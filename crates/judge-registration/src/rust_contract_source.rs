//! Check the contract on the executable declaration and bind reviewed I/O boundaries.
use vstd::prelude::*;

verus! {
/// Decide which production declarations meet this host's contract policy.
pub fn accepts_declaration(contract: bool, scheduled: bool, boundary: bool, matches: bool)
    -> (accepted: bool)
    ensures accepted == (contract && scheduled && !boundary || !contract && boundary && matches),
{
    if contract { scheduled && !boundary } else { boundary && matches }
}

fn comment_kind(kind: &str) -> (yes: bool)
    ensures yes == (kind@ == "line_comment"@ || kind@ == "block_comment"@),
{
    kind == "line_comment" || kind == "block_comment"
}

fn spec_arguments(guard: &str, comma: &str, spec_name: &str, last_kind: &str) -> (yes: bool)
    ensures yes == (guard@ == "verus_keep_ghost"@ && comma@ == ","@
        && spec_name@ == "verus_spec"@ && last_kind@ == "token_tree"@),
{
    guard == "verus_keep_ghost" && comma == "," && spec_name == "verus_spec"
        && last_kind == "token_tree"
}

pub(crate) fn substantive_token(t: &str) -> (yes: bool)
    ensures yes == (t@ != "("@ && t@ != ")"@ && t@ != ","@ && t@ != "true"@),
{
    t != "(" && t != ")" && t != "," && t != "true"
}

pub(crate) fn begins_ensures(word: &str, previous: Option<&str>) -> (yes: bool)
    ensures yes == (word@ == "ensures"@ && match previous {
        None => true, Some(p) => p@ == "=>"@ || p@ == ","@,
    }),
{
    word == "ensures" && match previous { None => true, Some(p) => p == "=>" || p == "," }
}

pub(crate) fn next_clause(word: &str) -> (yes: bool)
    ensures yes == (word@ == "decreases"@ || word@ == "opens_invariants"@
        || word@ == "no_unwind"@ || word@ == "returns"@),
{
    word == "decreases" || word == "opens_invariants" || word == "no_unwind" || word == "returns"
}

pub(crate) fn nonproduction(name: &str, single: Option<&str>) -> (skip: bool)
    ensures skip == (name@ == "test"@ || (name@ == "cfg"@ && match single {
        Some(t) => t@ == "test"@ || t@ == "verus_keep_ghost"@, None => false,
    })),
{
    name == "test" || (name == "cfg" && match single {
        Some(t) => t == "test" || t == "verus_keep_ghost", None => false,
    })
}

fn excludes_token(t: &str) -> (excludes: bool)
    ensures excludes == (t@ == "cfg"@ || t@ == "external"@ || t@ == "external_body"@ || t@ == "verify"@),
{
    t == "cfg" || t == "external" || t == "external_body" || t == "verify"
}

fn ghost_mode(t: &str) -> (skip: bool)
    ensures skip == (t@ == "spec"@ || t@ == "proof"@),
{
    t == "spec" || t == "proof"
}
}

#[cfg(not(verus_keep_ghost))]
pub use native::check_source;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::accepts_declaration;
    use sha2::{Digest, Sha256};
    use std::collections::{HashMap, HashSet};
    use tree_sitter::{Language, Node, Parser, Tree};

    // verus-boundary 24fba460a52778cbe2a67c48e52f46c895d260b779563a7e4498864bd56ac117 Enumerate named siblings through tree-sitter's node interface.
    fn named(node: Node<'_>) -> impl Iterator<Item = Node<'_>> {
        std::iter::successors(node.named_child(0), Node::next_named_sibling)
    }

    // verus-boundary 1c3fcfce68945ba1e33a76c9fc470d6793d94246c84159dcef192b44bfb51639 Borrow indexed children through the tree-sitter API.
    fn children(node: Node<'_>) -> impl Iterator<Item = Node<'_>> {
        (0..node.child_count()).filter_map(move |index| node.child(index))
    }

    // verus-boundary c5f9811c54eff538f4b244483ca709c7940a172790068a5f97681f730ed5c882 Pass the parser's node kind to comment_kind.
    fn comment(node: Node<'_>) -> bool {
        super::comment_kind(node.kind())
    }

    // verus-boundary 3e99e227549d9f967a19cafb23bfaf6bb439024f1a09e759a28389f6736b59c4 Slice the original UTF-8 source by the byte range returned by tree-sitter.
    fn spelling<'s>(node: Node<'_>, source: &'s str) -> &'s str {
        &source[node.byte_range()]
    }

    // Token boundaries and literal contents are part of the previously published fingerprint.
    fn tokens<'s>(node: Node<'_>, source: &'s str, emit: &mut impl FnMut(&'s str)) {
        if comment(node) {
            return;
        }
        if node.child_count() == 0 || node.kind().ends_with("_literal") {
            emit(spelling(node, source));
        } else {
            for child in children(node) {
                tokens(child, source, emit);
            }
        }
    }

    // verus-boundary 46a58866267cc725cdd8b33a9af25ea2310b721cd28e3e22ca2e5d6bd7ef4829 Feed token lengths and original bytes into sha2 preserving the registered boundary digest format.
    fn hash_tokens(digest: &mut Sha256, node: Node<'_>, source: &str) {
        tokens(node, source, &mut |token| {
            digest.update((token.len() as u64).to_be_bytes());
            digest.update(token.as_bytes());
        });
    }

    // verus-boundary a658b3451211977af6e4abd30fe4e17176aec6845abef75f6e976dae03211eff Collect parser token spellings as a native String.
    fn joined(node: Node<'_>, source: &str) -> String {
        let mut value = String::new();
        tokens(node, source, &mut |token| value.push_str(token));
        value
    }

    // verus-boundary 5abe5a10f178b2cbc721af15f6792f1ac8523532de1dfd2eeee1452e65bdd675 Project the parser's delimited child list without comment_kind nodes.
    fn arguments(tree: Node<'_>) -> Vec<Node<'_>> {
        (1..tree.child_count().saturating_sub(1))
            .filter_map(|i| tree.child(i))
            .filter(|n| !comment(*n))
            .collect()
    }

    // verus-boundary 7272608eaeb828512b15b939a01d44ba8d8fdbf26be56b2287060b825218281b Read the tree-sitter arguments field or return an empty list when absent.
    fn attr_args(attr: Node<'_>) -> Vec<Node<'_>> {
        attr.child_by_field_name("arguments")
            .map(arguments)
            .unwrap_or_default()
    }

    // verus-boundary 7e33cf2069c1136401176878c284e38282732122799f454fc1c3371f74b412fa Read the first named child from tree-sitter for the attribute name.
    fn attr_name(attr: Node<'_>, source: &str) -> String {
        attr.named_child(0)
            .map(|node| joined(node, source))
            .unwrap_or_default()
    }

    fn config_spec<'a>(attr: Node<'a>, source: &str) -> Option<Node<'a>> {
        if attr_name(attr, source) != "cfg_attr" {
            return None;
        }
        let args = attr_args(attr);
        match args.as_slice() {
            [guard, comma, spec, rest]
                if super::spec_arguments(
                    spelling(*guard, source),
                    spelling(*comma, source),
                    spelling(*spec, source),
                    rest.kind(),
                ) =>
            {
                Some(*rest)
            }
            _ => None,
        }
    }

    // verus-boundary 370dffdb1ef3ce9af17559a629ed7d74bcc66efa1e4fed89ed5bc99d455134d6 Fold substantive_token over the native token callback.
    fn substantive(node: Node<'_>, source: &str) -> bool {
        let mut found = false;
        tokens(node, source, &mut |t| found |= super::substantive_token(t));
        found
    }

    fn postcondition(attr: Node<'_>, source: &str) -> bool {
        let Some(spec) = config_spec(attr, source) else {
            return false;
        };
        let args = arguments(spec);
        let Some(pos) = args.iter().enumerate().position(|(i, n)| {
            super::begins_ensures(
                spelling(*n, source),
                i.checked_sub(1).map(|j| spelling(args[j], source)),
            )
        }) else {
            return false;
        };
        args[pos + 1..]
            .iter()
            .take_while(|n| !super::next_clause(spelling(**n, source)))
            .any(|n| substantive(*n, source))
    }

    fn ghost_or_test(attr: Node<'_>, source: &str) -> bool {
        let name = attr_name(attr, source);
        let arg = if name == "cfg" {
            match attr_args(attr).as_slice() {
                [arg] => Some(spelling(*arg, source)),
                _ => None,
            }
        } else {
            None
        };
        super::nonproduction(&name, arg)
    }

    fn can_exclude(attr: Node<'_>, source: &str) -> bool {
        match attr_name(attr, source).as_str() {
            "cfg" => joined(attr, source) != "cfg(not(test))",
            "cfg_attr" => {
                let args = attr_args(attr);
                let Some(comma) = args.iter().position(|n| spelling(*n, source) == ",") else {
                    return false;
                };
                args[comma + 1..].iter().any(|node| {
                    let mut excludes = false;
                    tokens(*node, source, &mut |token| {
                        excludes |= super::excludes_token(token)
                    });
                    excludes
                })
            }
            "verifier::external" | "verifier::external_body" | "verifier::verify" => true,
            _ => false,
        }
    }

    fn native_postcondition(node: Node<'_>, source: &str) -> bool {
        named(node)
            .filter(|q| q.kind() == "fn_qualifier")
            .flat_map(named)
            .filter(|clause| clause.kind() == "ensures_clause")
            .flat_map(named)
            .any(|n| substantive(n, source))
    }

    // verus-boundary cd86f48b022f2d2cbd2b6436e1177bec86b5938178bc5b57adf214c2138b31e3 Read parser function modes and fold ghost_mode over their tokens.
    fn ghost_function(node: Node<'_>, source: &str) -> bool {
        named(node)
            .filter(|n| n.kind() == "function_mode")
            .any(|mode| {
                let mut ghost = false;
                tokens(mode, source, &mut |t| ghost |= super::ghost_mode(t));
                ghost
            })
    }

    fn scope_name(node: Node<'_>, source: &str) -> Option<String> {
        match node.kind() {
            "function_item" | "mod_item" | "trait_item" => node
                .child_by_field_name("name")
                .map(|n| spelling(n, source).into()),
            "impl_item" => {
                let ty = joined(node.child_by_field_name("type")?, source);
                Some(match node.child_by_field_name("trait") {
                    Some(tr) => format!("<{ty} as {}>", joined(tr, source)),
                    None => ty,
                })
            }
            _ => None,
        }
    }

    fn parse(language: Language, source: &str) -> Result<Tree, String> {
        let mut parser = Parser::new();
        parser.set_language(&language).map_err(|e| e.to_string())?;
        parser
            .parse(source, None)
            .ok_or_else(|| "Rust parser stopped before producing a tree".into())
    }

    fn verify_parse(mut node: Node<'_>, path: &str, offset: usize) -> Result<(), String> {
        if !node.has_error() {
            return Ok(());
        }
        while let Some(error) = children(node).find(|n| n.has_error()) {
            node = error;
        }
        Err(format!(
            "{path}:{}: could not parse production Rust/Verus syntax",
            offset + node.start_position().row + 1
        ))
    }

    fn macro_name<'s>(node: Node<'_>, source: &'s str) -> &'s str {
        node.child_by_field_name("macro")
            .map(|name| spelling(name, source))
            .unwrap_or_default()
            .rsplit("::")
            .next()
            .unwrap_or_default()
    }

    // A bare thread_local! may resolve to a macro that generates items.
    // Only admit standard declarations whose entire body parses as data.
    fn standard_thread_locals(node: Node<'_>, source: &str) -> bool {
        if !node
            .child_by_field_name("macro")
            .is_some_and(|path| spelling(path, source) == "::std::thread_local")
        {
            return false;
        }
        let Some(body) = named(node).find(|n| n.kind() == "token_tree") else {
            return false;
        };
        let text = spelling(body, source);
        let Some(items) = text.get(1..text.len().saturating_sub(1)) else {
            return false;
        };
        let Ok(tree) = parse(tree_sitter_rust::LANGUAGE.into(), items) else {
            return false;
        };
        fn data(node: Node<'_>) -> bool {
            !matches!(
                node.kind(),
                "function_item"
                    | "function_signature_item"
                    | "closure_expression"
                    | "macro_invocation"
                    | "macro_definition"
                    | "mod_item"
                    | "attribute_item"
                    | "inner_attribute_item"
            ) && named(node).all(data)
        }
        let root = tree.root_node();
        let mut declarations = named(root).filter(|n| !comment(*n)).peekable();
        !root.has_error()
            && declarations.peek().is_some()
            && declarations.all(|n| {
                n.kind() == "static_item" && n.child_by_field_name("value").is_some() && data(n)
            })
    }

    // On a failed parse, distinguish Rust names from Verus syntax in the
    // grammar input only. Keep original byte offsets for names and digests.
    fn disambiguate_names(node: Node<'_>, source: &str, base: usize, text: &mut String) {
        if node.kind() == "identifier" {
            let mut rest = std::iter::successors(node.next_sibling(), Node::next_sibling)
                .filter(|n| !comment(*n))
                .map(|n| spelling(n, source));
            let next = rest.next();
            let start = "verus!".len() + (node.start_byte() - base);
            let identifier = match spelling(node, source) {
                "raw" if !matches!(next, Some("const" | "mut")) => {
                    std::iter::successors(node.prev_sibling(), Node::prev_sibling)
                        .find(|n| !comment(*n))
                        .is_some_and(|n| spelling(n, source) == "&")
                }
                "exists" => !next.is_some_and(|s| s.starts_with('|')),
                "proof" => matches!(next, Some("." | "," | ")" | "}" | "@")),
                "global" => next == Some("=="),
                "open" | "closed" => !matches!(next, Some("spec" | "proof" | "exec" | "fn")),
                "matches" => matches!(next, Some("!" | "}")),
                // Parse the grouped use tree as Rust. The compiler checks
                // broadcast semantics against the untouched source.
                "broadcast"
                    if next == Some("use") && rest.next().is_some_and(|s| s.starts_with('{')) =>
                {
                    text.replace_range(start..start + "broadcast".len(), "         ");
                    false
                }
                _ => false,
            };
            if identifier {
                text[start..start + 1].make_ascii_uppercase();
            }
        } else if node.kind() == "token_tree" {
            for child in named(node) {
                disambiguate_names(child, source, base, text);
            }
        }
    }

    fn parse_verus_body(
        body: Node<'_>,
        source: &str,
        path: &str,
        offset: usize,
    ) -> Result<(String, Tree), String> {
        let text = spelling(body, source);
        let inner = match (text.as_bytes().first(), text.as_bytes().last()) {
            (Some(b'{'), Some(b'}')) | (Some(b'('), Some(b')')) | (Some(b'['), Some(b']'))
                if body
                    .child(body.child_count() - 1)
                    .is_some_and(|end| !end.is_missing()) =>
            {
                &text[1..text.len() - 1]
            }
            _ => {
                return Err(format!(
                    "{path}:{}: could not parse production Rust/Verus syntax",
                    offset + 1
                ));
            }
        };
        let block = format!("verus!{{{inner}}}");
        let mut tree = parse(tree_sitter_verus::LANGUAGE.into(), &block)?;
        if tree.root_node().has_error() {
            let mut grammar_input = block.clone();
            disambiguate_names(body, source, body.start_byte(), &mut grammar_input);
            if grammar_input != block {
                tree = parse(tree_sitter_verus::LANGUAGE.into(), &grammar_input)?;
            }
        }
        verify_parse(tree.root_node(), path, offset)?;
        if !named(tree.root_node()).any(|node| node.kind() == "verus_block") {
            return Err(format!(
                "{path}:{}: could not parse verus! items",
                offset + 1
            ));
        }
        Ok((block, tree))
    }

    fn verify_rust_parse(node: Node<'_>, source: &str, path: &str) -> Result<(), String> {
        if node.is_error() || node.is_missing() {
            return verify_parse(node, path, 0);
        }
        let verus_macro = node.kind() == "macro_invocation" && macro_name(node, source) == "verus";
        for child in children(node).filter(|child| child.has_error()) {
            // The Rust lexer can reject Verus-only tokens in an otherwise delimited macro body.
            if verus_macro && child.kind() == "token_tree" {
                parse_verus_body(child, source, path, child.start_position().row)?;
            } else {
                verify_rust_parse(child, source, path)?;
            }
        }
        Ok(())
    }

    fn verus_attribute_errors(node: Node<'_>, source: &str) -> bool {
        if node.kind() == "attribute" {
            return config_spec(node, source).is_some();
        }
        let mut errors = children(node).filter(|n| n.has_error()).peekable();
        errors.peek().is_some() && errors.all(|n| verus_attribute_errors(n, source))
    }

    fn marker(node: Node<'_>, source: &str) -> bool {
        node.kind() == "line_comment"
            && spelling(node, source)
                .strip_prefix("//")
                .unwrap_or_default()
                .trim_start()
                .starts_with("verus-boundary")
    }

    fn boundaries<'s>(
        items: &[Node<'_>],
        source: &'s str,
        path: &str,
        offset: usize,
    ) -> Result<HashMap<usize, &'s str>, String> {
        let mut attached = HashMap::new();
        for (i, node) in items
            .iter()
            .copied()
            .enumerate()
            .filter(|(_, n)| marker(*n, source))
        {
            let mut row = node.start_position().row;
            let location = format!("{path}:{}", offset + row + 1);
            let parsed = spelling(node, source)
                .trim_end_matches('\r')
                .strip_prefix("// verus-boundary ")
                .and_then(|body| body.split_once(' '))
                .filter(|(hash, reason)| {
                    hash.len() == 64
                        && hash
                            .bytes()
                            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
                        && !reason.trim().is_empty()
                });
            let (hash, _) = parsed.ok_or_else(|| {
                format!("{location}: expected // verus-boundary <sha256> <reason>")
            })?;
            let prefix = &source[..node.start_byte()];
            if !prefix
                .rsplit('\n')
                .next()
                .unwrap_or_default()
                .trim()
                .is_empty()
            {
                return Err(format!(
                    "{location}: put the boundary annotation on its own line"
                ));
            }
            let mut target = None;
            for next in &items[i + 1..] {
                if next.start_position().row > row + 1 {
                    break;
                }
                if next.kind() == "attribute_item"
                    || named(*next).any(|n| n.kind() == "outer_doc_comment_marker")
                {
                    let end = next.end_position();
                    row = end.row.saturating_sub(usize::from(end.column == 0));
                    continue;
                }
                if marker(*next, source) {
                    return Err(format!("{location}: duplicate boundary annotation"));
                }
                if next.kind() == "function_item" {
                    target = Some(next.id());
                }
                break;
            }
            attached.insert(target.ok_or_else(||format!("{location}: boundary annotation must immediately precede a production function"))?,hash);
        }
        Ok(attached)
    }

    #[derive(Clone, Default)]
    struct Context {
        attrs: Sha256,
        excluded: bool,
    }

    impl Context {
        fn with_attrs(&self, attributes: &[Node<'_>], source: &str) -> Self {
            let mut context = self.clone();
            for attr in attributes {
                hash_tokens(&mut context.attrs, *attr, source);
                context.excluded |= can_exclude(*attr, source);
            }
            context
        }
    }

    struct Inspector<'a> {
        path: &'a str,
        scheduled: bool,
        names: HashSet<String>,
        errors: Vec<String>,
    }

    impl Inspector<'_> {
        fn visit(
            &mut self,
            parent: Node<'_>,
            source: &str,
            scope: &mut Vec<String>,
            enclosing: &Context,
            offset: usize,
        ) -> Result<(), String> {
            let mut items = Vec::new();
            for child in named(parent) {
                if child.kind() == "declaration_with_attrs" {
                    items.extend(named(child));
                } else {
                    items.push(child);
                }
            }
            let inner: Vec<_> = items
                .iter()
                .filter(|n| n.kind() == "inner_attribute_item")
                .filter_map(|n| n.named_child(0))
                .collect();
            if inner.iter().any(|a| ghost_or_test(*a, source)) {
                return Ok(());
            }
            let enclosing = enclosing.with_attrs(&inner, source);
            let markers = boundaries(&items, source, self.path, offset)?;
            let mut pending = Vec::new();
            for child in items {
                if comment(child) || child.kind() == "inner_attribute_item" {
                    continue;
                }
                if child.kind() == "attribute_item" {
                    pending.extend(child.named_child(0));
                    continue;
                }
                let attrs = std::mem::take(&mut pending);
                let boundary = markers.get(&child.id()).copied();
                let line = offset + child.start_position().row + 1;
                if attrs.iter().any(|a| ghost_or_test(*a, source))
                    || (child.kind() == "function_item" && ghost_function(child, source))
                {
                    if boundary.is_some() {
                        return Err(format!(
                            "{}:{line}: boundary annotation requires an executable production function",
                            self.path
                        ));
                    }
                    continue;
                }
                let context = enclosing.with_attrs(&attrs, source);
                let name = scope_name(child, source);
                let scoped = name.is_some();
                scope.extend(name);
                match child.kind() {
                    "function_item" => {
                        let name = scope.join("::");
                        if !self.names.insert(name.clone()) {
                            return Err(format!(
                                "{}:{line}: ambiguous production function {name}",
                                self.path
                            ));
                        }
                        let location = format!("{}:{line}: {name}", self.path);
                        let contract = !context.excluded
                            && (native_postcondition(child, source)
                                || attrs.iter().any(|a| postcondition(*a, source)));
                        let mut hash = context.attrs.clone();
                        hash_tokens(&mut hash, child, source);
                        let hash = hex::encode(hash.finalize());
                        if !accepts_declaration(
                            contract,
                            self.scheduled,
                            boundary.is_some(),
                            boundary == Some(hash.as_str()),
                        ) {
                            if contract {
                                if boundary.is_some() {
                                    self.errors.push(format!("{location}: already has a Verus contract; remove the boundary annotation"));
                                }
                                if !self.scheduled {
                                    self.errors.push(format!("{location}: register the production source with its scheduled Verus operation"));
                                }
                            } else {
                                let reason = if boundary.is_some() {
                                    "boundary fingerprint no longer matches"
                                } else {
                                    "missing a production Verus ensures contract"
                                };
                                self.errors
                                    .push(format!("{location}: {reason} (source sha256: {hash})"));
                            }
                        }
                        self.visit(child, source, scope, &context, offset)?;
                    }
                    "macro_invocation" => {
                        let macro_name = macro_name(child, source);
                        if macro_name == "verus" {
                            let body = named(child).last().ok_or_else(|| {
                                format!("{}:{line}: missing verus! body", self.path)
                            })?;
                            let start = offset + body.start_position().row;
                            let (block, tree) = parse_verus_body(body, source, self.path, start)?;
                            self.visit(tree.root_node(), &block, scope, &context, start)?;
                        } else {
                            let outer = if parent.kind() == "expression_statement" {
                                parent.parent().unwrap_or(parent)
                            } else {
                                parent
                            };
                            if macro_name == "include"
                                || matches!(
                                    outer.kind(),
                                    "source_file"
                                        | "declaration_list"
                                        | "declaration_with_attrs"
                                        | "verus_block"
                                ) && !standard_thread_locals(child, source)
                            {
                                return Err(format!(
                                    "{}:{line}: cannot enumerate functions from {macro_name}!; declare production functions directly in the registered Rust source",
                                    self.path
                                ));
                            }
                        }
                    }
                    "macro_definition" => {}
                    _ if child.named_child_count() > 0 => {
                        self.visit(child, source, scope, &context, offset)?
                    }
                    _ => {}
                }
                if scoped {
                    scope.pop();
                }
            }
            Ok(())
        }
    }

    pub fn check_source(path: &str, source: &[u8], verified: bool) -> Result<(), String> {
        let source =
            std::str::from_utf8(source).map_err(|e| format!("{path}: invalid UTF-8: {e}"))?;
        let mut tree = parse(tree_sitter_rust::LANGUAGE.into(), source)?;
        if tree.root_node().has_error() && verus_attribute_errors(tree.root_node(), source) {
            tree = parse(tree_sitter_verus::LANGUAGE.into(), source)?;
            verify_parse(tree.root_node(), path, 0)?;
        } else if tree.root_node().has_error() {
            verify_rust_parse(tree.root_node(), source, path)?;
        }
        let mut inspector = Inspector {
            path,
            scheduled: verified,
            names: HashSet::new(),
            errors: Vec::new(),
        };
        inspector.visit(
            tree.root_node(),
            source,
            &mut Vec::new(),
            &Context::default(),
            0,
        )?;
        if inspector.errors.is_empty() {
            Ok(())
        } else {
            Err(inspector.errors.join("\n"))
        }
    }
}
