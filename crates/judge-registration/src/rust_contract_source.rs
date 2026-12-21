//! Check the contract on the executable declaration and bind reviewed I/O boundaries.
use vstd::prelude::*;

verus! {
enum SourceAction { Inspect, RustErrors, Verus }

fn source_action<F: FnOnce() -> bool>(error: bool, attributes: F) -> (out: SourceAction)
    requires attributes.requires(()),
    ensures if error {
        (attributes.ensures((), true) && out == SourceAction::Verus)
        || (attributes.ensures((), false) && out == SourceAction::RustErrors)
    } else { out == SourceAction::Inspect },
{
    if !error { SourceAction::Inspect }
    else if attributes() { SourceAction::Verus }
    else { SourceAction::RustErrors }
}

fn parse_result<F: FnOnce() -> String>(failed: bool, message: F) -> (out: Result<(), String>)
    requires message.requires(()),
    ensures if failed { out matches Err(e) && message.ensures((), e) } else { out == Ok(()) },
{
    if failed { Err(message()) } else { Ok(()) }
}

fn executable(ghost_attr: bool, ghost_fn: bool, boundary: bool) -> (out: Result<bool, ()>)
    ensures out == if ghost_attr || ghost_fn { if boundary { Err(()) } else { Ok(false) } }
        else { Ok(true) },
{
    if ghost_attr || ghost_fn {
        if boundary { return Err(()); }
        return Ok(false);
    }
    Ok(true)
}

enum Diagnostic { Accept, Contract { remove: bool, register: bool }, Changed, Missing }

fn declaration(excluded: bool, native: bool, attr: bool, scheduled: bool, boundary: Option<&str>, hash: &str)
    -> (out: Diagnostic)
    ensures ({
        let contract = !excluded && (native || attr);
        out == if contract {
            if scheduled && boundary.is_none() { Diagnostic::Accept }
            else { Diagnostic::Contract { remove: boundary.is_some(), register: !scheduled } }
        } else { match boundary {
            None => Diagnostic::Missing,
            Some(value) => if value@ == hash@ { Diagnostic::Accept } else { Diagnostic::Changed },
        } }
    }),
{
    let contract = !excluded && (native || attr);
    if accepts_declaration(contract, scheduled, boundary.is_some(), boundary == Some(hash)) {
        Diagnostic::Accept
    } else if contract {
        Diagnostic::Contract { remove: boundary.is_some(), register: !scheduled }
    } else if boundary.is_some() { Diagnostic::Changed } else { Diagnostic::Missing }
}

enum MacroAction { Verus, Skip, Reject }

fn macro_action<F: FnOnce() -> bool>(name: &str, outer: &str, standard_data: F) -> (out: MacroAction)
    requires standard_data.requires(()),
    ensures if name@ == "verus"@ { out == MacroAction::Verus }
        else if name@ == "include"@ { out == MacroAction::Reject }
        else if outer@ == "source_file"@ || outer@ == "declaration_list"@
            || outer@ == "declaration_with_attrs"@ || outer@ == "verus_block"@ {
            (standard_data.ensures((), true) && out == MacroAction::Skip)
            || (standard_data.ensures((), false) && out == MacroAction::Reject)
        } else { out == MacroAction::Skip },
{
    if name == "verus" { return MacroAction::Verus; }
    if name == "include" || ((outer == "source_file" || outer == "declaration_list"
        || outer == "declaration_with_attrs" || outer == "verus_block") && !standard_data()) {
        return MacroAction::Reject;
    }
    MacroAction::Skip
}

fn boundary_marker(kind: &str, prefix: bool) -> (marked: bool)
    ensures marked == (kind@ == "line_comment"@ && prefix),
{
    kind == "line_comment" && prefix
}

fn annotation<'a>(parsed: Option<(&'a str, bool)>, own_line: bool)
    -> (out: Result<&'a str, &'static str>)
    ensures out == match parsed {
        Some((hash, true)) if super::wire::digest_text(hash@) =>
            if own_line { Ok(hash) } else { Err("put the boundary annotation on its own line") },
        _ => Err("expected // verus-boundary <sha256> <reason>"),
    },
{
    if let Some((hash, true)) = parsed {
        if super::wire::is_digest(hash) {
            if !own_line { return Err("put the boundary annotation on its own line"); }
            return Ok(hash);
        }
    }
    Err("expected // verus-boundary <sha256> <reason>")
}

enum Attachment { Continue, Function, Duplicate, Stop }

fn attachment(gap: bool, kind: &str, docs: bool, marker: bool) -> (out: Attachment)
    ensures out == if gap { Attachment::Stop }
        else if kind@ == "attribute_item"@ || docs { Attachment::Continue }
        else if marker { Attachment::Duplicate }
        else if kind@ == "function_item"@ { Attachment::Function } else { Attachment::Stop },
{
    if gap { return Attachment::Stop; }
    if kind == "attribute_item" || docs { return Attachment::Continue; }
    if marker { return Attachment::Duplicate; }
    if kind == "function_item" { Attachment::Function } else { Attachment::Stop }
}

fn inherited_exclusion(parent: bool, local: bool) -> (excluded: bool)
    ensures excluded == (parent || local),
{
    parent || local
}

fn parsed_tree<T>(tree: Option<T>) -> (out: Result<T, &'static str>)
    ensures out == match tree {
        Some(t) => Ok(t), None => Err("Rust parser stopped before producing a tree"),
    },
{
    tree.ok_or("Rust parser stopped before producing a tree")
}

fn data_kind(kind: &str) -> (ok: bool)
    ensures ok == !(kind@ == "function_item"@ || kind@ == "function_signature_item"@
        || kind@ == "closure_expression"@ || kind@ == "macro_invocation"@
        || kind@ == "macro_definition"@ || kind@ == "mod_item"@
        || kind@ == "attribute_item"@ || kind@ == "inner_attribute_item"@),
{
    kind != "function_item" && kind != "function_signature_item" && kind != "closure_expression"
        && kind != "macro_invocation" && kind != "macro_definition" && kind != "mod_item"
        && kind != "attribute_item" && kind != "inner_attribute_item"
}

fn initialized_static<F: FnOnce() -> bool>(kind: &str, initialized: bool, data: F) -> (ok: bool)
    requires data.requires(()),
    ensures if kind@ == "static_item"@ && initialized { data.ensures((), ok) } else { !ok },
{
    kind == "static_item" && initialized && data()
}

fn complete_list<F: FnOnce() -> bool>(error: bool, any: bool, all: F) -> (ok: bool)
    requires all.requires(()),
    ensures if !error && any { all.ensures((), ok) } else { !ok },
{
    !error && any && all()
}

enum NameEdit { Capitalize, Blank, Preserve }

fn grammar_name(name: &str, next: Option<&str>, borrowed: bool, pipe: bool, group: bool)
    -> (edit: NameEdit)
    ensures edit == if name@ == "broadcast"@ && (next matches Some(n) && n@ == "use"@) && group {
        NameEdit::Blank
    } else if (name@ == "raw"@ && borrowed && !(next matches Some(n) && (n@ == "const"@ || n@ == "mut"@)))
        || (name@ == "exists"@ && !pipe)
        || (name@ == "proof"@ && (next matches Some(n) &&
            (n@ == "."@ || n@ == ","@ || n@ == ")"@ || n@ == "}"@ || n@ == "@"@)))
        || (name@ == "global"@ && (next matches Some(n) && n@ == "=="@))
        || ((name@ == "open"@ || name@ == "closed"@) && !(next matches Some(n) &&
            (n@ == "spec"@ || n@ == "proof"@ || n@ == "exec"@ || n@ == "fn"@)))
        || (name@ == "matches"@ && (next matches Some(n) && (n@ == "!"@ || n@ == "}"@))) {
        NameEdit::Capitalize
    } else { NameEdit::Preserve },
{
    if name == "broadcast" && next == Some("use") && group { return NameEdit::Blank; }
    let identifier = if name == "raw" { borrowed && next != Some("const") && next != Some("mut") }
        else if name == "exists" { !pipe }
        else if name == "proof" { next == Some(".") || next == Some(",") || next == Some(")")
            || next == Some("}") || next == Some("@") }
        else if name == "global" { next == Some("==") }
        else if name == "open" || name == "closed" { next != Some("spec") && next != Some("proof")
            && next != Some("exec") && next != Some("fn") }
        else { name == "matches" && (next == Some("!") || next == Some("}")) };
    if identifier { NameEdit::Capitalize } else { NameEdit::Preserve }
}

fn delimited(first: Option<u8>, last: Option<u8>, closed: bool) -> (ok: bool)
    ensures ok == (closed && ((first == Some(b'{') && last == Some(b'}'))
        || (first == Some(b'(') && last == Some(b')')) || (first == Some(b'[') && last == Some(b']')))),
{
    closed && matches!((first, last), (Some(b'{'), Some(b'}')) | (Some(b'('), Some(b')'))
        | (Some(b'['), Some(b']')))
}

fn reparse<T, F: FnOnce() -> Result<T, String>>(tree: T, before: &str, after: &str, retry: F)
    -> (out: Result<T, String>)
    requires retry.requires(()),
    ensures if before@ == after@ { out == Ok(tree) } else { retry.ensures((), out) },
{
    if before == after { Ok(tree) } else { retry() }
}

fn verus_child(invocation: bool, name: &str, kind: &str) -> (yes: bool)
    ensures yes == (invocation && name@ == "verus"@ && kind@ == "token_tree"@),
{
    invocation && name == "verus" && kind == "token_tree"
}

enum TokenAction { Ignore, Emit, Descend }

fn token_action(kind: &str, children: u32, literal: bool) -> (out: TokenAction)
    ensures out == if kind@ == "line_comment"@ || kind@ == "block_comment"@ { TokenAction::Ignore }
        else if children == 0 || literal { TokenAction::Emit } else { TokenAction::Descend },
{
    if comment_kind(kind) { TokenAction::Ignore }
    else if children == 0 || literal { TokenAction::Emit }
    else { TokenAction::Descend }
}

// A parser child can contribute a result or be skipped. Never inspect past a decision.
fn first_selected<T, F: Fn(u32) -> Option<T>>(count: u32, select: F) -> (out: Option<T>)
    requires forall|i:u32| i < count ==> #[trigger] select.requires((i,)),
    ensures match out {
        None => forall|i:u32| i < count ==> #[trigger] select.ensures((i,), None),
        Some(_) => exists|i:u32| i < count && #[trigger] select.ensures((i,), out)
            && forall|j:u32| j < i ==> #[trigger] select.ensures((j,), None),
    },
{
    for i in 0..count
        invariant
            forall|j:u32| j < count ==> #[trigger] select.requires((j,)),
            forall|j:u32| j < i ==> #[trigger] select.ensures((j,), None),
    {
        let choice = select(i);
        assert(select.ensures((i,), choice));
        if choice.is_some() { return choice; }
    }
    None
}

fn configured_spec<'a, T, F>(name: &str, args: &'a [T], matches_spec: F) -> (out: Option<&'a T>)
    where F: FnOnce(&T, &T, &T, &T) -> bool,
    requires args.len() == 4 ==> matches_spec.requires((&args[0], &args[1], &args[2], &args[3])),
    ensures if name@ == "cfg_attr"@ && args.len() == 4 {
        exists|ok:bool| #[trigger] matches_spec.ensures((&args[0], &args[1], &args[2], &args[3]), ok)
            && out == if ok { Some(&args[3]) } else { None }
    } else { out.is_none() },
{
    if name != "cfg_attr" || args.len() != 4 { return None; }
    let ok = matches_spec(&args[0], &args[1], &args[2], &args[3]);
    if ok { Some(&args[3]) } else { None }
}

fn sole_argument<'a, T>(args: &'a [T]) -> (out: Option<&'a T>)
    ensures out == if args.len() == 1 { Some(&args[0]) } else { None },
{
    if args.len() == 1 { Some(&args[0]) } else { None }
}

#[verifier::prophetic]
spec fn starts_at<T, F: Fn(Option<&T>, &T) -> bool>(args: &[T], start: F, i: int, yes: bool) -> bool {
    start.ensures((if i == 0 { None } else { Some(&args[i-1]) }, &args[i]), yes)
}

// The first delimiter opens the scan. The first decisive token after it wins.
fn after_delimiter<T, F, G>(args: &[T], start: F, decide: G) -> (yes: bool)
    where F: Fn(Option<&T>, &T) -> bool, G: Fn(&T) -> Option<bool>,
    requires
        forall|p:Option<&T>, n:&T| #[trigger] start.requires((p,n)),
        forall|n:&T| #[trigger] decide.requires((n,)),
    ensures
        (!yes && forall|j:int| 0 <= j < args.len() ==> #[trigger] starts_at(args,start,j,false))
        || exists|i:int| 0 <= i < args.len() && #[trigger] starts_at(args,start,i,true)
            && (forall|j:int| 0 <= j < i ==> #[trigger] starts_at(args,start,j,false))
            && ((!yes && forall|j:int| i < j < args.len() ==> #[trigger] decide.ensures((&args[j],), None))
                || exists|k:int| i < k < args.len() && #[trigger] decide.ensures((&args[k],), Some(yes))
                    && forall|j:int| i < j < k ==> #[trigger] decide.ensures((&args[j],), None)),
{
    for i in 0..args.len()
        invariant
            forall|p:Option<&T>, n:&T| #[trigger] start.requires((p,n)),
            forall|n:&T| #[trigger] decide.requires((n,)),
            forall|j:int| 0 <= j < i ==> #[trigger] starts_at(args,start,j,false),
    {
        let previous = if i == 0 { None } else { Some(&args[i-1]) };
        let opened = start(previous, &args[i]);
        assert(starts_at(args,start,i as int,opened));
        if !opened { continue; }
        for k in (i+1)..args.len()
            invariant
                i < args.len(),
                forall|n:&T| #[trigger] decide.requires((n,)),
                starts_at(args,start,i as int,true),
                forall|j:int| 0 <= j < i ==> #[trigger] starts_at(args,start,j,false),
                forall|j:int| i < j < k ==> #[trigger] decide.ensures((&args[j],), None),
        {
            let decision = decide(&args[k]);
            assert(decide.ensures((&args[k as int],), decision));
            if let Some(value) = decision { return value; }
        }
        return false;
    }
    false
}

fn clause_token<F: FnOnce() -> bool>(word: &str, content: F) -> (out: Option<bool>)
    requires content.requires(()),
    ensures if word@ == "decreases"@ || word@ == "opens_invariants"@ ||
        word@ == "no_unwind"@ || word@ == "returns"@ { out == Some(false) }
    else { (content.ensures((), true) && out == Some(true))
        || (content.ensures((), false) && out == None) },
{
    if next_clause(word) { Some(false) }
    else if content() { Some(true) } else { None }
}

fn excluded_attribute<F: FnOnce() -> bool>(name: &str, test_guard: bool, conditional: F)
    -> (out: bool)
    requires conditional.requires(()),
    ensures if name@ == "cfg_attr"@ { conditional.ensures((), out) }
        else { out == ((name@ == "cfg"@ && !test_guard) || name@ == "verifier::external"@
            || name@ == "verifier::external_body"@ || name@ == "verifier::verify"@) },
{
    if name == "cfg_attr" { return conditional(); }
    (name == "cfg" && !test_guard) || name == "verifier::external"
        || name == "verifier::external_body" || name == "verifier::verify"
}

enum Part { Qualifier, Ensures, Mode }

fn selected_child<F: FnOnce() -> bool>(kind: &str, part: Part, inspect: F) -> (hit: Option<()>)
    requires inspect.requires(()),
    ensures if match part {
        Part::Qualifier => kind@ == "fn_qualifier"@,
        Part::Ensures => kind@ == "ensures_clause"@,
        Part::Mode => kind@ == "function_mode"@,
    } { inspect.ensures((), hit.is_some()) } else { hit.is_none() },
{
    let selected = match part {
        Part::Qualifier => kind == "fn_qualifier",
        Part::Ensures => kind == "ensures_clause",
        Part::Mode => kind == "function_mode",
    };
    if selected && inspect() { Some(()) } else { None }
}

fn error_child<T>(node: T, failed: bool) -> (out: Option<T>)
    ensures out == if failed { Some(node) } else { None },
{
    if failed { Some(node) } else { None }
}

fn rust_child<V, R>(invocation: bool, name: &str, kind: &str, parse_block: V, rust: R)
    -> (out: Result<(), String>)
    where V: FnOnce() -> Result<(), String>, R: FnOnce() -> Result<(), String>,
    requires parse_block.requires(()), rust.requires(()),
    ensures if invocation && name@ == "verus"@ && kind@ == "token_tree"@ {
        parse_block.ensures((), out)
    } else { rust.ensures((), out) },
{
    if verus_child(invocation, name, kind) { parse_block() } else { rust() }
}

#[verifier::prophetic]
spec fn child_passed<C: Fn(u32) -> Result<(), String>>(child: C, i: u32) -> bool {
    exists|result:Result<(),String>| result.is_ok() && #[trigger] child.ensures((i,), result)
}

fn rust_errors<F, C>(error: bool, missing: bool, report: F, count: u32, child: C)
    -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(), String>, C: Fn(u32) -> Result<(), String>,
    requires report.requires(()), forall|i:u32| i < count ==> #[trigger] child.requires((i,)),
    ensures if error || missing { report.ensures((), out) } else {
        match out {
            Ok(()) => forall|j:u32| j < count ==> #[trigger] child_passed(child,j),
            Err(_) => exists|i:u32| i < count && #[trigger] child.ensures((i,), out)
                && forall|j:u32| j < i ==> #[trigger] child_passed(child,j),
        }
    },
{
    if error || missing { return report(); }
    for i in 0..count
        invariant
            !error && !missing,
            forall|j:u32| j < count ==> #[trigger] child.requires((j,)),
            forall|j:u32| j < i ==> #[trigger] child_passed(child,j),
    {
        let result = child(i);
        assert(child.ensures((i,), result));
        if result.is_err() { return result; }
        assert(child_passed(child,i));
    }
    Ok(())
}

fn attribute_errors<F, C>(kind: &str, configured: F, count: u32, child: C) -> (ok: bool)
    where F: FnOnce() -> bool, C: Fn(u32) -> Option<bool>,
    requires configured.requires(()), forall|i:u32| i < count ==> #[trigger] child.requires((i,)),
    ensures if kind@ == "attribute"@ { configured.ensures((), ok) }
        else if ok {
            (exists|i:u32| i < count && #[trigger] child.ensures((i,), Some(true))) &&
            forall|j:u32| j < count ==> #[trigger] child.ensures((j,), None) || child.ensures((j,), Some(true))
        } else {
            (forall|j:u32| j < count ==> #[trigger] child.ensures((j,), None)) ||
            exists|i:u32| i < count && #[trigger] child.ensures((i,), Some(false))
        },
{
    if kind == "attribute" { return configured(); }
    let mut seen = false;
    for i in 0..count
        invariant
            kind@ != "attribute"@,
            forall|j:u32| j < count ==> #[trigger] child.requires((j,)),
            forall|j:u32| j < i ==> #[trigger] child.ensures((j,), None) || child.ensures((j,), Some(true)),
            seen ==> exists|j:u32| j < i && #[trigger] child.ensures((j,), Some(true)),
            !seen ==> forall|j:u32| j < i ==> #[trigger] child.ensures((j,), None),
    {
        let result = child(i);
        assert(child.ensures((i,), result));
        match result { Some(false) => return false, Some(true) => seen = true, None => () }
    }
    seen
}

enum Scope { Named, Impl, Other }

fn scope_kind(kind: &str) -> (out: Scope)
    ensures out == if kind@ == "function_item"@ || kind@ == "mod_item"@ || kind@ == "trait_item"@ {
        Scope::Named
    } else if kind@ == "impl_item"@ { Scope::Impl } else { Scope::Other },
{
    if kind == "function_item" || kind == "mod_item" || kind == "trait_item" { Scope::Named }
    else if kind == "impl_item" { Scope::Impl } else { Scope::Other }
}

fn qualified_scope<T, N, I, Q>(scope: Scope, named: N, implementation: I, qualify: Q)
    -> (out: Option<T>)
    where N: FnOnce() -> Option<T>, I: FnOnce() -> Option<(T, Option<T>)>, Q: FnOnce(T, T) -> T,
    requires named.requires(()), implementation.requires(()),
        forall|ty:T, tr:T| #[trigger] qualify.requires((ty, tr)),
    ensures match scope {
        Scope::Other => out.is_none(),
        Scope::Named => named.ensures((), out),
        Scope::Impl =>
            (implementation.ensures((), None) && out.is_none()) ||
            (exists|ty:T| #[trigger] implementation.ensures((), Some((ty, None))) && out == Some(ty)) ||
            (exists|ty:T, tr:T| #[trigger] implementation.ensures((), Some((ty, Some(tr))))
                && (out matches Some(name) && qualify.ensures((ty, tr), name))),
    },
{
    match scope {
        Scope::Other => None,
        Scope::Named => named(),
        Scope::Impl => {
            let (ty, tr) = implementation()?;
            Some(match tr { Some(t) => qualify(ty, t), None => ty })
        }
    }
}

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
    use super::{Diagnostic, MacroAction, SourceAction};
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
    // verus-boundary 6c1b365ef2dfdd57510a2a650aa7d36a61ec80b1a527fa471ff8e6b88f39efd8 Read Tree-sitter node properties and recursively emit the original spelling selected by token_action.
    fn tokens<'s>(node: Node<'_>, source: &'s str, emit: &mut impl FnMut(&'s str)) {
        match super::token_action(
            node.kind(),
            node.child_count(),
            node.kind().ends_with("_literal"),
        ) {
            super::TokenAction::Ignore => (),
            super::TokenAction::Emit => emit(spelling(node, source)),
            super::TokenAction::Descend => {
                for child in children(node) {
                    tokens(child, source, emit);
                }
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

    // verus-boundary 5eb795e4924e55dd3e96c6a578a2931373dba0e45b9d1383729e77b6a555d645 Pass parser arguments by index to configured_spec and their spellings to spec_arguments.
    fn config_spec<'a>(attr: Node<'a>, source: &str) -> Option<Node<'a>> {
        super::configured_spec(
            &attr_name(attr, source),
            &attr_args(attr),
            |g, c, s, body| {
                super::spec_arguments(
                    spelling(*g, source),
                    spelling(*c, source),
                    spelling(*s, source),
                    body.kind(),
                )
            },
        )
        .copied()
    }

    // verus-boundary 370dffdb1ef3ce9af17559a629ed7d74bcc66efa1e4fed89ed5bc99d455134d6 Fold substantive_token over the native token callback.
    fn substantive(node: Node<'_>, source: &str) -> bool {
        let mut found = false;
        tokens(node, source, &mut |t| found |= super::substantive_token(t));
        found
    }

    // verus-boundary 84f674a8af3c5bae42ae6170cfee684188da46cd132a865bd2226d459d7fd93c Supply ordered parser nodes and token content to after_delimiter and clause_token.
    fn postcondition(attr: Node<'_>, source: &str) -> bool {
        let Some(spec) = config_spec(attr, source) else {
            return false;
        };
        super::after_delimiter(
            &arguments(spec),
            |previous, node| {
                super::begins_ensures(
                    spelling(*node, source),
                    previous.map(|p| spelling(*p, source)),
                )
            },
            |node| super::clause_token(spelling(*node, source), || substantive(*node, source)),
        )
    }

    // verus-boundary 65e50fab6c2f2a371c31d09d2f95b8bdbca490a32143c089102a983704c8f2fd Supply the name and spelling selected by sole_argument to nonproduction.
    fn ghost_or_test(attr: Node<'_>, source: &str) -> bool {
        let single = super::sole_argument(&attr_args(attr)).map(|arg| spelling(*arg, source));
        super::nonproduction(&attr_name(attr, source), single)
    }

    // verus-boundary 380299b44c9a220c6870708081c79d5c6abb9444c0f89712efd8cbd328195f32 Supply attribute spellings and native token folds to excluded_attribute and after_delimiter.
    fn can_exclude(attr: Node<'_>, source: &str) -> bool {
        let name = attr_name(attr, source);
        super::excluded_attribute(
            &name,
            name == "cfg" && joined(attr, source) == "cfg(not(test))",
            || {
                super::after_delimiter(
                    &attr_args(attr),
                    |_, node| spelling(*node, source) == ",",
                    |node| {
                        let mut excludes = false;
                        tokens(*node, source, &mut |token| {
                            excludes |= super::excludes_token(token)
                        });
                        excludes.then_some(true)
                    },
                )
            },
        )
    }

    // verus-boundary 6a8b7b01d0a70b02842b1a73eb470c645be961d579e016c0470948c858c29ca8 Read Tree-sitter named children and token facts through first_selected and selected_child.
    fn native_postcondition(node: Node<'_>, source: &str) -> bool {
        super::first_selected(node.child_count(), |i| {
            let q = node.child(i).filter(|n| n.is_named())?;
            super::selected_child(q.kind(), super::Part::Qualifier, || {
                super::first_selected(q.child_count(), |j| {
                    let clause = q.child(j).filter(|n| n.is_named())?;
                    super::selected_child(clause.kind(), super::Part::Ensures, || {
                        super::first_selected(clause.child_count(), |k| {
                            substantive(clause.child(k).filter(|n| n.is_named())?, source)
                                .then_some(())
                        })
                        .is_some()
                    })
                })
                .is_some()
            })
        })
        .is_some()
    }

    // verus-boundary 3963d9f76cc16bc1f5d2c58e7c32f1a0ce9cc3334c4822c27da00b89f8c7e639 Read native function mode tokens through first_selected, selected_child and ghost_mode.
    fn ghost_function(node: Node<'_>, source: &str) -> bool {
        super::first_selected(node.child_count(), |i| {
            let mode = node.child(i).filter(|n| n.is_named())?;
            super::selected_child(mode.kind(), super::Part::Mode, || {
                let mut ghost = false;
                tokens(mode, source, &mut |t| ghost |= super::ghost_mode(t));
                ghost
            })
        })
        .is_some()
    }

    // verus-boundary 3f152295a182335c2c82e7f87de183464103f8612baa833b58620b3fbf6ed182 Provide native fields and formatting to qualified_scope and scope_kind.
    fn scope_name(node: Node<'_>, source: &str) -> Option<String> {
        super::qualified_scope(
            super::scope_kind(node.kind()),
            || {
                node.child_by_field_name("name")
                    .map(|n| spelling(n, source).into())
            },
            || {
                let ty = joined(node.child_by_field_name("type")?, source);
                let tr = node.child_by_field_name("trait").map(|t| joined(t, source));
                Some((ty, tr))
            },
            |ty, tr| format!("<{ty} as {tr}>"),
        )
    }

    // verus-boundary 7e245a82a8a163d42b8a242a9ba655b9d3b09f44a3a03a82e854ee16ca8c6173 Initialize the Tree-sitter language and pass the optional native parse result to parsed_tree.
    fn parse(language: Language, source: &str) -> Result<Tree, String> {
        let mut parser = Parser::new();
        parser.set_language(&language).map_err(|e| e.to_string())?;
        Ok(super::parsed_tree(parser.parse(source, None))?)
    }

    // verus-boundary 9d947e28e3dd17af61d35157bc8c7379a93f8afd5cf3b129f26d0d8db23dfdf1 Read the Tree-sitter error bit and coordinates at each first_selected failing child for parse_result.
    fn verify_parse(mut node: Node<'_>, path: &str, offset: usize) -> Result<(), String> {
        super::parse_result(node.has_error(), || {
            while let Some(error) = super::first_selected(node.child_count(), |i| {
                let child = node.child(i)?;
                super::error_child(child, child.has_error())
            }) {
                node = error;
            }
            format!(
                "{path}:{}: could not parse production Rust/Verus syntax",
                offset + node.start_position().row + 1
            )
        })
    }

    // verus-boundary 2ace5908f8920caa28554b83785a46c3a687e6311c9afc95ea183c49a3620495 Extract the terminal path component from the parser macro field.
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
    // verus-boundary 3e25ae2f0c07bdc58d5866d07a6f508d0dadfe389d18011ff0c7c3ab2541c9f4 Parse the standard macro body through Tree-sitter and supply its declarations to complete_list and initialized_static.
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
        // verus-boundary 86b570cb308a0fd9cdb2c4ee1a01c5f2b204c6ddcb9fea0f186bd7173accb81c Visit native named child nodes recursively under the data_kind restriction.
        fn data(node: Node<'_>) -> bool {
            super::data_kind(node.kind()) && named(node).all(data)
        }
        let root = tree.root_node();
        let mut declarations = named(root).filter(|n| !comment(*n)).peekable();
        super::complete_list(root.has_error(), declarations.peek().is_some(), || {
            declarations.all(|n| {
                super::initialized_static(
                    n.kind(),
                    n.child_by_field_name("value").is_some(),
                    || data(n),
                )
            })
        })
    }

    // On a failed parse, distinguish Rust names from Verus syntax in the
    // grammar input only. Keep original byte offsets for names and digests.
    // verus-boundary 2e9f26b2ca5c4a5cb8b248cddac8e7e8a05fe2f04e346f0aec3084de33d66a11 Extract adjacent non-comment tokens and apply grammar_name edits to a separate grammar buffer.
    fn disambiguate_names(node: Node<'_>, source: &str, base: usize, text: &mut String) {
        if node.kind() == "identifier" {
            let mut rest = std::iter::successors(node.next_sibling(), Node::next_sibling)
                .filter(|n| !comment(*n))
                .map(|n| spelling(n, source));
            let next = rest.next();
            let start = "verus!".len() + (node.start_byte() - base);
            let name = spelling(node, source);
            let borrowed = name == "raw"
                && std::iter::successors(node.prev_sibling(), Node::prev_sibling)
                    .find(|n| !comment(*n))
                    .is_some_and(|n| spelling(n, source) == "&");
            let group = name == "broadcast" && rest.next().is_some_and(|s| s.starts_with('{'));
            match super::grammar_name(
                name,
                next,
                borrowed,
                next.is_some_and(|s| s.starts_with('|')),
                group,
            ) {
                super::NameEdit::Capitalize => text[start..start + 1].make_ascii_uppercase(),
                // Keep grouped imports at the original offsets in the grammar input.
                super::NameEdit::Blank => {
                    text.replace_range(start..start + "broadcast".len(), "         ")
                }
                super::NameEdit::Preserve => (),
            }
        } else if node.kind() == "token_tree" {
            for child in named(node) {
                disambiguate_names(child, source, base, text);
            }
        }
    }

    // verus-boundary 49f0014bf8d14f041d014e72f66a813ae0b444955437bef110ee899912f4ba05 Observe parser delimiters and parse errors for delimited and reparse while preserving original source offsets.
    fn parse_verus_body(
        body: Node<'_>,
        source: &str,
        path: &str,
        offset: usize,
    ) -> Result<(String, Tree), String> {
        let text = spelling(body, source);
        if !super::delimited(
            text.as_bytes().first().copied(),
            text.as_bytes().last().copied(),
            body.child_count()
                .checked_sub(1)
                .and_then(|i| body.child(i))
                .is_some_and(|end| !end.is_missing()),
        ) {
            return Err(format!(
                "{path}:{}: could not parse production Rust/Verus syntax",
                offset + 1
            ));
        }
        let inner = &text[1..text.len() - 1];
        let block = format!("verus!{{{inner}}}");
        let mut tree = parse(tree_sitter_verus::LANGUAGE.into(), &block)?;
        if tree.root_node().has_error() {
            let mut grammar_input = block.clone();
            disambiguate_names(body, source, body.start_byte(), &mut grammar_input);
            tree = super::reparse(tree, &block, &grammar_input, || {
                parse(tree_sitter_verus::LANGUAGE.into(), &grammar_input)
            })?;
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

    // verus-boundary 34b6af9e7bae25d3e3f7cfa470152dbcf848a5acb9ad76549088571700faabd7 Supply Tree-sitter flags, children and recursive grammar readers to rust_errors and rust_child.
    fn verify_rust_parse(node: Node<'_>, source: &str, path: &str) -> Result<(), String> {
        super::rust_errors(
            node.is_error(),
            node.is_missing(),
            || verify_parse(node, path, 0),
            node.child_count(),
            |i| {
                let Some(child) = node
                    .child(i)
                    .and_then(|n| super::error_child(n, n.has_error()))
                else {
                    return Ok(());
                };
                let invocation = node.kind() == "macro_invocation";
                let name = if invocation {
                    macro_name(node, source)
                } else {
                    ""
                };
                super::rust_child(
                    invocation,
                    name,
                    child.kind(),
                    || {
                        parse_verus_body(child, source, path, child.start_position().row)
                            .map(|_| ())
                    },
                    || verify_rust_parse(child, source, path),
                )
            },
        )
    }

    // verus-boundary b7b6d56bf3da48ff6a00ba3e5c0fc8b973180dfd7a9e77cc78438d9472b5733e Read parser child errors and recursively provide configured attribute observations to attribute_errors.
    fn verus_attribute_errors(node: Node<'_>, source: &str) -> bool {
        super::attribute_errors(
            node.kind(),
            || config_spec(node, source).is_some(),
            node.child_count(),
            |i| {
                let child = node.child(i)?;
                super::error_child(child, child.has_error())
                    .map(|n| verus_attribute_errors(n, source))
            },
        )
    }

    // verus-boundary ebbacdc2aea02a8b1b1062afdd8b4a7735387d7384d360fc7f43316a92e3e77c Observe the line comment prefix and spelling for boundary_marker.
    fn marker(node: Node<'_>, source: &str) -> bool {
        super::boundary_marker(
            node.kind(),
            node.kind() == "line_comment"
                && spelling(node, source)
                    .strip_prefix("//")
                    .unwrap_or_default()
                    .trim_start()
                    .starts_with("verus-boundary"),
        )
    }

    // verus-boundary dfa2b0d2ebe9d6ed9a7137cefe5705bfec35a9127cab055bddbbd1daef0631aa Read comment fields, source coordinates and Tree-sitter node IDs for annotation and attachment.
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
                .map(|(hash, reason)| (hash, !reason.trim().is_empty()));
            let prefix = &source[..node.start_byte()];
            let own_line = prefix
                .rsplit('\n')
                .next()
                .unwrap_or_default()
                .trim()
                .is_empty();
            let hash = super::annotation(parsed, own_line)
                .map_err(|reason| format!("{location}: {reason}"))?;
            let mut target = None;
            for next in &items[i + 1..] {
                match super::attachment(
                    next.start_position().row > row + 1,
                    next.kind(),
                    named(*next).any(|n| n.kind() == "outer_doc_comment_marker"),
                    marker(*next, source),
                ) {
                    super::Attachment::Stop => break,
                    super::Attachment::Continue => {
                        let end = next.end_position();
                        row = end.row.saturating_sub(usize::from(end.column == 0));
                    }
                    super::Attachment::Duplicate => {
                        return Err(format!("{location}: duplicate boundary annotation"));
                    }
                    super::Attachment::Function => {
                        target = Some(next.id());
                        break;
                    }
                }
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
        // verus-boundary d265eda13ea95e2946f7790482d0a2b6de7f16ea1f474ca5edf53102954c1bbf Feed ordered attribute tokens into SHA-256 and carry inherited_exclusion across native nodes.
        fn with_attrs(&self, attributes: &[Node<'_>], source: &str) -> Self {
            let mut context = self.clone();
            for attr in attributes {
                hash_tokens(&mut context.attrs, *attr, source);
                context.excluded =
                    super::inherited_exclusion(context.excluded, can_exclude(*attr, source));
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
        // verus-boundary 15e1eb29c4ae523a711faacb5addb30f4f5aeee84f1555c46f2498cabc6de4a3 Walk syntax nodes and bind attributes, scopes and SHA-256 observations to executable, declaration and macro_action.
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
                if !super::executable(
                    attrs.iter().any(|a| ghost_or_test(*a, source)),
                    child.kind() == "function_item" && ghost_function(child, source),
                    boundary.is_some(),
                )
                .map_err(|()| {
                    format!(
                        "{}:{line}: boundary annotation requires an executable production function",
                        self.path
                    )
                })? {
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
                        let native = !context.excluded && native_postcondition(child, source);
                        let annotated = !context.excluded
                            && !native
                            && attrs.iter().any(|a| postcondition(*a, source));
                        let mut hash = context.attrs.clone();
                        hash_tokens(&mut hash, child, source);
                        let hash = hex::encode(hash.finalize());
                        match super::declaration(
                            context.excluded,
                            native,
                            annotated,
                            self.scheduled,
                            boundary,
                            &hash,
                        ) {
                            Diagnostic::Accept => (),
                            Diagnostic::Contract { remove, register } => {
                                if remove {
                                    self.errors.push(format!("{location}: already has a Verus contract; remove the boundary annotation"));
                                }
                                if register {
                                    self.errors.push(format!("{location}: register the production source with its scheduled Verus operation"));
                                }
                            }
                            failure => {
                                let reason = if matches!(failure, Diagnostic::Changed) {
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
                        let outer = if parent.kind() == "expression_statement" {
                            parent.parent().unwrap_or(parent)
                        } else {
                            parent
                        };
                        match super::macro_action(macro_name, outer.kind(), || {
                            standard_thread_locals(child, source)
                        }) {
                            MacroAction::Verus => {
                                let body = named(child).last().ok_or_else(|| {
                                    format!("{}:{line}: missing verus! body", self.path)
                                })?;
                                let start = offset + body.start_position().row;
                                let (block, tree) =
                                    parse_verus_body(body, source, self.path, start)?;
                                self.visit(tree.root_node(), &block, scope, &context, start)?;
                            }
                            MacroAction::Reject => {
                                return Err(format!(
                                    "{}:{line}: cannot enumerate functions from {macro_name}!; declare production functions directly in the registered Rust source",
                                    self.path
                                ));
                            }
                            MacroAction::Skip => (),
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

    // verus-boundary 7fec95d3c800df6c317916cb6d2a05777a39f4762aafd6b36ebc0a69caa84b85 Decode UTF-8, select the parser through source_action and format collected diagnostics for parse_result.
    pub fn check_source(path: &str, source: &[u8], verified: bool) -> Result<(), String> {
        let source =
            std::str::from_utf8(source).map_err(|e| format!("{path}: invalid UTF-8: {e}"))?;
        let mut tree = parse(tree_sitter_rust::LANGUAGE.into(), source)?;
        match super::source_action(tree.root_node().has_error(), || {
            verus_attribute_errors(tree.root_node(), source)
        }) {
            SourceAction::Verus => {
                tree = parse(tree_sitter_verus::LANGUAGE.into(), source)?;
                verify_parse(tree.root_node(), path, 0)?;
            }
            SourceAction::RustErrors => verify_rust_parse(tree.root_node(), source, path)?,
            SourceAction::Inspect => (),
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
        super::parse_result(!inspector.errors.is_empty(), || inspector.errors.join("\n"))
    }
}
