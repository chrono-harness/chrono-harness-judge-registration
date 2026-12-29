#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn check_rust_contract_source_expectations() {
    use super::registration::rust_contract_source::accepts_declaration;
    super::expect(accepts_declaration(true, true, false, false));
    super::expect(!accepts_declaration(true, false, false, true));
    super::expect(!accepts_declaration(true, true, true, true));
    super::expect(accepts_declaration(false, false, true, true));
    super::expect(!accepts_declaration(false, true, true, false));
}

fn distinguishes_an_ensures_clause_from_a_method_and_ends_it_before_other_clauses() {
    use super::registration::rust_contract_source::{begins_ensures, next_clause, nonproduction, substantive_token};
    proof {
        reveal_strlit("."); reveal_strlit("=>"); reveal_strlit(",");
        reveal_strlit("cfg"); reveal_strlit("test"); reveal_strlit("not(test)");
        reveal_strlit("verus_keep_ghost"); reveal_strlit("n");
        reveal_strlit("("); reveal_strlit(")"); reveal_strlit("true");
    }
    super::expect(begins_ensures("ensures", None));
    super::expect(begins_ensures("ensures", Some("=>")));
    super::expect(!begins_ensures("ensures", Some(".")));
    super::expect(!substantive_token("true") && substantive_token("n"));
    super::expect(next_clause("decreases") && next_clause("returns"));
    super::expect(nonproduction("cfg", Some("test")));
    super::expect(!nonproduction("cfg", Some("not(test)")));
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use chrono_judge_registration::rust_contract_source::check_source;

    const PATH: &str = "src/example.rs";
    const RULE: &str = "pub fn next(n: u8) -> u8 { n + 1 }";
    const POST: &str = "#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == n + 1,))]";
    const MARK: &str = "// verus-boundary 1b156dad7a32940ace0064a1c67494b5565cc01f83de5f8b2066100da2b8adbf Formats an HTTP response.";

    fn check(source: &str, scheduled: bool) -> Result<(), String> {
        check_source(PATH, source.as_bytes(), scheduled)
    }

    #[test]
    fn contracts_belong_to_executable_functions_and_their_proof() {
        let source = format!("{POST}{RULE}\nfn second() {{}}");
        assert!(
            check(&source, true)
                .unwrap_err()
                .contains("src/example.rs:2: second: missing")
        );
        assert!(
            check(&format!("{POST}{RULE}"), false)
                .unwrap_err()
                .contains("next: register")
        );
        assert!(check(&format!("{POST}{RULE}"), true).is_ok());
        for clauses in [
            "ensures true,",
            "ensures (true), decreases n,",
            "requires n.ensures()",
            "ensures,",
        ] {
            let source = format!("#[cfg_attr(verus_keep_ghost, verus_spec(r => {clauses}))]{RULE}");
            assert!(
                check(&source, true).unwrap_err().contains("next: missing"),
                "{source}"
            );
        }
        for attr in [
            "#[cfg(windows)]",
            "#[cfg_attr(unix, cfg(any()))]",
            "#[verifier::external_body]",
        ] {
            assert!(
                check(&format!("{attr}{POST}{RULE}"), true)
                    .unwrap_err()
                    .contains("next: missing")
            );
        }
        assert!(check(&format!("#[cfg(not(test))]{POST}{RULE}"), true).is_ok());
    }

    #[test]
    fn attribute_scans_respect_the_delimiter_and_exact_arguments() {
        let include = format!("#[cfg_attr(external, inline)]{POST}{RULE}");
        assert_eq!(check(&include, true), Ok(()));
        for source in [
            format!("#[cfg_attr(unix, inline, verifier::external)]{POST}{RULE}"),
            format!("#[cfg(test, unix)]{RULE}"),
            format!("{}{RULE}", POST.replace("))]", "), inline)]")),
            format!("{}{RULE}", POST.replace("r == n + 1", "true, returns n")),
        ] {
            let error = check(&source, true).unwrap_err();
            assert!(error.contains("next: missing"), "{source}: {error}");
        }
    }

    fn check_bindings(clause: &str, function: &str) {
        for name in ["window", "cfg", "external", "external_body", "verify"] {
            let expr = clause.replace("window", name);
            let source = format!(
                "#[cfg(verus_keep_ghost)]\nuse vstd::prelude::*;\n\n#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures\n    {expr},\n))]\n{function}\n"
            );
            assert_eq!(check(&source, true), Ok(()), "{source}");
            assert!(check(&source, false).unwrap_err().contains(": register"));
        }
    }

    #[test]
    fn pattern_bindings_are_not_exclusion_attributes() {
        check_bindings(
            "match out { Some(window) => window == x, None => false }",
            "pub fn wrap(x: u8) -> Option<u8> { Some(x) }",
        );
    }

    #[test]
    fn quantified_bindings_are_not_exclusion_attributes() {
        check_bindings(
            "forall|window: int| 0 <= window < x.len() ==> #[trigger] out[window] == x[window]",
            "pub fn same(x: &[u8]) -> &[u8] { x }",
        );
    }

    #[test]
    fn spec_bindings_do_not_hide_exclusions() {
        let post = POST.replace("r == n + 1", "match r { cfg => cfg == n + 1 }");
        assert_eq!(check(&format!("{post}{RULE}"), true), Ok(()));
        for attr in [
            "cfg(any())",
            "verifier::external",
            "verifier::external_body",
            "verifier::verify",
            "cfg_attr(unix, cfg_attr(windows, verifier::external))",
            "cfg_attr(unix, doc = include_str!(env![\"FILE\"]), verifier::verify)",
        ] {
            for source in [
                format!("#[{attr}]{post}{RULE}"),
                format!("{post}#[cfg_attr(unix, inline, {attr})]{RULE}"),
                format!("#[{attr}] mod outer {{ {post}{RULE} }}"),
                format!(
                    "{}{RULE}",
                    post.replace("match", &format!("#[{attr}] match"))
                ),
            ] {
                let error = check(&source, true).unwrap_err();
                assert!(error.contains("next: missing"), "{source}: {error}");
            }
        }
        for malformed in [
            post.replace("verus_keep_ghost", "unix"),
            post.replace("))]", "), inline)]"),
        ] {
            for extra in ["", POST] {
                let error = check(&format!("{malformed}{extra}{RULE}"), true).unwrap_err();
                assert!(error.contains("next: missing"), "{malformed}: {error}");
            }
        }
    }

    #[test]
    fn syntax_errors_preserve_the_first_failing_child_and_its_line() {
        let source = "mod outer {\n fn first() { let _ = ~; }\n fn second() { let _ = ~; }\n}";
        assert_eq!(
            check(source, true).unwrap_err(),
            "src/example.rs:2: could not parse production Rust/Verus syntax"
        );
        let source = "impl Plain { fn f() {} } impl Trait for Plain { fn f() {} }";
        let errors = check(source, true).unwrap_err();
        let names: Vec<_> = errors
            .lines()
            .map(|line| line.split(": missing").next().unwrap())
            .collect();
        assert_eq!(
            names,
            [
                "src/example.rs:1: Plain::f",
                "src/example.rs:1: <Plain as Trait>::f"
            ]
        );
    }

    #[test]
    fn parses_native_verus_and_ghost_attributes() {
        let source = r#"mod rules { vstd::prelude::verus! {
        spec fn positive(n:u8) -> bool { n > 0 }
        proof fn lemma() ensures positive(1) {}
        pub exec fn allowed(n:u8) -> (r:bool) ensures r == positive(n), { n > 0 }
        fn actual() -> (r:bool) ensures true, decreases 1, {true}
    } }
    #[cfg(verus_keep_ghost)] verus! { fn witness() { } }
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ =~= v@,))]
    fn identity(v: Vec<u8>) -> Vec<u8> { v }
    "#;
        let errors = check(source, true).unwrap_err();
        assert_eq!(errors.lines().count(), 1, "{errors}");
        assert!(errors.contains("rules::actual: missing"), "{errors}");
    }

    #[test]
    fn global_parameter_in_a_comparison_is_not_a_directive() {
        let source = r#"verus! {
pub fn unaffected(global: usize, files_only: bool) -> (ok: bool)
    ensures ok == (global == 0 && files_only),
{ global == 0 && files_only }
}"#;
        assert_eq!(check(source, true), Ok(()));
        let missing = source.replace("ensures ok == (global == 0 && files_only),", "");
        let error = check(&missing, true).unwrap_err();
        assert!(error.contains("unaffected: missing"), "{error}");
        let malformed = source.replace("global == 0 && files_only", "global ==");
        let error = check(&malformed, true).unwrap_err();
        assert!(error.contains("could not parse"), "{error}");
    }

    #[test]
    fn global_as_a_value_keeps_the_original_contract_location_and_tokens() {
        let source = r#"use vstd::prelude::*;
verus! {
pub fn accepts(global: u8) -> (value: u8)
    ensures value == global,
{ global }
}"#;
        assert_eq!(check(&source.replace("global", "selected"), true), Ok(()));
        for body in [
            "global",
            "global + 0",
            "if global == 0 { global } else { global }",
        ] {
            let input = source.replace("{ global }", &format!("{{ {body} }}"));
            assert_eq!(check(&input, true), Ok(()), "{body}");
        }
        let missing = source.replace("    ensures value == global,\n", "");
        // Length-prefixed tokens of the declaration, including both lowercase names.
        let digest = "8523b092cb290ea2e294f80828bf868ea0c67c54542a9980cfde7e1401ad21d3";
        let spaced = missing
            .replace("pub fn", "/* 前 */\npub fn")
            .replace("{ global }", "{ global /* 后 */ }");
        for (input, line) in [(&missing, 3), (&spaced, 4)] {
            assert_eq!(
                check(input, true).unwrap_err(),
                format!(
                    "{PATH}:{line}: accepts: missing a production Verus ensures contract (source sha256: {digest})"
                )
            );
        }
        let malformed = source.replace("{ global }", "{ global + }");
        assert_eq!(
            check(&malformed, true).unwrap_err(),
            "src/example.rs:5: could not parse production Rust/Verus syntax"
        );
    }

    #[test]
    fn global_directives_survive_identifier_disambiguation() {
        for invalid in ["global;", "global + 0;"] {
            let input = format!(
                "verus! {{\n{invalid}\nfn pick(arg: u8) -> (r: u8) ensures r == arg, {{ arg }}\n}}"
            );
            assert_eq!(
                check(&input, true).unwrap_err(),
                "src/example.rs:2: could not parse production Rust/Verus syntax",
                "{invalid}"
            );
        }
        for directive in [
            "global /* type */ size_of usize == 8;",
            "global layout usize is size == 8, align == 8;",
        ] {
            let input = format!(
                "verus! {{\n{directive}\nfn pick(global: u8) -> (r: u8) ensures r == global, {{ global }}\n}}"
            );
            assert_eq!(check(&input, true), Ok(()), "{directive}");
            let malformed = input.replace("== 8;", "== ;");
            assert_eq!(
                check(&malformed, true).unwrap_err(),
                "src/example.rs:2: could not parse production Rust/Verus syntax",
                "{directive}"
            );
        }
    }

    #[test]
    fn proof_can_be_borrowed_passed_and_returned_as_an_identifier() {
        for example in [
            r#"pub open spec fn same(value: &bool) -> bool { *value }
pub open spec fn observed(proof: bool) -> bool { same(&proof) }
pub fn check(b: bool) -> (ok: bool)
    ensures ok == observed(b),
{ b }"#,
            r#"pub fn check(b: bool) -> (ok: Option<bool>)
    ensures ok == Some(b),
{ let proof = b; Some(proof) }"#,
            r#"pub fn check(proof: bool) -> (ok: bool)
    ensures ok == proof,
{ proof }"#,
        ] {
            let source = format!("verus! {{\n{example}\n}}");
            assert_eq!(check(&source, true), Ok(()), "{example}");
            let missing = source
                .lines()
                .filter(|line| !line.trim_start().starts_with("ensures"))
                .collect::<Vec<_>>()
                .join("\n");
            let error = check(&missing, true).unwrap_err();
            assert!(error.contains("check: missing"), "{error}");
        }
    }

    #[test]
    fn a_view_of_proof_is_an_identifier_not_a_proof_block() {
        let source = r#"use vstd::prelude::*;
verus! {
pub fn duplicate(proof: &str) -> (out: String)
    ensures out@ == proof@,
{ proof.to_string() }
}"#;
        assert_eq!(check(&source.replace("proof", "text"), true), Ok(()));
        assert_eq!(check(source, true), Ok(()));
        let missing = source.replace("ensures out@ == proof@,", "");
        let error = check(&missing, true).unwrap_err();
        assert!(error.contains("duplicate: missing"), "{error}");
        let invalid = source.replace("proof@,", "proof@ ==,");
        let error = check(&invalid, true).unwrap_err();
        assert!(error.contains("could not parse"), "{error}");
    }

    #[test]
    fn proof_as_a_field_receiver_preserves_proof_blocks_and_functions() {
        let source = r#"verus! {
pub struct Value { pub report: bool }
pub open spec fn report_of(proof: &Value) -> bool { proof.report }
proof fn lemma() ensures true {}
pub fn observe(v: &Value) -> (b: bool)
    ensures b == report_of(v),
{
    proof { lemma(); }
    v.report
}
}"#;
        assert_eq!(check(source, true), Ok(()));
        let missing = source.replace("ensures b == report_of(v),", "");
        assert!(
            check(&missing, true)
                .unwrap_err()
                .contains("observe: missing")
        );
        let malformed = source.replace("proof.report", "proof.");
        assert!(
            check(&malformed, true)
                .unwrap_err()
                .contains("could not parse")
        );
    }

    #[test]
    fn borrowing_a_variable_named_raw_keeps_pointer_syntax_distinct() {
        let source = r#"verus! {
pub fn read_value(raw: bool) -> (v: bool)
    ensures v == raw,
{
    let item = &raw;
    *item
}
}"#;
        assert_eq!(check(source, true), Ok(()));
        let missing = source.replace("ensures v == raw,", "");
        assert!(
            check(&missing, true)
                .unwrap_err()
                .contains("read_value: missing")
        );
        let pointers = source.replace(
            "let item",
            "let mut n = 1u8; let a = &raw const n; let b = &raw mut n; let item",
        );
        assert_eq!(check(&pointers, true), Ok(()));
        let bad = pointers.replace("const n", "const");
        assert!(check(&bad, true).unwrap_err().contains("could not parse"));
    }

    #[test]
    fn distinguishes_boolean_bindings_from_verus_quantifiers() {
        let source = r#"verus! {
            fn allowed(exists: bool) -> (ok: bool)
                ensures ok == !exists,
            { !exists }
            proof fn witness() ensures exists|n: int| n == 0 {
                assert(exists|n: int| n == 0) by { assert(0int == 0); }
            }
        }"#;
        assert_eq!(check(source, true), Ok(()));
        let missing = source.replace("ensures ok == !exists,", "");
        assert!(
            check(&missing, true)
                .unwrap_err()
                .contains("allowed: missing")
        );
        let malformed = source.replace("!exists }", "! }");
        assert!(
            check(&malformed, true)
                .unwrap_err()
                .contains("could not parse")
        );
    }

    #[test]
    fn distinguishes_expression_names_from_verus_modifiers_and_operators() {
        for (args, predicate, body) in [
            ("open: bool", "open", "open"),
            ("closed: bool", "closed", "closed"),
            (
                "x: Option<bool>",
                "x.is_some()",
                "return matches!(x, Some(_));",
            ),
        ] {
            let contract = format!("ensures r == {predicate},");
            let source = format!(
                "verus! {{\n    pub open spec fn truth() -> bool {{ true }}\n    pub closed spec fn secret() -> bool {{ true }}\n    fn allowed({args}) -> (r: bool) {contract} {{ {body} }}\n}}"
            );
            assert_eq!(check(&source, true), Ok(()), "{source}");
            let missing = source.replace(&contract, "");
            let errors = check(&missing, true).unwrap_err();
            assert!(
                errors.contains("src/example.rs:4: allowed: missing"),
                "{errors}"
            );
            let malformed = source.replace(&format!("{{ {body} }}"), "{ ! }");
            assert!(
                check(&malformed, true)
                    .unwrap_err()
                    .contains("could not parse")
            );
        }
    }

    #[test]
    fn grouped_broadcast_imports_and_terminal_names_preserve_contracts() {
        let source = r#"verus! {
pub broadcast proof fn exact(x: int) ensures #[trigger] identity(x) == x, {}
pub open spec fn identity(x: int) -> int { x }
pub fn first(x: bool) -> (v: bool) ensures v == x, {
    broadcast use {exact};
    x
}
pub fn second(x: bool) -> (matches: bool) ensures matches == x, {
    let matches = x;
    proof { assert(x == matches); }
    matches
}
}"#;
        assert_eq!(check(source, true), Ok(()));
        let missing = source.replace("ensures matches == x,", "");
        let errors = check(&missing, true).unwrap_err();
        assert!(
            errors.contains("src/example.rs:8: second: missing"),
            "{errors}"
        );
        let bad_import = source.replace("{exact}", "{exact,,}");
        assert!(
            check(&bad_import, true)
                .unwrap_err()
                .contains("could not parse")
        );
    }

    #[test]
    fn parses_extensional_equality_inside_verus_macro_only() {
        let source = r#"mod rules { vstd::prelude::verus! {
            fn same(a: &[u8], b: &[u8]) -> (r: bool)
                ensures r == (a@ == b@),
            { assert(a@ =~= b@); true }
        } }"#;
        assert_eq!(check(source, true), Ok(()));
        assert!(
            check(source, false)
                .unwrap_err()
                .contains("rules::same: register")
        );

        for malformed in [
            source.replace("=~= b@", "=~="),
            format!("{source} fn broken() {{ let _ = ~; }}"),
            source.replace("vstd::prelude::verus!", "other!"),
            source.trim_end_matches('}').to_string(),
        ] {
            assert!(
                check(&malformed, true)
                    .unwrap_err()
                    .contains("could not parse production Rust/Verus syntax"),
                "{malformed}"
            );
        }
    }

    #[test]
    fn reports_boundary_and_schedule_errors_without_hiding_excluded_declarations() {
        let source = format!("{MARK}\n{POST}\n{RULE}");
        let errors = check(&source, false).unwrap_err();
        assert_eq!(
            errors,
            format!(
                "{PATH}:3: next: already has a Verus contract; remove the boundary annotation\n{PATH}:3: next: register the production source with its scheduled Verus operation"
            )
        );
        let nested =
            format!("#[cfg_attr(unix, verifier::external_body)] mod guarded {{ {POST} {RULE} }}");
        let errors = check(&nested, true).unwrap_err();
        assert!(errors.contains("guarded::next: missing"), "{errors}");
        let malformed = MARK.replace("1b15", "1B15");
        assert!(
            check(&format!("const K: u8 = 0; {malformed}\n{RULE}"), true)
                .unwrap_err()
                .contains("expected // verus-boundary")
        );
    }

    #[test]
    fn keeps_existing_digests_and_adjacent_declarations() {
        for docs in ["", "/// outside the fingerprint\n"] {
            assert!(
                check(
                    &format!("{MARK}\n{docs}{}", RULE.replace("n + 1", "n /* prose */+1")),
                    false
                )
                .is_ok()
            );
        }
        for changed in [RULE.replace("1", "2"), format!("#[inline]\n{RULE}")] {
            assert!(
                check(&format!("{MARK}\n{changed}"), false)
                    .unwrap_err()
                    .contains("fingerprint no longer matches")
            );
        }
        for target in ["", "\n", "mod rules {", "// another line\n", "#[test]\n"] {
            if target.is_empty() {
                continue;
            }
            assert!(check(&format!("{MARK}\n{target}{RULE}"), false).is_err());
        }
        assert!(
            check(&format!("{MARK}\n{MARK}\n{RULE}"), false)
                .unwrap_err()
                .contains("duplicate")
        );
        assert!(
            check(&format!("const C:bool=true; {MARK}\n{RULE}"), false)
                .unwrap_err()
                .contains("own line")
        );
        assert!(
            check(&format!("{MARK}\n{POST}{RULE}"), true)
                .unwrap_err()
                .contains("already has")
        );
        assert!(
            check(
                &format!(
                    "{}\n{RULE}",
                    MARK.replace("Formats an HTTP response.", "  ")
                ),
                false
            )
            .is_err()
        );
    }

    #[test]
    fn pending_contracts_and_diagnostics_follow_declaration_order() {
        let source = format!("{POST}\n// keep the attribute\n{RULE}\nfn plain() {{}}");
        let errors = check(&source, true).unwrap_err();
        assert_eq!(errors.lines().count(), 1, "{errors}");
        assert!(errors.contains(":4: plain: missing"), "{errors}");

        let errors = check(&format!("{MARK}\n{POST}\n{RULE}"), false).unwrap_err();
        assert_eq!(
            errors,
            format!(
                "{PATH}:3: next: already has a Verus contract; remove the boundary annotation\n{PATH}:3: next: register the production source with its scheduled Verus operation"
            )
        );
        let duplicate = format!("{RULE}\n{RULE}");
        assert_eq!(
            check(&duplicate, true).unwrap_err(),
            format!("{PATH}:2: ambiguous production function next")
        );
    }

    #[test]
    fn boundary_attachment_stops_at_the_first_decisive_sibling() {
        let docs = format!("{MARK}\n/// first\n/// second\n");
        assert_eq!(check(&format!("{docs}{RULE}"), false), Ok(()));
        for (middle, reason) in [
            (MARK, "duplicate boundary annotation"),
            (
                "",
                "boundary annotation must immediately precede a production function",
            ),
            (
                "const C: u8 = 0;",
                "boundary annotation must immediately precede a production function",
            ),
        ] {
            let source = format!("{docs}{middle}\n{RULE}");
            assert_eq!(
                check(&source, false).unwrap_err(),
                format!("{PATH}:1: {reason}")
            );
        }
    }

    #[test]
    fn reports_methods_and_nested_functions_and_skips_test_modules() {
        let source = "trait T {fn declared(); fn f() {}} impl T for A { fn f(){ fn inner(){} } } #[cfg(test)] mod tests { fn test(){} } mod other { #![cfg(test)] fn test(){} }";
        let errors = check(source, true).unwrap_err();
        assert_eq!(errors.lines().count(), 3, "{errors}");
        for name in [
            "T::f: missing",
            "<A as T>::f: missing",
            "<A as T>::f::inner: missing",
        ] {
            assert!(errors.contains(name), "{errors}");
        }
    }

    #[test]
    fn inventories_only_explicit_standard_thread_local_data() {
        let source = r#"#[cfg(not(verus_keep_ghost))]
::std::thread_local! {
    static VALUE: std::cell::Cell<u8> = std::cell::Cell::new(0);
    static NAMES: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}"#;
        assert_eq!(check(source, true), Ok(()));
        let missing = format!("{source}\nfn outside() {{}}");
        let errors = check(&missing, true).unwrap_err();
        assert!(
            errors.contains("src/example.rs:6: outside: missing"),
            "{errors}"
        );
        for opaque in [
            "::std::thread_local! {}".to_string(),
            "::std::thread_local! { /* no declarations */ }".to_string(),
            source.replace("static NAMES", "const NAMES"),
            source.replace("Vec::new()", "{ let f = || Vec::new(); f() }"),
            "::std::thread_local! { static VALUE: u8; }".to_string(),
            source.replace("new(0)", "new({ mod hidden; 0 })"),
            source.replace("new(0)", "new((|| 0)())"),
            source.replace("::std::", ""),
            source.replace("::std::", "other::"),
            source.replace("new(0)", "new({ fn hidden() -> u8 { 0 } hidden() })"),
            source.replace("new(0)", "new(other!())"),
            source.replace("new(0)", "new(+)"),
            source.replace("static VALUE", "const VALUE"),
            source.replace("static VALUE", "fn hidden() {} static VALUE"),
        ] {
            let error = check(&opaque, true).unwrap_err();
            assert!(error.contains("cannot enumerate"), "{opaque}: {error}");
        }
    }

    #[test]
    fn refuses_unenumerable_sources_and_ambiguous_names() {
        for source in [
            "fn e(",
            "include!(\"p.rs\");",
            "mod a { rules!{} }",
            "fn e(){} fn e(){}",
        ] {
            assert!(check(source, true).unwrap_err().contains(PATH));
        }
        let source = "macro_rules! value { () => {1} } fn f()->u8 { value!() }";
        assert!(check(source, true).unwrap_err().contains("f: missing"));
    }
}
