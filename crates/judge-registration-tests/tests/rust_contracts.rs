#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn proof_syntax_needs_its_original_context_and_propagates_parser_errors() {
    use super::registration::rust_contract_source::{proof_statement, proof_binding, rust_token_tree};
    proof {
        reveal_strlit("proof"); reveal_strlit("other"); reveal_strlit("other::proof");
        reveal_strlit("vstd::prelude::proof"); reveal_strlit("vstd::prelude::*");
        reveal_strlit("macro_definition"); reveal_strlit("use_declaration");
    }
    super::expect(proof_statement("block", true, true, "vstd::prelude::proof"));
    super::expect(proof_statement("block", true, true, "proof"));
    super::expect(!proof_statement("block", true, true, "other::proof"));
    super::expect(!proof_statement("block", true, false, "proof"));
    super::expect(proof_binding("use_declaration", "", "vstd::prelude::*", true, true) == Some(true));
    super::expect(proof_binding("macro_definition", "proof", "", false, false) == Some(false));
    let guarded = || -> (r:bool) ensures r, { true };
    let pass = || -> (r:Result<(),String>) ensures r.is_ok(), { Ok(()) };
    let fail = || -> (r:Result<(),String>) ensures r.is_err(), { Err(String::new()) };
    super::expect(rust_token_tree("proof", "token_tree", guarded, fail, pass).is_err());
    super::expect(rust_token_tree("other", "token_tree", guarded, pass, fail).is_err());
}

fn check_rust_contracts_expectations() {
    use super::registration::rust_contracts::{admit_root, consumes_source, root_ownership, RootError, RootOwner};
    super::expect(matches!(root_ownership("verus", "api", "api", Some("tests")), Some(RootOwner::Production)));
    super::expect(matches!(root_ownership("verus", "tests", "api", Some("tests")), Some(RootOwner::DedicatedTest)));
    super::expect(root_ownership("verus", "tests", "api", None).is_none());
    super::expect(root_ownership("verus", "other", "api", Some("tests")).is_none());
    super::expect(root_ownership("rustup", "tests", "api", Some("tests")).is_none());
    super::expect(consumes_source(true, false, false));
    super::expect(!consumes_source(false, false, true));
    super::expect(admit_root(true, true, true, false, true).is_ok());
    super::expect(matches!(admit_root(true, false, true, false, true), Err(RootError::Unscheduled)));
    super::expect(matches!(admit_root(true, true, true, true, true), Err(RootError::Partial)));
    super::expect(matches!(admit_root(true, true, true, false, false), Err(RootError::WrongRoot)));
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    //! Exercise the same composed on-disk registration consumed by the host command.
    use chrono_judge_registration::rust_contracts;
    use serde_json::{Value, json};
    use std::path::Path;
    use tempfile::TempDir;

    const CONFIG: &str = "config.json";
    const SOURCE: &str = "page.rs";
    const ROOT: &str = "lib.rs";

    #[test]
    fn digest_text_and_commit_ids_have_distinct_zero_and_length_rules() {
        use chrono_judge_registration::{facts::full_oid, wire::is_digest};

        let zero = "0".repeat(64);
        assert!(is_digest(&zero));
        assert!(full_oid(&zero).is_err());
        assert!(is_digest(&"0123456789abcdef".repeat(4)));
        assert!(full_oid(&"a".repeat(40)).is_ok());
        for invalid in [
            "a".repeat(40),
            "b".repeat(63),
            "c".repeat(65),
            format!("A{}", "0".repeat(63)),
            format!("{}g", "0".repeat(63)),
            format!("{}\u{e9}", "0".repeat(62)),
        ] {
            assert!(!is_digest(&invalid));
        }
    }

    #[test]
    fn contract_candidates_need_a_complete_nonzero_lowercase_oid() {
        use chrono_judge_registration::facts::full_oid;

        for length in [40, 64] {
            for valid in [
                format!("1{}", "0".repeat(length - 1)),
                format!("{}f", "0".repeat(length - 1)),
                "0123456789abcdef".repeat(4)[..length].to_owned(),
            ] {
                assert_eq!(full_oid(&valid), Ok(()));
            }
            for invalid in [
                "0".repeat(length),
                "a".repeat(length - 1),
                "a".repeat(length + 1),
                format!("{}A", "a".repeat(length - 1)),
                format!("g{}", "a".repeat(length - 1)),
                format!("{}\u{e9}", "a".repeat(length - 2)),
            ] {
                assert_eq!(
                    full_oid(&invalid).unwrap_err(),
                    "expected full nonzero lowercase commit OID"
                );
            }
        }
    }

    fn write(root: &Path, path: &str, value: &Value) {
        std::fs::write(root.join(path), serde_json::to_vec(value).unwrap()).unwrap();
    }

    struct Host {
        dir: TempDir,
        map: Value,
        projects: Value,
    }

    impl Host {
        fn new() -> Self {
            let dir = tempfile::tempdir().unwrap();
            write(
                dir.path(),
                CONFIG,
                &json!({"registries":{"filemap":"FILEMAP.json","projects":"projects.json"}}),
            );
            // The registered out-of-line production module shares its crate root.
            std::fs::write(dir.path().join(SOURCE), b"#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == n))]\nfn page(n:u32)->u32 { n }").unwrap();
            std::fs::write(dir.path().join(ROOT), "mod page;").unwrap();
            let map = json!({
                "files":[
                    {"path":SOURCE,"surface":"product","owner":"shared",
                     "edges":[{"kind":"runtime-input","to":"project:api"},{"kind":"test-execution","to":"test:api-tests"}],
                     "verification":{"role":"program","roots":[{"path":ROOT,"operation":"prove"}]}},
                    {"path":ROOT,"surface":"product","owner":"api",
                     "edges":[{"kind":"runtime-input","to":"project:api"},{"kind":"test-execution","to":"test:api-tests"}],
                     "verification":{"role":"program","roots":[{"path":ROOT,"operation":"prove"}]}}
                ],
                "execution_plans":{"test:api-tests":{"operations":["contracts","prove"],"timeout_seconds":60,"output_limit_bytes":1024}}
            });
            let projects = json!({
                "projects":[{"id":"api","kind":"production","language":"rust","test_project":"api-tests","actions":{
                    "contracts":{"operation":"contracts","tool":"chrono-judge-registration","argv":["rust-contracts",CONFIG,"api"]},
                    "verus":{"operation":"prove","tool":"verus","argv":["--no-cheating","--no-external-by-default",ROOT]}
                }}], "scripts":[]
            });
            Self { dir, map, projects }
        }

        fn check(&self, selected: Option<&str>) -> Result<Vec<String>, String> {
            write(self.dir.path(), "FILEMAP.json", &self.map);
            write(self.dir.path(), "projects.json", &self.projects);
            rust_contracts::check(self.dir.path(), CONFIG, selected)
        }
        fn rejects(&self, text: &str) {
            let errors = self.check(None).unwrap().join("\n");
            assert!(errors.contains(text), "{errors:?} did not contain {text:?}");
        }
    }

    const GHOST_PROOF: &str = r#"#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures n == a.len()))]
pub fn length(a: &[u8]) -> usize {
    let b = a;
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! { assert(a@ =~= b@); }
    b.len()
}"#;

    fn proof_host() -> Host {
        let host = Host::new();
        std::fs::write(
            host.dir.path().join(ROOT),
            "#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]\nmod page;",
        )
        .unwrap();
        host
    }

    #[test]
    fn ghost_proofs_preserve_the_production_function_and_its_obligations() {
        let mut host = proof_host();
        let path = host.dir.path().join(SOURCE);
        for spelling in ["proof!", "vstd::prelude::proof!"] {
            for operator in ["==", "=~="] {
                let source = GHOST_PROOF
                    .replace("vstd::prelude::proof!", spelling)
                    .replace("=~=", operator);
                std::fs::write(&path, &source).unwrap();
                assert_eq!(
                    host.check(Some("api")).unwrap(),
                    Vec::<String>::new(),
                    "{source}"
                );
                for contract in [
                    "",
                    "#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures true))]",
                ] {
                    let missing = source.replace(source.lines().nth(3).unwrap(), contract);
                    std::fs::write(&path, missing).unwrap();
                    host.rejects("page.rs:5: length: missing a production Verus ensures contract");
                }
            }
        }
        std::fs::write(&path, GHOST_PROOF).unwrap();
        host.map["execution_plans"]["test:api-tests"]["operations"] = json!(["contracts"]);
        host.rejects("schedule prove in test:api-tests");
        host.map["execution_plans"]["test:api-tests"]["operations"] = json!(["contracts", "prove"]);
        host.map["files"][0]["verification"]["roots"] = json!([]);
        host.rejects("page.rs): register a production Verus root");
    }

    #[test]
    fn only_guarded_proofs_with_complete_verus_syntax_can_explain_a_rust_error() {
        let host = proof_host();
        let bare = GHOST_PROOF.replace("vstd::prelude::proof!", "proof!");
        for invalid in [
            GHOST_PROOF.replace("=~= b@", "=~="),
            bare.replace("=~= b@", "=~="),
            bare.replace("); }", "); assert(true && ); }"),
            bare.replace("assert(a@ =~= b@);", "other!(a@ =~= );"),
            bare.replace("); }", ");"),
            bare.replace("proof!", "other!"),
            bare.replace("proof!", "other::proof!"),
            bare.replace("use vstd::prelude::*;", "use other::proof;"),
            bare.replacen("#[cfg(verus_keep_ghost)]", "#[cfg(test)]", 1),
            bare.replace("let b", "macro_rules! proof { ($($t:tt)*) => {} }\nlet b"),
            bare.replace("let b", "use other::proof;\nlet b"),
            GHOST_PROOF.replace("let b", "mod vstd {}\nlet b"),
            GHOST_PROOF.replace("let b", "extern crate other as vstd;\nlet b"),
            bare.replace("    #[cfg(verus_keep_ghost)]", ""),
            bare.replace("    #[cfg(verus_keep_ghost)]", "    #[cfg(test)]"),
            bare.replace(
                "    #[cfg(verus_keep_ghost)]",
                "    #[cfg(verus_keep_ghost)] let _ = 1;",
            ),
            format!("{bare}\nfn broken() {{ let _ = ~; }}"),
        ] {
            std::fs::write(host.dir.path().join(SOURCE), &invalid).unwrap();
            let errors = host.check(Some("api")).unwrap().join("\n");
            assert!(
                errors.contains("could not parse production Rust/Verus syntax"),
                "{invalid}\n{errors}"
            );
        }
        let multiline = bare.replace("assert(a@ =~= b@);", "\nassert(a@ =~= );\n");
        std::fs::write(host.dir.path().join(SOURCE), multiline).unwrap();
        host.rejects("page.rs:9: could not parse production Rust/Verus syntax");
    }

    fn paired_host() -> Host {
        let mut host = Host::new();
        std::fs::write(host.dir.path().join("tests.rs"), "mod page;").unwrap();
        host.projects["projects"]
            .as_array_mut()
            .unwrap()
            .push(json!({
                "id":"api-tests", "kind":"test", "tests_for":"api", "language":"rust",
                "actions":{"proof":{"operation":"test-proof","tool":"verus",
                    "argv":["--no-cheating","--no-external-by-default","tests.rs"]}}
            }));
        host.map["execution_plans"]["test:api-tests"]["operations"] =
            json!(["contracts", "prove", "test-proof"]);
        host.map["files"][0]["verification"]["roots"]
            .as_array_mut()
            .unwrap()
            .push(json!({"path":"tests.rs","operation":"test-proof"}));
        host
    }

    #[test]
    fn production_module_can_also_be_required_by_its_dedicated_test() {
        let mut host = paired_host();
        for selected in [None, Some("api")] {
            assert_eq!(host.check(selected).unwrap(), Vec::<String>::new());
        }
        host.map["files"][0]["verification"]["roots"]
            .as_array_mut()
            .unwrap()
            .remove(0);
        host.rejects("page.rs): register a production Verus root");
    }

    #[test]
    fn paired_script_proofs_require_strict_flags_and_the_reverse_link() {
        let mut host = paired_host();
        let mut scripts = host.projects["projects"].take();
        host.projects["projects"] = json!([]);
        for script in scripts.as_array_mut().unwrap() {
            script.as_object_mut().unwrap().remove("kind");
        }
        scripts[0].as_object_mut().unwrap().remove("test_project");
        scripts[0]["test_script"] = json!("api-tests");
        scripts[0]["path"] = json!(ROOT);
        scripts[1]["path"] = json!("tests.rs");
        host.projects["scripts"] = scripts;
        for file in host.map["files"].as_array_mut().unwrap() {
            file["edges"][0]["to"] = json!("script:api");
        }
        assert_eq!(host.check(Some("api")).unwrap(), Vec::<String>::new());
        assert_eq!(host.check(None).unwrap(), Vec::<String>::new());
        host.projects["scripts"][1]["actions"]["proof"]["argv"][0] = json!("--compile");
        host.rejects("test-proof must use both strict Verus flags");
        host.projects["scripts"][1]["tests_for"] = json!("elsewhere");
        host.rejects("test-proof requires an unambiguous Verus action");
    }

    #[test]
    fn additional_proof_requires_unique_reciprocal_pair_and_strict_scheduled_action() {
        let mut host = paired_host();
        host.projects["projects"][1]["tests_for"] = json!("other");
        host.rejects("test-proof requires an unambiguous Verus action");
        let mut host = paired_host();
        let duplicate = host.projects["projects"][1].clone();
        host.projects["projects"]
            .as_array_mut()
            .unwrap()
            .push(duplicate);
        host.rejects("test-proof requires an unambiguous Verus action");
        let mut host = paired_host();
        host.map["execution_plans"]["test:api-tests"]["operations"] = json!(["contracts", "prove"]);
        host.rejects("schedule test-proof in test:api-tests");
        let mut host = paired_host();
        host.projects["projects"][1]["actions"]["proof"]["argv"][2] = json!(ROOT);
        host.rejects("must compile its declared root tests.rs");
        let mut host = paired_host();
        host.projects["projects"][1]["actions"]["proof"]["argv"]
            .as_array_mut()
            .unwrap()
            .push(json!("--no-verify"));
        host.rejects("--no-verify restricts production verification");
    }

    #[test]
    fn checkout_contracts_resolve_reservations_only_at_the_requested_commit() {
        let mut host = Host::new();
        let root = host.dir.path();
        let candidate = "a".repeat(40);
        let bin = root.join(".chrono-harness/bin");
        std::fs::create_dir_all(&bin).unwrap();
        std::fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
        std::fs::copy(
            env!("CARGO_BIN_EXE_chrono-harness-test-cli"),
            bin.join("chrono-harness"),
        )
        .unwrap();
        let mut facts = json!({
            "checkout":{"head":candidate,"tracked":[],"untracked":["bin/tool"],"index_flags":[]},
            "candidate":{"entries":{SOURCE:{"mode":"100644"},ROOT:{"mode":"100644"},
                "FILEMAP.json":{"mode":"100644"},"projects.json":{"mode":"100644"}}}
        });
        let run = |map: &Value, projects: &Value, facts: &Value, unit: Option<&str>, status| {
            write(root, "FILEMAP.json", map);
            write(root, "projects.json", projects);
            write(root, ".chrono-harness/state/fixture-facts.json", facts);
            let output = std::process::Command::new(env!("CHRONO_TEST_REGISTRATION"))
                .current_dir(root)
                .env("PATH", &bin)
                .args(["rust-contracts", CONFIG])
                .args(unit)
                .args(["--candidate", &candidate])
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(status), "{output:?}");
            String::from_utf8(output.stderr).unwrap()
        };
        let mut map = json!({
            "schema_version":2,"status":"active","test_costs":[],"project_edges":[],"cost_models":{},
            "execution_plans":host.map["execution_plans"],"files":host.map["files"],
            "reserved_files":[{"selector":{"directory":"proofs","suffix":".lean"},
                "owner":"host","surface":"product","cost":"unmeasured","edges":[]}]
        });
        host.projects["projects"][0]["actions"]["contracts"]["argv"] = json!([
            "rust-contracts",
            CONFIG,
            "api",
            "--candidate",
            "{candidate}"
        ]);
        run(&map, &host.projects, &facts, None, 0);
        let mut modified = facts.clone();
        modified["checkout"]["tracked"] = json!([SOURCE]);
        assert!(run(&map, &host.projects, &modified, None, 2).contains("checkout"));
        write(root, "filemap.extra.json", &json!({"files":[]}));
        assert!(run(&map, &host.projects, &facts, None, 2).contains("missing regular candidate"));
        facts["candidate"]["entries"]["filemap.extra.json"] = json!({"mode":"100644"});
        let mut reserved = map["files"].as_array_mut().unwrap().remove(0);
        reserved.as_object_mut().unwrap().remove("path");
        reserved["selector"] = json!({"path":SOURCE});
        reserved["cost"] = "unmeasured".into();
        map["reserved_files"] = json!([reserved]);
        run(&map, &host.projects, &facts, Some("api"), 0);
        map["reserved_files"][0]["edges"] = json!([]);
        assert!(run(&map, &host.projects, &facts, None, 1).contains("production owner"));
        for mode in ["120000", "160000"] {
            facts["candidate"]["entries"][SOURCE]["mode"] = mode.into();
            assert!(run(&map, &host.projects, &facts, None, 2).contains("regular Git blob"));
        }
        map["files"] = host.map["files"].clone();
        assert!(run(&map, &host.projects, &facts, None, 2).contains("overlaps literal"));
        facts["checkout"]["head"] = "b".repeat(40).into();
        assert!(run(&map, &host.projects, &facts, None, 2).contains("checkout"));
        host.map = map;
        assert!(host.check(None).unwrap_err().contains("fixed Git tree"));
    }

    #[test]
    fn partial_verification_options_require_an_exact_name() {
        let mut host = Host::new();
        for flag in [
            "--verify-root",
            "--verify-module",
            "--verify-only-module",
            "--verify-function",
            "--no-verify",
            "--no-lifetime",
            "--no-erasure-check",
        ] {
            for arg in [flag.to_owned(), format!("{flag}=name=other")] {
                host.projects["projects"][0]["actions"]["verus"]["argv"] =
                    json!(["--no-cheating", "--no-external-by-default", ROOT, arg]);
                host.rejects("restricts production verification");
            }
            host.projects["projects"][0]["actions"]["verus"]["argv"] = json!([
                "--no-cheating",
                "--no-external-by-default",
                ROOT,
                format!("{flag}-other")
            ]);
            assert!(host.check(None).unwrap().is_empty(), "{flag}");
        }
    }

    #[test]
    fn reaches_only_scheduled_whole_unit_roots() {
        let mut host = Host::new();
        assert_eq!(host.check(None).unwrap(), Vec::<String>::new());
        assert!(host.check(Some("api")).unwrap().is_empty());
        for (args, expected) in [
            (json!(["--no-cheating", ROOT]), "both strict Verus flags"),
            (
                json!(["--no-cheating-extra", "--no-external-by-default", ROOT]),
                "both strict Verus flags",
            ),
            (
                json!(["--no-cheating", "--no-external-by-default", ROOT, ROOT]),
                "must compile its declared root lib.rs",
            ),
            (
                json!(["--no-cheating", "--no-external-by-default", "lib.rs.tmp"]),
                "must compile its declared root lib.rs",
            ),
            (
                json!([
                    "--no-cheating",
                    "--no-external-by-default",
                    ROOT,
                    "--no-verify",
                    "--no-lifetime"
                ]),
                "--no-verify restricts production verification",
            ),
            (
                json!([
                    "--no-cheating",
                    "--no-external-by-default",
                    ROOT,
                    "--verify-function=missing"
                ]),
                "restricts production verification",
            ),
            (
                json!(["--no-cheating", "--no-external-by-default", SOURCE]),
                "must compile its declared root lib.rs",
            ),
        ] {
            host.projects["projects"][0]["actions"]["verus"]["argv"] = args;
            host.rejects(expected);
        }
        host.map["execution_plans"]["test:api-tests"]["operations"] = json!(["contracts"]);
        host.rejects("schedule prove in test:api-tests");
        host.projects["projects"][0]["actions"]["verus"]["tool"] = json!("rustup");
        host.rejects("requires an unambiguous Verus action");
    }

    #[test]
    fn new_functions_and_each_extra_root_are_checked() {
        let mut host = Host::new();
        std::fs::write(host.dir.path().join(SOURCE), "fn page(n:u32)->u32 { n }").unwrap();
        host.rejects("page: missing a production Verus ensures contract");
        host.map["files"][0]["verification"]["roots"]
            .as_array_mut()
            .unwrap()
            .push(json!({"path":SOURCE,"operation":"another-proof"}));
        host.rejects("another-proof requires an unambiguous Verus action");
        host.map["files"][0]["edges"] = json!([{"kind":"test-execution","to":"test:api-tests"}]);
        host.rejects("register the production owner or runtime-input");
    }

    #[test]
    fn product_sources_require_matching_runtime_edges_or_a_rust_owner() {
        let mut host = Host::new();
        let files = host.map["files"].as_array_mut().unwrap();
        files.push(json!({"surface":"test","path":"ignored.rs"}));
        files.push(json!({"surface":"product","path":"ignored.rs.txt"}));
        files[0]["edges"][0]["to"] = json!("project:elsewhere");
        files[0]["edges"]
            .as_array_mut()
            .unwrap()
            .push(json!({"kind":"test-execution","to":"project:api"}));
        assert!(host.check(Some("api")).unwrap().is_empty());
        assert_eq!(
            host.check(None).unwrap(),
            vec![format!(
                "{SOURCE}: register the production owner or runtime-input edge to its unit"
            )]
        );
        let unit = &mut host.projects["projects"][0];
        unit["language"] = json!("other");
        unit["path"] = json!(SOURCE);
        assert!(host.check(None).unwrap().is_empty());
        host.map["files"][0]["edges"][1]["kind"] = json!("runtime-input");
        host.rejects("missing test-execution edge to test:api-tests");
        host.rejects("select a test plan that runs rust-contracts");
    }

    #[test]
    fn candidate_scope_must_match_the_registered_host_and_unit() {
        let mut host = Host::new();
        for args in [
            json!(["rust-contracts", CONFIG, "--candidate", "{candidate}"]),
            json!([
                "rust-contracts",
                CONFIG,
                "api",
                "--candidate",
                "{candidate}"
            ]),
        ] {
            host.projects["projects"][0]["actions"]["contracts"]["argv"] = args;
            assert!(host.check(None).unwrap().is_empty());
        }
        for args in [
            json!(["rust-contracts", CONFIG, "--candidate", "HEAD"]),
            json!([
                "rust-contracts",
                "other.json",
                "api",
                "--candidate",
                "{candidate}"
            ]),
            json!([
                "rust-contracts",
                CONFIG,
                "other",
                "--candidate",
                "{candidate}"
            ]),
            json!([
                "rust-contracts",
                CONFIG,
                "api",
                "--candidate",
                "{candidate}",
                "extra"
            ]),
        ] {
            host.projects["projects"][0]["actions"]["contracts"]["argv"] = args;
            host.rejects("select a test plan that runs rust-contracts for api");
        }
    }

    #[test]
    fn policy_selection_is_bound_to_registered_operation_scope() {
        let mut host = Host::new();
        host.projects["projects"][0]["actions"]["contracts"]["argv"] =
            json!(["rust-contracts", CONFIG, "other"]);
        host.rejects("select a test plan that runs rust-contracts for api");
        host.projects["projects"][0]["actions"]["contracts"]["argv"] =
            json!(["rust-contracts", CONFIG]);
        assert!(host.check(None).unwrap().is_empty());
        host.projects["projects"][0]["language"] = json!("javascript");
        assert!(host.check(Some("api")).unwrap().is_empty());
        host.map["files"][0]["edges"] = json!([{"kind":"runtime-input","to":"project:api"}]);
        host.rejects("missing test-execution edge to test:api-tests");
    }

    #[test]
    fn independent_units_have_distinct_source_obligations() {
        let mut host = Host::new();
        host.projects["scripts"] = json!([{"id":"tool","path":"tool.rs","language":"rust","test_script":"tool-tests","actions":{}}]);
        host.map["files"]
            .as_array_mut()
            .unwrap()
            .push(json!({"owner":"tool","path":"tool.rs","surface":"product","edges":[]}));
        // A single-unit check must never open a different unit's missing Rust source.
        assert!(host.check(Some("api")).unwrap().is_empty());
        assert!(host.check(None).unwrap_err().contains("tool.rs"));
        std::fs::write(host.dir.path().join("tool.rs"), "").unwrap();
        host.rejects("tool: register a production Verus root");
        assert!(host.check(Some("typo")).unwrap_err().contains("typo"));
        host.projects["scripts"][0]["tests_for"] = json!("another");
        host.map["files"].as_array_mut().unwrap().pop();
        assert!(host.check(None).unwrap().is_empty());
    }

    #[test]
    fn keeps_production_bindings_and_reports_missing_edges_in_order() {
        let mut host = paired_host();
        let file = &mut host.map["files"][0];
        file["verification"]["roots"]
            .as_array_mut()
            .unwrap()
            .reverse();
        assert!(host.check(None).unwrap().is_empty());
        host.map["files"][0]["edges"].as_array_mut().unwrap().pop();
        assert_eq!(
            host.check(Some("api")).unwrap(),
            [
                format!("api ({SOURCE}): missing test-execution edge to test:api-tests"),
                format!("api ({SOURCE}): select a test plan that runs rust-contracts for api"),
            ]
        );
    }

    #[test]
    fn platform_configurations_stop_at_the_first_invalid_path() {
        let host = Host::new();
        write(
            host.dir.path(),
            CONFIG,
            &json!({
                "schema":"chrono-git-configs/v2",
                "platforms":{"one":{"configurations":[{"path":"first.json"},{"path":"later.json"}]}}
            }),
        );
        let error = host.check(None).unwrap_err();
        assert!(
            error.contains("first.json") && !error.contains("later.json"),
            "{error}"
        );
    }

    #[test]
    fn rejects_missing_profiles_before_reading_a_project() {
        let host = Host::new();
        for (entry, reason) in [
            (
                json!({"schema":"chrono-git-configs/v3"}),
                "unsupported configuration",
            ),
            (
                json!({"schema":"chrono-git-configs/v1","platforms":{}}),
                "no registered platform profiles",
            ),
            (
                json!({"schema":"chrono-git-configs/v2","platforms":{"one":{"configurations":[]}}}),
                "platform has no configurations",
            ),
        ] {
            write(host.dir.path(), CONFIG, &entry);
            let error = host.check(None).unwrap_err();
            assert!(error.contains(reason), "{error}");
        }
    }

    #[test]
    fn root_diagnostics_select_the_first_broken_obligation() {
        let mut host = Host::new();
        let argv = json!(["--no-verify", "--verify-function=page", SOURCE]);
        host.projects["projects"][0]["actions"]["verus"]["argv"] = argv;
        host.map["execution_plans"]["test:api-tests"]["operations"] = json!(["contracts"]);
        let only = |host: &Host, expected: &str| {
            let errors = host.check(Some("api")).unwrap();
            assert_eq!(errors.len(), 2, "{errors:?}");
            assert!(
                errors.iter().all(|line| line.ends_with(expected)),
                "{errors:?}"
            );
        };
        only(&host, "schedule prove in test:api-tests");
        host.map["execution_plans"]["test:api-tests"]["operations"] = json!(["contracts", "prove"]);
        only(&host, "prove must use both strict Verus flags");
        host.projects["projects"][0]["actions"]["verus"]["argv"] = json!([
            "--no-cheating",
            "--no-external-by-default",
            "--no-verify",
            "--verify-function=page",
            SOURCE
        ]);
        only(
            &host,
            "prove: --no-verify restricts production verification",
        );
    }

    #[test]
    fn composes_platform_profiles_and_project_fragments() {
        let mut host = Host::new();
        let config = std::fs::read(host.dir.path().join(CONFIG)).unwrap();
        std::fs::write(host.dir.path().join("profile.json"), &config).unwrap();
        let fragment =
            json!({"files":host.map["files"].take(), "projects":host.projects["projects"].take()});
        host.map["files"] = json!([]);
        host.projects["projects"] = json!([]);
        write(host.dir.path(), "filemap.api.json", &fragment);
        for selector in [
            json!({"schema":"chrono-git-configs/v1","platforms":{"one":"profile.json","two":"profile.json"}}),
            json!({"schema":"chrono-git-configs/v2","platforms":{"one":{"configurations":[{"path":"profile.json","sha256":"a".repeat(64)}]}}}),
        ] {
            write(host.dir.path(), CONFIG, &selector);
            assert!(host.check(None).unwrap().is_empty());
        }
        std::fs::remove_file(host.dir.path().join("profile.json")).unwrap();
        assert!(host.check(None).unwrap_err().contains("profile.json"));
    }

    #[test]
    fn test_only_verus_root_does_not_create_a_production_obligation() {
        let mut host = Host::new();
        let actions = host.projects["projects"][0]["actions"].take();
        host.projects["projects"] = json!([]);
        host.projects["scripts"] = json!([
            {"id":"installer","language":"sh","path":"installer.sh","test_script":"host-installation","actions":{}},
            {"id":"host-installation","tests_for":"installer","language":"sh","path":"installer-test.sh","actions":actions}
        ]);
        host.map["files"] = json!([{"path":"host_adapters.rs","surface":"test","owner":"host-installation","edges":[]}]);
        assert!(host.check(None).unwrap().is_empty());
    }
}
