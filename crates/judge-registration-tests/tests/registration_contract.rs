#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use chrono_judge_registration::wire::{self, sha256};
#[cfg(not(verus_keep_ghost))]
#[path = "support/request_fixture.rs"]
mod request_fixture;
#[cfg(not(verus_keep_ghost))]
use chrono_registration_fixture as support;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};
#[cfg(not(verus_keep_ghost))]
use tempfile::TempDir;

#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(not(verus_keep_ghost))]
use chrono_judge_registration::verified_path_components as policy;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
#[cfg(verus_keep_ghost)]
fn original_versions_use_the_selected_configuration_and_its_registry_paths() {
    use super::registration::registrations::original_schema;
    proof {
        reveal_strlit("config"); reveal_strlit("workflow"); reveal_strlit("host");
        reveal_strlit("rules"); reveal_strlit("unavailable");
    }
    let lookup = |p: &str| -> (result: Option<u64>)
        ensures result == (if p@ == "host"@ { Some(5u64) }
            else if p@ == "rules"@ { Some(1u64) } else { None }),
    {
        if p == "host" { Some(5) } else if p == "rules" { Some(1) } else { None }
    };
    let config = original_schema("config", "host", Some("rules"), lookup);
    let workflow = original_schema("workflow", "host", Some("rules"), lookup);
    let no_path = original_schema("workflow", "host", None, lookup);
    let no_version = original_schema("workflow", "host", Some("unavailable"), lookup);
    assert(config matches Ok((p, n)) && p@ == "host"@ && n == 5);
    assert(workflow matches Ok((p, n)) && p@ == "rules"@ && n == 1);
    assert(no_path matches Err(e) && e@ == "original registry path"@);
    assert(no_version matches Err(e) && e@ == "original schema version"@);
}

#[cfg(verus_keep_ghost)]
fn fragment_identity_and_local_plan_selection() {
    use super::registration::registrations::{
        AssignmentError, RowIdentity, local_test, missing_profile, row_identity, unit_section,
    };
    proof {
        reveal_strlit("owners"); reveal_strlit("test_costs"); reveal_strlit("project_edges");
        reveal_strlit("scripts"); reveal_strlit("projects"); reveal_strlit("unknown");
        reveal_strlit("chrono-ci-check/v3"); reveal_strlit("policy"); reveal_strlit("execution_units");
    }
    metadata_expect(matches!(row_identity("owners"), RowIdentity::Owner));
    metadata_expect(matches!(row_identity("test_costs"), RowIdentity::Test));
    metadata_expect(matches!(row_identity("project_edges"), RowIdentity::Edge));
    metadata_expect(matches!(row_identity("scripts"), RowIdentity::Id { actions: true }));
    metadata_expect(matches!(row_identity("projects"), RowIdentity::Id { actions: true }));
    metadata_expect(matches!(row_identity("unknown"), RowIdentity::Id { actions: false }));
    let standalone = unit_section(Some("chrono-ci-check/v3"));
    let normal = unit_section(None);
    metadata_expect(standalone == "policy");
    metadata_expect(normal == "execution_units");
    metadata_expect(unit_section(Some("unknown")) == normal);
    metadata_expect(missing_profile(normal, false, Some("profile")).is_some());
    metadata_expect(missing_profile(normal, true, Some("profile")).is_none());
    metadata_expect(missing_profile(standalone, false, Some("profile")).is_none());
    proof { reveal_strlit("test:first"); reveal_strlit("test:last"); }
    let lookup = |s: &str| -> (found: bool)
        ensures found == (s@ == "test:last"@),
    { s == "test:last" };
    let bad = local_test(None, lookup);
    metadata_expect(matches!(bad, Err(AssignmentError::NotString)));
    let absent = local_test(Some("test:first"), lookup);
    metadata_expect(matches!(absent, Err(AssignmentError::NoLocalPlan(n)) if n == "test:first"));
    let local = local_test(Some("test:last"), lookup);
    metadata_expect(matches!(local, Ok(n) if n == "test:last"));
}

fn metadata_expect(accepted: bool)
    requires accepted,
{
    if !accepted { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn metadata_acceptance_distinguishes_all_ascii_cases_from_neighbors() {
    broadcast use vstd::array::group_array_axioms;
    metadata_expect(policy::is_git_metadata(&[46u8, 103u8, 105u8, 116u8]));
    metadata_expect(policy::is_git_metadata(&[46u8, 103u8, 105u8, 84u8]));
    metadata_expect(policy::is_git_metadata(&[46u8, 103u8, 73u8, 116u8]));
    metadata_expect(policy::is_git_metadata(&[46u8, 103u8, 73u8, 84u8]));
    metadata_expect(policy::is_git_metadata(&[46u8, 71u8, 105u8, 116u8]));
    metadata_expect(policy::is_git_metadata(&[46u8, 71u8, 105u8, 84u8]));
    metadata_expect(policy::is_git_metadata(&[46u8, 71u8, 73u8, 116u8]));
    metadata_expect(policy::is_git_metadata(&[46u8, 71u8, 73u8, 84u8]));
    metadata_expect(!policy::is_git_metadata(&[46u8, 103, 105, 116, 104, 117, 98]));
    metadata_expect(!policy::is_git_metadata(&[120u8, 46, 103, 105, 116]));
    metadata_expect(!policy::is_git_metadata(&[46u8, 103, 105]));
    metadata_expect(!policy::is_git_metadata(&[46u8, 103, 105, 117]));
    metadata_expect(!policy::is_git_metadata(&[46u8, 103, 196, 177, 116]));
}
}

#[cfg(not(verus_keep_ghost))]
fn registration_cli(root: &Path) -> Command {
    let mut command = Command::new(env!("CHRONO_TEST_REGISTRATION"));
    command.current_dir(root);
    command
}

#[cfg(not(verus_keep_ghost))]
fn closed_stdout() -> std::process::Stdio {
    // The write must fail even if another child temporarily holds a peer descriptor.
    let (_peer, writer) = std::os::unix::net::UnixStream::pair().unwrap();
    writer.shutdown(std::net::Shutdown::Write).unwrap();
    std::os::fd::OwnedFd::from(writer).into()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_version_writes_full_line_to_stdout() {
    let root = TempDir::new().unwrap();
    let output = registration_cli(root.path())
        .arg("--version")
        .output()
        .unwrap();
    let registries = fixture_registries();
    let version = registries["judges"]["judges"][0]["version"]
        .as_str()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(
        output.stdout,
        format!("chrono-judge-registration {version}\n").as_bytes()
    );
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_version_reports_closed_stdout() {
    let root = TempDir::new().unwrap();
    let output = registration_cli(root.path())
        .arg("--version")
        .stdout(closed_stdout())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(stderr.lines().count(), 1, "{stderr}");
    assert!(
        stderr.starts_with("E_OUTPUT: stdout write failed: Broken pipe (os error "),
        "{stderr}"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_version_joins_logging_after_stdout_failure() {
    let root = TempDir::new().unwrap();
    write(root.path(), ".chrono-harness/logging.json", &json!({}));
    std::os::unix::fs::symlink(
        env!("CARGO_BIN_EXE_chrono-harness-test-cli"),
        root.path().join("chrono-diagnostics"),
    )
    .unwrap();
    let output = registration_cli(root.path())
        .env("PATH", root.path())
        .arg("--version")
        .stdout(closed_stdout())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let stderr = String::from_utf8(output.stderr).unwrap();
    let mut lines = stderr.lines();
    let diagnostic = lines.next().unwrap();
    assert!(
        diagnostic.starts_with("E_OUTPUT: stdout write failed: Broken pipe (os error "),
        "{stderr}"
    );
    // The fixture returns its distinct status only after reading the full session through EOF.
    assert_eq!(
        lines.collect::<Vec<_>>(),
        ["chrono-diagnostics exited exit status: 70 after business exit 2"],
        "{stderr}"
    );
    let events: Value =
        serde_json::from_slice(&fs::read(root.path().join("events.json")).unwrap()).unwrap();
    assert_eq!(events, json!([{"diagnostic":diagnostic}, {"exit_code":2}]));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_invalid_argument_uses_logging_even_without_policy() {
    use std::os::unix::ffi::OsStrExt;

    let root = TempDir::new().unwrap();
    std::os::unix::fs::symlink(
        env!("CARGO_BIN_EXE_chrono-harness-test-cli"),
        root.path().join("chrono-diagnostics"),
    )
    .unwrap();
    let output = registration_cli(root.path())
        .env("PATH", root.path())
        .arg("--version")
        .arg(std::ffi::OsStr::from_bytes(&[0xff, 0x61]))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty());
    assert_eq!(
        output.stderr,
        b"chrono-diagnostics exited exit status: 70 after business exit 2\n"
    );
    let events: Value =
        serde_json::from_slice(&fs::read(root.path().join("events.json")).unwrap()).unwrap();
    assert_eq!(
        events,
        json!([{"invalid_argument":{"argv_index":2,"bytes":[255,97]}},{"exit_code":2}])
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_selector_and_command_errors_precede_unreadable_stdin() {
    let root = TempDir::new().unwrap();
    for (args, expected) in [
        (
            &["classification-inputs-v1"][..],
            "E_USAGE: classification-inputs-v1 SELECTOR\n",
        ),
        (
            &["classification-inputs-v1", "selector", "extra"],
            "E_USAGE: classification-inputs-v1 SELECTOR\n",
        ),
        (
            &["rust-contracts", "config", "--candidate"],
            "E_USAGE: rust-contracts CONFIG [UNIT] [--candidate OID]\n",
        ),
        (
            &["impact-views-v1", "extra"],
            "E_USAGE: expected a command or --protocol. See chrono-judge-registration --help (English / 中文).\n",
        ),
    ] {
        let output = registration_cli(root.path())
            .args(args)
            .stdin(fs::File::open(root.path()).unwrap())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{args:?} {output:?}");
        assert_eq!(output.stderr, expected.as_bytes(), "{args:?}");
        assert!(output.stdout.is_empty());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_selector_and_input_views_report_the_read_error_before_decode() {
    use std::io::Read;

    let root = TempDir::new().unwrap();
    let reason = fs::File::open(root.path())
        .unwrap()
        .read(&mut [0])
        .unwrap_err();
    for args in [
        &["classification-inputs-v1", "selector"][..],
        &["classification-views-v1"],
        &["execution-methods"],
        &["test-owners"],
        &["test-bindings-v1"],
        &["scoped-test-bindings-v1"],
        &["filemap-views"],
    ] {
        let output = registration_cli(root.path())
            .args(args)
            .stdin(fs::File::open(root.path()).unwrap())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{args:?} {output:?}");
        assert!(output.stdout.is_empty());
        assert_eq!(
            output.stderr,
            format!("E_PROTOCOL: stdin read failed: {reason}\n").as_bytes(),
            "{args:?}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_logging_uses_first_paired_root_and_ignores_a_trailing_flag() {
    let root = TempDir::new().unwrap();
    let alternate = TempDir::new().unwrap();
    write(alternate.path(), ".chrono-harness/logging.json", &json!({}));
    let invoke = |args: &[&str]| {
        registration_cli(root.path())
            .env("PATH", root.path())
            .args(args)
            .output()
            .unwrap()
    };
    let logged = alternate.path().to_str().unwrap();
    let regular = invoke(&["--host-root", ".", "--host-root", logged]);
    let trailing = invoke(&["--host-root"]);
    let first = invoke(&["--host-root", logged, "--host-root", "."]);
    for result in [&regular, &trailing, &first] {
        assert_eq!(result.status.code(), Some(2), "{result:?}");
    }
    assert!(String::from_utf8_lossy(&regular.stderr).contains("E_USAGE"));
    assert!(String::from_utf8_lossy(&trailing.stderr).contains("E_USAGE"));
    assert!(String::from_utf8_lossy(&first.stderr).starts_with("chrono-diagnostics: "));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_protocol_reports_stdin_read_failure() {
    use std::io::Read;

    let root = TempDir::new().unwrap();
    let mut stdin = fs::File::open(root.path()).unwrap();
    let reason = stdin.read(&mut [0]).unwrap_err();
    let output = registration_cli(root.path())
        .args(["--protocol", "chrono-judge/v1"])
        .stdin(stdin)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert_eq!(
        output.stderr,
        format!("E_PROTOCOL: stdin read failed: {reason}\n").as_bytes()
    );
}

#[cfg(not(verus_keep_ghost))]
fn protocol_request_of_size(size: u64) -> std::process::Output {
    let root = TempDir::new().unwrap();
    let path = root.path().join("request.json");
    fs::write(&path, b"{}").unwrap();
    fs::OpenOptions::new()
        .write(true)
        .open(&path)
        .unwrap()
        .set_len(size)
        .unwrap();
    registration_cli(root.path())
        .args(["--protocol", "chrono-judge/v1"])
        .stdin(fs::File::open(&path).unwrap())
        .output()
        .unwrap()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_protocol_reports_request_over_limit() {
    let output = protocol_request_of_size(64 * 1024 * 1024 + 1);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert_eq!(
        output.stderr,
        b"E_PROTOCOL: request exceeds 67108864 bytes\n"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_protocol_parses_request_at_limit() {
    let output = protocol_request_of_size(64 * 1024 * 1024);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert_eq!(
        output.stderr,
        b"E_PROTOCOL: trailing characters at line 1 column 3\n"
    );
}

#[test]
fn project_registry_query_preserves_first_error_during_pair_and_helper_repairs() {
    use chrono_judge_registration::project_views::check_projects;

    let action = json!({"execute":{"operation":"probe","tool":"host","argv":[]}});
    let mut registry = json!({
        "schema_version": 2, "status": "active", "owners": [],
        "projects": [
            {"id":"p","kind":"production","test_project":"t","tests_for":"t","root":"../bad","actions":action},
            {"id":"t","kind":"test","tests_for":"p","language":"rust","actions":action}
        ],
        "scripts": [
            {"id":"s","path":"s.py","test_script":"st","tests_for":"st","language":"python","actions":{}},
            {"id":"st","path":"st.py","tests_for":"s","language":"python","actions":action,
                "assertion_helpers":{"test:t":[]}}
        ]
    });
    let query = |value: &Value| check_projects(serde_json::to_vec(value).unwrap().as_slice());
    assert_eq!(
        query(&registry).unwrap_err(),
        "project \"p\": missing field language"
    );
    registry["projects"][0]["language"] = "rust".into();
    assert_eq!(
        query(&registry).unwrap_err(),
        "E_TEST_PAIR: project:p requires exactly one of test_project or tests_for"
    );
    registry["projects"][0]
        .as_object_mut()
        .unwrap()
        .remove("test_project");
    assert_eq!(
        query(&registry).unwrap_err(),
        "invalid relative path: \"../bad\""
    );
    registry["projects"][0]["root"] = "src".into();
    assert_eq!(query(&registry).unwrap_err(), "expected nonempty string");
    registry["projects"][0]
        .as_object_mut()
        .unwrap()
        .remove("tests_for");
    registry["projects"][0]["test_project"] = "t".into();
    assert_eq!(query(&registry).unwrap_err(), "empty actions");
    for (actions, first_error) in [
        (json!([]), "actions must be an object"),
        (json!({"": null}), "empty action name"),
        (
            json!({"build":{"operation":"","tool":"host","argv":false,"output_contract":{}}}),
            "expected nonempty string",
        ),
        (
            json!({"build":{"operation":"build","tool":null,"argv":false,"output_contract":{}}}),
            "expected nonempty string",
        ),
        (
            json!({"build":{"operation":"build","tool":"host","argv":false,"output_contract":{}}}),
            "expected array",
        ),
    ] {
        let mut invalid = registry.clone();
        invalid["scripts"][0]["actions"] = actions;
        assert_eq!(query(&invalid).unwrap_err(), first_error);
    }
    registry["scripts"][0]["path"] = "../bad".into();
    assert_eq!(
        query(&registry).unwrap_err(),
        "invalid relative path: \"../bad\""
    );
    registry["scripts"][0]["path"] = "s.py".into();
    registry["scripts"][0]["actions"] = action;
    assert_eq!(
        query(&registry).unwrap_err(),
        "E_TEST_PAIR: script:s requires exactly one of test_script or tests_for"
    );
    registry["scripts"][0]
        .as_object_mut()
        .unwrap()
        .remove("tests_for");
    assert_eq!(
        query(&registry).unwrap_err(),
        "E_TEST_BINDING: test:t is not a dedicated test of script:st"
    );
    registry["scripts"][1]["assertion_helpers"] = json!({"test:st":[]});
    assert_eq!(
        query(&registry).unwrap_err(),
        "assertion_helpers: empty operation list for test:st"
    );
    registry["scripts"][1]["assertion_helpers"] = json!({"test:st":["probe","probe",null]});
    assert_eq!(query(&registry).unwrap_err(), "duplicate ID probe");
    registry["scripts"][1]["assertion_helpers"] = json!({"test:st":["probe",null]});
    assert_eq!(query(&registry).unwrap_err(), "expected nonempty string");
    registry["scripts"][1]["assertion_helpers"] = json!({"test:st":["probe"]});
    assert_eq!(query(&registry), Ok(Value::Null));
}

#[test]
fn git_metadata_cannot_be_registered_as_a_host_file_or_external_input() {
    use chrono_judge_registration::Registrations;
    for (path, accepted) in [
        (".git/", false),
        ("nested/.GiT/", false),
        (".github/", true),
        (".chrono-harness/pr.json", true),
        (".git/HEAD", false),
        (".git-cache/", true),
        ("nested/.gitkeep/", true),
    ] {
        let mut values = support::values();
        values.get_mut(support::CONFIG).unwrap()["artifacts"][0]["path"] = json!(path);
        assert_eq!(
            Registrations::load(&values, support::CONFIG).is_ok(),
            accepted,
            "{path}"
        );
    }
    for path in [
        ".git/HEAD",
        "nested/.Git",
        "./invalid//.git/file",
        "/external/checkout/.GIT/HEAD",
        "/external/./nested//.git",
    ] {
        let mut values = support::values();
        let config = values.get_mut(support::CONFIG).unwrap();
        config["environment"]["inputs"] =
            json!([{"id":"external","location":path,"sha256":"a".repeat(64)}]);
        let error = Registrations::load(&values, support::CONFIG).err().unwrap();
        assert!(
            error.ends_with(&format!("protected Git metadata path: {path}")),
            "{path}: {error}"
        );
    }
    let mut values = support::values();
    values.get_mut(support::CONFIG).unwrap()["environment"]["inputs"] =
        json!([{"id":"external","location":"/external/.gitkeep/data","sha256":"a".repeat(64)}]);
    assert!(Registrations::load(&values, support::CONFIG).is_ok());
}

#[cfg(not(verus_keep_ghost))]
fn report_documents() -> support::Values {
    let mut values = support::values();
    let config = values.get_mut(support::CONFIG).unwrap();
    config["schema_version"] = json!(3);
    config["facts_git"] = json!({"tool":"sh","input":"git-bytes"});
    // Registration loads declarations only; this test does not launch Git.
    config["environment"]["inputs"] = json!([{
        "id":"git-bytes", "location":"declared-git", "presence":"present",
        "sha256":"a".repeat(64)
    }]);
    config["input_closure"]["status"] = json!("incomplete");
    config["execution_units"] = json!({
        "units":{
            "one":{"tests":["test:t"],"report_path":".chrono-harness/state/one.json"},
            "two":{"tests":["test:other"],"report_path":".chrono-harness/state/two.json"}
        },
        "shared_operations":{},
        "collection_limits":{"manifest_bytes":1024,"report_bytes":1024},
        "report_path":".chrono-harness/state/collected.json"
    });
    values
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn execution_reports_bound_names_sizes_and_shared_assignments() {
    use chrono_judge_registration::Registrations;
    let values = report_documents();
    let check = |units: Value| {
        let mut candidate = values.clone();
        candidate.get_mut(support::CONFIG).unwrap()["execution_units"] = units;
        Registrations::load(&candidate, support::CONFIG).err()
    };
    let original = &values[support::CONFIG]["execution_units"];
    for key in ["manifest_bytes", "report_bytes"] {
        for size in [1, 67_108_864] {
            let mut units = original.clone();
            units["collection_limits"][key] = json!(size);
            assert_eq!(check(units), None);
        }
        for size in [json!(0), json!(67_108_865), json!("1")] {
            let mut units = original.clone();
            units["collection_limits"][key] = size;
            let error = check(units).unwrap();
            assert!(error.contains(key), "{error}");
        }
    }
    for name in ["AZ.a_z-09", "", "bad name", "a/b", "aé"] {
        let mut units = original.clone();
        units["units"][name] = json!({
            "tests": [], "report_path": ".chrono-harness/state/third.json"
        });
        let error = check(units);
        assert_eq!(error.is_none(), name == "AZ.a_z-09", "{name}: {error:?}");
    }
    for (name, reason) in [
        ("", "empty shared operation"),
        ("test.t", "shared operation owners"),
    ] {
        let mut units = original.clone();
        units["shared_operations"][name] = Value::Null;
        let error = check(units).unwrap();
        assert!(error.ends_with(reason), "{error}");
    }
    for owners in [json!(["one"]), json!(["one", 2]), json!(["one", "two"])] {
        let mut units = original.clone();
        units["shared_operations"]["test.t"] = owners.clone();
        let error = check(units);
        assert_eq!(
            error.is_none(),
            owners == json!(["one", "two"]),
            "{error:?}"
        );
    }
}

#[test]
fn execution_report_registration_preserves_path_boundaries() {
    use chrono_judge_registration::Registrations;
    let values = report_documents();
    for (collection, one, two, accepted) in [
        ("collected.json", "one.json", "two.json", true),
        ("collected.json", "unit", "unit-other", true),
        ("汇总.json", "单元一.json", "单元二.json", true),
        ("report.json", "one.json", "two.json", false),
        ("collected.json", "report.json", "two.json", false),
        ("one.json", "one.json", "two.json", false),
        ("reports", "reports/one.json", "two.json", false),
        ("reports/all.json", "reports", "two.json", false),
        ("collected.json", "one.json", "one.json", false),
        ("collected.json", "reports", "reports/two.json", false),
        ("collected.json", "reports/one.json", "reports", false),
        ("", "one.json", "two.json", false),
        ("collected.json", "", "two.json", false),
        ("collected.json", "a/../one.json", "two.json", false),
        ("collected.json", "one.json\0", "two.json", false),
        ("collected.json", "a//one.json", "two.json", false),
        ("collected.json", "a/", "two.json", false),
        ("collected.json", "a/.", "two.json", false),
        ("collected.json", "a/.one", "two.json", true),
        ("collected.json", "a/..one", "two.json", true),
        ("collected.json", "a/one\n", "two.json", false),
        ("collected.json", "a/one\r", "two.json", false),
        ("collected.json", "a\\one", "two.json", false),
        ("a/./all.json", "one.json", "two.json", false),
        ("collected.json", "a/./one.json", "two.json", false),
    ] {
        let mut candidate = values.clone();
        let block = &mut candidate.get_mut(support::CONFIG).unwrap()["execution_units"];
        block["report_path"] = json!(format!(".chrono-harness/state/{collection}"));
        block["units"]["one"]["report_path"] = json!(format!(".chrono-harness/state/{one}"));
        block["units"]["two"]["report_path"] = json!(format!(".chrono-harness/state/{two}"));
        let error = Registrations::load(&candidate, support::CONFIG).err();
        assert_eq!(
            error.is_none(),
            accepted,
            "{collection:?}, {one:?}, {two:?}: {error:?}"
        );
    }
}

#[test]
fn retained_state_paths_require_nonempty_suffix_and_keep_lexical_spelling() {
    use chrono_judge_registration::inputs::retained_shape;
    for (path, accepted) in [
        (".chrono-harness/state/blob", true),
        (".chrono-harness/state/中文", true),
        (".chrono-harness/state/a/./blob", true),
        (".chrono-harness/state//blob/", true),
        (".chrono-harness/state/", false),
        (".chrono-harness/state", false),
        (".chrono-harness/states/blob", false),
        (".chrono-harness/state/../blob", false),
        (".chrono-harness/state/blob\0", false),
    ] {
        let reference = json!({"blob": path, "sha256": sha256(b""), "length": 0});
        let result = retained_shape(&reference);
        assert_eq!(result.is_ok(), accepted, "{path:?}");
        if let Err(error) = result {
            assert!(error.starts_with("E_INPUT_BLOB:"), "{error}");
        }
    }
}

#[test]
fn migration_and_retirement_preserve_nulls_and_error_order() {
    use chrono_judge_registration::Registrations;
    let mut values = support::values();
    let workflow = values.get_mut(support::WORKFLOW).unwrap();
    workflow["retirements"] =
        json!([{"kind":"script","id":"old","replacement":null,"reason":"obsolete"}]);
    workflow["migrations"] = json!([{"from_version":1,"to_version":2,"reason":"transition",
        "mappings":[{"from":null,"to":"new"},{"from":"old","to":null}]}]);
    Registrations::load(&values, support::CONFIG).unwrap();
    for (replacement, script, expected) in [
        (json!(""), true, "expected nonempty string"),
        (
            json!(null),
            true,
            "data conversion script and test must be declared together",
        ),
        (json!(null), false, "empty migration mapping"),
    ] {
        let mut changed = values.clone();
        let workflow = changed.get_mut(support::WORKFLOW).unwrap();
        workflow["retirements"][0]["replacement"] = replacement;
        workflow["migrations"][0]["mappings"][0]["to"] = json!(null);
        if script {
            workflow["migrations"][0]["script"] = json!("convert");
        }
        assert_eq!(
            Registrations::load(&changed, support::CONFIG).err(),
            Some(format!("workflow: {expected}"))
        );
    }
}

#[test]
fn schema_evolution_registers_conversion_tools_only_for_actual_data_conversion() {
    use chrono_judge_registration::Registrations;
    let mut values = support::values();
    let transition = json!({"from_version":1,"to_version":2,"mappings":[],
        "reason":"current workflow adoption without retained-data conversion"});
    values.get_mut(support::WORKFLOW).unwrap()["migrations"] = json!([transition]);
    Registrations::load(&values, support::CONFIG).unwrap();
    for key in ["script", "test"] {
        let mut incomplete = values.clone();
        incomplete.get_mut(support::WORKFLOW).unwrap()["migrations"][0][key] = json!("converter");
        assert!(Registrations::load(&incomplete, support::CONFIG).is_err());
    }
    values.get_mut(support::WORKFLOW).unwrap()["migrations"][0]["script"] = json!("converter");
    values.get_mut(support::WORKFLOW).unwrap()["migrations"][0]["test"] = json!("converter-tests");
    Registrations::load(&values, support::CONFIG).unwrap();
}

#[test]
fn operation_bounds_are_explicit_complete_and_local_to_listed_operations() {
    use chrono_judge_registration::execution::plans;
    let legacy = json!({"execution_plans":{"test:t":{"operations":["build","run"],
        "timeout_seconds":900,"output_limit_bytes":1048576}}});
    let parsed = plans(&legacy).unwrap();
    assert_eq!(
        serde_json::to_value(&parsed).unwrap(),
        legacy["execution_plans"]
    );
    let mut empty = legacy.clone();
    empty["execution_plans"]["test:t"]["operation_bounds"] = json!({});
    assert_eq!(
        serde_json::to_value(plans(&empty).unwrap()).unwrap(),
        legacy["execution_plans"]
    );
    let mut valid = legacy.clone();
    valid["execution_plans"]["test:t"]["operation_bounds"] =
        json!({"build":{"timeout_seconds":600,"output_limit_bytes":1048576}});
    assert!(plans(&valid).is_ok());
    for (seconds, bytes) in [(1, 1), (900, 67_108_864)] {
        let mut boundary = legacy.clone();
        boundary["execution_plans"]["test:t"]["operation_bounds"] =
            json!({"build":{"timeout_seconds":seconds,"output_limit_bytes":bytes}});
        assert!(plans(&boundary).is_ok());
    }
    for bounds in [
        json!({"unknown":{"timeout_seconds":600,"output_limit_bytes":1048576}}),
        json!({"build":{"timeout_seconds":0,"output_limit_bytes":1048576}}),
        json!({"build":{"timeout_seconds":600,"output_limit_bytes":0}}),
        json!({"build":{"timeout_seconds":600,"output_limit_bytes":67108865}}),
        json!({"build":{"timeout_seconds":600}}),
        json!({"build":{"timeout_seconds":600,"output_limit_bytes":1048576,"other":1}}),
        json!({"build":{"timeout_seconds":-1,"output_limit_bytes":1048576}}),
        json!({"build":{"timeout_seconds":1.5,"output_limit_bytes":1048576}}),
        json!({"build":{"timeout_seconds":"600","output_limit_bytes":1048576}}),
        json!({"build":null}),
        json!([]),
        Value::Null,
    ] {
        let mut invalid = valid.clone();
        invalid["execution_plans"]["test:t"]["operation_bounds"] = bounds.clone();
        assert!(
            plans(&invalid).unwrap_err().contains("E_EXECUTION_PLAN"),
            "{bounds}"
        );
    }
}

#[test]
fn collection_entry_uses_its_own_observations_and_preserves_unit_environment() {
    use chrono_judge_registration::inputs::{environment, validate_candidate_environment};

    let config = json!({"environment":{"inherit":["JOB","PATH"],"values":{"FIXED":"yes"}}});
    let inherited = json!({"JOB":"unit","PATH":"/unit"});
    let retained = environment(&config, &inherited).unwrap();
    let unit = json!({"inherited":inherited,"effective":retained});
    let mut entry = json!({"inherited":{"JOB":"collect","PATH":"/collect"},
                           "effective":{"JOB":"collect","PATH":"/collect","FIXED":"yes"}});
    assert!(validate_candidate_environment(&config, &retained, &entry, true).is_ok());
    assert!(validate_candidate_environment(&config, &retained, &unit, false).is_ok());
    assert!(validate_candidate_environment(&config, &retained, &entry, false).is_err());

    entry["effective"]["PATH"] = json!("/changed");
    assert_eq!(
        validate_candidate_environment(&config, &retained, &entry, false).unwrap_err(),
        "entry effective environment differs from its inherited observation"
    );
    assert!(validate_candidate_environment(&config, &retained, &entry, true).is_err());
    entry["inherited"].as_object_mut().unwrap().remove("JOB");
    let error = validate_candidate_environment(&config, &retained, &entry, true).unwrap_err();
    assert!(error.contains("JOB"), "{error}");
}

#[test]
fn same_platform_impact_uses_the_original_unit_environment_and_fixed_range() {
    use chrono_judge_registration::{inputs, project_views, wire};

    let host = Host::new();
    let mut request = request_fixture::sealed(&host, json!({}), false);
    request["scope"] = json!({"kind":"unit", "unit":"book"});
    let mut req: wire::Request = serde_json::from_value(request).unwrap();
    let mut docs = support::values();
    docs.get_mut(support::CONFIG).unwrap()["environment"] =
        json!({"inherit":["GITHUB_JOB"],"values":{},"inputs":[]});
    let registry = support::load(&docs);
    let view = json!({"binding":{"base":req.base.commit,"candidate":req.candidate.commit}});
    let evidence = |base: &str, candidate: &str, job: &str| {
        let endpoint = |id| {
            json!({
                "commit":id, "environment":{"GITHUB_JOB":job},
                "inherited":{"GITHUB_JOB":job}, "files":{}
            })
        };
        inputs::effective_evidence(
            "chrono-effective-inputs/v1",
            json!({"base":endpoint(base),"candidate":endpoint(candidate)}),
        )
        .unwrap()
    };
    let run = |request: &wire::Request, effective| {
        project_views::unit_impact_reply(request, &registry, &registry, view.clone(), effective)
    };
    for job in ["unit_book", "unit_setup"] {
        req.observations["environment"]["effective"] = json!({"GITHUB_JOB":job});
        let effective = evidence(&req.base.commit, &req.candidate.commit, job);
        let result = run(&req, effective.clone()).unwrap();
        assert_eq!(result["effective_inputs"], effective);
        assert_eq!(
            result["commits"],
            json!([req.base.commit, req.candidate.commit])
        );
        assert_eq!(result["request_id"], req.request_id);
        let impact = &result["impact_views"];
        assert_eq!(impact["registration_view"], view);
        assert_eq!(impact["base"]["config"], *registry.config());
        assert_eq!(impact["candidate"]["config"], *registry.config());
        for endpoint in impact["environments"].as_array().unwrap() {
            assert_eq!(endpoint["GITHUB_JOB"], job);
        }
        assert!(
            run(
                &req,
                evidence(&req.base.commit, &req.candidate.commit, "aggregate")
            )
            .is_err()
        );
        assert!(run(&req, evidence(&req.candidate.commit, &req.base.commit, job)).is_err());
        let mut invalid = effective.clone();
        invalid["identity"] = json!("incorrect");
        assert!(run(&req, invalid).is_err());
    }
    for (base, candidate, side) in [
        ("wrong", "wrong", "base"),
        (req.base.commit.as_str(), "wrong", "candidate"),
    ] {
        assert_eq!(
            run(&req, evidence(base, candidate, "wrong")).unwrap_err(),
            format!("E_COLLECTION_INPUT: {side} unit inputs belong to a different commit")
        );
    }
    req.scope = None;
    assert_eq!(
        run(&req, Value::Null).unwrap_err(),
        "E_COLLECTION_INPUT: same-platform impact requires a unit scope"
    );
    assert!(
        run(
            &req,
            evidence(&req.base.commit, &req.candidate.commit, "unit_setup")
        )
        .is_err()
    );
}

#[test]
fn retained_snapshot_binds_the_config_before_unit_test_projection() {
    use chrono_judge_registration::{Registrations, inputs};
    let host = Host::new();
    let mut docs = support::values();
    let config = docs.get_mut(support::CONFIG).unwrap();
    config["schema_version"] = json!(4);
    config["facts_git"] = json!({"tool":"sh"});
    config["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    config["canonical_check"]["profile"] = json!(".chrono-harness/check.json");
    config["canonical_check"]["inputs"] = json!({
        "local":{"operation":"prepare.check.local","tool":"sh","argv":["local"]},
        "ci":{"operation":"prepare.check.ci","tool":"sh","argv":["ci"]}
    });
    config["environment"]["inherit"] = json!([]);
    config["execution_units"] = json!({
        "units":{"one":{"tests":[],"report_path":".chrono-harness/state/one.json"},"two":{"tests":[],"report_path":".chrono-harness/state/two.json"}},
        "shared_operations":{},"collection_limits":{"manifest_bytes":1024,"report_bytes":1024},
        "report_path":".chrono-harness/state/collection.json"
    });
    let source = wire::digest(config).unwrap();
    let base = Registrations::load(&docs, support::CONFIG).unwrap();
    docs.get_mut(support::FM).unwrap()["schema_version"] = json!(2);
    docs.get_mut(support::FM).unwrap()["execution_plans"] = json!({});
    docs.insert(".chrono-harness/filemap.book.json".into(), json!({
        "files":[], "execution_plans":{"test:t":{"operations":["test.t"],"timeout_seconds":1,"output_limit_bytes":1024}},
        "unit_tests":{"one":["test:t"]}
    }));
    let candidate = Registrations::load(&docs, support::CONFIG).unwrap();
    assert_eq!(
        candidate.config()["execution_units"]["units"]["one"]["tests"],
        json!(["test:t"])
    );
    let projected = wire::digest(candidate.config()).unwrap();
    assert_ne!(source, projected);
    let mut request: wire::Request =
        serde_json::from_value(request_fixture::sealed(&host, host.context(), false)).unwrap();
    request.observations["environment"] = json!({"inherited":{},"effective":{}});
    for (name, endpoint) in [("base", &request.base), ("candidate", &request.candidate)] {
        request.observations["retained"][name] = json!({
            "schema":inputs::snapshot_schema_for(&candidate),"commit":endpoint.commit,
            "config_path":support::CONFIG,"config_digest":source,"files":{},"environment":{}
        });
    }
    let originals = json!({});
    for expected in [true, false] {
        if !expected {
            request.observations["retained"]["candidate"]["config_digest"] = json!(projected);
        }
        for result in [
            inputs::validate(&request, &base, &candidate),
            inputs::validate_retained_at(
                &request,
                &base,
                &candidate,
                &originals,
                &request.candidate.root,
                None,
            ),
        ] {
            if expected {
                result.unwrap();
            } else {
                assert_eq!(
                    result.unwrap_err(),
                    "candidate: snapshot configuration binding mismatch"
                );
            }
        }
    }
}

#[test]
fn retired_machine_input_does_not_require_matching_the_old_host() {
    use chrono_judge_registration::inputs;

    let host = Host::new();
    let mut request: wire::Request =
        serde_json::from_value(request_fixture::sealed(&host, host.context(), false)).unwrap();
    let mut base_docs = support::values();
    let config = base_docs.get_mut(support::CONFIG).unwrap();
    config["schema_version"] = json!(2);
    let old_bytes = b"old host";
    let retained = json!({"bytes":old_bytes});
    let live = host.root().join("candidate.env");
    fs::write(&live, b"current host").unwrap();
    config["environment"] = json!({"inherit":[], "values":{}, "inputs":[
        {"id":"retired","location":"/retired/host/input","presence":"present","sha256":sha256(old_bytes)},
        {"id":"shared","location":"candidate.env","presence":"present","sha256":sha256(b"current host")}
    ]});
    let base = support::load(&base_docs);
    let mut candidate_docs = base_docs.clone();
    candidate_docs.get_mut(support::CONFIG).unwrap()["environment"]["inputs"]
        .as_array_mut()
        .unwrap()
        .remove(0);
    let candidate = support::load(&candidate_docs);
    let snapshot = |commit: &str, docs: &support::Values| {
        json!({
            "schema":inputs::SNAPSHOT_SCHEMA_V2,"commit":commit,"config_path":support::CONFIG,
            "config_digest":wire::digest(&docs[support::CONFIG]).unwrap(),"environment":{},
            "files":{"shared":{"bytes":b"current host"}}
        })
    };
    request.observations["retained"] = json!({
        "base":snapshot(&request.base.commit, &base_docs),
        "candidate":snapshot(&request.candidate.commit, &candidate_docs)
    });
    request.observations["environment"] = json!({"inherited":{},"effective":{}});
    let validate = |request: &wire::Request| inputs::validate(request, &base, &candidate);

    let files = |evidence: &Value| evidence["endpoints"]["base"]["files"].clone();
    let missing = validate(&request).unwrap();
    assert!(files(&missing).get("retired").is_none());
    for observed in [
        json!({"absent":true}),
        json!({"bytes":b"another host"}),
        retained,
    ] {
        request.observations["retained"]["base"]["files"]["retired"] = observed.clone();
        assert_eq!(validate(&request).unwrap(), missing);
        assert_eq!(
            request.observations["retained"]["base"]["files"]["retired"],
            observed
        );
    }
    let mut endpoints = missing["endpoints"].clone();
    endpoints["base"]["files"]["retired"] = json!({
        "location":"/retired/host/input","sha256":sha256(old_bytes),
        "length":old_bytes.len(),"presence":"present"
    });
    let matching =
        inputs::effective_evidence(missing["schema"].as_str().unwrap(), endpoints).unwrap();
    assert_eq!(
        inputs::project_effective(&matching, &base, &candidate, None).unwrap(),
        missing
    );
    assert_eq!(
        inputs::project_effective(&missing, &base, &candidate, None).unwrap(),
        missing
    );

    let mut bad = request.clone();
    bad.observations["retained"]["base"]["files"]["shared"] = json!({"bytes":b"other"});
    assert_eq!(
        validate(&bad).unwrap_err(),
        "base: retained input digest/presence mismatch: shared"
    );
    let mut renamed = candidate_docs.clone();
    renamed.get_mut(support::CONFIG).unwrap()["environment"]["inputs"][0]["location"] =
        json!("/retired/host/input");
    let active = support::load(&renamed);
    assert_eq!(
        inputs::project_effective(&missing, &base, &active, None).unwrap_err(),
        "missing effective input base: retired"
    );
    let mut bad = request.clone();
    bad.observations["retained"]["base"]["files"]
        .as_object_mut()
        .unwrap()
        .remove("shared");
    assert_eq!(
        validate(&bad).unwrap_err(),
        "base: missing retained input shared"
    );
    let mut bad = request.clone();
    bad.observations["retained"]["base"]["config_digest"] = json!("0".repeat(64));
    assert_eq!(
        validate(&bad).unwrap_err(),
        "base: snapshot configuration binding mismatch"
    );
    let mut bad = request.clone();
    bad.observations["retained"]["base"]["files"]["retired"] = json!({
        "blob":".chrono-harness/state/absent-blob","sha256":sha256(old_bytes),"length":old_bytes.len()
    });
    assert!(
        inputs::validate_retained_at(&bad, &base, &candidate, &json!({}), host.root(), None)
            .unwrap_err()
            .contains("missing original artifact")
    );
    let mut bad = request.clone();
    bad.observations["retained"]["candidate"]["files"]["shared"] = json!({"absent":true});
    assert_eq!(
        validate(&bad).unwrap_err(),
        "candidate: retained input digest/presence mismatch: shared"
    );
    fs::write(live, b"changed during the check").unwrap();
    assert_eq!(
        validate(&request).unwrap_err(),
        "candidate input changed: shared"
    );
}

#[test]
fn retained_input_duplicates_check_each_descriptor_and_refresh_on_each_validation() {
    use chrono_judge_registration::{Registrations, inputs};
    let h = Host::new();
    let root = fs::canonicalize(h.root()).unwrap();
    let config_path = ".chrono-harness/config.json";
    let mut values = std::collections::BTreeMap::new();
    for name in ["config", "judges", "projects", "FILEMAP", "workflow"] {
        let path = format!(".chrono-harness/{name}.json");
        values.insert(
            path.clone(),
            serde_json::from_slice::<Value>(&fs::read(root.join(path)).unwrap()).unwrap(),
        );
    }
    let live = root.join(".chrono-harness/state/live-input");
    let blob = ".chrono-harness/state/retained-input";
    fs::create_dir_all(live.parent().unwrap()).unwrap();
    let original = b"original";
    fs::write(&live, original).unwrap();
    fs::write(root.join(blob), original).unwrap();
    let config = values.get_mut(config_path).unwrap();
    config["environment"] = json!({"inherit":[],"values":{},"inputs":[{"id":"data","location":live,"presence":"present"}]});
    let digest = wire::digest(config).unwrap();
    let r = Registrations::load(&values, config_path).unwrap();
    let snapshot = |commit: &str| json!({"schema":"chrono-input-snapshot/v2","commit":commit,"config_path":config_path,"config_digest":digest,"environment":{},"files":{"data":{"blob":blob,"sha256":sha256(original),"length":original.len()}}});
    let req: wire::Request = serde_json::from_value(json!({
        "protocol":"chrono-judge/v1","request_id":"","judge_id":"registration","mode":"evaluate",
        "base":{"commit":h.base,"tree":"c".repeat(40),"root":root},
        "candidate":{"commit":h.candidate,"tree":"d".repeat(40),"root":root},
        "delta":[],"registries":{"base":root,"candidate":root,"digest":"e".repeat(64)},
        "context":{"path":root.join("context.json"),"sha256":"f".repeat(64)},
        "impact":{"seeds":[],"edges":[],"tests":[],"retired_tests":[]},"prior_results":[],
        "config_path":config_path,"checkout":{"head":h.candidate,"tracked":[],"untracked":[],"index_flags":[]},
        "runner":{"path":"runner","sha256":"e".repeat(64),"version":"0.1.0"},
        "observations":{"retained":{"base":snapshot(&h.base),"candidate":snapshot(&h.candidate)},"environment":{"inherited":{},"effective":{}}}
    })).unwrap();
    let validate = |request: &wire::Request| inputs::validate(request, &r, &r);
    assert!(validate(&req).is_ok());
    let originals = json!({blob:{"schema":"chrono-retained-blob/v1","storage":blob,"sha256":sha256(original),"length":original.len()}});
    let validate_original = |request: &wire::Request| {
        inputs::validate_retained_at(request, &r, &r, &originals, &request.candidate.root, None)
    };
    assert!(validate_original(&req).is_ok());
    // A local copy cannot replace a missing original in imported evidence.
    assert_eq!(
        inputs::validate_retained_at(&req, &r, &r, &json!({}), &req.candidate.root, None)
            .unwrap_err(),
        format!("base: retained input data: missing original artifact {blob}")
    );
    // The base reference is observed first; the candidate points at that same path.
    for field in ["sha256", "length"] {
        let mut bad = req.clone();
        bad.observations["retained"]["candidate"]["files"]["data"][field] = if field == "sha256" {
            json!("0".repeat(64))
        } else {
            json!(original.len() + 1)
        };
        let error = validate(&bad).unwrap_err();
        assert!(
            error.contains("candidate: retained input data") && error.contains("identity mismatch"),
            "{field}: {error}"
        );
        let error = validate_original(&bad).unwrap_err();
        assert!(
            error.contains("candidate: retained input data")
                && error.contains("original input differs"),
            "{field}: {error}"
        );
    }
    let other = ".chrono-harness/state/different-input";
    fs::write(root.join(other), b"corrupt!").unwrap();
    let mut bad = req.clone();
    bad.observations["retained"]["candidate"]["files"]["data"]["blob"] = json!(other);
    assert!(validate(&bad).unwrap_err().contains("identity mismatch"));
    // A completed validation never supplies observations to the next call.
    fs::write(root.join(blob), b"corrupt!").unwrap();
    assert!(validate(&req).unwrap_err().contains("identity mismatch"));
    assert!(
        validate_original(&req)
            .unwrap_err()
            .contains("digest/length")
    );
    fs::remove_file(root.join(blob)).unwrap();
    assert!(validate(&req).is_err());
    assert!(validate_original(&req).is_err());
    std::os::unix::fs::symlink(&live, root.join(blob)).unwrap();
    assert!(validate(&req).unwrap_err().contains("symlink"));
    assert!(validate_original(&req).unwrap_err().contains("symlink"));
    fs::remove_file(root.join(blob)).unwrap();
    fs::write(root.join(blob), original).unwrap();
    assert!(validate(&req).is_ok());
    assert!(validate_original(&req).is_ok());
    fs::write(&live, b"corrupt!").unwrap();
    assert!(validate_original(&req).is_ok());
    let mut faults = req.clone();
    let files = &mut faults.observations["retained"]["base"]["files"];
    files["unknown"] = files["data"].clone();
    files.as_object_mut().unwrap().remove("data");
    assert_eq!(
        validate(&faults).unwrap_err(),
        "base: unregistered retained input unknown"
    );
    assert!(
        !inputs::endpoint_required_files("base", &r, &r, None)
            .unwrap()
            .contains("data")
    );
    assert!(
        inputs::endpoint_required_files("candidate", &r, &r, None)
            .unwrap()
            .contains("data")
    );
    faults.observations["retained"]["base"]["files"] = json!({});
    faults.observations["retained"]["candidate"]["files"] = json!({});
    assert_eq!(
        validate(&faults).unwrap_err(),
        "candidate: missing retained input data"
    );
    faults.observations["retained"]["candidate"] = snapshot(&h.candidate);
    assert_eq!(
        validate(&faults).unwrap_err(),
        "candidate input changed: data"
    );
    assert!(
        validate(&req)
            .unwrap_err()
            .contains("candidate input changed: data")
    );
}
#[cfg(not(verus_keep_ghost))]
#[path = "git_facts.rs"]
mod git_facts;
#[cfg(not(verus_keep_ghost))]
struct Host {
    dir: TempDir,
    base: String,
    candidate: String,
}
// Self-contained registry inputs; tests never query the source checkout's Git.
#[cfg(not(verus_keep_ghost))]
fn fixture_registries() -> Value {
    serde_json::from_str(include_str!("fixtures/host-registries.json")).unwrap()
}
#[cfg(not(verus_keep_ghost))]
fn fixture_git() -> PathBuf {
    let search_path = std::env::var_os("PATH").expect("test process PATH");
    let fixture_dir = std::env::split_paths(&search_path)
        .next()
        .expect("fixture directory");
    let selected = fixture_dir
        .join("git")
        .canonicalize()
        .expect("run tests with ./check.sh");
    assert_eq!(
        selected,
        std::path::Path::new(env!("CHRONO_TEST_GIT"))
            .canonicalize()
            .unwrap(),
        "test Git fixture must be first on PATH"
    );
    selected
}
#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, args: &[&str]) -> String {
    let out = Command::new(fixture_git())
        .arg("-C")
        .arg(root)
        .args(args)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap().trim().into()
}
#[cfg(not(verus_keep_ghost))]
fn write(root: &Path, path: &str, value: &Value) {
    let p = root.join(path);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, serde_json::to_vec_pretty(value).unwrap()).unwrap();
}
#[cfg(not(verus_keep_ghost))]
fn commit(root: &Path) -> String {
    git(root, &["add", "."]);
    git(
        root,
        &[
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "commit",
            "--no-gpg-sign",
            "-qm",
            "fixed fixture",
        ],
    );
    git(root, &["rev-parse", "HEAD"])
}
#[cfg(not(verus_keep_ghost))]
fn file(path: &str) -> Value {
    json!({"path":path,"owner":"repository","surface":"documentation","cost":"unmeasured","edges":[]})
}
#[cfg(not(verus_keep_ghost))]
fn bind_actual_git(config: &mut Value, _root: &Path) {
    let path = fixture_git();
    let version = Command::new(&path).arg("--version").output().unwrap();
    assert!(
        version.status.success(),
        "git --version failed: {version:?}"
    );
    let program = path.to_str().unwrap().to_owned();
    let expected_version = String::from_utf8(version.stdout)
        .unwrap()
        .trim_end()
        .to_owned();
    let digest = sha256(&fs::read(&path).unwrap());

    let tool = config["tools"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|tool| tool["id"] == "git")
        .expect("product config must retain its Git tool");
    tool["program"] = program.clone().into();
    tool["expected_version"] = expected_version.into();
    // This negative full-v3 fixture owns its mandatory binding. The current
    // scoped product policy no longer supplies a per-host expected digest.
    config["facts_git"]["input"] = json!("fixture-git-executable");
    config["environment"]["inputs"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id":"fixture-git-executable", "location":program,
            "presence":"present", "sha256":digest}));
}
#[cfg(not(verus_keep_ghost))]
impl Host {
    fn new() -> Self {
        let dir = tempfile::Builder::new()
            .prefix("registration host with spaces ")
            .tempdir()
            .unwrap();
        let root = dir.path();
        git(root, &["init", "-q"]);
        fs::create_dir_all(root.join(".chrono-harness/bin")).unwrap();
        for (project, binary) in [
            ("runner", "chrono-harness"),
            ("judge-registration", "chrono-judge-registration"),
        ] {
            let p = match (project, binary) {
                ("runner", "chrono-harness") => {
                    PathBuf::from(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
                }
                ("judge-registration", "chrono-judge-registration") => {
                    env!("CHRONO_TEST_REGISTRATION").into()
                }
                _ => panic!("unregistered fixture binary: {project}/{binary}"),
            };
            assert!(
                p.is_file(),
                "build registered fixture binaries first: {}",
                p.display()
            );
            fs::copy(p, root.join(format!(".chrono-harness/bin/{binary}"))).unwrap();
        }
        let mut values = std::collections::BTreeMap::new();
        for name in ["config", "judges", "projects", "FILEMAP", "workflow"] {
            let mut v = fixture_registries()[name].clone();
            v["status"] = "active".into();
            values.insert(name, v);
        }
        let c = values.get_mut("config").unwrap();
        c["enforcement"] = "enabled".into();
        c["schema_version"] = json!(5);
        c["runner"] = json!({"path":".chrono-harness/bin/chrono-harness"});
        c["facts_git"] = json!({"tool":"git"});
        c["canonical_check"] = current_documents()[support::CONFIG]["canonical_check"].clone();
        c["input_closure"] = json!({"status":"declared-complete","unresolved":[],"bindings":[{"id":"read","consumer":"judge:registration","kind":"git-facts","inputs":["tool:git","tool:sh"]}]});
        c["tools"] = current_documents()[support::CONFIG]["tools"].clone();
        c["semantic_fields"] = json!([]);
        c["environment"] = json!({"inherit":[],"values":{},"inputs":[]});
        c["artifacts"] = json!([{"path":".chrono-harness/bin/","owner":"repository","kind":"executable","tracked":false},{"path":".chrono-harness/state/","owner":"repository","kind":"evidence","tracked":false}]);
        let j = values.get_mut("judges").unwrap();
        let mut reg = j["judges"][0].clone();
        j["schema_version"] = json!(2);
        reg.as_object_mut().unwrap().remove("sha256");
        reg.as_object_mut().unwrap().remove("version");
        j["judges"] = json!([reg]);
        j["migration_validator"] = "registration".into();
        let p = values.get_mut("projects").unwrap();
        p["owners"] = json!(["repository"]);
        p["projects"] = json!([]);
        p["scripts"] = json!([]);
        let m = values.get_mut("FILEMAP").unwrap();
        m["files"] = json!([
            file(".gitignore"),
            file("document.txt"),
            file(".chrono-harness/config.json"),
            file(".chrono-harness/judges.json"),
            file(".chrono-harness/projects.json"),
            file(".chrono-harness/FILEMAP.json"),
            file(".chrono-harness/workflow.json")
        ]);
        m["project_edges"] = json!([
            {"from":"tool:git","kind":"runtime-input","to":"judge:registration"},
            {"from":"tool:sh","kind":"runtime-input","to":"judge:registration"}
        ]);
        m["test_costs"] = json!([]);
        let w = values.get_mut("workflow").unwrap();
        w["stability"] = json!([]);
        w["integration"]["tests"] = json!([]);
        for (name, v) in &values {
            write(root, &format!(".chrono-harness/{name}.json"), v);
        }
        fs::write(
            root.join(".gitignore"),
            ".chrono-harness/bin/\n.chrono-harness/state/\nignored.txt\n",
        )
        .unwrap();
        fs::write(root.join("document.txt"), "base document").unwrap();
        fs::write(
            root.join("historical-unregistered.txt"),
            "unrelated historical omission",
        )
        .unwrap();
        let base = commit(root);
        fs::write(root.join("document.txt"), "candidate document").unwrap();
        let candidate = commit(root);
        Self {
            dir,
            base,
            candidate,
        }
    }
    fn root(&self) -> &Path {
        self.dir.path()
    }
    fn edit(&mut self, path: &str, f: impl FnOnce(&mut Value)) {
        let mut v: Value =
            serde_json::from_slice(&fs::read(self.root().join(path)).unwrap()).unwrap();
        f(&mut v);
        write(self.root(), path, &v);
        self.candidate = commit(self.root());
    }
    fn context(&self) -> Value {
        json!({"schema_version":1,"base":self.base,"candidate":self.candidate,"dev_tip":self.base,"branch_ref":"integration/fixture","fork_point":self.base,"branch_started_at":"2026-01-01T00:00:00Z","observed_at":"2026-01-01T01:00:00Z","operation":"validate.delta","integration_evidence":null})
    }
    fn run_context(&self, context: Value) -> (i32, Value) {
        request_fixture::invoke(self, context, false)
    }
    fn run(&self) -> (i32, Value) {
        self.run_context(self.context())
    }
}
#[cfg(not(verus_keep_ghost))]
fn finding(v: &Value, code: &str) -> bool {
    v["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["code"] == code)
}

#[cfg(not(verus_keep_ghost))]
fn initial_host() -> Host {
    let mut h = Host::new();
    git(h.root(), &["checkout", "--orphan", "initial-fixture"]);
    for name in ["config", "judges", "projects", "FILEMAP", "workflow"] {
        let path = format!(".chrono-harness/{name}.json");
        let mut v: Value =
            serde_json::from_slice(&fs::read(h.root().join(&path)).unwrap()).unwrap();
        v["status"] = json!("proposed");
        if name == "config" {
            let current = current_documents();
            for key in [
                "schema_version",
                "runner",
                "canonical_check",
                "facts_git",
                "tools",
            ] {
                v[key] = current[support::CONFIG][key].clone();
            }
            v["enforcement"] = json!("not-implemented");
            v["input_closure"] = json!({"status":"incomplete","unresolved":["toolchain"]});
        }
        if name == "judges" {
            v["schema_version"] = json!(2);
            for key in ["version", "sha256"] {
                v["judges"][0].as_object_mut().unwrap().remove(key);
            }
        }
        if name == "FILEMAP" {
            v["files"].as_array_mut().unwrap().extend([
                file("historical-unregistered.txt"),
                file(".chrono-harness/initial.json"),
            ]);
        }
        write(h.root(), &path, &v);
    }
    write(
        h.root(),
        ".chrono-harness/initial.json",
        &json!({
            "schema":"chrono-initial-check/v2", "host_config":".chrono-harness/config.json",
            "timeout_seconds":30, "stdout_limit_bytes":1048576,
            "judges":[{"id":"initial-registration","executable":".chrono-harness/bin/chrono-judge-registration",
                "argv":["--protocol","chrono-initial-judge/v1"],"selector":"every-initial","after":[],"modes":["inventory"]}]
        }),
    );
    h.candidate = commit(h.root());
    h
}

#[cfg(not(verus_keep_ghost))]
fn initial_run(h: &Host) -> (i32, Value) {
    request_fixture::invoke(h, h.context(), true)
}

#[cfg(not(verus_keep_ghost))]
fn amend_initial(h: &mut Host) {
    git(h.root(), &["add", "."]);
    git(
        h.root(),
        &[
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "commit",
            "--amend",
            "--no-gpg-sign",
            "-qm",
            "fixed initial fixture",
        ],
    );
    h.candidate = git(h.root(), &["rev-parse", "HEAD"]);
}

#[test]
fn initial_inventory_checks_semantic_field_references_without_old_history() {
    let mut h = initial_host();
    let path = ".chrono-harness/config.json";
    let mut cfg: Value = serde_json::from_slice(&fs::read(h.root().join(path)).unwrap()).unwrap();
    cfg["semantic_fields"] =
        json!([{"path":"missing.json","pointers":["/policy"],"on":"add-modify-delete"}]);
    write(h.root(), path, &cfg);
    amend_initial(&mut h);
    let (exit, r) = initial_run(&h);
    assert_ne!(exit, 0, "{r}");
    assert!(finding(&r, "E_REFERENCE"), "{r}");
    assert_eq!(r["status"], "fail");
    assert!(r["outputs"].get("inventory").is_none(), "{r}");
}

#[test]
fn initial_inventory_rejects_unregistered_dangling_and_malformed_declarations() {
    for case in [
        "unregistered",
        "dangling",
        "missing-file",
        "schema",
        "activation",
    ] {
        let mut h = initial_host();
        let mut path = ".chrono-harness/FILEMAP.json";
        let mut value: Value =
            serde_json::from_slice(&fs::read(h.root().join(path)).unwrap()).unwrap();
        let expected = match case {
            "unregistered" => {
                fs::write(h.root().join("extra.txt"), "not registered").unwrap();
                "E_UNREGISTERED"
            }
            "dangling" => {
                value["project_edges"] =
                    json!([{"from":"file:document.txt","kind":"compile","to":"project:missing"}]);
                "E_DANGLING_EDGE"
            }
            "missing-file" => {
                value["files"]
                    .as_array_mut()
                    .unwrap()
                    .push(file("missing.txt"));
                "E_REFERENCE"
            }
            "schema" => {
                value["unknown"] = json!(true);
                "E_INITIAL_INPUT"
            }
            "activation" => {
                path = ".chrono-harness/config.json";
                value = serde_json::from_slice(&fs::read(h.root().join(path)).unwrap()).unwrap();
                value["status"] = json!("active");
                value["enforcement"] = json!("enabled");
                "E_INITIAL_INPUT"
            }
            _ => unreachable!(),
        };
        write(h.root(), path, &value);
        amend_initial(&mut h);
        let (exit, r) = initial_run(&h);
        assert_ne!(exit, 0, "{case}: {r}");
        assert!(finding(&r, expected), "{case}: {r}");
        assert_ne!(r["status"], "complete");
    }
}

#[test]
fn initial_inventory_rejects_dirty_hidden_and_wrong_checkouts() {
    for case in ["tracked", "ignored", "assume-unchanged", "head"] {
        let h = initial_host();
        request_fixture::checkout_case(&h, case);
        let (exit, r) = initial_run(&h);
        assert_ne!(exit, 0, "{case}: {r}");
        assert!(finding(&r, "E_INITIAL_INPUT"), "{case}: {r}");
        assert_ne!(r["status"], "complete");
        assert_eq!(r["status"], "error");
        assert!(r["outputs"].get("inventory").is_none(), "{case}: {r}");
    }
}

#[test]
fn initial_inventory_resolves_its_installed_image() {
    let host = initial_host();
    let installed = TempDir::new().unwrap();
    let name = "chrono-judge-registration";
    let alias = host.root().join(".chrono-harness/bin").join(name);
    let image = installed.path().join(name);
    fs::rename(&alias, &image).unwrap();
    std::os::unix::fs::symlink(&image, &alias).unwrap();
    let (exit, response) = initial_run(&host);
    assert_eq!(exit, 0, "{response}");
    assert_eq!(response["status"], "pass");
}

#[test]
fn explicit_initial_inventory_runs_candidate_judge_without_a_delta_or_activation_claim() {
    let h = initial_host();
    let (exit, r) = initial_run(&h);
    assert_eq!(exit, 0, "{r}");
    assert_eq!(r["status"], "pass");
    assert_eq!(
        r["outputs"]["inventory"]["scope"],
        "schema-references-checkout"
    );
    let cfg: Value =
        serde_json::from_slice(&fs::read(h.root().join(".chrono-harness/config.json")).unwrap())
            .unwrap();
    assert_eq!(cfg["status"], "proposed");
    assert_eq!(cfg["input_closure"]["status"], "incomplete");
}

#[test]
fn selected_initial_inventory_keeps_entry_identity_and_runs_the_effective_policy() {
    let mut h = initial_host();
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let selector = ".chrono-harness/platforms.json";
    let git_image = fixture_git();
    let git_path = git_image.to_str().unwrap();
    let mut config: Value =
        serde_json::from_slice(&fs::read(h.root().join(".chrono-harness/config.json")).unwrap())
            .unwrap();
    config["facts_git"] = json!({"tool":"git","input":"git-binary"});
    config["tools"][0]["program"] = json!(git_path);
    config["environment"]["inputs"] =
        json!([{"id":"git-binary","location":git_path,"presence":"present"}]);
    config["canonical_check"]["argv"][3] = selector.into();
    write(h.root(), ".chrono-harness/config.json", &config);
    write(
        h.root(),
        selector,
        &json!({"schema":"chrono-git-configs/v1","platforms":{platform: ".chrono-harness/config.json"}}),
    );
    let profile_path = ".chrono-harness/initial.json";
    let mut profile: Value =
        serde_json::from_slice(&fs::read(h.root().join(profile_path)).unwrap()).unwrap();
    profile["host_config"] = selector.into();
    write(h.root(), profile_path, &profile);
    let filemap_path = ".chrono-harness/FILEMAP.json";
    let mut filemap: Value =
        serde_json::from_slice(&fs::read(h.root().join(filemap_path)).unwrap()).unwrap();
    filemap["files"]
        .as_array_mut()
        .unwrap()
        .push(file(selector));
    write(h.root(), filemap_path, &filemap);
    amend_initial(&mut h);

    let (exit, report) = initial_run(&h);
    assert_eq!(exit, 0, "{report}");
    assert_eq!(report["status"], "pass");
    assert_eq!(
        report["outputs"]["inventory"]["scope"],
        "schema-references-checkout"
    );
}

#[cfg(not(verus_keep_ghost))]
fn paired_host(key: &str) -> Host {
    let mut h = Host::new();
    let (tool, rows) = if key == "scripts" {
        (
            "python3",
            json!([
                {"id":"work","path":"work.py","test_script":"work-test","actions":{"execute":{"operation":"run.work","tool":"python3","argv":["work.py"]}}},
                {"id":"work-test","path":"work-test.py","tests_for":"work","actions":{"execute":{"operation":"test.work","tool":"python3","argv":["work-test.py"]}}}
            ]),
        )
    } else {
        (
            "cargo",
            json!([
                {"id":"work","kind":"production","root":"work","manifest":"work/Cargo.toml","lockfile":"work/Cargo.lock","test_project":"work-test","actions":{"build":{"operation":"build.work","tool":"cargo","argv":["build","--locked","--manifest-path","work/Cargo.toml"]}}},
                {"id":"work-test","kind":"test","root":"work-test","manifest":"work-test/Cargo.toml","lockfile":"work-test/Cargo.lock","tests_for":"work","actions":{"execute":{"operation":"test.work","tool":"cargo","argv":["test","--locked","--manifest-path","work-test/Cargo.toml"]}}}
            ]),
        )
    };
    h.edit(".chrono-harness/config.json", |v| {
        v["tools"].as_array_mut().unwrap().push(
            json!({"id":tool,"program":tool,"resolution":"PATH-once","version_argv":["--version"]}),
        );
        v["input_closure"]["bindings"][0]["inputs"]
            .as_array_mut()
            .unwrap()
            .push(json!(format!("tool:{tool}")));
    });
    h.edit(support::FM, |v| {
        v["project_edges"].as_array_mut().unwrap().push(
            json!({"from":format!("tool:{tool}"),"kind":"runtime-input","to":"judge:registration"}),
        )
    });
    let mut files = Vec::new();
    for row in rows.as_array().unwrap() {
        for field in ["path", "manifest", "lockfile"] {
            if let Some(path) = row[field].as_str() {
                let target = h.root().join(path);
                fs::create_dir_all(target.parent().unwrap()).unwrap();
                // Registration validates these explicit references, not their language contents.
                fs::write(target, "registered fixture input\n").unwrap();
                let mut entry = file(path);
                entry["owner"] = row["id"].clone();
                files.push(entry);
            }
        }
    }
    h.edit(".chrono-harness/projects.json", |v| {
        v["owners"] = json!(["repository", "work", "work-test"]);
        v[key] = rows;
    });
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        v["files"].as_array_mut().unwrap().extend(files);
    });
    let (exit, response) = h.run();
    assert_eq!(exit, 0, "valid paired {key} host: {response:#}");
    assert_eq!(response["status"], "pass");
    h.base = h.candidate.clone();
    h
}
#[cfg(not(verus_keep_ghost))]
fn remove_membership(h: &mut Host, path: &str) {
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        v["files"]
            .as_array_mut()
            .unwrap()
            .retain(|f| f["path"] != path);
    });
}
#[cfg(not(verus_keep_ghost))]
fn assert_removed_input_wakes_consumer(key: &str, field: &str, path: &str) {
    let mut h = paired_host(key);
    remove_membership(&mut h, path);
    assert!(h.root().join(path).is_file());
    let (exit, response) = h.run();
    assert_eq!(exit, 1, "removed {field} membership: {response:#}");
    assert_eq!(response["status"], "fail");
    assert_eq!(
        request_fixture::recorded_delta(&h)
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(
        request_fixture::recorded_delta(&h)[0]["path"],
        ".chrono-harness/FILEMAP.json"
    );
    assert!(
        response["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "E_REFERENCE"
                && f["message"] == format!("missing/unregistered {field}: {path}")),
        "{response:#}"
    );
}
#[test]
fn removed_script_filemap_membership_wakes_unchanged_script() {
    assert_removed_input_wakes_consumer("scripts", "path", "work.py");
}
#[test]
fn removed_manifest_filemap_membership_wakes_unchanged_project() {
    assert_removed_input_wakes_consumer("projects", "manifest", "work/Cargo.toml");
}
#[test]
fn removed_lockfile_filemap_membership_wakes_unchanged_project() {
    assert_removed_input_wakes_consumer("projects", "lockfile", "work/Cargo.lock");
}
#[test]
fn retiring_paired_consumers_and_filemap_memberships_together_is_valid() {
    for key in ["projects", "scripts"] {
        let mut h = paired_host(key);
        h.edit(".chrono-harness/projects.json", |v| {
            v[key] = json!([]);
            v["owners"] = json!(["repository"]);
        });
        h.edit(".chrono-harness/FILEMAP.json", |v| {
            v["files"]
                .as_array_mut()
                .unwrap()
                .retain(|f| f["owner"] == "repository");
        });
        let (exit, response) = h.run();
        assert_eq!(exit, 0, "retired {key}: {response:#}");
        assert_eq!(response["status"], "pass");
    }
}
#[test]
fn unrelated_historical_project_and_script_membership_omissions_are_not_rejudged() {
    for (key, path) in [
        ("scripts", "work.py"),
        ("projects", "work/Cargo.toml"),
        ("projects", "work/Cargo.lock"),
    ] {
        let mut h = paired_host(key);
        remove_membership(&mut h, path);
        h.base = h.candidate.clone();
        fs::write(h.root().join("document.txt"), "unrelated later change").unwrap();
        h.candidate = commit(h.root());
        let (exit, response) = h.run();
        assert_eq!(exit, 0, "historical omission {path}: {response:#}");
        assert_eq!(response["status"], "pass");
        assert_eq!(
            request_fixture::recorded_delta(&h)
                .as_array()
                .unwrap()
                .len(),
            1
        );
        assert_eq!(
            request_fixture::recorded_delta(&h)[0]["path"],
            "document.txt"
        );
    }
}
#[test]
fn external_registration_passes_bounded_host_without_judging_historical_omission() {
    let h = Host::new();
    let (exit, r) = h.run();
    assert_eq!(exit, 0, "{r:#}");
    assert_eq!(r["status"], "pass");
    assert_eq!(r["outputs"]["registration"]["scope"], "registration-only");
}
#[test]
fn removing_a_row_for_an_unchanged_tracked_file_reports_that_file() {
    let mut h = Host::new();
    h.base = h.candidate.clone();
    h.edit(".chrono-harness/FILEMAP.json", |registry| {
        registry["files"]
            .as_array_mut()
            .unwrap()
            .retain(|row| row["path"] != "document.txt");
    });
    let (exit, report) = h.run();
    assert_eq!(exit, 1, "{report:#}");
    assert!(
        report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|finding| finding["code"] == "E_UNREGISTERED"
                && finding["delta_refs"] == json!(["/filemap/files"])
                && finding["message"]
                    .as_str()
                    .unwrap()
                    .contains("document.txt"))
    );
}
#[test]
fn changed_unregistered_fails_and_explicit_registration_repairs() {
    let mut h = Host::new();
    fs::write(h.root().join("new.txt"), "changed").unwrap();
    h.candidate = commit(h.root());
    let (exit, r) = h.run();
    assert_eq!(exit, 1, "{r:#}");
    assert!(finding(&r, "E_UNREGISTERED"));
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        v["files"].as_array_mut().unwrap().push(file("new.txt"))
    });
    assert_eq!(h.run().0, 0);
}
#[test]
fn ignored_untracked_staged_and_wrong_checkout_fail() {
    for kind in ["ignored", "untracked", "staged", "unstaged", "head"] {
        let h = Host::new();
        request_fixture::checkout_case(&h, kind);
        let (exit, r) = h.run();
        assert_ne!(exit, 0, "{kind}");
        assert!(finding(&r, "E_SNAPSHOT_DIRTY"), "{kind}: {r:#}");
    }
}
#[test]
fn selected_view_shares_equal_documents_and_rechecks_each_fixed_endpoint() {
    let mut host = Host::new();
    configure_unit(&mut host);
    let entry = ".chrono-harness/config.json";
    let target = ".chrono-harness/host.json";
    let next_target = ".chrono-harness/next-host.json";
    let workflow = ".chrono-harness/workflow.json";
    let projects = ".chrono-harness/projects.json";
    let filemap = ".chrono-harness/FILEMAP.json";
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    fs::rename(host.root().join(entry), host.root().join(target)).unwrap();
    write(
        host.root(),
        entry,
        &json!({"schema":"chrono-git-configs/v1","platforms":{platform.as_str():target}}),
    );
    host.edit(filemap, |map| {
        map["files"].as_array_mut().unwrap().push(file(target))
    });
    host.base = host.candidate.clone();
    fs::copy(host.root().join(target), host.root().join(next_target)).unwrap();
    write(
        host.root(),
        entry,
        &json!({"schema":"chrono-git-configs/v1","platforms":{platform:next_target}}),
    );
    host.edit(filemap, |map| {
        map["files"].as_array_mut().unwrap().push(file(next_target))
    });
    host.edit(projects, |docs| {
        docs["owners"]
            .as_array_mut()
            .unwrap()
            .push(json!("new-owner"))
    });
    let (exit, response) = host.run();
    assert_eq!(exit, 0, "{response:#}");
    let emitted = &response["outputs"]["registration_view"];
    let references = emitted["base_from_candidate"].as_array().unwrap();
    assert!(references.contains(&json!(workflow)));
    assert!(!references.contains(&json!(projects)));
    assert!(emitted["base"].get(workflow).is_none());
    assert!(emitted["base"].get(target).is_some());
    assert!(emitted["candidate"].get(target).is_none());
    assert!(emitted["base"].get(next_target).is_none());
    assert!(emitted["candidate"].get(next_target).is_some());
    assert_ne!(emitted["base"][projects], emitted["candidate"][projects]);

    let root = host.root();
    let mut request = request_fixture::sealed(&host, host.context(), false);
    request["judge_id"] = json!("workflow");
    let facts: Value = serde_json::from_slice(
        &fs::read(root.join(".chrono-harness/state/fixture-facts.json")).unwrap(),
    )
    .unwrap();
    let replay_all = |views: &[&Value]| {
        let mut req = request.clone();
        req["prior_results"] = Value::Array(
            views
                .iter()
                .map(|view| {
                    let mut prior = response.clone();
                    prior["outputs"]["registration_view"] = (*view).clone();
                    prior
                })
                .collect(),
        );
        req.as_object_mut().unwrap().remove("request_id");
        req["request_id"] = json!(chrono_judge_registration::wire::digest(&req).unwrap());
        let body = json!({"request":req,"replay":true,"originals":[facts["before"]["originals"],facts["after"]["originals"]]});
        chrono_judge_registration::workflow_views::query(root, body.to_string().as_bytes())
    };
    let replay = |view: &Value| replay_all(&[view]);
    assert_eq!(replay(emitted).unwrap()["replayed"], true);
    assert_eq!(replay_all(&[emitted, emitted]).unwrap()["replayed"], true);
    let mut unbound = emitted.clone();
    unbound["binding"]["registry"] = json!("f".repeat(64));
    unbound["candidate"] = Value::Null;
    assert_eq!(
        replay(&unbound).unwrap()["error"],
        "registration view binding mismatch"
    );
    let mut bad_candidate = emitted.clone();
    bad_candidate["candidate"][projects] = Value::Null;
    bad_candidate["base_from_candidate"] = json!(["missing"]);
    assert_eq!(
        replay(&bad_candidate).unwrap()["error"],
        "registration view selection binding mismatch"
    );
    let mut full = emitted.clone();
    full.as_object_mut().unwrap().remove("base_from_candidate");
    full["base"] = facts["before"]["values"].clone();
    assert_eq!(replay(&full).unwrap()["replayed"], true);
    assert_eq!(
        replay_all(&[emitted, &full]).unwrap()["error"],
        "registration view binding mismatch"
    );
    let mut conversion = full.clone();
    conversion["conversion"] = json!({"input":{"original":full["base"],"original_bytes":{}}});
    assert_eq!(
        replay(&conversion).unwrap()["error"],
        "registration view original endpoint mismatch"
    );
    let mut reference = full.clone();
    reference["schema"] = json!("chrono-registration-view/v3");
    reference.as_object_mut().unwrap().remove("base");
    let retained = [&next_target, &projects, &".chrono-harness/judges.json"];
    reference["candidate"]
        .as_object_mut()
        .unwrap()
        .retain(|path, _| retained.iter().any(|p| **p == path));
    let mut scoped = request_fixture::sealed(&host, host.context(), false);
    scoped["scope"] = json!({"kind":"unit","unit":"one"});
    scoped.as_object_mut().unwrap().remove("request_id");
    scoped["request_id"] = json!(chrono_judge_registration::wire::digest(&scoped).unwrap());
    let (exit, scoped_response) = request_fixture::invoke_request(&host, &scoped);
    assert_eq!(exit, 0, "{scoped_response:#}");
    assert_eq!(scoped_response["outputs"]["registration_view"], reference);
    assert_eq!(replay(&reference).unwrap()["replayed"], true);
    let mut forged = reference.clone();
    forged["candidate"][projects]["owners"] = json!(["wrong-owner"]);
    assert!(replay(&forged).unwrap().get("error").is_some());
    assert_eq!(
        replay(&forged).unwrap()["error"],
        "fixed registration view differs from its original endpoints"
    );
    let mut extra = reference.clone();
    extra["candidate"][workflow] = emitted["candidate"][workflow].clone();
    assert_eq!(
        replay(&extra).unwrap()["error"],
        "fixed registration view differs from its original endpoints"
    );
    let mut omitted = reference.clone();
    omitted["candidate"]
        .as_object_mut()
        .unwrap()
        .remove(projects);
    assert!(replay(&omitted).unwrap().get("error").is_some());
    let mut corrupted = emitted.clone();
    corrupted["base"].as_object_mut().unwrap().remove(projects);
    corrupted["base_from_candidate"]
        .as_array_mut()
        .unwrap()
        .push(json!(projects));
    assert_eq!(
        replay(&corrupted).unwrap()["error"],
        "registration view original endpoint mismatch"
    );
    for (path, error) in [
        (workflow, "conflicting shared registration document"),
        (
            ".chrono-harness/missing.json",
            "missing shared registration document",
        ),
    ] {
        let mut bad = emitted.clone();
        bad["base_from_candidate"]
            .as_array_mut()
            .unwrap()
            .push(json!(path));
        assert_eq!(replay(&bad).unwrap()["error"], error);
    }
}

#[test]
fn inventory_rejects_decoded_values_that_do_not_match_the_original_bytes() {
    let h = Host::new();
    let state = h.root().join(".chrono-harness/state");
    fs::create_dir_all(&state).unwrap();
    fs::write(state.join("mock-inconsistent-registry"), b"").unwrap();
    let (exit, report) = h.run();
    assert_eq!(exit, 2, "{report:#}");
    let findings = report["findings"].as_array().unwrap();
    assert!(
        findings.iter().any(|f| f["message"]
            == "E_SNAPSHOT_IDENTITY: original registry and decoded snapshot differ"),
        "{findings:#?}"
    );
}
#[test]
fn fixed_snapshots_precede_context_and_publication() {
    let h = Host::new();
    let req = request_fixture::sealed(&h, h.context(), false);
    let base = Path::new(req["base"]["root"].as_str().unwrap()).join(support::CONFIG);
    let candidate = h.root().join(support::CONFIG);
    let context = Path::new(req["context"]["path"].as_str().unwrap());
    let originals = [&base, &candidate].map(|p| fs::read(p).unwrap());
    fs::write(&base, b"{}").unwrap();
    fs::write(&candidate, b"{}").unwrap();
    fs::write(context, b"{}").unwrap();
    let reject = |code: &str, message: &str| {
        let (exit, report) = request_fixture::invoke_request(&h, &req);
        assert_eq!(exit, 2, "{report:#}");
        let findings = report["findings"].as_array().unwrap();
        assert_eq!(findings.len(), 1, "{report:#}");
        assert_eq!(findings[0]["code"], code);
        assert_eq!(findings[0]["message"], message);
        assert!(report["outputs"].get("registration_view").is_none());
    };
    reject("E_IDENTITY", "base snapshot differs from fixed Git data");
    fs::write(&base, &originals[0]).unwrap();
    reject(
        "E_CONFIG_MISMATCH",
        &format!(
            "checkout registry differs from candidate: {}",
            support::CONFIG
        ),
    );
    fs::write(&candidate, &originals[1]).unwrap();
    reject("E_CONTEXT_MISMATCH", "context digest mismatch");

    let mut local = h.context();
    local["integration_evidence"] = json!("bad");
    local["observed_at"] = Value::Null;
    local["branch_started_at"] = json!("2026-01-01T00:00:00+01:00");
    for (key, expected) in [
        ("branch_started_at", "context time must be UTC RFC3339"),
        ("observed_at", "expected nonempty string"),
        (
            "integration_evidence",
            "invalid integration evidence digest",
        ),
    ] {
        let (exit, report) = h.run_context(local.clone());
        assert_eq!(exit, 2, "{report:#}");
        assert_eq!(report["findings"][0]["message"], expected, "{report:#}");
        local[key] = h.context()[key].clone();
    }
    let (exit, report) = h.run_context(local);
    assert_eq!(exit, 0, "{report:#}");
    assert!(report["outputs"]["registration_view"].is_object());
}

#[test]
fn context_and_config_identity_mismatch() {
    let h = Host::new();
    let mut c = h.context();
    c["candidate"] = h.base.clone().into();
    let (exit, r) = h.run_context(c.clone());
    assert_eq!(exit, 2);
    assert!(finding(&r, "E_CONTEXT_MISMATCH"), "{r:#}");
    let p = h.root().join(".chrono-harness/config.json");
    let mut bytes = fs::read(&p).unwrap();
    bytes.push(b' ');
    fs::write(&p, bytes).unwrap();
    let (exit, r) = h.run_context(c);
    assert_eq!(exit, 2);
    assert!(finding(&r, "E_CONFIG_MISMATCH"), "{r:#}");
    assert!(!finding(&r, "E_CONTEXT_MISMATCH"), "{r:#}");
    assert!(r["outputs"].get("registration_view").is_none(), "{r:#}");
}

#[cfg(not(verus_keep_ghost))]
fn configure_unit(h: &mut Host) {
    std::os::unix::fs::symlink(
        "chrono-harness",
        h.root().join(".chrono-harness/bin/chrono-judge-routes"),
    )
    .unwrap();
    h.edit(support::FM, |v| {
        v["schema_version"] = json!(2);
        v["execution_plans"] = json!({});
    });
    h.edit(support::CONFIG, |v| {
        v["execution_units"] = json!({
            "units":{"one":{"tests":[],"report_path":".chrono-harness/state/one.json"}},
            "shared_operations":{},"collection_limits":{"manifest_bytes":1024,"report_bytes":1024},
            "report_path":".chrono-harness/state/collected.json"
        })
    });
}

#[test]
fn native_push_targets_require_exact_candidate_registration() {
    use chrono_judge_registration::{registered_push_ref, wire::sha256};
    let workflow = json!({"target_branch":"dev","integration_prefix":"integration-"});
    let config = json!({"canonical_check":{"inputs":{"ci":{"operation":"prepare.check.ci",
        "tool":"chrono-ci","argv":["check-inputs","--config",".chrono-harness/ci/github.json"]}}}});
    let provider = json!({"schema":"chrono-github-units/v2","collection":{
        "schema":"chrono-github-ci/v4","push_branches":["integration-checks","integration-","other"],
        "pull_request_branches":["integration-pr"]}});
    let bytes = serde_json::to_vec(&provider).unwrap();
    let digest = sha256(&bytes);
    let report = json!({"provider_sha256":digest,"detection":{"provider_sha256":digest}});
    let admit = |cfg: &Value, report: &Value, target: &str| {
        registered_push_ref(cfg, &workflow, report, target, |path| {
            assert_eq!(path, ".chrono-harness/ci/github.json");
            Ok(bytes.clone())
        })
        .unwrap()
    };
    let target = "refs/heads/integration-checks";
    assert!(admit(&Value::Null, &Value::Null, "refs/heads/dev"));
    for (workflow, reference, expected) in [
        (json!({"target_branch":"dev"}), "refs/heads/dev", true),
        (Value::Null, "refs/tags/dev", false),
    ] {
        assert_eq!(
            registered_push_ref(&config, &workflow, &report, reference, |_| {
                panic!("unexpected provider read")
            }),
            Ok(expected)
        );
    }
    assert!(admit(&config, &report, target));
    for reference in [
        "refs/tags/integration-checks",
        "refs/heads/integration-",
        "refs/heads/integration-pr",
        "refs/heads/integration-checks-2",
        "refs/heads/other",
    ] {
        assert!(!admit(&config, &report, reference));
    }
    for field in ["/provider_sha256", "/detection/provider_sha256"] {
        let mut wrong = report.clone();
        *wrong.pointer_mut(field).unwrap() = json!("0".repeat(64));
        assert!(!admit(&config, &wrong, target));
    }
    let mut wrong = config.clone();
    let no_read = |cfg: &Value| {
        registered_push_ref(cfg, &workflow, &report, target, |_| {
            panic!("unexpected provider read")
        })
    };
    wrong["canonical_check"]["inputs"]["ci"]["argv"] = json!(["check-inputs", "--config"]);
    assert_eq!(no_read(&wrong).unwrap_err(), "missing CI provider path");
    wrong["canonical_check"]["inputs"]["ci"]["argv"] =
        json!(["check-inputs", "--config", null, "--config"]);
    assert_eq!(no_read(&wrong), Ok(false));
    wrong["canonical_check"]["inputs"]["ci"]["argv"] =
        json!(["check-inputs", "--config", "../bad", "tail", "--config"]);
    assert_eq!(no_read(&wrong), Ok(false));
    wrong = config.clone();
    wrong["canonical_check"]["inputs"]["ci"]["argv"][0] = json!("generate");
    assert!(!admit(&wrong, &report, target));
    assert!(
        registered_push_ref(&config, &workflow, &report, target, |_| Err(
            "missing provider".into()
        ))
        .is_err()
    );
}

#[test]
fn registration_checks_native_push_preparation_for_unit_and_collection() {
    let mut h = Host::new();
    configure_unit(&mut h);
    h.base = h.candidate.clone();
    fs::write(h.root().join("document.txt"), "push").unwrap();
    h.candidate = commit(h.root());
    let inputs = ".chrono-harness/state/push-inputs.json";
    let captured = request_fixture::sealed(&h, h.context(), false);
    write(h.root(), inputs, &captured["observations"]["retained"]);
    let context = json!({"schema_version":2,"run_kind":"push","operation":"validate.delta",
        "base":h.base,"dev_tip":h.base,"candidate":h.candidate,"retained_inputs":inputs});
    let native = request_fixture::sealed(&h, context.clone(), false);
    let report = json!({"schema":"chrono-ci-inputs/v1","event":"push","source":"push-before-after",
        "initial":false,"base":h.base,"candidate":h.candidate,"event_head":h.candidate,
        "full_context":{"semantic_digest":native["context"]["sha256"]},
        "detection":{"schema":"chrono-ci-detection/v2","repository":"example/project","event":"push",
            "source":"push-before-after","initial":false,"base":h.base,"candidate":h.candidate,
            "event_head":h.candidate}});
    let payload = json!({"repository":{"full_name":"example/project"},"ref":"refs/heads/dev",
        "before":h.base,"after":h.candidate,"created":false,"deleted":false,"forced":false});
    let original = |name: &str, value: &Value| {
        let path = format!(".chrono-harness/state/{name}.json");
        write(h.root(), &path, value);
        let bytes = fs::read(h.root().join(&path)).unwrap();
        json!({"path":path,"sha256":chrono_judge_registration::wire::sha256(&bytes)})
    };
    let record = original("push-report", &report);
    let event = original("push-event", &payload);
    let invoke = |mut req: Value| {
        req.as_object_mut().unwrap().remove("request_id");
        req["request_id"] = json!(chrono_judge_registration::wire::digest(&req).unwrap());
        request_fixture::invoke_request(&h, &req)
    };
    for scope in [
        json!({"kind":"unit","unit":"one"}),
        json!({"kind":"collect","manifest":".chrono-harness/state/collection.json"}),
    ] {
        let mut req = native.clone();
        req["scope"] = scope.clone();
        let (exit, result) = invoke(req.clone());
        assert_eq!(exit, 2, "{result:#}");
        assert!(finding(&result, "E_INPUT"), "{result:#}");
        req["observations"]["preparation"]["result"] = json!({
            "schema":"chrono-check-inputs/v1","source":"ci","scope":scope,"initial":false,
            "base":h.base,"candidate":h.candidate,"context":{"semantic_digest":req["context"]["sha256"]},
            "evidence":{"event":"push","source":"push-before-after","report_path":record["path"],
                "report_sha256":record["sha256"],"payload":event}
        });
        let (exit, result) = invoke(req.clone());
        assert_eq!(exit, 0, "{result:#}");
        assert!(
            result["outputs"]["registration_view"].is_object(),
            "{result:#}"
        );
        let reject = |bad: &Value, expected: &str| {
            let (exit, result) = invoke(bad.clone());
            assert_eq!(exit, 2, "{result:#}");
            assert!(
                result["findings"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|f| f["code"] == "E_INPUT" && f["message"] == expected),
                "{expected}: {result:#}"
            );
        };
        let mut bad = req.clone();
        let prep = "/observations/preparation/result";
        bad.pointer_mut(prep).unwrap()["source"] = json!("local");
        bad.pointer_mut(prep).unwrap()["evidence"]["report_sha256"] = json!("0".repeat(64));
        bad.pointer_mut(prep).unwrap()["evidence"]["payload"] = Value::Null;
        reject(&bad, "native push context differs from its CI preparation");
        bad.pointer_mut(prep).unwrap()["source"] = json!("ci");
        reject(&bad, "fixture original digest mismatch");
        bad.pointer_mut(prep).unwrap()["evidence"]["report_sha256"] = record["sha256"].clone();
        reject(&bad, "missing fixture field path");

        let mut wrong_range = report.clone();
        wrong_range["event_head"] = json!(h.base);
        let other = original("wrong-range", &wrong_range);
        let mut no_ref = payload.clone();
        no_ref["ref"] = Value::Null;
        let evidence = &mut bad.pointer_mut(prep).unwrap()["evidence"];
        evidence["report_path"] = other["path"].clone();
        evidence["report_sha256"] = other["sha256"].clone();
        evidence["payload"] = original("missing-ref", &no_ref);
        reject(&bad, "expected nonempty string");
        bad.pointer_mut(prep).unwrap()["evidence"]["payload"] = event.clone();
        reject(&bad, "native push originals differ from the CI preparation");
        no_ref["repository"]["full_name"] = json!("example/other");
        bad.pointer_mut(prep).unwrap()["evidence"]["payload"] = original("other-no-ref", &no_ref);
        reject(&bad, "native push originals differ from the CI preparation");
        for (field, invalid) in [
            ("/source", json!("local")),
            ("/scope", Value::Null),
            ("/context/semantic_digest", json!("0".repeat(64))),
            ("/evidence/report_sha256", json!("0".repeat(64))),
            (
                "/evidence/payload",
                original(
                    "wrong-repo",
                    &json!({
                        "repository":{"full_name":"example/other"},"ref":"refs/heads/dev",
                        "before":h.base,"after":h.candidate,"created":false,"deleted":false
                    }),
                ),
            ),
        ] {
            let mut invalid_req = req.clone();
            *invalid_req["observations"]["preparation"]["result"]
                .pointer_mut(field)
                .unwrap() = invalid;
            let (exit, result) = invoke(invalid_req);
            assert_eq!(exit, 2, "{field}: {result:#}");
            assert!(finding(&result, "E_INPUT"), "{field}: {result:#}");
        }
    }
}

#[test]
fn registration_accepts_v2_publication_and_local_origins() {
    let h = Host::new();
    let mut local = h.context();
    local["schema_version"] = json!(2);
    local["run_kind"] = json!("integration");
    let (exit, report) = h.run_context(local.clone());
    assert_eq!(exit, 0, "{report:#}");
    let mut published = local.clone();
    published["github_branch_publication"] = json!({
        "repository": "contributor/books",
        "target_repository": "publisher/books",
        "source_ref": local["branch_ref"],
        "target_ref": "main",
        "publication_activity": 12,
        "first_remote_commit": h.candidate,
        "published_at": local["branch_started_at"],
        "target_activity": 11,
        "target_commit": h.base,
    });
    let (exit, report) = h.run_context(published.clone());
    assert_eq!(exit, 0, "{report:#}");
    let mut fixed = published.clone();
    fixed["github_branch_publication"]["repository"] = json!("publisher/books");
    fixed["github_branch_publication"]["head_publication"] = json!({
        "activity": 13, "head": "3".repeat(40), "published_at": "2026-01-01T00:59:53Z"
    });
    let (exit, report) = h.run_context(fixed.clone());
    assert_eq!(exit, 0, "{report:#}");
    // Repair one error at a time. Local evidence is checked only after the publication.
    let mut broken = fixed.clone();
    broken["integration_evidence"] = json!("bad");
    let failures = [
        (
            "/head_publication/activity",
            json!(0),
            "head publication activity requires a positive integer",
        ),
        (
            "/head_publication/head",
            json!("bad"),
            "expected full nonzero lowercase commit OID",
        ),
        (
            "/head_publication/published_at",
            json!("2026-01-01T00:59:53+01:00"),
            "context time must be UTC RFC3339",
        ),
        ("/target_ref", Value::Null, "expected nonempty string"),
        (
            "/first_remote_commit",
            json!("bad"),
            "expected full nonzero lowercase commit OID",
        ),
        ("/target_commit", Value::Null, "expected nonempty string"),
        (
            "/publication_activity",
            json!(0),
            "publication publication_activity requires a positive integer",
        ),
        (
            "/target_activity",
            json!(0),
            "publication target_activity requires a positive integer",
        ),
        (
            "/source_ref",
            json!("other"),
            "GitHub publication disagrees with enclosing context",
        ),
    ];
    let reject = |value: &Value, expected: &str| {
        let (exit, report) = h.run_context(value.clone());
        assert_eq!(exit, 2, "{report:#}");
        assert!(
            report["findings"]
                .as_array()
                .unwrap()
                .iter()
                .any(|f| f["code"] == "E_INPUT" && f["message"] == expected),
            "{expected}: {report:#}"
        );
    };
    let key = "github_branch_publication";
    for (path, invalid, _) in &failures {
        *broken[key].pointer_mut(path).unwrap() = invalid.clone();
    }
    broken[key]["extra"] = json!(1);
    broken[key]["head_publication"]["nested"] = json!(1);
    reject(&broken, "unknown field extra");
    broken[key].as_object_mut().unwrap().remove("extra");
    reject(&broken, "unknown field nested");
    broken[key]["head_publication"]
        .as_object_mut()
        .unwrap()
        .remove("nested");
    for (path, _, expected) in failures {
        reject(&broken, expected);
        *broken[key].pointer_mut(path).unwrap() = fixed[key].pointer(path).unwrap().clone();
    }
    reject(&broken, "invalid integration evidence digest");
    for (field, invalid) in [
        ("extra", json!(true)),
        ("activity", json!(0)),
        ("activity", json!("13")),
        ("head", json!("abc")),
        ("head", json!("0".repeat(40))),
        ("published_at", json!("2026-01-01T00:59:53+01:00")),
        ("published_at", json!("invalid")),
    ] {
        let mut bad = fixed.clone();
        bad["github_branch_publication"]["head_publication"][field] = invalid;
        let (exit, report) = h.run_context(bad);
        assert_eq!(exit, 2, "{field}: {report:#}");
        assert!(finding(&report, "E_INPUT"), "{field}: {report:#}");
    }
    for invalid in [Value::Null, json!({"activity":13, "head":"3".repeat(40)})] {
        let mut bad = fixed.clone();
        bad["github_branch_publication"]["head_publication"] = invalid;
        let (exit, report) = h.run_context(bad);
        assert_eq!(exit, 2, "{report:#}");
        assert!(finding(&report, "E_INPUT"), "{report:#}");
    }
    for (field, invalid) in [
        ("extra", json!(true)),
        ("target_activity", json!("11")),
        ("publication_activity", json!(0)),
        ("target_commit", json!("abc")),
        ("first_remote_commit", json!("0".repeat(40))),
        ("published_at", json!("2026-01-01T00:05:00Z")),
        ("source_ref", json!("other")),
        ("repository", json!("")),
    ] {
        let mut bad = published.clone();
        bad["github_branch_publication"][field] = invalid;
        let (exit, report) = h.run_context(bad);
        assert_eq!(exit, 2, "{field}: {report:#}");
        assert!(finding(&report, "E_INPUT"), "{field}: {report:#}");
    }
    let mut missing = published.clone();
    missing["github_branch_publication"]
        .as_object_mut()
        .unwrap()
        .remove("target_ref");
    let mut null = published.clone();
    null["github_branch_publication"] = Value::Null;
    let mut delivery = published.clone();
    delivery["run_kind"] = json!("delivery");
    let mut legacy = h.context();
    legacy["github_branch_publication"] = published["github_branch_publication"].clone();
    for bad in [missing, null, delivery, legacy] {
        let (exit, report) = h.run_context(bad);
        assert_eq!(exit, 2, "{report:#}");
        assert!(finding(&report, "E_INPUT"), "{report:#}");
    }
}

#[test]
fn strict_five_schemas_duplicate_keys_ids_and_unknown_fields() {
    for name in ["config", "judges", "projects", "FILEMAP", "workflow"] {
        let mut h = Host::new();
        h.edit(&format!(".chrono-harness/{name}.json"), |v| {
            v["unknown"] = true.into();
        });
        let (exit, r) = h.run();
        assert_eq!(exit, 2);
        assert!(finding(&r, "E_SCHEMA"), "{name}: {r:#}");
    }
    let mut h = Host::new();
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        let row = v["files"][0].clone();
        v["files"].as_array_mut().unwrap().push(row);
    });
    assert!(finding(&h.run().1, "E_SCHEMA"));
    let mut h = Host::new();
    let p = h.root().join(".chrono-harness/projects.json");
    let raw = fs::read_to_string(&p).unwrap().replacen(
        "\"status\":",
        "\"status\":\"active\",\"status\":",
        1,
    );
    fs::write(p, raw).unwrap();
    h.candidate = commit(h.root());
    let (exit, r) = h.run();
    assert_eq!(exit, 2);
    assert!(r.to_string().contains("duplicate JSON"));
}

#[test]
fn registration_distinguishes_optional_empty_text_from_empty_input_names() {
    use chrono_judge_registration::Registrations;
    let mut values = support::values();
    let config = values.get_mut(support::CONFIG).unwrap();
    config["schema_version"] = json!(3);
    config["facts_git"] = json!({"tool":"sh","input":"git-bytes"});
    config["environment"]["inputs"] = json!([{
        "id":"git-bytes", "location":"declared-git", "presence":"present",
        "sha256":"a".repeat(64)
    }]);
    config["input_closure"] = json!({
        "status": "incomplete", "unresolved": [""],
        "bindings": [{"id":"runtime","consumer":"judge:registration","kind":"toolchain","inputs":[]}]
    });
    assert_eq!(Registrations::load(&values, support::CONFIG).err(), None);
    for (field, value, expected) in [
        ("unresolved", json!(false), "expected array"),
        ("unresolved", json!(["", null]), "expected string array"),
        (
            "inputs",
            json!(["tool:rust", ""]),
            "expected nonempty string array",
        ),
        (
            "inputs",
            json!(["tool:rust", 1]),
            "expected nonempty string array",
        ),
    ] {
        let mut changed = values.clone();
        let closure = &mut changed.get_mut(support::CONFIG).unwrap()["input_closure"];
        if field == "inputs" {
            closure["bindings"][0][field] = value;
        } else {
            closure[field] = value;
        }
        assert_eq!(
            Registrations::load(&changed, support::CONFIG).err(),
            Some(format!("config: {}: {expected}", support::CONFIG))
        );
    }
}

#[test]
fn input_closure_bindings_are_v3_only() {
    for schema_version in [1, 2] {
        let mut h = Host::new();
        h.edit(".chrono-harness/config.json", |v| {
            v["schema_version"] = schema_version.into();
            v["input_closure"]["bindings"] = json!([{
                "id": "legacy-closure",
                "consumer": "judge:registration",
                "kind": "toolchain",
                "inputs": ["tool:python"]
            }]);
        });
        let (exit, r) = h.run();
        assert_eq!(exit, 2, "schema {schema_version}: {r:#}");
        assert!(finding(&r, "E_SCHEMA"), "schema {schema_version}: {r:#}");
    }
}

#[test]
fn changed_references_fail_and_unrelated_historical_ones_are_not_rejudged() {
    let mut h = Host::new();
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        v["files"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|f| f["path"] == "document.txt")
            .unwrap()["edges"] = json!([{"kind":"test-execution","to":"test:missing"}]);
    });
    let (exit, r) = h.run();
    assert_eq!(exit, 1);
    assert!(finding(&r, "E_DANGLING_EDGE"), "{r:#}");
}
#[test]
fn proposed_and_incomplete_never_receive_governance_success() {
    let mut h = Host::new();
    h.edit(".chrono-harness/config.json", |v| {
        v["status"] = "proposed".into();
        v["input_closure"]["status"] = "incomplete".into();
    });
    let (exit, r) = h.run();
    assert_eq!(exit, 2);
    assert!(finding(&r, "E_ACTIVATION"));
    assert!(finding(&r, "E_EVIDENCE_UNRESOLVED"));
}
#[test]
fn real_host_pseudo_script_and_tool_defects_are_concrete() {
    let mut h = Host::new();
    let host = fixture_registries()["projects"].clone();
    h.edit(".chrono-harness/projects.json", |v| {
        v["scripts"] = host["scripts"].clone()
    });
    let (exit, r) = h.run();
    assert_eq!(exit, 2);
    assert!(finding(&r, "E_SCHEMA"), "{r:#}");
    assert!(r.to_string().contains("path") || r.to_string().contains("kind"));
    // Repair only structure in the synthetic fixture, exposing the separate undeclared tool defect.
    fs::write(h.root().join("verify.py"), "fixture").unwrap();
    fs::write(h.root().join("verify-tests.py"), "fixture").unwrap();
    h.edit(".chrono-harness/projects.json",|v|v["scripts"]=json!([{"id":"ci-verify","path":"verify.py","test_script":"verify-tests","actions":host["scripts"][0]["actions"]},{"id":"verify-tests","path":"verify-tests.py","tests_for":"ci-verify","actions":{"execute":{"operation":"test.verify","tool":"chrono-ci","argv":[]}}}]));
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        v["files"]
            .as_array_mut()
            .unwrap()
            .extend([file("verify.py"), file("verify-tests.py")])
    });
    let (exit, r) = h.run();
    assert_eq!(exit, 1, "{r:#}");
    assert!(finding(&r, "E_REFERENCE"));
    assert!(r.to_string().contains("undeclared tool"));
}
#[test]
fn proposed_registries_cannot_pass_full_governance() {
    let mut h = Host::new();
    let mut config: Value =
        serde_json::from_slice(&fs::read(h.root().join(support::CONFIG)).unwrap()).unwrap();
    config["status"] = json!("proposed");
    config["enforcement"] = json!("not-implemented");
    write(h.root(), ".chrono-harness/config.json", &config);
    h.candidate = commit(h.root());
    h.base = h.candidate.clone();
    fs::write(
        h.root().join("document.txt"),
        "current host negative closure",
    )
    .unwrap();
    h.candidate = commit(h.root());
    let (exit, r) = h.run();
    assert_eq!(exit, 2);
    assert!(finding(&r, "E_ACTIVATION"), "{r:#}");
}
#[test]
fn rename_is_delete_add_and_no_delta_still_checks_inputs() {
    let mut h = Host::new();
    fs::rename(h.root().join("document.txt"), h.root().join("renamed.txt")).unwrap();
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        let rows = v["files"].as_array_mut().unwrap();
        rows.retain(|f| f["path"] != "document.txt");
        rows.push(file("renamed.txt"));
    });
    let (exit, r) = h.run();
    assert_eq!(exit, 0, "{r:#}");
    h.base = h.candidate.clone();
    assert_eq!(h.run().0, 0);
    request_fixture::checkout_case(&h, "ignored");
    assert!(finding(&h.run().1, "E_SNAPSHOT_DIRTY"));
}
#[test]
fn checkout_accumulates_dirty_and_hidden_flags_without_publishing() {
    let h = Host::new();
    let checkout = json!({"head":h.candidate,"tracked":["document.txt"],"untracked":[],
        "index_flags":[{"tag":"h","path":"document.txt"},{"tag":"S","path":"second.txt"}]});
    write(
        h.root(),
        ".chrono-harness/state/fixture-checkout.json",
        &checkout,
    );
    let (exit, report) = h.run();
    assert_eq!(exit, 2, "{report:#}");
    let findings = report["findings"].as_array().unwrap();
    assert_eq!(findings[0]["code"], "E_SNAPSHOT_DIRTY", "{report:#}");
    assert_eq!(
        findings[1]["message"],
        "unsupported index flag h: document.txt"
    );
    assert_eq!(
        findings[2]["message"],
        "unsupported index flag S: second.txt"
    );
    assert!(report["outputs"].get("registration_view").is_none());
}

#[test]
fn hidden_index_flags_and_submodules_are_visible_errors() {
    for flag in ["--assume-unchanged", "--skip-worktree"] {
        let h = Host::new();
        git(h.root(), &["update-index", flag, "document.txt"]);
        fs::write(h.root().join("document.txt"), "hidden dirt").unwrap();
        let before = git(h.root(), &["ls-files", "-v"]);
        request_fixture::checkout_case(&h, flag);
        let (exit, r) = h.run();
        assert_eq!(exit, 2);
        assert!(finding(&r, "E_INPUT_UNSUPPORTED"), "{r:#}");
        assert_eq!(git(h.root(), &["ls-files", "-v"]), before);
    }
    let mut h = Host::new();
    git(
        h.root(),
        &[
            "update-index",
            "--add",
            "--cacheinfo",
            &format!("160000,{},module", h.base),
        ],
    );
    git(
        h.root(),
        &[
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "commit",
            "--no-gpg-sign",
            "-qm",
            "submodule fixture",
        ],
    );
    h.candidate = git(h.root(), &["rev-parse", "HEAD"]);
    let (exit, r) = h.run();
    assert_eq!(exit, 2);
    assert!(finding(&r, "E_INPUT_UNSUPPORTED"), "{r:#}");
}
#[test]
fn removed_reference_targets_wake_unchanged_consumers() {
    let mut h = Host::new();
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        v["files"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|f| f["path"] == "document.txt")
            .unwrap()["edges"] = json!([{"kind":"runtime-input","to":"file:.gitignore"}])
    });
    h.base = h.candidate.clone();
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        v["files"]
            .as_array_mut()
            .unwrap()
            .retain(|f| f["path"] != ".gitignore")
    });
    let (exit, r) = h.run();
    assert_eq!(exit, 1);
    assert!(finding(&r, "E_DANGLING_EDGE"), "{r:#}");
}

#[test]
fn base_executable_binding_is_data_only() {
    let mut h = Host::new();
    let original: Value =
        serde_json::from_slice(&fs::read(h.root().join(".chrono-harness/judges.json")).unwrap())
            .unwrap();
    h.edit(".chrono-harness/judges.json", |v| {
        v["judges"][0]["executable"] = ".chrono-harness/bin/nonexistent-old-judge".into();
    });
    h.base = h.candidate.clone();
    h.edit(".chrono-harness/judges.json", |v| *v = original);
    let (exit, r) = h.run();
    assert_eq!(exit, 0, "{r:#}");
    assert_eq!(r["judge_id"], "registration");
}

#[test]
fn unrelated_historical_dangling_record_is_not_rejudged() {
    let mut h = Host::new();
    h.edit(".chrono-harness/FILEMAP.json", |v| {
        let mut f = file("historical-unregistered.txt");
        f["edges"] = json!([{"kind":"runtime-input","to":"file:historical-missing"}]);
        v["files"].as_array_mut().unwrap().push(f);
    });
    h.base = h.candidate.clone();
    fs::write(h.root().join("document.txt"), "new bounded delta").unwrap();
    h.candidate = commit(h.root());
    let (exit, r) = h.run();
    assert_eq!(exit, 0, "{r:#}");
}

#[test]
fn explicit_same_project_group_bindings_and_legacy_scripts_have_one_owner() {
    use chrono_judge_registration::execution::test_bindings;
    let legacy = json!({"projects":[{"id":"t","kind":"test","actions":{"execute":{"operation":"old"},"alpha":{"operation":"a"},"beta":{"operation":"b"}}}],"scripts":[{"id":"s","tests_for":"producer","actions":{"execute":{"operation":"script"}}}]});
    let bindings = test_bindings(&legacy).unwrap();
    assert_eq!(bindings["test:t"][0].operation, "old");
    assert_eq!(bindings["test:s"][0].owner, "script:s");
    let mut grouped = legacy.clone();
    grouped["projects"][0]["test_groups"] = json!({"t":"alpha","opaque/suffix":"beta"});
    let bindings = test_bindings(&grouped).unwrap();
    assert_eq!(bindings["test:t"][0].operation, "a");
    assert_eq!(bindings["test:opaque/suffix"][0].owner, "project:t");
    assert_eq!(bindings["test:opaque/suffix"][0].action, "beta");
    let mut invalid = grouped.clone();
    invalid["projects"][0]["test_groups"] = json!({"a":"absent","t":null});
    assert_eq!(
        test_bindings(&invalid).unwrap_err(),
        "E_TEST_BINDING: action key must be a string"
    );
    invalid["projects"][0]["test_groups"]["t"] = json!("alpha");
    assert_eq!(
        test_bindings(&invalid).unwrap_err(),
        "E_TEST_BINDING: project:t has no action absent"
    );
    assert_eq!(
        grouped["projects"][0]["actions"]["execute"]["operation"],
        "old"
    );
    for mode in 0..7 {
        let mut bad = grouped.clone();
        match mode {
            0 => bad["projects"][0]["test_groups"] = json!({}),
            1 => bad["projects"][0]["test_groups"] = json!({"other":"alpha"}),
            2 => bad["projects"][0]["test_groups"]["t"] = json!("foreign-action"),
            3 => bad["projects"][0]["test_groups"]["opaque/suffix"] = json!("alpha"),
            4 => bad["projects"][0]["kind"] = json!("production"),
            5 => bad["scripts"][0]["test_groups"] = json!({"s":"execute"}),
            _ => bad["projects"][0]["test_groups"]["s"] = json!("execute"),
        }
        assert!(
            test_bindings(&bad).unwrap_err().contains("E_TEST_BINDING"),
            "mode {mode}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scheduling_reports_the_first_invalid_stage_and_output() {
    use chrono_judge_registration::execution::scheduling;
    let mut fm = json!({
        "execution_plans":{"test:t":{"operations":["run"],"timeout_seconds":1,"output_limit_bytes":1}},
        "execution_scheduling":{"max_running":0,"resources":["db"],"priority":["missing"],
            "claims":{"run":{"resources":["db"],"outputs":["out/","other"]}}}
    });
    let empty = json!({"projects":[],"scripts":[]});
    let pr = json!({"projects":[{"id":"t","actions":{"execute":{"operation":"run","tool":"sh","argv":[]}}}],"scripts":[]});
    let missing = Value::Null;
    let reject = |fm: &Value, projects: &Value, artifacts: &Value| {
        scheduling(fm, projects, artifacts).unwrap_err()
    };
    assert!(
        scheduling(&json!({}), &missing, &missing)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        reject(&fm, &empty, &missing),
        "E_SCHEDULING: positive max_running and unique resource names required"
    );
    fm["execution_scheduling"]["max_running"] = json!(1);
    assert_eq!(
        reject(&fm, &empty, &missing),
        "E_SCHEDULING: priority must list distinct registered operation IDs"
    );
    fm["execution_scheduling"]["priority"] = json!(["run"]);
    assert_eq!(
        reject(&fm, &empty, &missing),
        "E_SCHEDULING: unknown or ambiguous operation run"
    );
    assert_eq!(
        reject(&fm, &pr, &missing),
        "E_SCHEDULING: artifact declarations missing"
    );
    for artifacts in [
        json!([]),
        json!([{"path":"out"}]),
        json!([{"path":"out/"},{"path":"out"}]),
        json!([{"path":"out/"},{},{"path":"other"},{"path":"out/."}]),
    ] {
        assert_eq!(
            reject(&fm, &pr, &artifacts),
            "E_SCHEDULING: output must name one registered artifact path: run: out/"
        );
    }
    assert_eq!(
        reject(&fm, &pr, &json!([{"path":"out/"}])),
        "E_SCHEDULING: output must name one registered artifact path: run: other"
    );
    let artifacts = json!([{},{"path":null},{"path":"other"},{"path":"out/"}]);
    assert!(scheduling(&fm, &pr, &artifacts).unwrap().is_some());
    fm["execution_scheduling"]["claims"]["run"]["outputs"] = json!([]);
    assert!(scheduling(&fm, &pr, &missing).unwrap().is_some());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scheduling_distinguishes_invalid_names_from_unregistered_artifacts() {
    use chrono_judge_registration::execution::scheduling;
    let fm = json!({"execution_plans":{}, "execution_scheduling":{
        "max_running":1,"resources":["db"],"claims":{"run":{"resources":[],"outputs":[]}}
    }});
    for (field, names) in [
        ("resources", json!(["db", "db"])),
        ("outputs", json!(["out", "out/"])),
        ("outputs", json!(["ok", "bad\u{0}name"])),
        ("outputs", json!([""])),
    ] {
        let mut bad = fm.clone();
        bad["execution_scheduling"]["claims"]["run"][field] = names;
        assert_eq!(
            scheduling(&bad, &Value::Null, &Value::Null).unwrap_err(),
            "E_SCHEDULING: invalid claims for run"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scheduling_selects_direct_empty_claim_changes_and_global_order_changes() {
    use chrono_judge_registration::execution::scheduling_tests;
    let old = json!({"scheduling":{"max_running":2,"resources":["x","y"],"priority":["a","b"],
        "claims":{"a":{"resources":[],"outputs":[]},"b":{"resources":[],"outputs":[]}}},
        "operations":{"test:old":["a"],"test:both":["a","added"]}});
    let mut new = old.clone();
    new["operations"] = json!({"test:new":["b"],"test:both":["b"]});
    let selected = |left: &Value, right: &Value| {
        scheduling_tests(json!([left, right]).to_string().as_bytes())
            .unwrap()
            .into_iter()
            .collect::<Vec<_>>()
    };
    assert!(selected(&old, &new).is_empty());
    new["scheduling"]["claims"]["added"] = json!({"resources":[],"outputs":[]});
    assert_eq!(selected(&old, &new), ["test:both"]);
    assert_eq!(selected(&new, &old), ["test:both"]);
    let mut moved = old.clone();
    moved["scheduling"]["claims"]
        .as_object_mut()
        .unwrap()
        .remove("a");
    moved["scheduling"]["claims"]["new_only"] = json!({"resources":[],"outputs":[]});
    moved["operations"] = json!({"test:new":["new_only"], "test:unrelated":["b"]});
    for (left, right) in [(&old, &moved), (&moved, &old)] {
        assert_eq!(selected(left, right), ["test:both", "test:new", "test:old"]);
    }
    for (field, order) in [
        ("priority", json!(["b", "a"])),
        ("resources", json!(["y", "x"])),
    ] {
        let mut changed = new.clone();
        changed["scheduling"][field] = order;
        assert_eq!(
            selected(&old, &changed),
            ["test:both", "test:new", "test:old"]
        );
    }
    new["scheduling"] = Value::Null;
    assert_eq!(selected(&new, &old), ["test:both", "test:new", "test:old"]);
}

#[test]
fn scheduling_accepts_valid_production_claims_outside_test_plans() {
    use chrono_judge_registration::execution::scheduling;
    let fm = json!({"execution_plans":{"test:t":{"operations":["run"],"timeout_seconds":30,"output_limit_bytes":4096}},"execution_scheduling":{"max_running":2,"resources":[],"claims":{"run":{"resources":[],"outputs":[]},"build.bootstrap":{"resources":[],"outputs":["out/"]}}}});
    let projects = json!({"projects":[{"id":"t","actions":{"execute":{"operation":"run","tool":"sh","argv":[]},"build":{"operation":"build.bootstrap","tool":"sh","argv":[]}}}],"scripts":[]});
    let artifacts = json!([{"path":"out/"}]);
    let policy = scheduling(&fm, &projects, &artifacts)
        .expect("a valid production output claim must not require a redundant test operation")
        .unwrap();
    assert!(policy.claims.contains_key("build.bootstrap"));
    for invalid in 0..5 {
        let mut bad = fm.clone();
        let mut methods = projects.clone();
        match invalid {
            0 => {
                methods["projects"][0]["actions"]
                    .as_object_mut()
                    .unwrap()
                    .remove("build");
            }
            1 => {
                methods["projects"][0]["actions"]["other"] =
                    methods["projects"][0]["actions"]["build"].clone();
            }
            2 => {
                bad["execution_scheduling"]["claims"]["build.bootstrap"]["outputs"] =
                    json!(["unknown/"]);
            }
            3 => {
                bad["execution_scheduling"]["claims"]["build.bootstrap"]["resources"] =
                    json!(["unknown"]);
            }
            _ => {
                bad["execution_scheduling"]["claims"]
                    .as_object_mut()
                    .unwrap()
                    .remove("run");
            }
        }
        assert!(scheduling(&bad, &methods, &artifacts).is_err());
    }
}

#[test]
fn scheduling_requires_complete_unambiguous_explicit_claims() {
    use chrono_judge_registration::execution::scheduling;
    let fm = json!({"execution_plans":{"test:t":{"operations":["run"],"timeout_seconds":30,"output_limit_bytes":4096}},"execution_scheduling":{"max_running":2,"resources":["db"],"claims":{"run":{"resources":["db"],"outputs":["out/"]}}}});
    let pr = json!({"projects":[{"id":"t","actions":{"execute":{"operation":"run","tool":"sh","argv":[]}}}],"scripts":[]});
    let artifacts = json!([{"path":"out/"}]);
    assert!(scheduling(&fm, &pr, &artifacts).unwrap().is_some());
    let mut priority = fm.clone();
    priority["execution_scheduling"]["priority"] = json!(["run"]);
    assert!(scheduling(&priority, &pr, &artifacts).unwrap().is_some());
    for invalid in [
        json!(["missing"]),
        json!(["run", "run"]),
        json!([""]),
        json!(["\u{0}"]),
        json!(null),
        json!("run"),
    ] {
        priority["execution_scheduling"]["priority"] = invalid.clone();
        assert!(
            scheduling(&priority, &pr, &artifacts).is_err(),
            "accepted invalid priority {invalid}"
        );
    }
    let mut old = fm.clone();
    old.as_object_mut().unwrap().remove("execution_scheduling");
    assert!(scheduling(&old, &pr, &artifacts).unwrap().is_none());
    for mode in 0..9 {
        let mut bad = fm.clone();
        let mut p = pr.clone();
        let mut a = artifacts.clone();
        match mode {
            0 => bad["execution_scheduling"]["max_running"] = json!(0),
            1 => {
                bad["execution_scheduling"]["claims"]
                    .as_object_mut()
                    .unwrap()
                    .remove("run");
            }
            2 => {
                bad["execution_scheduling"]["claims"]["extra"] =
                    json!({"resources":[],"outputs":[]})
            }
            3 => bad["execution_scheduling"]["claims"]["run"]["resources"] = json!(["unknown"]),
            4 => bad["execution_scheduling"]["claims"]["run"]["outputs"] = json!(["unknown/"]),
            5 => {
                let row = p["projects"][0].clone();
                p["projects"].as_array_mut().unwrap().push(row);
            }
            6 => bad["execution_scheduling"]["claims"]["run"] = json!({"resources":[]}),
            7 => bad["execution_scheduling"]["claims"]["run"]["outputs"] = json!(["../out/"]),
            _ => a.as_array_mut().unwrap().push(json!({"path":"out"})),
        }
        assert!(
            scheduling(&bad, &p, &a).is_err(),
            "accepted invalid declaration {mode}"
        );
    }
}

#[test]
fn configuration_edges_select_exact_policy_without_changing_shared_graph() {
    use chrono_judge_registration::select_filemap;
    let shared = json!({"from":"project:p","kind":"test-execution","to":"test:t"});
    let private = json!({"from":"input:private","kind":"runtime-input","to":"project:p"});
    let base = json!({"schema_version":2,"status":"proposed","cost_models":{},
        "files":[file(".chrono-harness/a.json"),file(".chrono-harness/b.json")],
        "project_edges":[shared],"test_costs":[],"execution_plans":{}});
    assert_eq!(select_filemap(&base, None).unwrap(), base);
    let mut scoped = base.clone();
    scoped["configuration_edges"] = json!({"schema":"chrono-filemap-configuration-edges/v1",
        "configurations":[{"config":".chrono-harness/a.json","edges":[private]}]});
    let query = |doc: &Value, config: Option<&str>| {
        let input = json!({"filemap": doc, "effective_config": config});
        chrono_judge_registration::query_configuration_edges(
            serde_json::to_vec(&input).unwrap().as_slice(),
        )
    };
    assert_eq!(
        query(&scoped, Some(".chrono-harness/a.json")).unwrap(),
        json!([private])
    );
    assert_eq!(
        query(&scoped, Some(".chrono-harness/b.json")).unwrap(),
        json!([])
    );
    assert_eq!(query(&base, None).unwrap(), json!([]));
    assert!(query(&scoped, None).is_err());
    let mut repeated = scoped.clone();
    repeated["configuration_edges"]["configurations"][0]["edges"] = json!([private, private]);
    assert_eq!(
        query(&repeated, Some(".chrono-harness/a.json")).unwrap_err(),
        "duplicate active configuration edge"
    );
    let source = scoped.clone();
    let selected = select_filemap(&scoped, Some(".chrono-harness/a.json")).unwrap();
    assert_eq!(selected["project_edges"], json!([shared, private]));
    assert!(selected.get("configuration_edges").is_none());
    assert_eq!(scoped, source, "projection must not mutate retained source");
    let second = json!({"from":"input:second","kind":"runtime-input","to":"project:p"});
    let mut ordered = scoped.clone();
    ordered["configuration_edges"]["configurations"][0]["edges"] = json!([second, private]);
    assert_eq!(
        select_filemap(&ordered, Some(".chrono-harness/a.json")).unwrap()["project_edges"],
        json!([shared, second, private])
    );
    assert_eq!(
        select_filemap(&scoped, Some(".chrono-harness/b.json")).unwrap(),
        base
    );
    assert!(
        select_filemap(&scoped, None)
            .unwrap_err()
            .contains("configuration")
    );
    for table in [
        Value::Null,
        json!({"schema":"unknown","configurations":[]}),
        json!({"schema":"chrono-filemap-configuration-edges/v1","configurations":[]}),
        json!({"schema":"chrono-filemap-configuration-edges/v1","configurations":[{"config":"../a.json","edges":[private]}]}),
        json!({"schema":"chrono-filemap-configuration-edges/v1","configurations":[{"config":".chrono-harness/missing.json","edges":[private]}]}),
        json!({"schema":"chrono-filemap-configuration-edges/v1","configurations":[{"config":".chrono-harness/a.json","edges":[private]},{"config":".chrono-harness/a.json","edges":[private]}]}),
        json!({"schema":"chrono-filemap-configuration-edges/v1","configurations":[{"config":".chrono-harness/a.json","edges":[]}]}),
        json!({"schema":"chrono-filemap-configuration-edges/v1","configurations":[{"config":".chrono-harness/a.json","edges":[private],"fallback":true}]}),
        json!({"schema":"chrono-filemap-configuration-edges/v1","configurations":[{"config":".chrono-harness/a.json","edges":[{"from":"input:private","kind":"guess","to":"project:p"}]}]}),
    ] {
        let mut bad = scoped.clone();
        bad["configuration_edges"] = table.clone();
        assert_eq!(
            query(&bad, None).unwrap_err(),
            query(&bad, Some(".chrono-harness/a.json")).unwrap_err()
        );
        assert!(
            select_filemap(&bad, Some(".chrono-harness/a.json")).is_err(),
            "{table}"
        );
    }
    let mut duplicate = scoped.clone();
    duplicate["configuration_edges"]["configurations"][0]["edges"] = json!([shared]);
    assert!(
        select_filemap(&duplicate, Some(".chrono-harness/a.json"))
            .unwrap_err()
            .contains("duplicate")
    );
    let mut legacy = scoped;
    legacy["schema_version"] = json!(1);
    assert!(select_filemap(&legacy, Some(".chrono-harness/a.json")).is_err());
}

#[test]
fn public_methods_keep_every_owner_and_reject_a_bad_registry_before_writing() {
    use chrono_judge_registration::execution::ExecutionView;
    let sample = |id, tool| {
        json!({"id":id, "actions":{
        "verify":{"operation":"check","tool":tool,"argv":["--fixture","two words"]}}})
    };
    let projects =
        json!({"projects":[sample("one","compiler")],"scripts":[sample("two","checker")]});
    let mut output = Vec::new();
    ExecutionView::Methods
        .write(&serde_json::to_vec(&projects).unwrap(), &mut output)
        .unwrap();
    let methods: Value = serde_json::from_slice(&output).unwrap();
    assert_eq!(
        methods,
        json!({"check":[
            {"owner":"project:one","operation":"check","tool":"compiler","argv":["--fixture","two words"]},
            {"owner":"script:two","operation":"check","tool":"checker","argv":["--fixture","two words"]}
        ]})
    );
    for (input, error) in [
        (
            br#"{"projects":[],"projects":[],"scripts":[]}"#.as_slice(),
            "duplicate",
        ),
        (
            br#"{"projects":[]}"#.as_slice(),
            "projects collection missing",
        ),
        (
            br#"{"projects":[],"scripts":[{"actions":{"x":{"operation":"x"}}}]}"#.as_slice(),
            "owner missing",
        ),
        (
            br#"{"projects":[],"scripts":[{"id":"s","actions":{"x":{"operation":"x"}}}]}"#
                .as_slice(),
            "tool missing",
        ),
    ] {
        output.clear();
        let failure = ExecutionView::Methods
            .write(input, &mut output)
            .unwrap_err();
        assert!(failure.contains(error), "{failure}");
        assert!(output.is_empty());
    }
}

#[test]
fn public_test_owners_preserve_grouped_tests_and_reject_ambiguous_bindings() {
    use chrono_judge_registration::execution::ExecutionView;
    let project = json!({"id":"suite","kind":"test","test_groups":{"suite":"default","extra":"extra"},
        "actions":{"default":{"operation":"suite.check"},"extra":{"operation":"suite.extra"}}});
    let mut input = json!({"projects":[project],"scripts":[]});
    let mut output = Vec::new();
    ExecutionView::TestOwners
        .write(&serde_json::to_vec(&input).unwrap(), &mut output)
        .unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&output).unwrap(),
        json!({"project:suite":["test:extra","test:suite"]})
    );
    output.clear();
    ExecutionView::TestBindings
        .write(&serde_json::to_vec(&input).unwrap(), &mut output)
        .unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&output).unwrap(),
        json!({
            "test:suite":[{"owner":"project:suite","action":"default","operation":"suite.check"}],
            "test:extra":[{"owner":"project:suite","action":"extra","operation":"suite.extra"}]
        })
    );
    input["projects"][0]["test_groups"]["extra"] = json!("default");
    output.clear();
    let error = ExecutionView::TestOwners
        .write(&serde_json::to_vec(&input).unwrap(), &mut output)
        .unwrap_err();
    assert!(error.contains("repeated action binding"), "{error}");
    assert!(output.is_empty());
}

#[test]
fn scoped_test_bindings_validate_v2_before_returning_the_map() {
    use chrono_judge_registration::execution::ExecutionView;
    let input = &support::values()[support::PROJECTS];
    let mut v2 = input.clone();
    v2["schema_version"] = json!(2);
    for key in ["projects", "scripts"] {
        for row in v2[key].as_array_mut().unwrap() {
            row["language"] = json!("rust");
        }
    }
    let query = |view: ExecutionView, doc: &Value| {
        let mut output = Vec::new();
        let result = view.write(&serde_json::to_vec(doc).unwrap(), &mut output);
        (result, output)
    };
    let expected = query(ExecutionView::TestBindings, &v2);
    assert!(expected.0.is_ok());
    assert_eq!(query(ExecutionView::ScopedTestBindings, &v2), expected);
    v2["extra"] = json!(true);
    let error = chrono_judge_registration::validate_projects(&v2).unwrap_err();
    assert_eq!(
        query(ExecutionView::ScopedTestBindings, &v2),
        (Err(error), Vec::new())
    );
    let legacy = json!({"schema_version":1,"projects":[],"scripts":[],"extra":true});
    assert_eq!(
        query(ExecutionView::ScopedTestBindings, &legacy),
        (Ok(()), b"{}".to_vec())
    );
}

#[test]
fn scoped_execution_checks_the_declarations_behind_the_returned_bindings() {
    use chrono_judge_registration::execution::scoped_execution;
    let mut input = json!({
        "projects":{"schema_version":1,"projects":[],"scripts":[{"id":"suite","actions":{
            "execute":{"operation":"verify","tool":"test","argv":[]}}}]},
        "filemap":{"schema_version":2,"execution_plans":{"test:suite":{
            "operations":["verify"],"timeout_seconds":1,"output_limit_bytes":20}},
            "execution_scheduling":{"max_running":1,"resources":[],"claims":{
                "verify":{"resources":[],"outputs":["reports/"]}}},"reference_syntax":[]},
        "artifacts":[{"path":"reports/"}]
    });
    let check = |doc: &Value| scoped_execution(serde_json::to_vec(doc).unwrap().as_slice());
    assert_eq!(
        check(&input).unwrap()["test:suite"][0]["operation"],
        "verify"
    );
    let mut unscheduled = input.clone();
    let map = &mut unscheduled["filemap"];
    map.as_object_mut().unwrap().remove("execution_scheduling");
    map["execution_plans"]["test:suite"]["timeout_seconds"] = json!(0);
    map["reference_syntax"] = json!({});
    assert!(
        check(&unscheduled)
            .unwrap_err()
            .contains("E_EXECUTION_PLAN")
    );
    unscheduled["filemap"]["execution_plans"]["test:suite"]["timeout_seconds"] = json!(1);
    assert!(check(&unscheduled).unwrap_err().contains("invalid type"));
    unscheduled["filemap"]
        .as_object_mut()
        .unwrap()
        .remove("reference_syntax");
    assert_eq!(check(&unscheduled).unwrap(), check(&input).unwrap());
    for (pointer, value, reason) in [
        (
            "/filemap/execution_plans/test:suite/timeout_seconds",
            json!(0),
            "E_EXECUTION_PLAN",
        ),
        (
            "/filemap/execution_scheduling/claims",
            json!({}),
            "E_SCHEDULING",
        ),
        ("/artifacts", json!([]), "E_SCHEDULING"),
        ("/filemap/reference_syntax", json!({}), "invalid type"),
        (
            "/projects/schema_version",
            json!(7),
            "unsupported registry version",
        ),
    ] {
        let mut invalid = input.clone();
        *invalid.pointer_mut(pointer).unwrap() = value;
        let error = check(&invalid).unwrap_err();
        assert!(error.contains(reason), "{pointer}: {error}");
    }
    input["filemap"]
        .as_object_mut()
        .unwrap()
        .remove("execution_scheduling");
    input["filemap"]["execution_plans"]["test:suite"]["operations"] = json!([]);
    assert!(check(&input).unwrap_err().contains("E_EXECUTION_PLAN"));
    input["filemap"] = json!({"schema_version":1});
    assert_eq!(
        check(&input).unwrap()["test:suite"][0]["owner"],
        "script:suite"
    );
}

#[test]
fn cost_filemap_views_keep_all_node_ids_and_only_the_ordered_cost_fields() {
    let mut host = paired_host("projects");
    host.edit(support::FM, |map| {
        map["test_costs"] = json!([{"test":"work-test", "cost":"unmeasured"}]);
    });
    let mut request = request_fixture::sealed(&host, host.context(), false);
    let mut read = |judge: &str| {
        request["judge_id"] = json!(judge);
        request.as_object_mut().unwrap().remove("request_id");
        request["request_id"] = json!(wire::digest(&request).unwrap());
        let (exit, reply) = request_fixture::query(&host, &request, &["filemap-views"]);
        assert_eq!(exit, 0);
        assert_eq!(reply["request_id"], request["request_id"]);
        assert!(reply.get("error").is_none(), "{}", reply["error"]);
        reply
    };
    let full = read("filemap");
    let costs = read("cost");
    assert_ne!(
        full["base"]["filemap"]["test_costs"],
        full["candidate"]["filemap"]["test_costs"]
    );
    assert!(
        costs["candidate"]["nodes"]
            .as_array()
            .unwrap()
            .contains(&json!("project:work"))
    );
    assert!(costs["git_facts"].is_object());
    assert_eq!(costs["git_facts"], request["observations"]["git_facts"]);
    assert_eq!(costs["git_facts"], full["git_facts"]);
    for side in ["base", "candidate"] {
        let doc = &full[side]["filemap"];
        assert!(doc.get("schema_version").is_some());
        let files: Vec<_> = doc["files"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| json!({"path":row["path"], "owner":row["owner"], "cost":row["cost"]}))
            .collect();
        assert!(!files.is_empty());
        assert_eq!(
            costs[side],
            json!({
                "path":full[side]["path"], "nodes":full[side]["nodes"],
                "filemap":{"files":files, "cost_models":doc["cost_models"], "test_costs":doc["test_costs"]}
            })
        );
    }
    assert!(costs.to_string().len() < full.to_string().len());
}

#[test]
fn filemap_projection_preserves_declared_cost_data_and_test_group_identities() {
    let mut values = support::values();
    let project = &mut values.get_mut(support::PROJECTS).unwrap()["projects"][1];
    project["actions"]["second"] =
        json!({"operation":"execute.second","tool":"sh","argv":["-c","exit 0"]});
    project["test_groups"] = json!({"t":"execute","opaque-group":"second"});
    let registrations = support::load(&values);
    let view = registrations.filemap_view();
    assert_eq!(view["path"], support::FM);
    assert_eq!(view["filemap"], registrations.filemap().clone());
    let nodes = view["nodes"].as_array().unwrap();
    assert!(nodes.contains(&json!("project:p")));
    assert!(nodes.contains(&json!("test:opaque-group")));
}

#[test]
fn freeze_requires_a_unique_registered_target_and_explicit_thaw_details() {
    use chrono_judge_registration::Registrations;
    use chrono_registration_fixture::{CONFIG, FM, values};
    let mut docs = values();
    let mut load = |rows: Value| {
        docs.get_mut(FM).unwrap()["contract_freeze"] = rows;
        Registrations::load(&docs, CONFIG).map(|_| ())
    };
    let file = json!({"path":"src.bin"});
    load(json!([file])).unwrap();
    for invalid in [
        json!(null),
        json!([file, file]),
        json!([{"path":FM}]),
        json!([{"path":"missing"}]),
        json!([{"path":"src.bin","requirement":""}]),
        json!([{"path":"src.bin","thaw":null}]),
        json!([{"path":"src.bin","thaw":{"reason":" ","impact":"users"}}]),
        json!([{"path":"src.bin","thaw":{"reason":"bug"}}]),
        json!([{"path":"src.bin","ignore":true}]),
    ] {
        assert!(load(invalid.clone()).is_err(), "{invalid}");
    }
}

#[test]
fn freeze_covers_removal_retargeting_thaw_and_refreeze() {
    use chrono_judge_registration::freeze::check;
    let none = json!({});
    let frozen = json!({"contract_freeze":[{"path":"api"}]});
    let thaw = json!({"contract_freeze":[{"path":"api","thaw":{"reason":"v2","impact":"client"}}]});
    let moved = json!({"contract_freeze":[{"path":"api-v2"}]});
    let tree = json!({"api":{"kind":"blob","mode":"100644","oid":"a".repeat(40)}});
    let mut changed = tree.clone();
    changed["api"]["oid"] = json!("b".repeat(40));
    let run = |old: &Value, new: &Value, after: &Value| {
        check(old, new, "old", "new", |op| {
            assert_eq!(op["op"], "tree-entries");
            match op["endpoint"].as_str().unwrap() {
                "base" => Ok(tree.clone()),
                "candidate" => Ok(after.clone()),
                _ => panic!("{op}"),
            }
        })
    };
    check(&none, &none, "old", "new", |_| panic!("no frozen inputs")).unwrap();
    run(&none, &frozen, &tree).unwrap();
    run(&frozen, &frozen, &tree).unwrap();
    for new in [&none, &moved] {
        assert!(run(&frozen, new, &tree).unwrap_err().contains("removed"));
    }
    for new in [&frozen, &thaw] {
        assert!(run(&frozen, new, &changed).unwrap_err().contains("content"));
        assert!(
            run(&frozen, new, &json!({}))
                .unwrap_err()
                .contains("missing")
        );
    }
    assert!(run(&none, &thaw, &tree).is_err());
    run(&frozen, &thaw, &tree).unwrap();
    run(&thaw, &none, &changed).unwrap();
    run(&thaw, &frozen, &changed).unwrap();
    let mut both = changed.clone();
    both["api"]["mode"] = json!("100755");
    assert!(run(&frozen, &thaw, &both).unwrap_err().contains("mode"));
    check(&thaw, &thaw, "old", "new", |_| panic!("already thawed")).unwrap();
    for mode in ["120000", "100755"] {
        let mut replaced = tree.clone();
        replaced["api"]["mode"] = json!(mode);
        assert!(run(&frozen, &frozen, &replaced).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn freeze_reads_only_needed_endpoints_once_and_stops_at_the_first_failure() {
    use chrono_judge_registration::freeze::check;
    let policy = json!({"contract_freeze":[
        {"path":"spec.json","requirement":"a"},
        {"path":"spec.json","requirement":"b"}
    ]});
    let catalog = json!({"schema":2,"repository":"org/product","requirements":[
        {"id":"a","behavior":"first","acceptance":["one"],"requires":[]},
        {"id":"b","behavior":"second","acceptance":["two"],"requires":[]}
    ]});
    let tree =
        |endpoint| json!({"op":"tree-entries","endpoint":endpoint,"retain_output_modes":false});
    let blob = |commit| json!({"op":"blob-bytes","commit":commit,"path":"spec.json"});
    let both = vec![tree("candidate"), tree("base"), blob("new"), blob("old")];
    let run = |old: &Value, changed: bool, fail_at: Option<usize>| {
        let mut reads = Vec::new();
        let result = check(old, &policy, "old", "new", |op| {
            reads.push(op.clone());
            if fail_at == Some(reads.len()) {
                return Err("unavailable".into());
            }
            match op["op"].as_str().unwrap() {
                "tree-entries" => {
                    let oid = if changed && op["endpoint"] == "base" {
                        "a"
                    } else {
                        "b"
                    };
                    Ok(json!({"spec.json":{"kind":"blob","mode":"100644","oid":oid.repeat(40)}}))
                }
                "blob-bytes" => Ok(json!(serde_json::to_vec(&catalog).unwrap())),
                _ => panic!("{op}"),
            }
        });
        (result, reads)
    };
    assert_eq!(
        run(&Value::Null, false, None),
        (Ok(()), vec![tree("candidate"), blob("new")])
    );
    assert_eq!(run(&policy, false, None), (Ok(()), both[..3].to_vec()));
    assert_eq!(run(&policy, true, None), (Ok(()), both.clone()));
    for n in 1..=both.len() {
        let (result, reads) = run(&policy, true, Some(n));
        assert_eq!(reads, both[..n]);
        assert_eq!(result.unwrap_err(), "spec.json a: unavailable");
    }
    let removed = check(&policy, &Value::Null, "old", "new", |_| {
        panic!("removed target")
    });
    assert!(removed.unwrap_err().contains("frozen declaration removed"));

    let thaw = json!({"contract_freeze":[{"path":"api","thaw":{"reason":"v2","impact":"client"}}]});
    check(&thaw, &thaw, "old", "new", |_| panic!("unchanged thaw")).unwrap();
    let mut changed = thaw.clone();
    changed["contract_freeze"][0]["thaw"]["reason"] = json!("v3");
    assert_eq!(
        check(&thaw, &changed, "old", "new", |_| panic!("changed thaw")).unwrap_err(),
        "api None: thaw needs a frozen baseline"
    );
    let invalid = json!({"contract_freeze":[
        {"path":"api"},
        {"path":"api","requirement":" ","thaw":null}
    ]});
    assert_eq!(
        check(&invalid, &policy, "old", "new", |_| panic!(
            "invalid declaration"
        ))
        .unwrap_err(),
        "contract_freeze/1: expected nonblank text"
    );

    // Even a cache hit for the tree must validate the next target's own entry.
    let pair = json!({"contract_freeze":[{"path":"a"},{"path":"b"}]});
    let mut reads = Vec::new();
    let missing = check(&pair, &pair, "old", "new", |op| {
        reads.push(op);
        Ok(json!({"a":{"kind":"blob","mode":"100644","oid":"a".repeat(40)}}))
    });
    assert_eq!(missing.unwrap_err(), "b : b: missing regular file");
    assert_eq!(reads, both[..2]);
}

#[test]
fn freeze_compares_the_selected_spec_contract_by_identity() {
    use chrono_judge_registration::freeze::check;
    let policy = json!({"contract_freeze":[{"path":"spec/catalog.json","requirement":"p/read"}]});
    let original = json!({"schema":2,"repository":"org/p","requirements":[
        {"id":"p/read","behavior":"read","acceptance":["returns data"],"requires":[]},
        {"id":"p/write","behavior":"write","acceptance":["stores data"],"requires":[]}
    ]});
    let run = |catalog: &Value| {
        check(&policy, &policy, "old", "new", |op| {
            match op["op"].as_str().unwrap() {
                "tree-entries" => {
                    let oid = if op["endpoint"] == "base" { "a" } else { "b" };
                    Ok(
                        json!({"spec/catalog.json":{"mode":"100644","kind":"blob","oid":oid.repeat(40)}}),
                    )
                }
                "blob-bytes" => {
                    assert_eq!(op["path"], "spec/catalog.json");
                    let doc = match op["commit"].as_str().unwrap() {
                        "old" => &original,
                        "new" => catalog,
                        _ => panic!("{op}"),
                    };
                    Ok(json!(serde_json::to_vec(doc).unwrap()))
                }
                _ => panic!("{op}"),
            }
        })
    };
    let mut next = original.clone();
    next["requirements"][0]["evidence"] = json!(["link"]);
    next["requirements"][1]["behavior"] = json!("new write");
    next["requirements"].as_array_mut().unwrap().reverse();
    run(&next).unwrap();
    let mut renamed = next.clone();
    renamed["repository"] = json!("org/other");
    renamed["requirements"][1]["behavior"] = json!("drift");
    assert!(run(&renamed).unwrap_err().contains("repository changed"));
    let mut bad_schema = next.clone();
    bad_schema["schema"] = json!(1);
    assert_eq!(
        run(&bad_schema).unwrap_err(),
        "spec/catalog.json p/read: expected a schema 2 SPEC catalog"
    );
    let mut blank = next.clone();
    blank["requirements"][1]["acceptance"] = json!([]);
    assert!(run(&blank).unwrap_err().contains("empty acceptance"));
    for (field, value) in [
        ("behavior", json!("drift")),
        ("acceptance", json!(["weaker"])),
        ("requires", json!(["p/write"])),
    ] {
        let mut drift = next.clone();
        drift["requirements"][1][field] = value;
        let message = run(&drift).unwrap_err();
        assert!(
            message.contains("p/read") && message.contains(field),
            "{message}"
        );
    }
    let mut two_errors = next.clone();
    two_errors["requirements"][1]["acceptance"] = json!(["ok", " "]);
    two_errors["requirements"][1]["requires"] = json!(null);
    assert_eq!(
        run(&two_errors).unwrap_err(),
        "spec/catalog.json p/read: expected nonblank text"
    );
    two_errors["requirements"][1]["acceptance"] = json!(["ok"]);
    two_errors["requirements"][1]["requires"] = json!(["valid", " "]);
    assert_eq!(
        run(&two_errors).unwrap_err(),
        "spec/catalog.json p/read: expected nonblank text"
    );
    two_errors["requirements"][0]["id"] = json!("p/read");
    assert_eq!(
        run(&two_errors).unwrap_err(),
        "spec/catalog.json p/read: duplicate requirement"
    );
    next["requirements"][0]["id"] = json!("p/read");
    assert!(run(&next).unwrap_err().contains("duplicate"));
    next["requirements"] = json!([]);
    assert!(run(&next).unwrap_err().contains("missing"));
    assert!(
        check(
            &policy,
            &policy,
            "old",
            "new",
            |_| Err("unavailable".into())
        )
        .unwrap_err()
        .contains("unavailable")
    );
}

#[test]
fn split_filemap_preserves_rows_and_reports_their_original_pointers() {
    use chrono_registration_fixture::{FM, values};
    let base = values();
    let mut candidate = base.clone();
    let row = candidate.get_mut(FM).unwrap()["files"]
        .as_array_mut()
        .unwrap()
        .pop()
        .unwrap();
    let path = row["path"].as_str().unwrap().to_owned();
    let fragment = ".chrono-harness/filemap.project.json";
    candidate.insert(fragment.into(), json!({"files":[row]}));
    let full = support::load(&candidate);
    let read = |candidate: &support::Values| {
        chrono_judge_registration::filemap_view(
            json!({"path":FM,"documents":candidate})
                .to_string()
                .as_bytes(),
        )
    };
    let view = read(&candidate).unwrap();
    assert_eq!(full.filemap(), support::load(&base).filemap());
    let mut absent = json!({"path":FM, "documents":candidate, "projects_path":"missing-projects.json", "config_path":"missing-config.json"});
    let project_error =
        chrono_judge_registration::filemap_view(absent.to_string().as_bytes()).unwrap_err();
    assert_eq!(project_error, "missing FILEMAP missing-projects.json");
    absent["documents"]["missing-projects.json"] = json!({});
    let config_error =
        chrono_judge_registration::filemap_view(absent.to_string().as_bytes()).unwrap_err();
    assert_eq!(config_error, "missing FILEMAP missing-config.json");
    assert_eq!(view["filemap"], base[FM]);
    assert_eq!(
        view["file_origins"][&path],
        json!({"path":fragment,"pointer":"/files/0"})
    );

    let other = ".chrono-harness/filemap.template.json";
    candidate.insert(other.into(), candidate[fragment].clone());
    let error = read(&candidate).unwrap_err();
    for detail in [&path, fragment, other, "/files/0"] {
        assert!(error.contains(detail), "{error}");
    }
}

#[test]
fn downstream_project_edges_preserve_the_publisher_and_reject_conflicting_origins() {
    use chrono_registration_fixture::{FM, values};
    let fragment = ".chrono-harness/filemap.rotor.json";
    let edge = json!({"from":"script:arc-rotor-card","kind":"test-execution","to":"test:arc-rotor-readout"});
    let other =
        json!({"from":"script:other-card","kind":"test-execution","to":"test:arc-rotor-readout"});
    let mut docs = values();
    let original = docs[FM]["project_edges"].as_array().unwrap().clone();
    let read = |docs: &support::Values| {
        chrono_judge_registration::filemap_view(
            json!({"path": FM, "documents": docs})
                .to_string()
                .as_bytes(),
        )
    };
    assert_eq!(
        read(&docs).unwrap()["filemap"]["project_edges"],
        json!(original)
    );
    docs.insert(
        fragment.into(),
        json!({"files":[],"project_edges":[edge,other]}),
    );
    let mut expected = original.clone();
    expected.extend([edge.clone(), other]);
    assert_eq!(
        read(&docs).unwrap()["filemap"]["project_edges"],
        json!(expected)
    );

    let mut repeated = docs.clone();
    repeated.get_mut(FM).unwrap()["project_edges"]
        .as_array_mut()
        .unwrap()
        .push(edge.clone());
    let error = read(&repeated).unwrap_err();
    for origin in [
        format!("{FM}#/project_edges/{}", original.len()),
        format!("{fragment}#/project_edges/0"),
    ] {
        assert!(error.contains(&origin), "{error}");
    }
    let another = ".chrono-harness/filemap.second.json";
    docs.insert(another.into(), json!({"files":[],"project_edges":[edge]}));
    let error = read(&docs).unwrap_err();
    for source in [fragment, another] {
        assert!(
            error.contains(&format!("{source}#/project_edges/0")),
            "{error}"
        );
    }

    docs.remove(another);
    docs.get_mut(fragment).unwrap()["project_edges"][0]["kind"] = json!("unregistered-kind");
    let error = read(&docs).unwrap_err();
    assert!(
        error.contains(fragment) && error.contains("kind"),
        "{error}"
    );
}

#[test]
fn downstream_verification_uses_the_fixed_filemap_and_project_roots() {
    use chrono_registration_fixture::{FM, PROJECTS, values};
    let mut docs = values();
    let fragment = ".chrono-harness/filemap.project.json";
    let program = "books/quantum-geometry/replay/chair44-hull-equality-replay.py";
    let proof = "books/quantum-geometry/replay/chair44.rs";
    let plan = json!({"operations":["verify.chair44","test.chair44"],"timeout_seconds":300,"output_limit_bytes":4096});
    let action = json!({"operation":"verify.chair44","tool":"verus","argv":[proof]});
    let scripts = json!([
        {"id":"chair44","language":"python","path":program,"test_script":"chair44-tests","actions":{"verify":action}},
        {"id":"chair44-tests","language":"python","path":"tests/chair44.py","tests_for":"chair44","actions":{"execute":{"operation":"test.chair44","tool":"python","argv":["tests/chair44.py"]}}}
    ]);
    // The fixed Books endpoint supplies v2 projects and FILEMAP, like this fixture.
    docs.get_mut(PROJECTS).unwrap()["schema_version"] = json!(2);
    for key in ["projects", "scripts"] {
        for row in docs.get_mut(PROJECTS).unwrap()[key].as_array_mut().unwrap() {
            row["language"] = json!("rust");
        }
    }
    docs.get_mut(FM).unwrap()["schema_version"] = json!(2);
    docs.get_mut(FM).unwrap()["execution_plans"] = json!({"test:t":{"operations":["publisher.test"],"timeout_seconds":60,"output_limit_bytes":1024}});
    let base = docs.clone();
    let mut row = docs[FM]["files"][0].clone();
    row["path"] = json!(program);
    row["verification"] =
        json!({"role":"program","roots":[{"operation":"verify.chair44","path":proof}]});
    docs.insert(fragment.into(),json!({"files":[row],"execution_plans":{"test:chair44-tests":plan},"test_costs":[{"test":"chair44-tests","cost":"unknown"}],"owners":["chair44","chair44-tests"],"scripts":scripts}));
    let read = |docs: &support::Values| {
        chrono_judge_registration::filemap_view(
            json!({"path":FM,"projects_path":PROJECTS,"documents":docs})
                .to_string()
                .as_bytes(),
        )
    };
    let old = read(&base).unwrap();
    let current = read(&docs).unwrap();
    assert_eq!(old["projects"], base[PROJECTS]);
    assert_eq!(old["filemap"], base[FM]);
    assert_eq!(
        current["filemap"]["execution_plans"]["test:t"],
        old["filemap"]["execution_plans"]["test:t"]
    );
    assert_eq!(
        current["filemap"]["execution_plans"]["test:chair44-tests"],
        plan
    );
    assert_eq!(
        current["filemap"]["files"]
            .as_array()
            .unwrap()
            .last()
            .unwrap()["verification"]["roots"][0]["path"],
        proof
    );
    let host = Host::new();
    let mut request = request_fixture::sealed(&host, host.context(), false);
    for (documents, expected) in [(&base, &old), (&docs, &current)] {
        request["registries"]["digest"] =
            json!(chrono_judge_registration::facts::registry_digest(documents, documents).unwrap());
        request.as_object_mut().unwrap().remove("request_id");
        request["request_id"] = json!(wire::digest(&request).unwrap());
        let originals: std::collections::BTreeMap<_, _> = documents
            .iter()
            .map(|(path, value)| (path, value.to_string()))
            .collect();
        let input =
            json!({"request":request, "originals":[originals,originals], "validate_inputs":false});
        let reply =
            chrono_judge_registration::project_views::views(input.to_string().as_bytes()).unwrap();
        assert!(reply["error"].is_null(), "{reply}");
        assert_eq!(reply["projects"], expected["projects"]);
        assert_eq!(reply["view"]["candidate"][PROJECTS], documents[PROJECTS]);
    }
    let full = support::load(&docs);
    assert_eq!(full.projects(), &current["projects"]);
    assert_eq!(full.filemap(), &current["filemap"]);
    let methods = chrono_judge_registration::execution::methods(full.projects()).unwrap();
    assert_eq!(methods["verify.chair44"][0].argv, [proof]);
    assert_eq!(
        full.test_bindings()["test:chair44-tests"][0].operation,
        "test.chair44"
    );
    let mut repeated = docs.clone();
    let original = base[PROJECTS]["owners"][0].clone();
    repeated.get_mut(PROJECTS).unwrap()["owners"] = json!([original, original]);
    let projected = read(&repeated).unwrap();
    assert_eq!(
        projected["projects"]["owners"],
        json!([original, original, "chair44", "chair44-tests"])
    );
    repeated.get_mut(fragment).unwrap()["owners"] = json!(["fresh", original, original]);
    let error = read(&repeated).unwrap_err();
    assert!(error.contains(&format!("{PROJECTS}#/owners/0")), "{error}");
    assert!(error.contains(&format!("{fragment}#/owners/1")), "{error}");
    assert!(!error.contains(&format!("{fragment}#/owners/2")), "{error}");
    repeated.get_mut(fragment).unwrap()["owners"] = Value::Null;
    let error = read(&repeated).unwrap_err();
    assert!(
        error.contains(&format!("{fragment}#/owners must be an array")),
        "{error}"
    );
    for (key, value, conflict) in [
        ("execution_plans", json!({"test:t":plan}), FM),
        ("test_costs", json!([base[FM]["test_costs"][0]]), FM),
        ("owners", json!([base[PROJECTS]["owners"][0]]), PROJECTS),
        ("projects", json!([base[PROJECTS]["projects"][0]]), PROJECTS),
    ] {
        let mut bad = docs.clone();
        bad.get_mut(fragment).unwrap()[key] = value;
        let error = read(&bad).unwrap_err();
        assert!(
            error.contains(conflict) && error.contains(fragment) && error.contains(key),
            "{error}"
        );
    }
    let mut bad = docs.clone();
    bad.get_mut(fragment).unwrap()["scripts"][1]["actions"]["execute"]["operation"] =
        json!("verify.chair44");
    let error = read(&bad).unwrap_err();
    assert!(
        error.contains("/scripts/0/actions/verify") && error.contains("/scripts/1/actions/execute"),
        "{error}"
    );
    bad.get_mut(fragment).unwrap()["scripts"][1]["test_groups"] = json!({});
    assert_eq!(read(&bad).unwrap_err(), error);
}

#[test]
fn downstream_test_assignment_uses_only_its_own_plan_and_existing_profile_units() {
    let fragment = ".chrono-harness/filemap.project.json";
    let profile = ".chrono-harness/profile.json";
    let plan =
        json!({"operations":["verify.chair44"],"timeout_seconds":300,"output_limit_bytes":4096});
    let mut query = json!({"path":support::FM, "config_path":profile,"documents":{
        (support::FM):{"files":[],"execution_plans":{}},
        (profile):{"execution_units":{"units":{"book":{"tests":["test:tbook"]},"publication":{"tests":[]}}}},
        (fragment):{"files":[],"execution_plans":{"test:chair44":plan},"unit_tests":{"book":["test:chair44"]}}
    }});
    let read = |q: &Value| chrono_judge_registration::filemap_view(q.to_string().as_bytes());
    assert_eq!(
        read(&query).unwrap()["config"]["execution_units"]["units"]["book"]["tests"],
        json!(["test:tbook", "test:chair44"])
    );
    for (units, expected) in [
        (
            json!({"unknown":null}),
            vec!["unknown execution unit", "unknown"],
        ),
        (
            json!({"book":["test:chair44",null,"test:missing"]}),
            vec!["/unit_tests/book/1", "test must be a string"],
        ),
        (
            json!({"unknown":["test:chair44"]}),
            vec!["unknown execution unit", "unknown"],
        ),
        (
            json!({"book":["test:tbook"]}),
            vec!["missing execution plan", "test:tbook"],
        ),
        (
            json!({"book":["test:chair44"],"publication":["test:chair44"]}),
            vec!["/unit_tests/publication/0", "/unit_tests/book/0"],
        ),
    ] {
        let mut bad = query.clone();
        bad["documents"][fragment]["unit_tests"] = units;
        let err = read(&bad).unwrap_err();
        assert!(
            expected.iter().all(|token| err.contains(token)) && err.contains(fragment),
            "{err}"
        );
    }
    query["documents"][profile]["execution_units"]["units"]["publication"]["tests"] =
        json!(["test:chair44"]);
    let err = read(&query).unwrap_err();
    assert!(
        err.contains(profile)
            && err.contains("/execution_units/units/publication/tests/0")
            && err.contains(fragment),
        "{err}"
    );
}

#[test]
fn standalone_units_come_from_the_fixed_check_profile() {
    let fragment = ".chrono-harness/filemap.book.json";
    let profile = ".chrono-harness/ci/check.json";
    let mut query = json!({"path":support::FM, "config_path":profile, "documents":{
        (support::FM):{"files":[],"execution_plans":{}},
        (profile):{"schema":"chrono-ci-check/v3","policy":{"units":{"book":{"tests":["test:tbook"]}}}},
        (fragment):{"files":[],"execution_plans":{"test:rotor":{"operations":["verify.rotor"]}},
                    "unit_tests":{"book":["test:rotor"]}}
    }});
    let read = |q: &Value| chrono_judge_registration::filemap_view(q.to_string().as_bytes());
    let effective = read(&query).unwrap();
    assert_eq!(
        effective["config"]["policy"]["units"]["book"]["tests"],
        json!(["test:tbook", "test:rotor"])
    );
    assert!(effective["config"].get("execution_units").is_none());
    query["documents"][profile]["policy"]["units"]["book"]["tests"] = json!(["test:rotor"]);
    let error = read(&query).unwrap_err();
    assert!(
        error.contains(&format!("{profile}#/policy/units/book/tests/0")),
        "{error}"
    );
    assert!(
        error.contains(&format!("{fragment}#/unit_tests/book/0")),
        "{error}"
    );
    query["documents"][profile]["schema"] = json!("unknown");
    assert!(
        read(&query)
            .unwrap_err()
            .contains("unknown execution unit book")
    );
}

#[test]
fn host_validation_resolves_standalone_units_from_its_own_canonical_profile() {
    use chrono_judge_registration::Registrations;
    let mut docs = support::values();
    let profile = ".chrono-harness/ci/check.json";
    let fragment = ".chrono-harness/filemap.book.json";
    let config = docs.get_mut(support::CONFIG).unwrap();
    config["schema_version"] = json!(4);
    config["facts_git"] = json!({"tool":"sh"});
    config["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    config["canonical_check"]["profile"] = json!(profile);
    config["canonical_check"]["inputs"] = json!({
        "local":{"operation":"prepare.check.local","tool":"sh","argv":["local"]},
        "ci":{"operation":"prepare.check.ci","tool":"sh","argv":["ci"]}
    });
    // This plan is deliberately absent, so the selected source is observable
    // before unrelated project scheduling can run.
    docs.insert(
        fragment.into(),
        json!({"files":[], "unit_tests":{"book":["test:rotor"]}}),
    );
    let error = Registrations::load(&docs, support::CONFIG).err().unwrap();
    assert!(
        error.contains(profile) && error.contains(fragment),
        "{error}"
    );
    docs.insert(
        profile.into(),
        json!({"schema":"chrono-ci-check/v3","policy":{"units":{"book":{"tests":[]}}}}),
    );
    let error = Registrations::load(&docs, support::CONFIG).err().unwrap();
    assert!(
        error.contains("missing execution plan test:rotor"),
        "{error}"
    );
}

#[test]
fn filemap_reads_edits_in_an_ordinary_directory() {
    let dir = TempDir::new().unwrap();
    let root = "FILEMAP.json";
    let member = "filemap.project.json";
    fs::write(dir.path().join(root), br#"{"files":[]}"#).unwrap();
    fs::write(
        dir.path().join("filemap.template.json"),
        br#"{"files":[{"path":"guide.md"}]}"#,
    )
    .unwrap();
    fs::create_dir(dir.path().join("nested")).unwrap();
    for ignored in [
        "notes.json",
        "Filemap.wrong.json",
        "filemap.wrong.json.bak",
        "nested/filemap.hidden.json",
    ] {
        fs::write(dir.path().join(ignored), b"ignored").unwrap();
    }
    let read = || chrono_judge_registration::read_filemap(dir.path(), root).unwrap();
    for name in ["en.html", "zh.html"] {
        fs::write(
            dir.path().join(member),
            json!({"files":[{"path":name}]}).to_string(),
        )
        .unwrap();
        assert_eq!(read(), json!({"files":[{"path":name},{"path":"guide.md"}]}));
    }
    fs::remove_file(dir.path().join(member)).unwrap();
    assert_eq!(read(), json!({"files":[{"path":"guide.md"}]}));
    fs::remove_file(dir.path().join("filemap.template.json")).unwrap();
    assert_eq!(read(), json!({"files":[]}));
    for name in ["filemap..json", "filemap.Δ.json"] {
        let fragment = dir.path().join(name);
        fs::write(&fragment, br#"{"files":[{"path":"appendix.md"}]}"#).unwrap();
        assert_eq!(read(), json!({"files":[{"path":"appendix.md"}]}));
        fs::remove_file(fragment).unwrap();
    }
}

#[test]
fn filemap_prefix_and_suffix_cannot_share_the_same_dot() {
    let query = json!({"path":"FILEMAP.json","documents":{
        "FILEMAP.json":{"files":[]},
        "filemap.json":{"files":[{"path":"ignored.md"}]},
        "filemap..json":{"files":[{"path":"selected.md"}]}
    }});
    let view = chrono_judge_registration::filemap_view(query.to_string().as_bytes()).unwrap();
    assert_eq!(view["filemap"]["files"], json!([{"path":"selected.md"}]));
}

#[test]
fn filemap_siblings_require_a_files_array() {
    for document in [
        json!(null),
        json!({}),
        json!({"files":null}),
        json!({"files":[{}]}),
        json!({"files":[],"cost_models":{}}),
    ] {
        let query = json!({"path":"FILEMAP.json","documents":{"FILEMAP.json":{"files":[]},"filemap.site.json":document}});
        assert!(
            chrono_judge_registration::filemap_view(query.to_string().as_bytes())
                .unwrap_err()
                .contains("filemap.site.json")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
fn filemap_cli(operation: &str, input: &Value) -> std::process::Output {
    use std::process::Stdio;

    let root = TempDir::new().unwrap();
    let mut child = registration_cli(root.path())
        .arg(operation)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    serde_json::to_writer(child.stdin.take().unwrap(), input).unwrap();
    child.wait_with_output().unwrap()
}

#[cfg(not(verus_keep_ghost))]
fn tree_filemap_query(version: u64) -> Value {
    let mut filemap = support::values().remove(support::FM).unwrap();
    filemap["schema_version"] = json!(version);
    filemap["files"] = json!([support::file("doc.txt", json!([]))]);
    if version == 2 {
        filemap["execution_plans"] = json!({});
    }
    json!({
        "path": support::FM,
        "documents": {support::FM: filemap},
        "tree": {support::FM: "100644", "doc.txt": "100644"}
    })
}

#[cfg(not(verus_keep_ghost))]
fn binding_query() -> Value {
    let mut q = tree_filemap_query(2);
    q["repository"] = json!("chrono-harness/chrono-harness-site");
    q["commit"] = json!("a".repeat(40));
    q["bindings_path"] = json!("links.json");
    q["tree"]["links.json"] = json!("100644");
    let row = |kind, requirement| {
        json!({
            "path":"doc.txt", "owner":q["documents"][support::FM]["files"][0]["owner"],
            "kind":kind, "requirement":requirement, "criterion":"b".repeat(40)
        })
    };
    q["documents"]["links.json"] = json!([
        row("document", "site/read"),
        row("document", "site/write"),
        row("source", "site/read"),
        row("test", "site/read"),
        row("proof", "site/read"),
        row("host", "site/read")
    ]);
    q
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn graph_preflight_precedes_bindings_and_scoped_rows_keep_their_positions() {
    let run = |q: &Value| chrono_judge_registration::criterion_bindings(q.to_string().as_bytes());
    let mut q = binding_query();
    q["tree"]["../invalid"] = json!("100644");
    q["tree"].as_object_mut().unwrap().remove("links.json");
    q["tree"][".chrono-harness/filemap.unlisted.json"] = json!("100644");
    q["documents"]["links.json"] = json!({});
    assert!(run(&q).unwrap_err().starts_with("tree: "));
    q["tree"].as_object_mut().unwrap().remove("../invalid");
    assert_eq!(
        run(&q).unwrap_err(),
        "links.json: missing regular registry document in tree"
    );
    q["tree"]["links.json"] = json!("100755");
    assert_eq!(
        run(&q).unwrap_err(),
        ".chrono-harness/filemap.unlisted.json: missing FILEMAP fragment"
    );
    q["tree"]
        .as_object_mut()
        .unwrap()
        .remove(".chrono-harness/filemap.unlisted.json");
    assert_eq!(run(&q).unwrap_err(), "links.json: expected binding array");

    let mut q = scoped_query('c');
    q["documents"]["links.json"][2]["owner"] = json!("bad:owner");
    q["documents"]["links.json"][4]["owner"] = json!("bad:owner");
    let out = run(&q).unwrap();
    let gaps = out["coverage"]["gaps"][q["criteria"][0].as_str().unwrap()]
        .as_array()
        .unwrap();
    assert_eq!(gaps.len(), 2);
    assert!(
        gaps[0]
            .as_str()
            .unwrap()
            .starts_with("links.json#/2: owner")
    );
    assert!(
        gaps[1]
            .as_str()
            .unwrap()
            .starts_with("links.json#/4: owner")
    );
    let sources: Vec<_> = out["edges"]
        .as_array()
        .unwrap()
        .iter()
        .map(|edge| edge["source"].as_str().unwrap())
        .collect();
    assert_eq!(
        sources,
        [
            "links.json#/0",
            "links.json#/1",
            "links.json#/3",
            "links.json#/5"
        ]
    );
    q.as_object_mut().unwrap().remove("criteria");
    assert_eq!(run(&q).unwrap_err(), gaps[0]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn trace_contract_belongs_only_to_a_declared_source_edge() {
    let query = |index: usize, trace: serde_json::Value| {
        let mut q = binding_query();
        q["documents"]["links.json"][index]["trace"] = trace;
        chrono_judge_registration::criterion_bindings(q.to_string().as_bytes())
    };
    let value = query(2, json!("report-bytes/v1")).unwrap();
    assert_eq!(value["edges"][2]["trace"], "report-bytes/v1");
    assert!(value["edges"][3].get("trace").is_none());
    for index in [0, 1, 3, 4, 5] {
        assert!(query(index, json!("report-bytes/v1")).is_err());
    }
    for value in [json!(""), json!(" "), json!(null), json!(2)] {
        assert!(query(2, value).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn declared_bindings_share_nodes_without_adding_execution_edges() {
    let q = binding_query();
    let output = chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap();
    assert_eq!(output["schema"], "chrono-concepts/v1");
    assert_eq!(output["commit"], q["commit"]);
    assert_eq!(output["repository"], q["repository"]);
    let nodes = output["nodes"].as_array().unwrap();
    assert_eq!(nodes.len(), 5);
    for node in nodes {
        assert_eq!(node["source"], format!("{}#/files/0", support::FM));
        assert_eq!(node["key"], "doc.txt");
    }
    let edges = output["edges"].as_array().unwrap();
    assert_eq!(edges.len(), 6);
    assert_eq!(edges[0]["from"], edges[1]["from"]);
    for (i, relation) in [
        "references",
        "references",
        "implements",
        "checks",
        "checks",
        "consumes",
    ]
    .iter()
    .enumerate()
    {
        let requirement = if i == 1 { "write" } else { "read" };
        assert_eq!(edges[i]["relation"], *relation);
        assert_eq!(edges[i]["source"], format!("links.json#/{i}"));
        assert_eq!(
            edges[i]["to"],
            format!(
                "site/{requirement}@{}:criterion:{}",
                "a".repeat(40),
                "b".repeat(40)
            )
        );
    }
}

#[cfg(not(verus_keep_ghost))]
fn rule_query() -> Value {
    let mut q = binding_query();
    for path in ["CLAUDE.md", ".chrono-harness/rules.json"] {
        q["tree"][path] = json!("100644");
        q["documents"][support::FM]["files"]
            .as_array_mut()
            .unwrap()
            .push(support::file(path, json!([])));
    }
    q["rules_trace"] = json!({
        "source":{"url":"https://raw.githubusercontent.com/chrono-harness/chrono-harness-instructions/published-rules/rules.en.json",
                  "locale":"en","sha256":"a".repeat(64)},
        "selection":{"path":".chrono-harness/rules.json","sha256":"b".repeat(64)},
        "guide":{"path":"CLAUDE.md","sha256":"c".repeat(64),"state":"current"},
        "rules":[{"id":"example.selected","selected":true,"sha256":"d".repeat(64)}]
    });
    q["documents"]["links.json"]
        .as_array_mut()
        .unwrap()
        .push(json!({
            "requirement":"site/read","criterion":"b".repeat(40),"kind":"rule",
            "rule":"example.selected","sha256":"d".repeat(64),
            "repository":"chrono-harness/chrono-harness-instructions"
        }));
    q
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rule_bindings_distinguish_shared_use_from_ambiguous_identity() {
    let mut q = rule_query();
    let rows = q["documents"]["links.json"].as_array_mut().unwrap();
    let mut another = rows[6].clone();
    another["requirement"] = json!("site/write");
    let mut consumer = rows[5].clone();
    consumer["requirement"] = json!("site/write");
    rows.extend([another, consumer]);
    let out = chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap();
    let rules: Vec<_> = out["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["kind"] == "rule")
        .collect();
    assert_eq!(rules.len(), 1);
    let rule = rules[0];
    assert_eq!(rule["key"], "example.selected");
    assert_eq!(rule["use"], "unknown");
    assert_eq!(rule["catalog"], q["rules_trace"]["source"]);
    assert_eq!(rule["selection"], q["rules_trace"]["selection"]);
    assert_eq!(rule["guide"], q["rules_trace"]["guide"]);
    for (index, source) in [(6, 2), (7, 8)] {
        let edge = &out["edges"][index];
        assert_eq!(edge["from"], out["edges"][source]["to"]);
        assert_eq!(
            edge["to"],
            format!(
                "site@{}:rule:registration:{}:example.selected",
                "a".repeat(40),
                "d".repeat(64)
            )
        );
        assert_eq!(edge["source"], format!("links.json#/{index}"));
        assert_eq!(edge["relation"], "consumes");
    }
    assert_eq!(out["edges"][0]["relation"], "references");
    q["rules_trace"]["source"]["url"] = json!("embedded:rules.en.json");
    let offline = chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap();
    assert_eq!(offline["edges"], out["edges"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rule_bindings_reject_wrong_authority_stale_and_incomplete_evidence() {
    let reject = |q: &Value, reason: &str| {
        let err =
            chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap_err();
        for part in ["links.json#/6", "example.selected", reason] {
            assert!(err.contains(part), "{err}");
        }
    };
    for (pointer, value, reason) in [
        (
            "/documents/links.json/6/repository",
            json!("other/instructions"),
            "repository",
        ),
        (
            "/rules_trace/source/url",
            json!("https://example.org/rules.en.json"),
            "source",
        ),
        ("/rules_trace/source/locale", json!("zh-CN"), "source"),
        (
            "/rules_trace/source/url",
            json!("embedded:rules.json"),
            "source",
        ),
        ("/rules_trace/guide/sha256", Value::Null, "guide"),
        ("/rules_trace/guide/state", json!("stale"), "guide"),
        ("/rules_trace/selection/path", json!("missing"), "selection"),
        (
            "/rules_trace/rules/0/sha256",
            json!("e".repeat(64)),
            "sha256",
        ),
        ("/rules_trace/rules/0/selected", json!(false), "selected"),
        ("/rules_trace/rules", json!([]), "missing"),
        ("/rules_trace", Value::Null, "rules_trace"),
    ] {
        let mut q = rule_query();
        *q.pointer_mut(pointer).unwrap() = value;
        reject(&q, reason);
    }
    let mut q = rule_query();
    let rules = q["rules_trace"]["rules"].as_array_mut().unwrap();
    rules.push(rules[0].clone());
    reject(&q, "ambiguous");
    let mut q = rule_query();
    let rows = q["documents"]["links.json"].as_array_mut().unwrap();
    for row in &mut rows[2..6] {
        row["requirement"] = json!("site/other");
    }
    reject(&q, "missing file");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rule_trace_rejects_the_first_bad_document_before_duplicates() {
    let valid = rule_query();
    let mut q = valid.clone();
    let trace = &mut q["rules_trace"];
    trace["source"]["url"] = json!("embedded:wrong");
    trace["selection"]["path"] = Value::Null;
    trace["guide"]["sha256"] = Value::Null;
    trace["guide"]["state"] = json!("stale");
    trace["rules"][0]["selected"] = json!(false);
    let duplicate = trace["rules"][0].clone();
    trace["rules"].as_array_mut().unwrap().push(duplicate);
    let reject = |q: &Value, expected: &str| {
        let error =
            chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap_err();
        assert!(error.ends_with(expected), "{error}");
    };
    for (path, error) in [
        ("/source/url", "wrong rule source or missing catalog digest"),
        (
            "/selection/path",
            "invalid selection registration or digest",
        ),
        ("/guide/sha256", "invalid guide registration or digest"),
        ("/guide/state", "guide is not current"),
    ] {
        reject(&q, error);
        *q["rules_trace"].pointer_mut(path).unwrap() =
            valid["rules_trace"].pointer(path).unwrap().clone();
    }
    reject(&q, "ambiguous rule identity");
    q["rules_trace"]["rules"].as_array_mut().unwrap().pop();
    reject(&q, "rule not selected");
}

#[cfg(not(verus_keep_ghost))]
fn scoped_query(version: char) -> Value {
    let mut q = binding_query();
    let rev = version.to_string().repeat(40);
    let write = support::file("out.txt", json!([]));
    q["tree"]["out.txt"] = json!("100644");
    q["documents"]["links.json"][1]["kind"] = json!("source");
    q["documents"]["links.json"][1]["path"] = json!("out.txt");
    q["documents"]["links.json"][1]["owner"] = write["owner"].clone();
    q["documents"][support::FM]["files"]
        .as_array_mut()
        .unwrap()
        .push(write);
    q["commit"] = json!(rev);
    q["criteria"] =
        json!(["read", "write"].map(|k| format!("site/{k}@{rev}:criterion:{}", "b".repeat(40))));
    q
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binding_scope_rejects_duplicate_and_invalid_endpoints_before_loading_files() {
    let run = |q: &Value| chrono_judge_registration::criterion_bindings(q.to_string().as_bytes());
    let mut q = scoped_query('c');
    let first = q["criteria"][0].as_str().unwrap().to_owned();
    q["criteria"][1] = json!(first);
    q["tree"] = json!({});
    assert_eq!(
        run(&q).unwrap_err(),
        format!("criteria: duplicate endpoint {first}")
    );
    let foreign = first.replacen("site/", "foreign/", 1);
    q["criteria"][0] = json!(foreign);
    assert_eq!(
        run(&q).unwrap_err(),
        format!("criteria: invalid endpoint {foreign}")
    );

    let mut plain = scoped_query('c');
    plain.as_object_mut().unwrap().remove("criteria");
    assert!(run(&plain).unwrap().get("coverage").is_none());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binding_errors_keep_the_first_cause_and_isolate_scoped_gaps() {
    let run = |q: &Value| chrono_judge_registration::criterion_bindings(q.to_string().as_bytes());
    let mut q = scoped_query('c');
    q["documents"]["links.json"][1]["owner"] = json!("bad:owner");
    q["tree"].as_object_mut().unwrap().remove("out.txt");
    let output = run(&q).unwrap();
    let gaps = output["coverage"]["gaps"].as_object().unwrap();
    assert_eq!(gaps.len(), 1);
    let reasons = &gaps[q["criteria"][1].as_str().unwrap()];
    assert_eq!(
        reasons[0],
        format!(
            "links.json#/1: {}#/files/1 missing regular file out.txt",
            support::FM
        )
    );
    assert_eq!(
        reasons[1],
        "links.json: missing file binding beyond documentation"
    );
    q.as_object_mut().unwrap().remove("criteria");
    assert_eq!(run(&q).unwrap_err(), reasons[0]);
    q["tree"]["out.txt"] = json!("100755");
    assert!(run(&q).unwrap_err().contains("owner bad:owner disagrees"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binding_admission_and_base_replay_preserve_first_errors() {
    let mut q = scoped_query('c');
    let run = |q: &Value| chrono_judge_registration::criterion_bindings(q.to_string().as_bytes());
    q.as_object_mut().unwrap().remove("criteria");
    let row = &mut q["documents"]["links.json"][1];
    row["requirement"] = json!("other/write");
    row["criterion"] = json!("bad");
    row["kind"] = json!("unknown");
    assert_eq!(
        run(&q).unwrap_err(),
        "links.json#/1: invalid local requirement other/write"
    );
    q["documents"]["links.json"][1]["requirement"] = json!("site/write");
    assert_eq!(
        run(&q).unwrap_err(),
        "links.json#/1: invalid criterion label bad"
    );
    q["documents"]["links.json"][1]["criterion"] = json!("b".repeat(40));
    assert_eq!(
        run(&q).unwrap_err(),
        "links.json#/1: unsupported kind unknown"
    );

    let mut q = scoped_query('c');
    q["base"] = scoped_query('a');
    q["base"]["repository"] = json!("chrono-harness/chrono-harness-other");
    q["base"]["criteria"] = Value::Null;
    q["base"]["tree"] = json!({});
    q["successors"] = json!([{"from":"undeclared","to":[],"reason":"retired"}]);
    assert_eq!(
        run(&q).unwrap_err(),
        "expected a single base for the same repository"
    );
    q["base"]["repository"] = q["repository"].clone();
    assert_eq!(run(&q).unwrap_err(), "expected fixed criteria");
    q["base"] = scoped_query('a');
    assert_eq!(
        run(&q).unwrap_err(),
        "invalid or duplicate disposition for undeclared"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn successor_rejects_invalid_dispositions_before_target_lookup() {
    let mut q = scoped_query('c');
    q["base"] = scoped_query('a');
    let from = q["base"]["criteria"][1].clone();
    q["criteria"].as_array_mut().unwrap().pop();
    q["documents"]["links.json"]
        .as_array_mut()
        .unwrap()
        .remove(1);
    let reject = |q: &Value| {
        chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap_err()
    };
    q["successors"] = json!([{"from":from,"to":["unknown","unknown"],"reason":"split"}]);
    let invalid = format!(
        "invalid or duplicate disposition for {}",
        from.as_str().unwrap()
    );
    assert_eq!(reject(&q), invalid);
    q["successors"][0]["to"] = json!(["unknown"]);
    q["successors"][0]["reason"] = json!("  ");
    assert_eq!(reject(&q), invalid);
    q["successors"][0]["reason"] = json!("transfer");
    assert_eq!(
        reject(&q),
        format!("unknown successor unknown for {}", from.as_str().unwrap())
    );
    q["successors"][0]["to"] = json!([q["criteria"][0], "second", "third"]);
    assert_eq!(
        reject(&q),
        format!("unknown successor second for {}", from.as_str().unwrap())
    );
    q["successors"][0]["to"] = json!([q["criteria"][0]]);
    q["tree"].as_object_mut().unwrap().remove("doc.txt");
    let out = chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap();
    assert_eq!(
        out["coverage"]["gaps"][from.as_str().unwrap()],
        json!([format!(
            "successor {} has unresolved bindings",
            q["criteria"][0].as_str().unwrap()
        )])
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binding_delta_isolates_omissions_and_preserves_independent_paths() {
    let mut q = scoped_query('c');
    q["base"] = scoped_query('a');
    let run = |q: &Value| {
        chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap()
    };
    let initial = run(&q);
    assert_eq!(initial["coverage"]["gaps"], json!({}));
    q["documents"]["links.json"]
        .as_array_mut()
        .unwrap()
        .remove(0);
    let docs = run(&q);
    assert_eq!(docs["coverage"]["changed"], json!([]));
    let missing = format!("site/other@{}:criterion:{}", "c".repeat(40), "e".repeat(40));
    q["criteria"].as_array_mut().unwrap().push(json!(missing));
    q["tree"].as_object_mut().unwrap().remove("out.txt");
    let delta = run(&q);
    let gaps = delta["coverage"]["gaps"].as_object().unwrap();
    assert_eq!(gaps.len(), 2);
    assert!(gaps[&missing].to_string().contains("missing"));
    assert!(
        gaps[q["criteria"][1].as_str().unwrap()]
            .to_string()
            .contains("out.txt")
    );
    assert_eq!(delta["edges"].as_array().unwrap().len(), 4);
    assert_eq!(delta["coverage"]["added"], json!([missing]));
    q["criteria"][0] = q["base"]["criteria"][0].clone();
    let err = chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap_err();
    assert!(err.contains("criteria") && err.contains("version"), "{err}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binding_delta_accepts_renamed_sources_but_exposes_missing_test_role() {
    let mut q = scoped_query('c');
    q["base"] = scoped_query('a');
    q["tree"].as_object_mut().unwrap().remove("out.txt");
    q["tree"]["renamed.txt"] = json!("100644");
    q["documents"][support::FM]["files"][1]["path"] = json!("renamed.txt");
    q["documents"]["links.json"][1]["path"] = json!("renamed.txt");
    let run = |q: &Value| {
        chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap()
    };
    let comparison = run(&q);
    assert_eq!(comparison["coverage"]["gaps"], json!({}));
    assert_eq!(comparison["coverage"]["changed"], json!([q["criteria"][1]]));
    q["documents"]["links.json"]
        .as_array_mut()
        .unwrap()
        .remove(3);
    let incomplete = run(&q);
    let gaps = incomplete["coverage"]["gaps"].as_object().unwrap();
    assert_eq!(gaps.len(), 1);
    assert!(
        gaps[q["criteria"][0].as_str().unwrap()]
            .to_string()
            .contains("lost test")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn binding_delta_requires_explicit_split_merge_and_rename_destinations() {
    let mut q = scoped_query('c');
    q["base"] = scoped_query('a');
    let old = q["base"]["criteria"][0].clone();
    let ids = ["left", "right"].map(|name| {
        format!(
            "site/{name}@{}:criterion:{}",
            "c".repeat(40),
            "b".repeat(40)
        )
    });
    q["criteria"][0] = json!(ids[0]);
    q["criteria"].as_array_mut().unwrap().push(json!(ids[1]));
    let rows = q["documents"]["links.json"].as_array_mut().unwrap();
    for row in rows.iter_mut().filter(|r| r["requirement"] == "site/read") {
        row["requirement"] = json!("site/left");
    }
    let mut right = rows[2].clone();
    right["requirement"] = json!("site/right");
    rows.push(right);
    let run = |q: &Value| {
        chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap()
    };
    let observed = run(&q);
    assert_eq!(observed["coverage"]["removed"], json!([old]));
    assert!(!observed["coverage"]["gaps"][old.as_str().unwrap()].is_null());
    q["successors"] = json!([{"from":old,"to":ids,"reason":"split the old obligation"}]);
    let migrated = run(&q);
    assert_eq!(migrated["coverage"]["gaps"], json!({}));
    let mut partial = q.clone();
    partial["documents"]["links.json"]
        .as_array_mut()
        .unwrap()
        .pop();
    let partial = run(&partial);
    assert_eq!(
        partial["coverage"]["gaps"][old.as_str().unwrap()],
        json!([format!("successor {} has unresolved bindings", ids[1])])
    );
    let mut rollback = q["base"].clone();
    let mut prior = q.clone();
    prior.as_object_mut().unwrap().remove("base");
    prior.as_object_mut().unwrap().remove("successors");
    rollback["base"] = prior;
    rollback["successors"] = json!(
        ids.iter()
            .map(|id| json!({"from":id,"to":[old],"reason":"restore prior version"}))
            .collect::<Vec<_>>()
    );
    assert_eq!(run(&rollback)["coverage"]["gaps"], json!({}));
    q["successors"][0]["to"][0] = old;
    assert!(chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn invalid_bindings_report_registration_locations() {
    let check = |q: Value, expected: &[&str]| {
        let error =
            chrono_judge_registration::criterion_bindings(q.to_string().as_bytes()).unwrap_err();
        for part in expected {
            assert!(error.contains(part), "{error}");
        }
    };
    for (field, value) in [
        ("owner", "foreign"),
        ("path", "absent"),
        ("requirement", "other/read"),
        ("criterion", "latest"),
        ("kind", "compile"),
    ] {
        let mut q = binding_query();
        q["documents"]["links.json"][0][field] = json!(value);
        check(q, &["links.json#/0", value]);
    }
    for mode in [None, Some("120000"), Some("160000")] {
        let mut q = binding_query();
        q["tree"].as_object_mut().unwrap().remove("doc.txt");
        if let Some(mode) = mode {
            q["tree"]["doc.txt"] = json!(mode);
        }
        check(q, &["links.json#/0", "doc.txt", "#/files/0"]);
    }
    let mut q = binding_query();
    q["documents"]["links.json"][1] = q["documents"]["links.json"][0].clone();
    check(q, &["links.json#/0", "links.json#/1"]);
    let mut q = binding_query();
    let rows = q["documents"][support::FM]["files"].as_array_mut().unwrap();
    rows.push(rows[0].clone());
    check(q, &["#/files/0", "#/files/1"]);
}

#[cfg(not(verus_keep_ghost))]
fn reservation(selector: Value) -> Value {
    json!({
        "selector": selector, "owner": "p", "surface": "product", "cost": "unknown",
        "edges": [{"kind":"compile", "to":"project:p"}]
    })
}

#[cfg(not(verus_keep_ghost))]
fn filemap_cli_view(output: std::process::Output) -> Value {
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[cfg(not(verus_keep_ghost))]
fn assert_tree_filemap_rejected(query: &Value) {
    let output = filemap_cli("filemap-tree-view-v1", query);
    assert_eq!(
        output.status.code(),
        Some(2),
        "input: {query}\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stdout.is_empty(), "input: {query}");
    assert!(!output.stderr.is_empty(), "input: {query}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn impact_cli_opt_in_preserves_the_projected_json_bytes() {
    use std::io::{Read, Write};
    use std::process::Stdio;
    let root = TempDir::new().unwrap();
    let docs = support::values()
        .into_iter()
        .map(|(k, v)| (k, v.to_string()))
        .collect::<std::collections::BTreeMap<_, _>>();
    let query = json!({"operation":{"mode":"endpoints","base":"1".repeat(40),
        "candidate":"2".repeat(40),"config":support::CONFIG}, "originals":[docs,docs]});
    let run = |compressed| {
        let mut command = registration_cli(root.path());
        command.env_remove("CHRONO_IMPACT_VIEWS_GZIP");
        if compressed {
            command.env("CHRONO_IMPACT_VIEWS_GZIP", "1");
        }
        let mut child = command
            .arg("impact-views-v1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(query.to_string().as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success());
        output.stdout
    };
    let plain = run(false);
    let gzip = run(true);
    let value: Value = serde_json::from_slice(&plain).unwrap();
    assert_eq!(value["commits"], json!(["1".repeat(40), "2".repeat(40)]));
    let mut decoder = flate2::bufread::GzDecoder::new(gzip.as_slice());
    let mut decoded = Vec::new();
    decoder.read_to_end(&mut decoded).unwrap();
    assert_eq!(decoded, plain);
    assert!(decoder.into_inner().is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn full_transition_and_collection_expand_only_the_fixed_endpoints() {
    use chrono_judge_registration::{ci_transition, impact_views, wire::Request};

    let dir = TempDir::new().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let before = support::values();
    let mut reserved = before.clone();
    let path = "lean/proofs/proposition/Solution.lean";
    reserved.get_mut(support::FM).unwrap()["reserved_files"] =
        json!([reservation(json!({"path":path}))]);
    let base = "1".repeat(40);
    let head = "2".repeat(40);
    let facts = |entries: Value, delta: Value| {
        write(
            &root,
            ".chrono-harness/state/fixture-facts.json",
            &json!({"base":{"entries":{}}, "candidate":{"entries":entries}, "delta":delta}),
        );
    };
    let schedule = |old: &support::Values| {
        let query = json!({"config":support::CONFIG, "base":base, "candidate":head,
            "documents":[old,reserved], "retired":[], "mode":"full-schedule"});
        ci_transition::query(&root, query.to_string().as_bytes()).unwrap()["result"].clone()
    };
    let contains = |plans: &Value, endpoint: &str| {
        plans[endpoint]["filemap"]["files"]
            .as_array()
            .unwrap()
            .iter()
            .any(|row| row["path"] == path)
    };

    facts(json!({}), json!([]));
    assert!(!contains(&schedule(&before)["Ok"], "candidate"));
    let added = json!([{"kind":"A","path":path,"old_blob":null,"new_blob":head,
        "old_mode":null,"new_mode":"100644"}]);
    facts(json!({(path):{"mode":"100644"}}), added.clone());
    let plans = schedule(&reserved)["Ok"].clone();
    assert!(!contains(&plans, "previous"));
    assert!(contains(&plans, "candidate"));
    assert!(
        schedule(&before)["Err"]
            .as_str()
            .unwrap()
            .contains("requires unchanged base declarations")
    );

    let original = wire::digest(&json!({"base":reserved,"candidate":reserved})).unwrap();
    let mut request: Request = serde_json::from_value(json!({
        "protocol":"chrono-judge/v1","request_id":"","judge_id":"ci","mode":"evaluate",
        "scope":{"kind":"collect","manifest":"manifest.json"},
        "base":{"commit":base,"tree":base,"root":root},
        "candidate":{"commit":head,"tree":head,"root":root},"delta":added,
        "registries":{"base":"before","candidate":"after","digest":original},
        "context":{"path":"context","sha256":"a".repeat(64)},"impact":{},"prior_results":[],
        "config_path":support::CONFIG,"checkout":{"head":head,"tracked":[],"untracked":[],"index_flags":[]},
        "runner":{"path":"runner","sha256":"a".repeat(64),"version":"fixture"}
    })).unwrap();
    let documents: std::collections::BTreeMap<_, _> = reserved
        .iter()
        .map(|(path, doc)| (path.as_str(), doc.to_string()))
        .collect();
    let plain_endpoints = |previous: &support::Values| {
        let previous: std::collections::BTreeMap<_, _> = previous
            .iter()
            .map(|(path, doc)| (path.as_str(), doc.to_string()))
            .collect();
        let query = json!({"operation":{"mode":"endpoints","config":support::CONFIG,
            "base":base,"candidate":head},"originals":[previous,documents]});
        impact_views::query(&root, query.to_string().as_bytes())
    };
    let plain = plain_endpoints(&reserved).unwrap();
    assert!(!contains(&plain, "base"));
    assert!(contains(&plain, "candidate"));
    assert_eq!(plain["commits"], json!([base, head]));
    assert!(plain.get("git_facts").is_some());
    assert!(
        plain_endpoints(&before)
            .unwrap_err()
            .contains("requires unchanged base declarations")
    );

    let (old, new, _) = chrono_judge_registration::interpret(
        &root,
        &base,
        &head,
        support::CONFIG,
        reserved.clone(),
        reserved.clone(),
        &Default::default(),
    )
    .unwrap();
    let old_docs = old.documents_for_routes(reserved.clone()).unwrap();
    let new_docs = new.documents_for_routes(reserved.clone()).unwrap();
    let mut original = reserved.clone();
    original
        .get_mut(support::FM)
        .unwrap()
        .as_object_mut()
        .unwrap()
        .remove("reserved_files");
    assert_eq!(old_docs, original);
    let expected_files = original.get_mut(support::FM).unwrap()["files"]
        .as_array_mut()
        .unwrap();
    expected_files.push(
        json!({"path":path, "owner":"p", "surface":"product", "cost":"unknown",
        "edges":[{"kind":"compile","to":"project:p"}]}),
    );
    assert_eq!(new_docs, original);
    let retirements = json!({"judge":"routes","retired_tests":[],"endpoints":{
        "mode":"documents","config":support::CONFIG,"base":old_docs,"candidate":new_docs}});
    assert!(
        chrono_judge_registration::test_retirements::query(
            &root,
            retirements.to_string().as_bytes()
        )
        .is_ok()
    );

    let collect = |request: &mut Request| {
        let mut payload = serde_json::to_value(&*request).unwrap();
        payload.as_object_mut().unwrap().remove("request_id");
        request.request_id = wire::digest(&payload).unwrap();
        let query = json!({"operation":{"mode":"ci-collection","request":request,"migration":null},
            "originals":[documents,documents]});
        impact_views::query(&root, query.to_string().as_bytes()).unwrap()["outcome"].clone()
    };
    assert_eq!(collect(&mut request)["ready"], plans);
    request.registries.digest = "0".repeat(64);
    assert_eq!(collect(&mut request)["error"], "registry digest mismatch");
    for mode in ["collection", "request"] {
        let query =
            json!({"operation":{"mode":mode,"request":request},"originals":[documents,documents]});
        let reply = impact_views::query(&root, query.to_string().as_bytes()).unwrap();
        assert_eq!(reply["error"], "registry digest mismatch");
        assert_eq!(reply["request_id"], request.request_id);
        assert_eq!(reply["commits"], json!([base, head]));
        assert!(reply.get("outcome").is_none());
    }
    for hidden in [
        json!({"mode":"projects","request":request,"validate_inputs":false}),
        json!({"mode":"workflow","request":request,"replay":true}),
    ] {
        let query = json!({"operation":hidden,"originals":[documents,documents]});
        let error = impact_views::query(&root, query.to_string().as_bytes()).unwrap_err();
        assert!(error.contains("unknown variant"), "{error}");
    }

    write(
        &root,
        ".chrono-harness/state/fixture-facts.json",
        &json!({"base":{"entries":{}}}),
    );
    assert!(
        schedule(&reserved)["Err"]
            .as_str()
            .unwrap()
            .contains("missing fixture endpoint tree")
    );
}

#[test]
fn filemap_tree_view_materializes_declared_rows_with_source_pointers() {
    let root = support::FM;
    let fragment = ".chrono-harness/filemap.site.json";
    let literal = support::file("guide.md", json!([]));
    let modules = "lean/proofs/detlefs-counterexample/Modules";
    let dir_paths = [
        "lean/proofs/detlefs-counterexample/Modules/Top.lean",
        "lean/proofs/detlefs-counterexample/Modules/Inventory/Nested.lean",
    ];
    let exact = "lean/proofs/detlefs-counterexample/Solution.lean";
    let edge = json!([{"kind":"compile", "to":"project:p"}]);
    let verification = json!({"role":"data", "roots":[]});
    let expanded = |path| {
        json!({"path":path, "owner":"p", "surface":"product", "cost":"unknown", "edges":edge,
            "verification":verification})
    };
    let mut exact_reservation = reservation(json!({"path":exact}));
    exact_reservation["verification"] = verification.clone();
    let mut directory_reservation = reservation(json!({"directory":modules, "suffix":".lean"}));
    directory_reservation["verification"] = verification.clone();
    for version in [1, 2] {
        let mut query = tree_filemap_query(version);
        query["documents"][root]["reserved_files"] = json!([
            exact_reservation,
            directory_reservation,
            reservation(json!({"path":"dir/Optional.lean"}))
        ]);
        query["documents"][fragment] = json!({"files":[literal]});
        query["tree"] = json!({
            root: "100644", fragment: "100644", "doc.txt": "100644", "guide.md": "100644",
            exact: "100644", dir_paths[0]: "100644", dir_paths[1]: "100755",
            (format!("{modules}/NotLean.lean.txt")): "100644", (format!("{modules}/Case.LEAN")): "100644",
            (format!("{modules}Other/Sibling.lean")): "100644", "other/Solution.lean": "100644"
        });
        let view = filemap_cli_view(filemap_cli("filemap-tree-view-v1", &query));
        assert!(view["filemap"].get("reserved_files").is_none());
        assert_eq!(view["filemap"]["schema_version"], version);
        let rows = view["filemap"]["files"].as_array().unwrap();
        assert_eq!(rows.len(), 5, "{rows:?}");
        for expected in [
            support::file("doc.txt", json!([])),
            literal.clone(),
            expanded(exact),
            expanded(dir_paths[0]),
            expanded(dir_paths[1]),
        ] {
            assert!(rows.contains(&expected), "missing row {expected}");
        }
        let origins = &view["file_origins"];
        assert_eq!(
            origins["doc.txt"],
            json!({"path":root, "pointer":"/files/0"})
        );
        assert_eq!(
            origins["guide.md"],
            json!({"path":fragment, "pointer":"/files/0"})
        );
        assert_eq!(
            origins[exact],
            json!({"path":root, "pointer":"/reserved_files/0"})
        );
        for path in dir_paths {
            assert_eq!(
                origins[path],
                json!({"path":root, "pointer":"/reserved_files/1"})
            );
        }
        assert_eq!(origins.as_object().unwrap().len(), rows.len());
    }
}

#[test]
fn filemap_tree_view_rejects_overlaps_before_a_matching_file_exists() {
    let exact = "dir/Modules/Nested/Solution.lean";
    let by_path = reservation(json!({"path": exact}));
    let by_directory = reservation(json!({"directory":"dir/Modules", "suffix":".lean"}));
    let mut query = tree_filemap_query(1);
    query["documents"][support::FM]["reserved_files"] = json!([by_directory]);
    filemap_cli_view(filemap_cli("filemap-tree-view-v1", &query));
    for reservations in [
        json!([by_path, by_path]),
        json!([by_path, by_directory]),
        json!([
            by_directory,
            reservation(json!({"directory":"dir/Modules/Nested", "suffix":".proof.lean"}))
        ]),
    ] {
        query["documents"][support::FM]["reserved_files"] = reservations;
        assert_tree_filemap_rejected(&query);
    }
    let row = support::file(exact, json!([]));
    query["documents"][support::FM]["reserved_files"] = json!([by_directory]);
    query["documents"][support::FM]["files"]
        .as_array_mut()
        .unwrap()
        .push(row.clone());
    assert_tree_filemap_rejected(&query);
    query["documents"][support::FM]["files"]
        .as_array_mut()
        .unwrap()
        .pop();
    let fragment = ".chrono-harness/filemap.site.json";
    query["documents"][fragment] = json!({"files":[row]});
    query["tree"][fragment] = json!("100644");
    assert_tree_filemap_rejected(&query);
}

#[test]
fn filemap_tree_view_rejects_reserved_symlinks_and_gitlinks() {
    let exact = "dir/Solution.lean";
    let nested = "dir/Modules/Sub/Proof.lean";
    let mut query = tree_filemap_query(1);
    query["documents"][support::FM]["reserved_files"] = json!([
        reservation(json!({"path":exact})),
        reservation(json!({"directory":"dir/Modules", "suffix":".lean"}))
    ]);
    filemap_cli_view(filemap_cli("filemap-tree-view-v1", &query));
    for path in [exact, nested] {
        for mode in ["120000", "160000"] {
            query["tree"][path] = json!(mode);
            assert_tree_filemap_rejected(&query);
        }
        query["tree"].as_object_mut().unwrap().remove(path);
    }
}

#[test]
fn filemap_tree_view_validates_reservation_schema_even_with_no_matches() {
    let mut query = tree_filemap_query(2);
    let valid = reservation(json!({"path":"dir/Solution.lean"}));
    query["documents"][support::FM]["reserved_files"] = json!([valid]);
    filemap_cli_view(filemap_cli("filemap-tree-view-v1", &query));
    for selector in [
        json!({}),
        json!({"path":"dir/Solution.lean", "directory":"dir", "suffix":".lean"}),
        json!({"directory":"dir"}),
        json!({"path":"../Solution.lean"}),
        json!({"path":"dir//Solution.lean"}),
        json!({"directory":"dir/.GiT", "suffix":".lean"}),
        json!({"directory":"dir", "suffix":""}),
        json!({"directory":"dir", "suffix":"sub/.lean"}),
    ] {
        query["documents"][support::FM]["reserved_files"] = json!([valid]);
        query["documents"][support::FM]["reserved_files"][0]["selector"] = selector;
        assert_tree_filemap_rejected(&query);
    }
    for (field, value) in [
        ("owner", json!("")),
        ("surface", json!("invalid-surface")),
        ("cost", json!(17)),
        ("edges", json!([{"kind":"unknown-edge","to":"project:p"}])),
        ("edges", json!([{"kind":"compile","to":""}])),
        ("edges", json!([{"from":"a","kind":"compile","to":"b"}])),
        ("symlink", json!("dir/other.lean")),
    ] {
        query["documents"][support::FM]["reserved_files"] = json!([valid]);
        query["documents"][support::FM]["reserved_files"][0][field] = value;
        assert_tree_filemap_rejected(&query);
    }
    query["documents"][support::FM]["reserved_files"] = json!([valid]);
    query["documents"][support::FM]["reserved_files"][0]["edges"] = json!([
        {"kind":"bad-first","to":"p"}, {"kind":"bad-second","to":"q"}
    ]);
    let failed = filemap_cli("filemap-tree-view-v1", &query);
    assert!(!failed.status.success());
    let diagnostic = String::from_utf8_lossy(&failed.stderr);
    assert!(diagnostic.contains("bad-first"), "{diagnostic}");
    assert!(!diagnostic.contains("bad-second"), "{diagnostic}");
    query["documents"][support::FM]
        .as_object_mut()
        .unwrap()
        .remove("reserved_files");
    let fragment = ".chrono-harness/filemap.site.json";
    query["documents"][fragment] = json!({"files":[], "reserved_files":[valid]});
    query["tree"][fragment] = json!("100644");
    assert_tree_filemap_rejected(&query);
}

#[test]
fn filemap_tree_view_is_explicit_and_preserves_the_legacy_view() {
    let mut query = tree_filemap_query(1);
    let fragment = ".chrono-harness/filemap.site.json";
    let literal = support::file("guide.md", json!([]));
    query["documents"][fragment] = json!({"files":[literal]});
    query["tree"][fragment] = json!("100644");
    query["tree"]["guide.md"] = json!("100644");
    let tree_view = filemap_cli_view(filemap_cli("filemap-tree-view-v1", &query));
    query.as_object_mut().unwrap().remove("tree");
    let legacy = filemap_cli_view(filemap_cli("filemap-view-v1", &query));
    assert_eq!(tree_view, legacy);
    assert_eq!(
        legacy["filemap"]["files"],
        json!([support::file("doc.txt", json!([])), literal])
    );
    assert_eq!(
        legacy["file_origins"]["guide.md"],
        json!({"path":fragment, "pointer":"/files/0"})
    );

    query["documents"][support::FM]["reserved_files"] =
        json!([reservation(json!({"path":"dir/Optional.lean"}))]);
    assert_tree_filemap_rejected(&query);
    let output = filemap_cli("filemap-view-v1", &query);
    if output.status.success() {
        let view = filemap_cli_view(output);
        let mut unexpanded = legacy;
        unexpanded["filemap"]["reserved_files"] =
            query["documents"][support::FM]["reserved_files"].clone();
        assert_eq!(view, unexpanded);
    } else {
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        assert!(!output.stderr.is_empty());
    }
}

#[test]
fn registry_identity_keeps_the_entry_and_the_ordered_input_pair() {
    use chrono_judge_registration::facts::{registry_digest, registry_identity, utf8};
    let base = support::values();
    let identity = registry_identity(&base, support::CONFIG).unwrap();
    assert_eq!(identity.entry_path, support::CONFIG);
    assert_eq!(identity.effective_path, support::CONFIG);
    assert!(identity.selection.is_none());
    assert_eq!(
        registry_identity(&base, "missing.json").unwrap_err(),
        "missing configuration entry"
    );
    let mut candidate = base.clone();
    candidate.get_mut(support::FM).unwrap()["schema_version"] = json!(99);
    let pair = registry_digest(&base, &candidate).unwrap();
    assert_ne!(pair, registry_digest(&candidate, &base).unwrap());
    assert_eq!(
        pair,
        wire::digest(&json!({"base":base,"candidate":candidate})).unwrap()
    );
    assert_eq!(utf8(vec![0xc3, 0xa9]).unwrap().as_bytes(), &[0xc3, 0xa9]);
    assert_eq!(
        utf8(vec![0xc3]).unwrap_err(),
        "E_INPUT_UNSUPPORTED: non UTF-8 Git output"
    );
}

#[test]
fn original_registry_documents_and_versions_survive_loading() {
    let documents = support::values();
    let regs = support::load(&documents);
    assert_eq!(regs.entry_path(), support::CONFIG);
    assert_eq!(regs.entry(), &documents[support::CONFIG]);
    assert_eq!(regs.effective_config_path(), support::CONFIG);
    assert!(regs.selection().is_none());
    assert_eq!(regs.original_schemas().len(), 5);
    for (name, path, observed) in [
        ("config", support::CONFIG, regs.config()),
        ("judges", support::JUDGES, regs.judges()),
        ("projects", support::PROJECTS, regs.projects()),
        ("filemap", support::FM, regs.filemap()),
        ("workflow", support::WORKFLOW, regs.workflow()),
    ] {
        let original = &documents[path];
        assert_eq!(observed, original);
        let (source, version) = &regs.original_schemas()[name];
        assert_eq!(source, path);
        assert_eq!(*version, original["schema_version"].as_u64().unwrap());
    }
}

#[test]
fn worktree_input_queries_preserve_selected_views_and_path_boundaries() {
    let mut documents = support::values();
    let entry = support::CONFIG;
    documents.get_mut(entry).unwrap()["artifacts"].as_array_mut().unwrap().push(
        json!({"path":".chrono-harness/pr.json","kind":"binding","owner":"repository","tracked":false})
    );
    let regs = chrono_judge_registration::Registrations::load(&documents, entry).unwrap();
    let request = |input| {
        let bytes = serde_json::to_vec(&input).unwrap();
        chrono_judge_registration::worktree::query(bytes.as_slice())
    };
    let view =
        request(json!({"operation":"snapshot","entry":entry,"documents":documents})).unwrap();
    assert_eq!(view["effective_config"], regs.effective_config_path());
    assert_eq!(&view["filemap"], regs.filemap());

    documents.get_mut(support::FM).unwrap()["reserved_files"] =
        json!([reservation(json!({"path": "Optional.lean"}))]);
    let mut snapshot = json!({"operation":"snapshot","entry":entry,"documents":documents});
    assert!(request(snapshot.clone()).is_err());
    snapshot["tree"] = json!({});
    let absent = request(snapshot.clone()).unwrap();
    assert_eq!(absent["filemap"]["files"], view["filemap"]["files"]);
    snapshot["tree"]["Optional.lean"] = json!("100644");
    let present = request(snapshot.clone()).unwrap();
    assert!(
        present["filemap"]["files"]
            .as_array()
            .unwrap()
            .iter()
            .any(|row| row["path"] == "Optional.lean")
    );
    snapshot["tree"]["Optional.lean"] = json!("120000");
    assert!(request(snapshot.clone()).is_err());
    snapshot["tree"] = json!({"../outside": "100644"});
    let invalid_tree = request(snapshot.clone()).unwrap_err();
    assert!(invalid_tree.starts_with("tree: "), "{invalid_tree}");
    snapshot["documents"] = json!({});
    assert_eq!(request(snapshot).unwrap_err(), invalid_tree);

    let paths = [
        ".chrono-harness/state/report",
        ".chrono-harness/state-old/report",
        "src/main.rs",
        ".chrono-harness/state",
        ".chrono-harness/State/file",
        ".chrono-harness/state/报告",
        "src/main.rs",
        ".chrono-harness/pr.json",
        ".chrono-harness/pr.json.bak",
        ".chrono-harness/pr.json/child",
    ];
    let filtered =
        request(json!({"operation":"nonartifact-paths","config":regs.config(),"paths":paths}))
            .unwrap();
    assert_eq!(
        filtered["paths"],
        json!([
            paths[1], paths[2], paths[3], paths[4], paths[6], paths[8], paths[9]
        ])
    );
    let path = request(json!({"operation":"custody-config","config":regs.config()})).unwrap();
    assert_eq!(path["filemap_path"], regs.config()["registries"]["filemap"]);
    assert_eq!(
        request(json!({"operation":"custody-filemap","filemap":regs.filemap()})).unwrap(),
        json!({"valid":true})
    );
    assert!(request(json!({"operation":"custody-filemap","filemap":{}})).is_err());
    assert!(
        request(
            json!({"operation":"custody-config","config":{"registries":{"filemap":"unvalidated"}}})
        )
        .is_err()
    );
    assert!(request(json!({"operation":"nonartifact-paths","config":{},"paths":paths})).is_err());
}

#[test]
fn classification_view_projects_changed_surfaces_and_interpreted_documents() {
    let values = support::values();
    let registry = support::load(&values);
    let view = registry.classification_view(&[support::FM, "src.bin", "absent"].into());
    assert_eq!(view["endpoint"]["workflow"], support::WORKFLOW);
    assert_eq!(
        view["endpoint"]["surfaces"],
        json!({support::FM:"product","src.bin":"product"})
    );
    assert_eq!(
        view["endpoint"]["semantic_fields"],
        values[support::CONFIG]["semantic_fields"]
    );
    assert_eq!(
        view["warning_code"],
        values[support::WORKFLOW]["mixed_change"]["code"]
    );
    assert_eq!(view["documents"], json!({support::FM:registry.filemap()}));
}

#[cfg(unix)]
#[test]
fn capture_plan_resolves_pinned_members_of_the_selected_installation() {
    use std::os::unix::fs::symlink;

    let host = tempfile::tempdir().unwrap();
    let first = tempfile::tempdir().unwrap();
    let second = tempfile::tempdir().unwrap();
    let bin = host.path().join(".chrono-harness/bin");
    fs::create_dir_all(&bin).unwrap();
    let tool = bin.join("verus");
    let member = "lib/vstd.vir";
    let content = b"verus proof metadata";
    let mut documents = support::values();
    let cfg = documents.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(4);
    cfg["input_closure"] =
        json!({"status":"incomplete","unresolved":["Full activation is outside this capture."]});
    cfg["facts_git"] = json!({"tool": "git"});
    cfg["tools"] = json!([{"id":"verus","program":".chrono-harness/bin/verus","resolution":"PATH-once",
        "version_argv":["--version"],"expected_version":"Verus v1"}]);
    cfg["environment"]["inputs"] = json!([{"id":"proof","relative_to_tool":"verus",
        "location":member,"presence":"present","sha256":sha256(content)}]);
    let mut q = json!({"config":support::CONFIG,"documents":documents,"unit":null});
    let collect = |q: &Value| {
        chrono_judge_registration::inputs::capture_plan_at(q.to_string().as_bytes(), host.path())
    };
    for installation in [first.path(), second.path()] {
        fs::create_dir(installation.join("lib")).unwrap();
        fs::write(installation.join("verus"), b"compiler").unwrap();
        fs::write(installation.join(member), content).unwrap();
        symlink(installation.join("verus"), &tool).unwrap();
        assert_eq!(
            collect(&q).unwrap()["installed_paths"]["proof"],
            json!(fs::canonicalize(installation.join(member)).unwrap())
        );
        let mut later = q.clone();
        later["documents"][support::CONFIG]["tools"].as_array_mut().unwrap().insert(0,
            json!({"id":"other","program":"other","resolution":"PATH-once","version_argv":["--version"]}));
        assert_eq!(
            collect(&later).unwrap()["installed_paths"]["proof"],
            json!(fs::canonicalize(installation.join(member)).unwrap())
        );
        fs::remove_file(&tool).unwrap();
    }
    symlink(first.path().join("verus"), &tool).unwrap();
    fs::write(first.path().join(member), b"changed").unwrap();
    assert!(collect(&q).unwrap_err().contains("digest differs"));
    fs::remove_file(first.path().join(member)).unwrap();
    assert!(collect(&q).is_err());
    symlink(second.path().join(member), first.path().join(member)).unwrap();
    assert!(collect(&q).is_err());
    q["documents"][support::CONFIG]["environment"]["inputs"][0]["location"] = json!("../vstd.vir");
    assert!(collect(&q).is_err());
    q["documents"][support::CONFIG]["environment"]["inputs"][0]["location"] = json!(member);
    q["documents"][support::CONFIG]["environment"]["inputs"][0]["relative_to_tool"] =
        json!("missing");
    assert!(collect(&q).is_err());
}

#[cfg(unix)]
#[test]
fn capture_plan_binds_verus_sysroot_to_native_toolchain_and_member_identity() {
    use std::os::unix::fs::symlink;

    let (platform, target, other_target) = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => (
            "macos_aarch64",
            "aarch64-apple-darwin",
            "x86_64-unknown-linux-gnu",
        ),
        ("linux", "x86_64") => (
            "linux_x86_64",
            "x86_64-unknown-linux-gnu",
            "aarch64-apple-darwin",
        ),
        _ => return,
    };
    let toolchain = format!("1.95.0-{target}");
    let version =
        format!("Verus\n  Version: fixture\n  Platform: {platform}\n  Toolchain: {toolchain}");
    let host = TempDir::new().unwrap();
    let install = TempDir::new().unwrap();
    let install = fs::canonicalize(install.path()).unwrap();
    let bin = host.path().join(".chrono-harness/bin");
    let state = host.path().join(".chrono-harness/state");
    fs::create_dir_all(&bin).unwrap();
    fs::create_dir_all(&state).unwrap();
    for name in ["verus", "rust_verify"] {
        fs::write(install.join(name), name).unwrap();
    }
    symlink(install.join("verus"), bin.join("verus")).unwrap();

    let location = format!("lib/rustlib/{target}/lib/libstd.rlib");
    let content = b"pinned rust archive";
    let mut documents = support::values();
    let cfg = documents.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(4);
    cfg["facts_git"] = json!({"tool": "git"});
    cfg["input_closure"] = json!({"status":"incomplete","unresolved":["test"]});
    cfg["tools"] = json!([{"id":"verus","program":".chrono-harness/bin/verus","resolution":"PATH-once",
        "version_argv":["--version"],"expected_version":version}]);
    cfg["environment"] = json!({"inherit":["PATH","RUSTUP_HOME"],"values":{},"inputs":[
        {"id":"launcher","relative_to_tool":"verus","location":"verus","presence":"present","sha256":sha256(b"verus")},
        {"id":"backend","relative_to_tool":"verus","location":"rust_verify","presence":"present","sha256":sha256(b"rust_verify")},
        {"id":"std","relative_to_sysroot":{"tool":"verus","toolchain":toolchain,"target":target},
         "location":location,"presence":"present","sha256":sha256(content),"length":content.len()}
    ]});
    let mut request = json!({"config":support::CONFIG,"documents":documents,"unit":null});
    let collect = |q: &Value| {
        chrono_judge_registration::inputs::capture_plan_at(q.to_string().as_bytes(), host.path())
    };
    let missing_environment = collect(&request).unwrap_err();
    assert!(
        missing_environment.contains("requires inherited_environment"),
        "{missing_environment}"
    );
    let mut base = request.clone();
    base["baseline"] = json!(true);
    base["endpoint"] =
        json!({"base":"a".repeat(40),"candidate":"b".repeat(40),"commit":"a".repeat(40)});
    assert_eq!(collect(&base).unwrap()["required"], json!([]));
    base["documents"][support::CONFIG]["tools"][0]["program"] = json!("verus");
    let error = collect(&base).unwrap_err();
    assert!(
        error.contains("requires a registered host-local tool"),
        "{error}"
    );
    let receipt = |kind: &str, stdout: &str, exit: i32, failure: Value, stderr: &str| {
        fs::write(state.join(format!("{kind}-receipt.json")), json!({
            "exit_code":exit,"failure":failure,"executable":install.join("verus"),"sha256":sha256(b"verus"),
            "cwd":host.path(),"argv":[],"environment":{},"stdin_sha256":sha256(b""),
            "stdout_bytes":stdout.as_bytes(),"stdout_sha256":sha256(stdout.as_bytes()),"stdout":stdout,"stderr":stderr,
        }).to_string()).unwrap();
    };
    receipt("version", &version, 0, Value::Null, "");
    let mut roots = Vec::new();
    for name in ["rust-a", "rust-b"] {
        let home = install.join(name).join(".rustup");
        let root = home.join("toolchains").join(&toolchain);
        let member = root.join(&location);
        fs::create_dir_all(member.parent().unwrap()).unwrap();
        fs::write(&member, content).unwrap();
        let pair = format!(
            "{}\n{}\n",
            root.display(),
            member.parent().unwrap().display()
        );
        receipt("sysroot", &pair.repeat(2), 0, Value::Null, "");
        request["inherited_environment"] = json!({"PATH":"/own/bin","RUSTUP_HOME":home});
        assert_eq!(
            collect(&request).unwrap()["installed_paths"]["std"],
            json!(member)
        );
        let observed: Value =
            serde_json::from_slice(&fs::read(state.join("sysroot-observed.json")).unwrap())
                .unwrap();
        assert_eq!(observed["env"], request["inherited_environment"]);
        assert_eq!(observed["program"], json!(install.join("verus")));
        assert_eq!(observed["expected_sha256"], sha256(b"verus"));
        assert_eq!(observed["output_limit_bytes"], 16384);
        let mut fallback = request.clone();
        fallback["documents"][support::CONFIG]["environment"]["inherit"] =
            json!(["PATH", "RUSTUP_HOME", "HOME"]);
        fallback["inherited_environment"]["HOME"] = json!(install.join("unused"));
        assert_eq!(
            collect(&fallback).unwrap()["installed_paths"]["std"],
            json!(member)
        );
        fallback["inherited_environment"]["RUSTUP_HOME"] = Value::Null;
        fallback["inherited_environment"]["HOME"] = json!(install.join(name));
        assert_eq!(
            collect(&fallback).unwrap()["installed_paths"]["std"],
            json!(member)
        );
        fallback["inherited_environment"]["HOME"] = Value::Null;
        assert_eq!(
            collect(&fallback).unwrap_err(),
            format!(
                "E_INPUT_SYSROOT: {location}: Rust sysroot requires the declared RUSTUP_HOME or HOME"
            )
        );
        roots.push((root, member, pair));
    }

    // The same host also builds with a native compiler from a different Rustup toolchain.
    let native_version = "rustc 1.99.1 (fixture)";
    let native_toolchain = format!("1.99.1-{target}");
    let data_root = install.join("rust-b/.rustup/toolchains");
    let release = |q: &Value| {
        chrono_judge_registration::inputs::baseline_capture_plan_at(
            q.to_string().as_bytes(),
            host.path(),
        )
    };
    let baseline = json!({"capture":request,"release_toolchains":data_root});
    let observed = state.join("sysroot-observed.json");
    fs::remove_file(&observed).unwrap();
    let version_observed = state.join("version-observed.json");
    fs::remove_file(&version_observed).unwrap();
    let unpinned = |q: &Value, index: usize, omit: bool| {
        let mut q = q.clone();
        let tool = &mut q["documents"][support::CONFIG]["tools"][index];
        if omit {
            tool.as_object_mut().unwrap().remove("expected_version");
        } else {
            tool["expected_version"] = Value::Null;
        }
        q
    };
    for omit in [true, false] {
        let mut archive = baseline.clone();
        archive["capture"] = unpinned(&request, 0, omit);
        assert_eq!(
            release(&archive).unwrap()["installed_paths"]["std"],
            json!(roots[1].1)
        );
        archive["capture"]["documents"][support::CONFIG]["environment"]["inputs"][2]["sha256"] =
            json!(sha256(b"wrong release member"));
        assert!(release(&archive).unwrap_err().contains("differs"));
    }
    assert!(collect(&baseline).is_err());
    assert_eq!(
        release(&baseline).unwrap()["installed_paths"]["std"],
        json!(roots[1].1)
    );
    assert!(
        !observed.exists() && !version_observed.exists(),
        "release data must not invoke the historical compiler"
    );
    for attribute in ["sha256", "length"] {
        let mut mismatch = baseline.clone();
        mismatch["capture"]["documents"][support::CONFIG]["environment"]["inputs"][2][attribute] =
            if attribute == "length" {
                json!(0)
            } else {
                json!(sha256(b"different"))
            };
        assert!(release(&mismatch).unwrap_err().contains("differs"));
    }
    let mut absent = baseline.clone();
    absent["release_toolchains"] = json!(install.join("missing"));
    assert!(release(&absent).is_err());
    let mut wrong_target = baseline.clone();
    wrong_target["capture"]["documents"][support::CONFIG]["environment"]["inputs"][2]["relative_to_sysroot"]
        ["target"] = json!(other_target);
    assert!(release(&wrong_target).is_err());
    assert!(!observed.exists());
    let rustup_home = install.join("rust-b/.rustup");
    let native_root = rustup_home.join("toolchains").join(&native_toolchain);
    let native_compiler = native_root.join("bin/rustc");
    let native_member = native_root.join(&location);
    fs::create_dir_all(native_compiler.parent().unwrap()).unwrap();
    fs::create_dir_all(native_member.parent().unwrap()).unwrap();
    fs::write(&native_compiler, b"rustc").unwrap();
    fs::write(&native_member, b"native archive").unwrap();
    symlink(&native_compiler, bin.join("rustc")).unwrap();
    let mut native_request = request.clone();
    let native_cfg = &mut native_request["documents"][support::CONFIG];
    native_cfg["tools"].as_array_mut().unwrap().push(json!({
        "id":"rustc","program":".chrono-harness/bin/rustc","resolution":"PATH-once",
        "version_argv":["--version"],"expected_version":native_version
    }));
    native_cfg["environment"]["inputs"] = json!([
        {"id":"compiler","relative_to_tool":"rustc","location":"rustc","presence":"present","sha256":sha256(b"rustc")},
        {"id":"std","relative_to_sysroot":{"tool":"rustc","toolchain":native_toolchain,"target":target},
         "location":location,"presence":"present","sha256":sha256(b"native archive"),"length":14}
    ]);
    let native_pair = format!(
        "{}\n{}\n",
        native_root.display(),
        native_member.parent().unwrap().display()
    );
    let native_receipt = |kind: &str, output: &str| {
        receipt(kind, output, 0, Value::Null, "");
        let path = state.join(format!("{kind}-receipt.json"));
        let mut record: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        record["executable"] = json!(native_compiler);
        record["sha256"] = json!(sha256(b"rustc"));
        fs::write(path, serde_json::to_vec(&record).unwrap()).unwrap();
    };
    native_receipt("version", native_version);
    native_receipt("sysroot", &native_pair);
    assert_eq!(
        collect(&native_request).unwrap()["installed_paths"]["std"],
        json!(native_member)
    );
    let observed: Value =
        serde_json::from_slice(&fs::read(state.join("sysroot-observed.json")).unwrap()).unwrap();
    assert_eq!(observed["program"], json!(native_compiler));
    assert_eq!(observed["expected_sha256"], sha256(b"rustc"));
    for omit in [true, false] {
        let q = unpinned(&native_request, 1, omit);
        native_receipt("version", "rustc 1.99.1 (other build)\n");
        assert_eq!(
            collect(&q).unwrap()["installed_paths"]["std"],
            json!(native_member)
        );
        assert!(
            collect(&native_request)
                .unwrap_err()
                .contains("rustc version differs")
        );
        native_receipt("version", "rustc 1.95.0 (fixture)");
        assert!(collect(&q).unwrap_err().contains("rustc version differs"));
    }
    native_receipt("version", native_version);
    native_receipt("sysroot", &native_pair.repeat(2));
    assert!(
        collect(&native_request)
            .unwrap_err()
            .contains("different sysroot")
    );
    native_receipt("sysroot", &roots[1].2);
    assert!(
        collect(&native_request)
            .unwrap_err()
            .contains("different sysroot")
    );
    native_receipt("sysroot", &native_pair);
    native_receipt("version", "rustc 1.95.0 (fixture)");
    assert!(
        collect(&native_request)
            .unwrap_err()
            .contains("rustc version differs")
    );
    native_receipt("version", native_version);
    for (key, value, expected) in [
        ("target", other_target, "native platform"),
        (
            "toolchain",
            toolchain.as_str(),
            "registered rustc version differs",
        ),
    ] {
        let mut other = native_request.clone();
        other["documents"][support::CONFIG]["environment"]["inputs"][1]["relative_to_sysroot"]
            [key] = json!(value);
        assert!(collect(&other).unwrap_err().contains(expected));
    }
    fs::write(&native_member, b"different bytes").unwrap();
    assert!(
        collect(&native_request)
            .unwrap_err()
            .contains("digest or length differs")
    );
    receipt("version", &version, 0, Value::Null, "");
    receipt("sysroot", &roots[1].2, 0, Value::Null, "");
    let (_, member, pair) = &roots[1];
    let rejects = |query: &Value, cause: &str| {
        let error = collect(query).unwrap_err();
        assert!(
            error.contains(&location) && error.contains(cause),
            "{error}"
        );
    };
    let with = |key: &str, val: Value| {
        let mut changed = request.clone();
        changed["documents"][support::CONFIG]["environment"]["inputs"][2]["relative_to_sysroot"]
            [key] = val;
        changed
    };
    let override_note = " (overridden by environment variable RUSTUP_TOOLCHAIN)";
    let mut annotated = request.clone();
    let annotated_version = format!("{version}{override_note}");
    annotated["documents"][support::CONFIG]["tools"][0]["expected_version"] =
        json!(annotated_version);
    receipt("version", &annotated_version, 0, Value::Null, "");
    collect(&annotated).unwrap();
    for omit in [true, false] {
        let q = unpinned(&request, 0, omit);
        receipt("version", &annotated_version, 0, Value::Null, "");
        assert_eq!(
            collect(&q).unwrap()["installed_paths"]["std"],
            json!(member)
        );
        for wrong in [
            version.replace(platform, "other"),
            version.replace(&toolchain, "other"),
        ] {
            receipt("version", &wrong, 0, Value::Null, "");
            rejects(&q, "Verus platform or toolchain differs");
        }
        receipt("version", "", 7, Value::Null, "version unavailable");
        rejects(&q, "version unavailable");
    }
    receipt("version", &annotated_version, 0, Value::Null, "");
    let mut different_toolchain = annotated.clone();
    different_toolchain["documents"][support::CONFIG]["environment"]["inputs"][2]["relative_to_sysroot"]
        ["toolchain"] = json!(format!("1.96.0-{target}"));
    rejects(
        &different_toolchain,
        "registered Verus platform or toolchain differs",
    );
    annotated["documents"][support::CONFIG]["tools"][0]["expected_version"] =
        json!(format!("{version} (unexpected override)"));
    rejects(&annotated, "registered Verus platform or toolchain differs");
    receipt("version", &version, 0, Value::Null, "");
    rejects(&with("target", json!(other_target)), "native platform");
    rejects(
        &with("toolchain", json!(format!("1.96.0-{target}"))),
        "registered Verus platform or toolchain differs",
    );
    receipt("version", "wrong version", 0, Value::Null, "");
    rejects(&request, "Verus version differs");
    receipt("version", &version, 0, Value::Null, "");
    receipt(
        "sysroot",
        &format!("{pair}{}", roots[0].2),
        0,
        Value::Null,
        "",
    );
    rejects(&request, "different sysroot or target-libdir");
    receipt("sysroot", "", 124, json!("timeout"), "deadline reached");
    rejects(&request, "deadline reached");
    receipt("sysroot", pair, 0, Value::Null, "");
    fs::write(member, b"changed").unwrap();
    rejects(&request, "digest or length differs");
    fs::write(member, content).unwrap();
    let mut wrong_length = request.clone();
    wrong_length["documents"][support::CONFIG]["environment"]["inputs"][2]["length"] =
        json!(content.len() + 1);
    rejects(&wrong_length, "digest or length differs");
    fs::remove_file(member).unwrap();
    rejects(&request, "missing sysroot member");
    symlink(&roots[0].1, member).unwrap();
    rejects(&request, "symlink input");
    fs::remove_file(member).unwrap();
    fs::rename(
        member.parent().unwrap(),
        member.parent().unwrap().with_extension("original"),
    )
    .unwrap();
    symlink(roots[0].1.parent().unwrap(), member.parent().unwrap()).unwrap();
    rejects(&request, "symlink input");
}

#[cfg(unix)]
#[test]
fn file_observations_keep_missing_nodes_distinct_from_invalid_paths() {
    use chrono_judge_registration::inputs::observe_file;
    use std::os::unix::fs::symlink;

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let missing = root.join("missing");
    assert_eq!(observe_file(&missing).unwrap(), None);
    assert_eq!(
        observe_file(&root).unwrap_err(),
        format!("not a regular input file: {}", root.display())
    );

    let file = root.join("file");
    std::fs::write(&file, b"data").unwrap();
    assert_eq!(observe_file(&file).unwrap(), Some((sha256(b"data"), 4)));
    let nested = file.join("missing");
    assert!(
        observe_file(&nested)
            .unwrap_err()
            .starts_with(&format!("E_INPUT_PATH: {}:", nested.display()))
    );

    let parent = missing.join("../file");
    assert_eq!(
        observe_file(&parent).unwrap_err(),
        format!("E_INPUT_PATH: non-normal input path: {}", parent.display())
    );
    let link = root.join("link");
    symlink(&missing, &link).unwrap();
    assert_eq!(
        observe_file(&link.join("../file")).unwrap_err(),
        format!("E_INPUT_PATH: symlink input: {}", link.display())
    );
}

#[cfg(unix)]
#[test]
fn capture_plan_resolves_only_pinned_external_program_inputs() {
    use std::os::unix::fs::symlink;

    let host = tempfile::tempdir().unwrap();
    let external = tempfile::tempdir().unwrap();
    let bin = host.path().join(".chrono-harness/bin");
    std::fs::create_dir_all(&bin).unwrap();
    let external_file = external.path().join("demo");
    let body = b"released demo bytes";
    let hash = sha256(body);
    std::fs::write(&external_file, body).unwrap();
    let location = ".chrono-harness/bin/demo";
    let link = bin.join("demo");
    symlink(&external_file, &link).unwrap();

    let mut documents = support::values();
    let cfg = documents.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(2);
    cfg["tools"] = json!([{"id":"demo","program":location,"resolution":"PATH-once",
        "version_argv":["--version"],"expected_version":"demo v1"}]);
    cfg["environment"]["inputs"] = json!([{"id":"image","location":location,
        "sha256":hash,"presence":"present"}]);
    let mut q = json!({"config":support::CONFIG,"documents":documents,"unit":null});
    let collect = |q: &Value| {
        chrono_judge_registration::inputs::capture_plan_at(q.to_string().as_bytes(), host.path())
    };
    assert_eq!(
        collect(&q).unwrap()["installed_paths"]["image"],
        json!(std::fs::canonicalize(&external_file).unwrap())
    );
    let mut later = q.clone();
    later["documents"][support::CONFIG]["tools"]
        .as_array_mut()
        .unwrap()
        .insert(
            0,
            json!({"id":"other","program":".chrono-harness/bin/other","resolution":"PATH-once",
            "version_argv":["--version"],"expected_version":"other v1"}),
        );
    assert_eq!(
        collect(&later).unwrap()["installed_paths"],
        collect(&q).unwrap()["installed_paths"]
    );
    std::fs::write(&external_file, b"different").unwrap();
    assert!(collect(&q).unwrap_err().contains("digest differs"));
    let mut baseline = q.clone();
    baseline["baseline"] = json!(true);
    assert!(
        collect(&baseline)
            .unwrap_err()
            .contains("missing base endpoint")
    );
    let old = "a".repeat(40);
    let new = "b".repeat(40);
    baseline["endpoint"] = json!({"base":old,"candidate":new,"commit":new});
    assert!(
        collect(&baseline)
            .unwrap_err()
            .contains("fixed base endpoint")
    );
    baseline["endpoint"]["commit"] = json!(old);
    baseline["documents"][support::CONFIG]["environment"]["inputs"][0]["location"] = json!("file");
    assert_eq!(collect(&baseline).unwrap()["required"], json!(["image"]));
    baseline["documents"][support::CONFIG]["environment"]["inputs"][0]["location"] =
        json!(location);
    let projected = collect(&baseline).unwrap();
    assert_eq!(projected["required"], json!([]));
    assert!(projected.get("installed_paths").is_none());
    later["baseline"] = json!(true);
    later["endpoint"] = baseline["endpoint"].clone();
    assert_eq!(collect(&later).unwrap()["required"], json!([]));
    later["documents"][support::CONFIG]["tools"]
        .as_array_mut()
        .unwrap()
        .pop();
    assert_eq!(collect(&later).unwrap()["required"], json!(["image"]));
    for (base, candidate, flag) in [
        (old.clone(), old.clone(), true),
        (old.clone(), new.clone(), false),
        ("A".repeat(40), new.clone(), true),
        (old.clone(), "B".repeat(64), true),
        ("a".repeat(39), new.clone(), true),
        (old.clone(), "b".repeat(65), true),
    ] {
        baseline["baseline"] = json!(flag);
        baseline["endpoint"] = json!({"base":base,"candidate":candidate,"commit":base});
        assert_eq!(
            collect(&baseline).unwrap_err(),
            "E_CAPTURE_PLAN: baseline requires the fixed base endpoint"
        );
    }
    let base = "a".repeat(64);
    baseline["endpoint"] = json!({"base":base,"candidate":"b".repeat(64),"commit":base});
    assert_eq!(collect(&baseline).unwrap(), projected);
    assert!(collect(&q).unwrap_err().contains("digest differs"));
    q["required"] = json!([]);
    let skipped = collect(&q).unwrap();
    assert_eq!(skipped["required"], json!([]));
    assert!(skipped.get("installed_paths").is_none());
    q.as_object_mut().unwrap().remove("required");
    std::fs::write(&external_file, body).unwrap();
    std::fs::remove_file(&link).unwrap();
    std::fs::write(host.path().join("unrelated"), body).unwrap();
    symlink(host.path().join("unrelated"), &link).unwrap();
    assert!(collect(&q).unwrap_err().contains("inside checkout"));
    std::fs::remove_file(&link).unwrap();
    std::fs::write(&link, body).unwrap();
    assert!(collect(&q).unwrap().get("installed_paths").is_none());
    std::fs::remove_file(&link).unwrap();
    symlink(&external_file, &link).unwrap();
    q["documents"][support::CONFIG]["tools"][0]["program"] = json!("other");
    assert!(collect(&q).unwrap().get("installed_paths").is_none());
    assert!(chrono_judge_registration::inputs::observe_file(&link).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn observed_versions_still_require_the_request_bound_git() {
    let mut host = Host::new();
    for schema in [5, 4, 3] {
        if schema != 5 {
            host.edit(support::CONFIG, |cfg| cfg["schema_version"] = json!(schema));
            let (_, report) = host.run();
            assert!(finding(&report, "E_SCHEMA"), "{report}");
            continue;
        }
        for binding in [Some("git"), Some("other-git"), None] {
            let mut request = request_fixture::sealed(&host, host.context(), false);
            let observation = binding.map(|tool| {
                json!({"binding":{"tool":tool},
                "processes":[{"argv":["--version"],"exit_code":0}]})
            });
            request["observations"]["git_facts"] = json!(observation);
            request.as_object_mut().unwrap().remove("request_id");
            request["request_id"] = json!(wire::digest(&request).unwrap());
            let facts_path = ".chrono-harness/state/fixture-facts.json";
            let mut facts: Value =
                serde_json::from_slice(&fs::read(host.root().join(facts_path)).unwrap()).unwrap();
            facts["observation"] = json!(observation);
            write(host.root(), facts_path, &facts);
            let (_, report) = request_fixture::invoke_request(&host, &request);
            let rejected = |tool: &str| {
                report["findings"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|finding| {
                        finding["code"] == "E_INPUT_UNDECLARED"
                            && finding["message"]
                                == format!("tool \"{tool}\" has no expected version")
                    })
            };
            assert!(!rejected("sh"), "{report}");
            assert_eq!(rejected("git"), binding != Some("git"), "{report}");
            if binding == Some("git") {
                assert_eq!(report["outputs"]["git_facts"], json!(observation));
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn migration_documents() -> (support::Values, support::Values) {
    let raw = support::values();
    let mut docs = raw.clone();
    support::script_pair(&mut docs, "st");
    let workflow = docs.get_mut(support::WORKFLOW).unwrap();
    workflow["schema_version"] = json!(3);
    workflow["historical_profiles"] = json!([{
        "id":"test","script":"s","test":"st","mappings":[],"legacy_records":[],"ambiguities":[],
        "from_versions":{"config":1,"projects":1,"workflow":1,"filemap":1,"judges":1},
        "to_versions":{"config":5,"projects":1,"workflow":3,"filemap":1,"judges":2}
    }]);
    docs.insert(
        support::JUDGES.into(),
        current_documents()[support::JUDGES].clone(),
    );
    let cfg = docs.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(5);
    cfg["runner"] = json!({"path":".chrono-harness/bin/chrono-harness"});
    cfg["facts_git"] = json!({"tool":"git"});
    cfg["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    cfg["tools"][0]
        .as_object_mut()
        .unwrap()
        .remove("expected_version");
    cfg["canonical_check"]["profile"] = json!(".chrono-harness/check.json");
    cfg["canonical_check"]["inputs"] = json!({
        "local":{"operation":"prepare.check.local","tool":"sh","argv":["local"]},
        "ci":{"operation":"prepare.check.ci","tool":"sh","argv":["ci"]}
    });
    (raw, docs)
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn historical_definitions_and_replacements_precede_node_owner_and_method_errors() {
    let mut host = Host::new();
    let (converted, docs) = migration_documents();
    let mut raw = converted.clone();
    let original = json!({"id":"before","path":"old.sh","actions":{
        "execute":{"operation":"script.s","tool":"sh","argv":["old.sh"]}
    }});
    raw.get_mut(support::PROJECTS).unwrap()["scripts"] = json!([original]);
    for (path, value) in &raw {
        write(host.root(), path, value);
    }
    host.base = commit(host.root());
    fs::write(host.root().join("s.sh"), "fixture").unwrap();
    host.candidate = commit(host.root());
    let _ = request_fixture::sealed(&host, host.context(), false);
    fs::write(
        host.root().join(".chrono-harness/state/migration-probe"),
        "sh 4.2.1\n",
    )
    .unwrap();
    let run = |profile: &Value, historical: &Value| {
        let mut candidate = docs.clone();
        candidate.get_mut(support::WORKFLOW).unwrap()["historical_profiles"][0] = profile.clone();
        write(
            host.root(),
            ".chrono-harness/state/selector-plan.json",
            &json!({"mappings":profile["mappings"],"historical":historical,"values":converted}),
        );
        chrono_judge_registration::interpret(
            host.root(),
            &host.base,
            &host.candidate,
            support::CONFIG,
            raw.clone(),
            candidate,
            &Default::default(),
        )
        .map(|(_, _, view)| view)
    };

    let mut profile = docs[support::WORKFLOW]["historical_profiles"][0].clone();
    let record = json!({"collection":"scripts","id":"before","definition":original,"nodes":["script:before"]});
    let source =
        json!({"owner":"script:before","operation":"script.s","tool":"sh","argv":["old.sh"]});
    let target = json!({"owner":"script:s","operation":"script.s","tool":"sh","argv":["s.sh"]});
    let replacement = json!({"from":source,"to":target,"reason":"move the registered script"});
    let script = json!({"from":"script:before","to":"script:s"});
    let owner = json!({"from":"owner:before","to":"owner:s"});
    let history = json!({"script:before":[["script:before",original]]});
    let invalid = "E_MIGRATION: method replacement must bind original and unique candidate methods with an explicit owner mapping";
    profile["legacy_records"] = json!([record]);
    profile["legacy_records"][0]["definition"]["path"] = json!("different.sh");
    profile["method_replacements"] = json!([replacement]);
    assert_eq!(
        run(&profile, &json!({})).unwrap_err(),
        "E_MIGRATION: historical definition mismatch"
    );
    profile["legacy_records"][0] = record.clone();
    assert_eq!(
        run(&profile, &json!({})).unwrap_err(),
        "E_MIGRATION: lost historical definition"
    );
    assert_eq!(run(&profile, &history).unwrap_err(), invalid);

    profile["mappings"] = json!([script, owner]);
    profile["legacy_records"] = json!([record, record]);
    assert_eq!(run(&profile, &history).unwrap_err(), invalid);
    profile["legacy_records"][1]["definition"]["id"] = json!("invalid");
    assert_eq!(
        run(&profile, &history).unwrap_err(),
        "E_MIGRATION: historical definition mismatch"
    );
    profile["legacy_records"] = json!([record]);
    profile["method_replacements"][0]["from"]["argv"] = json!(["wrong.sh"]);
    assert_eq!(run(&profile, &history).unwrap_err(), invalid);
    profile["method_replacements"][0] = replacement.clone();
    profile["method_replacements"][0]["to"]["argv"] = json!(["wrong.sh"]);
    assert_eq!(run(&profile, &history).unwrap_err(), invalid);

    profile["method_replacements"] = json!([]);
    profile["mappings"] = json!([script, script]);
    assert_eq!(
        run(&profile, &history).unwrap_err(),
        "E_MIGRATION: missing/ambiguous mapping to unique candidate identity"
    );
    profile["mappings"] = json!([script]);
    assert_eq!(
        run(&profile, &history).unwrap_err(),
        "E_MIGRATION: missing retired owner mapping"
    );
    profile["mappings"] = json!([script, owner]);
    assert_eq!(
        run(&profile, &history).unwrap_err(),
        "E_MIGRATION: historical method changed without supported mapping"
    );
    profile["method_replacements"] = json!([replacement]);
    let view = run(&profile, &history).unwrap();
    assert_eq!(view["historical"], history);
    assert_eq!(
        view["conversion"]["output"]["mappings"],
        profile["mappings"]
    );
    assert_eq!(view["base"], json!(converted));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn migration_validator_defers_only_its_dependencies() {
    use chrono_judge_registration::downstream_validator;
    let mut docs = support::values();
    let registration = support::load(&docs);
    assert!(!downstream_validator(&registration, "filemap"));
    docs.get_mut(support::JUDGES).unwrap()["migration_validator"] = json!("filemap");
    let filemap = support::load(&docs);
    assert!(downstream_validator(&filemap, "registration"));
    assert!(!downstream_validator(&filemap, "filemap"));
    assert!(!downstream_validator(&filemap, "absent"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_conversion_replays_nonempty_unit_and_rejects_first_bad_receipt() {
    use chrono_judge_registration::{views, wire};

    let mut host = Host::new();
    let (raw, mut docs) = migration_documents();
    for (path, value) in &raw {
        write(host.root(), path, value);
    }
    host.base = commit(host.root());
    let path = ".chrono-harness/state/one.json";
    let manifest = ".chrono-harness/state/manifest.json";
    let cfg = docs.get_mut(support::CONFIG).unwrap();
    cfg["environment"]["inherit"] = json!([]);
    cfg["environment"]["inputs"] =
        json!([{"id":"shell","location":"/bin/sh","presence":"present"}]);
    cfg["execution_units"] = json!({
        "units":{"one":{"tests":[],"report_path":path}},
        "shared_operations":{},"collection_limits":{"manifest_bytes":1024,"report_bytes":1048576},
        "report_path":".chrono-harness/state/collected.json"
    });
    for (name, value) in &docs {
        write(host.root(), name, value);
    }
    fs::write(host.root().join("s.sh"), "fixture").unwrap();
    host.candidate = commit(host.root());
    let sealed = request_fixture::sealed(&host, host.context(), false);
    let with_scope = |scope| {
        let mut request = sealed.clone();
        request["scope"] = scope;
        request.as_object_mut().unwrap().remove("request_id");
        request["request_id"] = json!(wire::digest(&request).unwrap());
        request
    };
    let unit = with_scope(json!({"kind":"unit","unit":"one"}));
    let collect: wire::Request =
        serde_json::from_value(with_scope(json!({"kind":"collect","manifest":manifest}))).unwrap();
    let probe = host.root().join(".chrono-harness/state/migration-probe");
    fs::write(&probe, "sh 4.2.1\n").unwrap();
    write(
        host.root(),
        ".chrono-harness/state/selector-plan.json",
        &json!({"mappings":[],"historical":{},"values":raw}),
    );
    let (_, _, view) = views(&serde_json::from_value(unit.clone()).unwrap()).unwrap();
    assert_eq!(view["conversion"]["output"]["values"], json!(raw));
    assert_eq!(
        view["conversion"]["process"]["argv"],
        json!(["/bin/sh", "s.sh"])
    );
    fs::remove_file(&probe).unwrap();
    let replay = |original: &Value, conversion: &Value| {
        let report = json!({"request":original,"judges":[{"id":"registration",
            "response":{"request_id":original["request_id"],"outputs":{"registration_view":{"conversion":conversion}}}}]});
        let bytes = serde_json::to_vec(&report).unwrap();
        fs::write(host.root().join(path), &bytes).unwrap();
        write(
            host.root(),
            manifest,
            &json!({"schema":"chrono-full-collection/v1",
            "reports":[{"unit":"one","path":path,"sha256":wire::sha256(&bytes)}]}),
        );
        views(&collect).map(|(_, _, selected)| selected)
    };
    let retained = &view["conversion"];
    let selected = replay(&unit, retained).unwrap();
    assert_eq!(selected["conversion"], *retained);
    assert_eq!(selected["base"], view["base"]);
    let mut broken = retained.clone();
    broken["tool"]["version"]["stdout_sha256"] = json!("0".repeat(64));
    broken["process"]["stdout_sha256"] = json!("1".repeat(64));
    let wrong_unit = with_scope(json!({"kind":"unit","unit":"other"}));
    assert_eq!(
        replay(&wrong_unit, &broken).unwrap_err(),
        "E_COLLECTION_INPUT: original conversion bootstrap binding"
    );
    assert_eq!(
        replay(&unit, &broken).unwrap_err(),
        r#"fixture process stdout mismatch ["/bin/sh","--version"]"#
    );
    broken["tool"] = retained["tool"].clone();
    assert_eq!(
        replay(&unit, &broken).unwrap_err(),
        r#"fixture process stdout mismatch ["/bin/sh","s.sh"]"#
    );
    broken["process"] = retained["process"].clone();
    broken["input_digest"] = json!("f".repeat(64));
    assert_eq!(
        replay(&unit, &broken).unwrap_err(),
        "E_MIGRATION: retained conversion differs from declared original contract"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn collected_conversion_stops_at_the_first_invalid_original() {
    use chrono_judge_registration::{views, wire};

    let mut host = Host::new();
    let (raw, mut docs) = migration_documents();
    for (path, value) in &raw {
        write(host.root(), path, value);
    }
    host.base = commit(host.root());
    let path = ".chrono-harness/state/one.json";
    let manifest = ".chrono-harness/state/manifest.json";
    docs.get_mut(support::CONFIG).unwrap()["execution_units"] = json!({
        "units":{"one":{"tests":[],"report_path":path}},
        "shared_operations":{},"collection_limits":{"manifest_bytes":1024,"report_bytes":1024},
        "report_path":".chrono-harness/state/collected.json"
    });
    for (name, value) in &docs {
        write(host.root(), name, value);
    }
    host.candidate = commit(host.root());
    let mut request = request_fixture::sealed(&host, host.context(), false);
    request["scope"] = json!({"kind":"collect","manifest":manifest});
    request.as_object_mut().unwrap().remove("request_id");
    request["request_id"] = json!(wire::digest(&request).unwrap());
    let request: wire::Request = serde_json::from_value(request).unwrap();
    let run = |reports: Value| {
        write(
            host.root(),
            manifest,
            &json!({"schema":"chrono-full-collection/v1","reports":reports}),
        );
        views(&request)
            .err()
            .expect("missing or invalid retained conversion")
    };
    let save = |records: Value| {
        let bytes = serde_json::to_vec(&json!({"judges":records})).unwrap();
        fs::write(host.root().join(path), &bytes).unwrap();
        json!({"unit":"one","path":path,"sha256":wire::sha256(&bytes)})
    };
    let absent = json!({"unit":"missing","path":path,"sha256":"f".repeat(64)});
    let missing = save(json!([{"id":"other"}]));
    let mut stale = missing.clone();
    stale["sha256"] = json!("0".repeat(64));
    assert_eq!(
        run(json!([stale, absent])),
        "E_COLLECTION_INPUT: original report digest"
    );
    assert_eq!(
        run(json!([absent, stale])),
        "E_COLLECTION_INPUT: unregistered original unit"
    );
    assert_eq!(run(json!([missing])), "original registration");
    let empty = save(json!([
        {"id":"other"}, {"id":"registration"},
        {"id":"registration","response":{"outputs":{"registration_view":{"conversion":{}}}}}
    ]));
    assert_eq!(
        run(json!([empty])),
        "E_MIGRATION: collection lacks original conversion evidence"
    );
    assert_eq!(
        run(json!([empty, empty])),
        "E_COLLECTION_INPUT: original unit registration"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn migration_uses_the_observed_tool_for_the_selected_script() {
    let mut host = Host::new();
    fs::write(host.root().join("s.sh"), "fixture").unwrap();
    host.candidate = commit(host.root());
    let _ = request_fixture::sealed(&host, host.context(), false);
    let state = host.root().join(".chrono-harness/state");
    let (raw, docs) = migration_documents();
    write(
        host.root(),
        ".chrono-harness/state/selector-plan.json",
        &json!({"mappings":[],"historical":{},"values":raw}),
    );
    for (constrained, probe, error) in [
        (false, "sh 3.5.1\n", None),
        (true, "sh 4.2.1\n", None),
        (true, "sh 3.5.1\n", Some("script.s requires mapfile 4.0.0")),
        (false, "", Some("probe failed")),
    ] {
        fs::write(state.join("migration-probe"), probe).unwrap();
        let mut candidate = docs.clone();
        if constrained {
            candidate.get_mut(support::CONFIG).unwrap()["tools"][0]["version_requirements"] =
                json!([{"consumer":"script.s","feature":"mapfile","minimum":"4.0.0"}]);
        }
        let result = chrono_judge_registration::interpret(
            host.root(),
            &host.base,
            &host.candidate,
            support::CONFIG,
            raw.clone(),
            candidate,
            &Default::default(),
        );
        if let Some(expected) = error {
            let reason = result.err().unwrap();
            assert!(reason.contains(expected), "{reason}");
        } else {
            let (_, _, view) = result.unwrap();
            assert_eq!(view["conversion"]["tool"]["version"]["stdout"], probe);
            assert_eq!(
                view["conversion"]["input"]["schema"],
                "chrono-historical-decode/v2"
            );
            assert_eq!(
                view["conversion"]["input"]["original"],
                serde_json::to_value(&raw).unwrap()
            );
            assert!(view["conversion"]["input"].get("profile_bytes").is_none());
        }
    }
    fs::write(state.join("migration-probe"), "sh 4.2.1\n").unwrap();
    let interpret = |candidate| {
        chrono_judge_registration::interpret(
            host.root(),
            &host.base,
            &host.candidate,
            support::CONFIG,
            raw.clone(),
            candidate,
            &Default::default(),
        )
    };
    let mut duplicate = docs.clone();
    let profiles = duplicate.get_mut(support::WORKFLOW).unwrap()["historical_profiles"]
        .as_array_mut()
        .unwrap();
    let mut other = profiles[0].clone();
    other["id"] = json!("also-matches");
    profiles.push(other);
    assert_eq!(
        interpret(duplicate).err().unwrap(),
        "E_MIGRATION_PROFILE: missing/ambiguous historical profile"
    );
    let mut wrong_pair = docs.clone();
    wrong_pair.get_mut(support::WORKFLOW).unwrap()["historical_profiles"][0]["test"] = json!("s");
    assert_eq!(
        interpret(wrong_pair).err().unwrap(),
        "E_TEST_PAIR: migration script"
    );
    let mut mismatch = docs.clone();
    mismatch.get_mut(support::WORKFLOW).unwrap()["historical_profiles"][0]["mappings"] =
        json!([{"from":"old","to":"new"}]);
    assert_eq!(
        interpret(mismatch).err().unwrap(),
        "E_MIGRATION: mapping mismatch"
    );
    let mut wrong_version = docs.clone();
    wrong_version.get_mut(support::WORKFLOW).unwrap()["historical_profiles"][0]["from_versions"]
        ["filemap"] = json!(2);
    let (_, _, direct) = interpret(wrong_version).unwrap();
    assert!(direct["conversion"].is_null());
    fs::write(host.root().join("s.sh"), "changed after the snapshot").unwrap();
    assert_eq!(
        interpret(docs).err().unwrap(),
        "E_MIGRATION: decoder differs from fixed candidate"
    );
}

#[cfg(not(verus_keep_ghost))]
fn current_documents() -> support::Values {
    let mut docs = support::values();
    let cfg = docs.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(5);
    cfg["runner"] = json!({"path":".chrono-harness/bin/chrono-harness"});
    cfg["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    cfg["facts_git"] = json!({"tool":"git"});
    cfg["tools"] = json!([
        {"id":"git","program":"git","resolution":"PATH-once","version_argv":["--version"]},
        {"id":"sh","program":"sh","resolution":"PATH-once","version_argv":["--version"],
         "version_requirements":[{"consumer":"prepare.check.local","feature":"pipefail","minimum":"3.0.0"}]}
    ]);
    cfg["environment"]["inputs"] = json!([{"id":"checker","location":".chrono-harness/bin/chrono-judge-registration","presence":"present"}]);
    cfg["canonical_check"]["profile"] = json!(".chrono-harness/check.json");
    cfg["canonical_check"]["inputs"] = json!({
        "local":{"operation":"prepare.check.local","tool":"sh","argv":["local"]},
        "ci":{"operation":"prepare.check.ci","tool":"sh","argv":["ci"]}
    });
    let table = docs.get_mut(support::JUDGES).unwrap();
    table["schema_version"] = json!(2);
    for binding in table["judges"].as_array_mut().unwrap() {
        binding.as_object_mut().unwrap().remove("version");
        binding.as_object_mut().unwrap().remove("sha256");
    }
    docs
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn schema_membership_preserves_the_rejected_value_and_version_precedence() {
    use chrono_judge_registration::{Registrations, validate_projects};

    let mut docs = current_documents();
    let projects = docs.get_mut(support::PROJECTS).unwrap();
    for status in ["active", "proposed"] {
        projects["status"] = json!(status);
        validate_projects(projects).unwrap();
    }
    projects["status"] = json!("Active");
    assert_eq!(
        validate_projects(projects).unwrap_err(),
        "unsupported value Active"
    );
    projects["status"] = json!("active");
    // Only versions 3 through 5 admit facts_git. Check field errors before membership.
    let config = docs.get_mut(support::CONFIG).unwrap();
    config["schema_version"] = json!(6);
    let error = Registrations::load(&docs, support::CONFIG).err().unwrap();
    assert!(error.ends_with("unknown field facts_git"), "{error}");
    let git = docs
        .get_mut(support::CONFIG)
        .unwrap()
        .as_object_mut()
        .unwrap()
        .remove("facts_git")
        .unwrap();
    for version in [json!(0), json!(6), json!("5")] {
        let config = docs.get_mut(support::CONFIG).unwrap();
        config["schema_version"] = version;
        config["status"] = json!("unknown");
        let error = Registrations::load(&docs, support::CONFIG).err().unwrap();
        assert!(
            error.ends_with("unsupported schema_version; migration evidence required"),
            "{error}"
        );
    }
    docs.get_mut(support::CONFIG).unwrap()["schema_version"] = json!(5);
    docs.get_mut(support::CONFIG).unwrap()["facts_git"] = git;
    let error = Registrations::load(&docs, support::CONFIG).err().unwrap();
    assert!(error.ends_with("unsupported value unknown"), "{error}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn filemap_classification_flag_distinguishes_false_from_non_booleans() {
    let mut filemap = support::values().remove(support::FM).unwrap();
    filemap["schema_version"] = json!(2);
    filemap["execution_plans"] = json!({});
    let custody = |filemap: &Value| {
        let request = json!({"operation":"custody-filemap","filemap":filemap});
        chrono_judge_registration::worktree::query(request.to_string().as_bytes())
    };
    for flag in [false, true] {
        filemap["require_new_file_classification"] = json!(flag);
        custody(&filemap).unwrap();
    }
    for invalid in [json!("false"), json!(0), Value::Null] {
        filemap["require_new_file_classification"] = invalid;
        assert_eq!(custody(&filemap).unwrap_err(), "filemap: expected bool");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn current_judge_reports_missing_fields_in_order_before_unknown_fields() {
    use chrono_judge_registration::Registrations;
    let mut docs = current_documents();
    let binding = &mut docs.get_mut(support::JUDGES).unwrap()["judges"][0];
    let object = binding.as_object_mut().unwrap();
    let modes = object.remove("modes").unwrap();
    let after = object.remove("after").unwrap();
    object.insert("extra".into(), Value::Null);
    for (field, original, expected) in [
        ("modes", modes, "missing field modes"),
        ("after", after, "missing field after"),
    ] {
        let error = Registrations::load(&docs, support::CONFIG).err().unwrap();
        assert!(
            error.contains("/judges/0") && error.ends_with(expected),
            "{error}"
        );
        docs.get_mut(support::JUDGES).unwrap()["judges"][0][field] = original;
    }
    let error = Registrations::load(&docs, support::CONFIG).err().unwrap();
    assert!(error.ends_with("unknown field extra"), "{error}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retirement_requests_keep_nulls_without_inventing_replacements() {
    use chrono_judge_registration::{
        replacements, retirement_declaration, retirement_requests, validate_test_retirement,
    };
    let mut docs = support::values();
    docs.get_mut(support::WORKFLOW).unwrap()["retirements"] = json!([
        {"kind":"test","id":"a","replacement":"test:t","reason":"qualified"},
        {"kind":"test","id":"b","replacement":"t","reason":"local"},
        {"kind":"test","id":"c","replacement":null,"reason":"pair removed"},
        {"kind":"project","id":"a","replacement":"p","reason":"project moved"}
    ]);
    let regs = support::load(&docs);
    let requests = retirement_requests(&regs).unwrap();
    let mapped = replacements(&regs).unwrap();
    assert_eq!(requests.len(), 3);
    assert_eq!(mapped.len(), 2);
    for id in ["test:a", "test:b"] {
        assert_eq!(requests[id].as_deref(), Some("test:t"));
        assert_eq!(mapped[id], "test:t");
    }
    assert_eq!(requests["test:c"], None);
    assert_eq!(
        retirement_declaration(&regs, "project", "a").unwrap()["replacement"],
        "p"
    );
    assert_eq!(
        retirement_declaration(&regs, "test", "missing").unwrap_err(),
        "E_RETIREMENT: missing/ambiguous test:missing"
    );
    for node in ["project:p", "test:t", "test:absent"] {
        assert_eq!(
            validate_test_retirement(&regs, &regs, node).unwrap_err(),
            format!("E_RETIREMENT: test is not a removed baseline identity: {node}")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn conversion_tool_decode_requires_a_named_record() {
    use chrono_judge_registration::reused_tools;
    let mut view = json!({"conversion":{"tool":{"malformed":true}}});
    assert!(reused_tools(&view).unwrap().is_empty());
    view["conversion"]["tool_id"] = json!("decoder");
    assert!(reused_tools(&view).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn conversion_replays_original_schedule_and_propagates_process_mismatches() {
    use chrono_judge_registration::{Registrations, replay_conversion_request};
    let docs = current_documents();
    let candidate = Registrations::load(&docs, support::CONFIG).unwrap();
    let image = "/installation/judge";
    let digest = sha256(b"judge");
    let request = json!({"judge_id":"registration","observations":{"registry_bindings":{"candidate":"path"}}});
    let probe = json!({"executable":image,"argv":[image,"--version"],"sha256":digest,
        "cwd":"/host","environment":{},"stdin_sha256":sha256(b""),"exit_code":0});
    let report = json!({"request":request,"judges":[
        {"id":"registration","process":{"executable":image,"sha256":digest,
            "argv":[image,"--protocol","chrono-judge/v1"],"cwd":"/host","environment":{},
            "stdin_sha256":wire::digest(&request).unwrap(),"judge_version_process":probe}},
        {"id":"local","process":{"executable":"/host/local"}}
    ]});
    let replay = |source: &Value| {
        replay_conversion_request(source, &candidate, |query| {
            assert_eq!(query["operation"], "retained-judges");
            assert_eq!(query["judge"], "registration");
            assert_eq!(query["request"], request);
            assert_eq!(query["bindings"], docs[support::JUDGES]["judges"]);
            assert_eq!(query["records"], source["judges"]);
            let process = &query["records"][0]["process"];
            if process["judge_version_process"] != probe {
                return Err("E_RETAINED_JUDGES: version process mismatch".into());
            }
            assert!(
                query["records"][1]["process"]
                    .get("judge_version_process")
                    .is_none()
            );
            Ok(json!({"request":request,"status":"pass"}))
        })
    };
    assert_eq!(replay(&report).unwrap(), request);
    let mut missing = report.clone();
    missing["judges"][0]["process"]
        .as_object_mut()
        .unwrap()
        .remove("judge_version_process");
    assert_eq!(
        replay(&missing).unwrap_err(),
        "E_RETAINED_JUDGES: version process mismatch"
    );
    missing["judges"][0]["judge_version_process"] = probe.clone();
    assert!(replay(&missing).is_err());
    for field in [
        "sha256",
        "executable",
        "argv",
        "cwd",
        "environment",
        "stdin_sha256",
    ] {
        let mut altered = report.clone();
        altered["judges"][0]["process"]["judge_version_process"][field] = json!("substitution");
        assert_eq!(
            replay(&altered).unwrap_err(),
            "E_RETAINED_JUDGES: version process mismatch"
        );
    }
    for reply in [json!({}), json!({"request":{"judge_id":"other"}})] {
        assert_eq!(
            replay_conversion_request(&report, &candidate, |_| Ok(reply)).unwrap_err(),
            "E_COLLECTION_INPUT: original registration request"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn current_declarations_reject_installation_identity_at_every_entry() {
    use chrono_judge_registration::Registrations;
    let docs = current_documents();
    let load = |data: &support::Values| Registrations::load(data, support::CONFIG);
    load(&docs).unwrap();
    for (document, pointer, field, value) in [
        (support::CONFIG, "/runner", "sha256", Value::Null),
        (support::CONFIG, "/runner", "version", json!("1.2.3")),
        (support::CONFIG, "/tools/0", "expected_version", Value::Null),
        (support::CONFIG, "/tools/0", "size", json!(45)),
        (support::CONFIG, "/environment/inputs/0", "length", json!(1)),
        (
            support::CONFIG,
            "/environment/inputs/0",
            "sha256",
            json!("a".repeat(64)),
        ),
        (
            support::CONFIG,
            "/environment/inputs/0",
            "build_id",
            json!("id"),
        ),
        (
            support::JUDGES,
            "/judges/0",
            "sha256",
            json!("b".repeat(64)),
        ),
        (support::JUDGES, "/judges/1", "version", Value::Null),
    ] {
        let mut mutated = docs.clone();
        mutated
            .get_mut(document)
            .unwrap()
            .pointer_mut(pointer)
            .unwrap()[field] = value;
        let err = load(&mutated)
            .err()
            .expect("forbidden installation identity");
        assert!(
            err.contains(document) && err.contains(pointer) && err.contains(field),
            "{err}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn v4_tool_requirements_name_a_feature_and_a_consumer_of_that_tool() {
    use chrono_judge_registration::Registrations;
    let mut docs = support::values();
    support::script_pair(&mut docs, "st");
    let cfg = docs.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(4);
    cfg["facts_git"] = json!({"tool":"git"});
    cfg["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    cfg["canonical_check"]["profile"] = json!(".chrono-harness/check.json");
    cfg["canonical_check"]["inputs"] = json!({
        "local":{"operation":"prepare.check.local","tool":"sh","argv":["local"]},
        "ci":{"operation":"prepare.check.ci","tool":"sh","argv":["ci"]}
    });
    cfg["tools"] = json!([
        {"id":"git","program":"git","resolution":"PATH-once","version_argv":["--version"]},
        {"id":"sh","program":"sh","resolution":"PATH-once","version_argv":["--version"]}
    ]);
    let load = |docs: &support::Values| Registrations::load(docs, support::CONFIG);
    load(&docs).unwrap();
    let cfg = docs.get_mut(support::CONFIG).unwrap();
    cfg["tools"][0]["version_requirements"] = json!([
        {"consumer":"facts_git","feature":"switch","minimum":"2.23.0"}
    ]);
    cfg["tools"][1]["version_requirements"] = json!([
        {"consumer":"prepare.check.local","feature":"pipefail","minimum":"3.0.0"},
        {"consumer":"prepare.check.ci","feature":"pipefail","minimum":"3.0.0"},
        {"consumer":"execute.t","feature":"mapfile","minimum":"4.0.0"},
        {"consumer":"script.s","feature":"mapfile","minimum":"4.0.0"}
    ]);
    load(&docs).unwrap();
    let mut ordered = docs.clone();
    let requirements =
        &mut ordered.get_mut(support::CONFIG).unwrap()["tools"][1]["version_requirements"];
    requirements.as_array_mut().unwrap().swap(0, 2);
    load(&ordered).unwrap();
    let requirements =
        &mut ordered.get_mut(support::CONFIG).unwrap()["tools"][1]["version_requirements"];
    requirements[1]["consumer"] = json!("first.unknown");
    requirements[3]["consumer"] = json!("later.unknown");
    let error = load(&ordered).err().unwrap();
    assert!(error.contains("version consumer first.unknown"), "{error}");
    let mut duplicate = docs.clone();
    duplicate.get_mut(support::PROJECTS).unwrap()["scripts"][1]["actions"]["execute"]["operation"] =
        json!("script.s");
    let error = load(&duplicate).err().unwrap();
    assert!(
        error.contains("version consumer script.s does not name a unique action"),
        "{error}"
    );
    let mut wrong = docs.clone();
    wrong.get_mut(support::CONFIG).unwrap()["tools"][0]["version_requirements"][0]["consumer"] =
        json!("prepare.check.ci");
    let error = load(&wrong).err().unwrap();
    assert!(
        error.contains("version consumer prepare.check.ci does not name a unique action"),
        "{error}"
    );
    for (field, value) in [
        ("consumer", "unregistered"),
        ("consumer", "facts_git"),
        ("feature", " "),
        ("minimum", "3"),
        ("minimum", "3.1.-1"),
        ("minimum", "3.1.0.0"),
        ("unknown", "1"),
    ] {
        let mut bad = docs.clone();
        bad.get_mut(support::CONFIG).unwrap()["tools"][1]["version_requirements"][0][field] =
            json!(value);
        assert!(load(&bad).is_err(), "{field}={value}");
    }
    let mut bad = docs.clone();
    bad.get_mut(support::CONFIG).unwrap()["tools"][0]["expected_version"] = json!("git 2.23.0");
    assert!(load(&bad).is_err());
    let mut bad = docs.clone();
    bad.get_mut(support::CONFIG).unwrap()["tools"][0]["version_requirements"][0]["consumer"] =
        json!("execute.t");
    assert!(load(&bad).is_err());
    let mut bad = support::values();
    bad.get_mut(support::CONFIG).unwrap()["tools"][0]
        .as_object_mut()
        .unwrap()
        .remove("expected_version");
    assert!(load(&bad).is_err());
}

#[test]
fn capture_plan_binds_the_input_set_and_rejects_unregistered_units() {
    let mut values = support::values();
    values.get_mut(support::CONFIG).unwrap()["environment"]["inputs"] = json!([
        {"id":"sdk","location":"sdk.txt","sha256":"a".repeat(64)}
    ]);
    let mut input = json!({"config":support::CONFIG,"documents":values});
    let query = |v: &Value| {
        chrono_judge_registration::inputs::capture_plan(serde_json::to_vec(v).unwrap().as_slice())
    };
    let plan = query(&input).unwrap();
    assert_eq!(
        plan,
        json!({"effective_config":support::CONFIG,"schema":"chrono-input-snapshot/v1",
                             "required":["sdk"],"selection":null})
    );
    input["required"] = json!(["sdk"]);
    assert_eq!(query(&input).unwrap(), plan);
    input["required"] = json!(["unknown", "zzz", "sdk"]);
    assert_eq!(
        query(&input).unwrap_err(),
        "E_CAPTURE_PLAN: unknown endpoint input unknown"
    );
    input["required"] = json!(["unknown"]);
    assert!(
        query(&input)
            .unwrap_err()
            .contains("unknown endpoint input unknown")
    );
    input["unit"] = json!("ci");
    input["required"] = json!([]);
    assert!(query(&input).unwrap_err().contains("mutually exclusive"));
    input.as_object_mut().unwrap().remove("required");
    input["unit"] = json!("missing");
    assert!(query(&input).is_err());
    input["documents"]
        .as_object_mut()
        .unwrap()
        .remove(support::PROJECTS);
    assert!(query(&input).is_err());
}

#[test]
fn plan_declarations_keep_unselected_bounds_duplicate_methods_and_their_original_errors() {
    let plan = json!({"operations":["shared","run"],"timeout_seconds":60,"output_limit_bytes":4096,
        "operation_bounds":{"shared":{"timeout_seconds":9,"output_limit_bytes":512}}});
    let projects = json!({"projects":[{"id":"p","actions":{"build":{"operation":"shared","tool":"cargo","argv":["build"]}}}],
        "scripts":[{"id":"s","actions":{"execute":{"operation":"shared","tool":"sh","argv":["s.sh"]}}}]});
    let mut query =
        json!({"filemap":{"execution_plans":{"test:fixture":plan}},"projects":projects});
    let read = |q: &Value| {
        chrono_judge_registration::execution::plan_declarations(q.to_string().as_bytes())
    };
    let result = read(&query).unwrap();
    assert_eq!(result["plans"]["test:fixture"], plan);
    assert_eq!(
        result["methods"]["Ok"]["shared"],
        json!([
        {"owner":"project:p","operation":"shared","tool":"cargo","argv":["build"]},
        {"owner":"script:s","operation":"shared","tool":"sh","argv":["s.sh"]}])
    );
    query["projects"] = json!({});
    assert_eq!(
        read(&query).unwrap()["methods"]["Err"],
        "projects collection missing"
    );
    query["filemap"]["execution_plans"]["test:fixture"]["operations"] = json!([]);
    assert_eq!(
        read(&query).unwrap_err(),
        "E_EXECUTION_PLAN: invalid operations or bounds: test:fixture"
    );
}

#[test]
fn execution_plan_queries_enforce_operation_identity_and_both_resource_limits() {
    use chrono_judge_registration::PROJECTS_INPUT_LIMIT as LIMIT;
    use chrono_judge_registration::execution::plan_declarations;
    let max = json!({"timeout_seconds":u64::MAX,"output_limit_bytes":LIMIT});
    let min = json!({"timeout_seconds":1,"output_limit_bytes":1});
    let plan = json!({"operations":["a","b"], "timeout_seconds":1, "output_limit_bytes":LIMIT,
        "operation_bounds":{"b":max,"a":min}});
    let read = |plans: Value| {
        let q =
            json!({"filemap":{"execution_plans":plans}, "projects":{"projects":[],"scripts":[]}});
        plan_declarations(q.to_string().as_bytes())
    };
    let result = read(json!({"test:ok":plan})).unwrap();
    assert_eq!(result["plans"]["test:ok"], plan);
    for (field, invalid) in [
        ("operations", json!([])),
        ("operations", json!(["a", ""])),
        ("operations", json!(["a", "b", "a"])),
        ("timeout_seconds", json!(0)),
        ("output_limit_bytes", json!(0)),
        ("output_limit_bytes", json!(LIMIT + 1)),
        ("operation_bounds", json!({"c":min})),
        (
            "operation_bounds",
            json!({"a":{"timeout_seconds":0,"output_limit_bytes":1}}),
        ),
        (
            "operation_bounds",
            json!({"b":{"timeout_seconds":1,"output_limit_bytes":0}}),
        ),
        (
            "operation_bounds",
            json!({"b":{"timeout_seconds":1,"output_limit_bytes":LIMIT+1}}),
        ),
    ] {
        let mut candidate = plan.clone();
        candidate[field] = invalid;
        // The earlier invalid plan wins over the later invalid plan name.
        let err = read(json!({"test:a":candidate,"z":plan})).unwrap_err();
        assert_eq!(
            err, "E_EXECUTION_PLAN: invalid operations or bounds: test:a",
            "{field}"
        );
        let err = read(json!({"bad":candidate,"test:a":candidate})).unwrap_err();
        assert_eq!(err, "E_EXECUTION_PLAN: invalid plan bad", "{field}");
    }
}

#[test]
fn classification_preparation_consumes_each_endpoint_and_starts_only_admitted_selectors() {
    use chrono_judge_registration::classification_inputs::query;
    let mut host = Host::new();
    let config = ".chrono-harness/config.json";
    let rules = json!([{"path":config,"pointers":["/protocol"],"on":"add-modify-delete"}]);
    host.edit(config, |value| {
        value["semantic_fields"] = rules.clone();
        value["protocol"]["timeout_seconds"] = json!(17);
        value["protocol"]["stdout_limit_bytes"] = json!(455);
    });
    let mut req = request_fixture::sealed(&host, host.context(), false);
    req.as_object_mut().unwrap().remove("request_id");
    req["impact"] = json!({"request":"impact"});
    req["prior_results"] = json!([
        {"protocol":wire::PROTOCOL,"request_id":"earlier","judge_id":"filemap","status":"pass",
         "findings":[],"evidence":[],"outputs":{"impact":1}},
        {"protocol":wire::PROTOCOL,"request_id":"earlier","judge_id":"cost","status":"pass",
         "findings":[],"evidence":[],"outputs":{"costs":2}},
        {"protocol":wire::PROTOCOL,"request_id":"earlier","judge_id":"another","status":"warn",
         "findings":[],"evidence":[],"outputs":{"impact":null,"additional":0}}
    ]);
    req["request_id"] = json!(wire::digest(&req).unwrap());
    let request = serde_json::from_value(req.clone()).unwrap();
    let state = host.root().join(".chrono-harness/state");
    let selector = state.join("selector");
    fs::write(&selector, b"selector bytes").unwrap();
    let observed = state.join("selector-observed.json");
    let plan = json!({"base":[config],"candidate":[config],"context":{"selected":true}});
    fs::write(
        state.join("selector-plan.json"),
        serde_json::to_vec(&plan).unwrap(),
    )
    .unwrap();
    let error = query(&request, Path::new("relative-selector"));
    assert_eq!(
        error["result"]["Err"],
        "E_PROTOCOL: classification selector must be an absolute path"
    );
    assert!(!observed.exists());
    let reply = query(&request, &selector);
    let result = &reply["result"]["Ok"];
    assert!(result.is_object(), "{reply}");
    let executed: Value = serde_json::from_slice(&fs::read(&observed).unwrap()).unwrap();
    assert_eq!(
        executed["header"],
        json!({"program":selector, "args":["plan-classification-v1"],
        "env":req["observations"]["environment"]["effective"],"timeout_seconds":17,
        "output_limit_bytes":455,"expected_sha256":wire::sha256(b"selector bytes")})
    );
    let old: Value =
        serde_json::from_slice(&request_fixture::blob(host.root(), &host.base, config)).unwrap();
    assert_eq!(result["before"][config], old);
    assert_eq!(result["after"][config]["semantic_fields"], rules);
    assert_eq!(result["context"], plan["context"]);
    assert_eq!(result["base"]["semantic_fields"], old["semantic_fields"]);
    assert_eq!(result["candidate"]["semantic_fields"], rules);
    assert_eq!(
        executed["payload"],
        json!({"base":result["base"],"candidate":result["candidate"],
        "delta":req["delta"],"impact":req["impact"],"prior_impacts":[1,null],"prior_costs":[2],
        "binding":{"base":host.base,"candidate":host.candidate,"candidate_tree":req["candidate"]["tree"],
        "registry_digest":req["registries"]["digest"],"context_digest":req["context"]["sha256"]}})
    );
    use chrono_judge_registration::classification_inputs::query_transport;
    let mut large = plan.clone();
    large["context"]["detail"] = json!("Ω".repeat(1024));
    fs::write(
        state.join("selector-plan.json"),
        serde_json::to_vec(&large).unwrap(),
    )
    .unwrap();
    let negotiated = query_transport(&request, &selector, true);
    assert_eq!(
        negotiated["result"]["Ok"]["context"], large["context"],
        "{negotiated}"
    );
    assert_eq!(negotiated["outputs"], reply["outputs"]);
    let mut recorded: Value = serde_json::from_slice(&fs::read(&observed).unwrap()).unwrap();
    let offer = recorded["header"]["env"]
        .as_object_mut()
        .unwrap()
        .remove(chrono_bulk::ENV)
        .unwrap();
    let offer: Value = serde_json::from_str(offer.as_str().unwrap()).unwrap();
    assert_eq!(offer["operation"], "plan-classification-v1");
    assert_eq!(offer["pipe_request"], 455);
    assert_eq!(offer["pipe_response"], 455);
    assert!(offer["request_bytes"].as_u64().unwrap() > 455);
    assert!(!Path::new(offer["directory"].as_str().unwrap()).exists());
    assert_eq!(recorded, executed);
    fs::write(state.join("selector-plan.json"), b"{").unwrap();
    for (receipt, expected) in [
        (json!([7, "launch failure", "ignored"]), "launch failure"),
        (json!([7, null, "  rejected\r\n"]), "  rejected"),
        (
            json!([-1, null, " \n"]),
            "classification selector exited -1",
        ),
    ] {
        fs::write(state.join("selector-exit.json"), receipt.to_string()).unwrap();
        let failed = query(&request, &selector);
        assert_eq!(failed["result"]["Err"], expected);
        assert_eq!(failed["outputs"], reply["outputs"]);
        assert_eq!(query_transport(&request, &selector, true), failed);
    }
    fs::remove_file(state.join("selector-exit.json")).unwrap();
    let invalid = query(&request, &selector);
    assert!(invalid["result"]["Err"].as_str().unwrap().contains("EOF"));
    assert_eq!(invalid["outputs"], reply["outputs"]);
    fs::remove_file(&observed).unwrap();
    for (time, size, first) in [
        (json!(0), json!(-1), "timeout_seconds"),
        (json!(1), json!(0), "stdout_limit_bytes"),
    ] {
        host.edit(config, |value| {
            value["protocol"]["timeout_seconds"] = time;
            value["protocol"]["stdout_limit_bytes"] = size;
        });
        let r =
            serde_json::from_value(request_fixture::sealed(&host, host.context(), false)).unwrap();
        let rejected = query(&r, Path::new("also-relative"));
        let error = rejected["result"]["Err"].as_str().unwrap();
        assert!(
            error.ends_with(&format!("invalid protocol {first}")),
            "{error}"
        );
        assert!(!observed.exists());
    }
}

#[test]
fn classification_documents_read_only_missing_selected_paths() {
    use chrono_judge_registration::classification_inputs::documents;
    let present = ["converted", "extra"].into();
    let known = json!({"converted":{"interpreted":true}});
    let mut read = vec![];
    let selected = vec!["converted".into(), "extra".into()];
    let result = documents(&selected, &present, &known, |p| {
        read.push(p.to_string());
        Ok(br#"{"source":"Git"}"#.to_vec())
    })
    .unwrap();
    assert_eq!(result["converted"], json!({"interpreted":true}));
    assert_eq!(result["extra"], json!({"source":"Git"}));
    assert_eq!(read, ["extra"]);
    for denied in [
        vec!["unselected".into()],
        vec!["converted".into(), "converted".into()],
    ] {
        assert!(documents(&denied, &present, &known, |_| panic!("unexpected Git read")).is_err());
    }
    let error = documents(&["extra".into()], &present, &known, |_| {
        Ok(br#"{"a":0,"a":1}"#.to_vec())
    })
    .unwrap_err();
    assert!(error.starts_with("E_SEMANTIC_INPUT: extra: duplicate JSON member"));
    let mut paths = Vec::new();
    let error = documents(&selected, &present, &json!({}), |path| {
        paths.push(path.to_string());
        Err("missing base blob".into())
    })
    .unwrap_err();
    assert_eq!(error, "missing base blob");
    assert_eq!(paths, ["converted"]);
    let invalid = |present| {
        documents(&["../bad".into()], &present, &known, |_| {
            panic!("invalid path reached Git")
        })
        .unwrap_err()
    };
    assert_eq!(
        invalid(Default::default()),
        "E_SEMANTIC_INPUT: invalid selected document ../bad"
    );
    assert!(invalid(["../bad"].into()).contains("relative path"));
}

#[test]
fn input_profile_keeps_credentials_out_of_snapshots_and_validates_optional_units() {
    let config = serde_json::json!({"schema_version":4,"environment":{"inherit":["PATH","TOKEN"],"values":{},"credential_environment":["TOKEN"]},"execution_units":"malformed"});
    let query = |config: &serde_json::Value, inspect| {
        let q = serde_json::json!({"config":config,"inspect_execution_units":inspect});
        chrono_judge_registration::inputs::input_profile(serde_json::to_vec(&q).unwrap().as_slice())
    };
    assert_eq!(
        query(&config, false).unwrap(),
        serde_json::json!({"credential_environment":["TOKEN"],"has_execution_units":null})
    );
    assert!(query(&config, true).is_err());
    let environment = |observed| chrono_judge_registration::inputs::environment(&config, &observed);
    let mut overlap = config.clone();
    overlap["environment"]["values"] = json!({"PATH":"fixed"});
    let merge =
        |snapshot: Value| chrono_judge_registration::inputs::environment(&overlap, &snapshot);
    assert_eq!(
        merge(json!({"PATH":"inherited", "TOKEN":null})).unwrap()["PATH"],
        "fixed"
    );
    assert_eq!(
        merge(json!({"TOKEN":null})).unwrap_err(),
        "missing retained environment variable PATH"
    );
    assert_eq!(
        merge(json!({"EXTRA":"", "PATH":false})).unwrap_err(),
        "unregistered retained environment variable EXTRA"
    );
    let empty = environment(json!({"PATH":"", "TOKEN":null})).unwrap();
    assert_eq!(empty["PATH"], "");
    assert!(!empty.contains_key("TOKEN"));
    for invalid in [
        json!({"PATH":null}),
        json!({"PATH":null, "TOKEN":""}),
        json!({"PATH":"", "TOKEN":false}),
    ] {
        assert_eq!(
            environment(invalid).unwrap_err(),
            "acquisition credentials cannot be retained as business environment inputs"
        );
    }
    assert_eq!(
        environment(json!({"PATH":false, "TOKEN":""})).unwrap_err(),
        "environment must distinguish absent/null and string (including empty)"
    );
    assert_eq!(
        environment(json!({"EXTRA":null})).unwrap_err(),
        "unregistered retained environment variable EXTRA"
    );
    let mut missing = config.clone();
    missing.as_object_mut().unwrap().remove("execution_units");
    assert_eq!(query(&missing, true).unwrap()["has_execution_units"], false);
    missing["environment"]["credential_environment"] = serde_json::json!(["UNDECLARED"]);
    assert!(
        query(&missing, false)
            .unwrap_err()
            .contains("invalid acquisition credential environment binding")
    );
}

#[test]
fn checked_documents_return_the_admitted_policy_and_reject_a_missing_registry() {
    let mut documents = support::values();
    let check = |documents: &support::Values| {
        let bytes =
            serde_json::to_vec(&json!({"entry":support::CONFIG,"documents":documents})).unwrap();
        chrono_judge_registration::check_documents(bytes.as_slice())
    };
    assert_eq!(check(&documents).unwrap(), support::CONFIG);
    let order = [
        (support::JUDGES, "judges:"),
        (support::PROJECTS, "projects:"),
        (support::FM, "filemap:"),
        (support::WORKFLOW, "workflow:"),
    ];
    let mut damaged = documents.clone();
    for (path, _) in order {
        damaged.get_mut(path).unwrap()["unknown"] = json!(true);
    }
    for (path, expected) in order {
        let error = check(&damaged).unwrap_err();
        assert!(error.starts_with(expected), "{path}: {error}");
        damaged.insert(path.to_owned(), documents[path].clone());
    }
    documents.remove(support::WORKFLOW);
    assert_eq!(check(&documents).unwrap_err(), "missing registry bytes");
}

#[test]
fn registration_passes_source_declarations_and_optional_contracts_to_the_installed_owner() {
    let mut filemap = support::values().remove(support::FM).unwrap();
    let file = json!({"path":"declaration.rs","owner":"host","surface":"product","cost":"unknown","edges":[],
        "verification":{"role":"data","roots":[]}});
    filemap["files"].as_array_mut().unwrap().push(file);
    let custody = |filemap: &Value| {
        let request = json!({"operation":"custody-filemap","filemap":filemap});
        chrono_judge_registration::worktree::query(request.to_string().as_bytes())
    };
    assert!(custody(&filemap).is_ok());
    filemap["files"].as_array_mut().unwrap().last_mut().unwrap()["verification"]["role"] =
        json!("program");
    assert!(
        custody(&filemap)
            .unwrap_err()
            .contains("declaration.rs: source declaration rejected by fixture")
    );

    let mut projects = support::values().remove(support::PROJECTS).unwrap();
    let contract = json!({"version":"fixture","commit":"valid"});
    projects["projects"][0]["actions"]["execute"]["output_contract"] = contract.clone();
    let methods = chrono_judge_registration::execution::methods(&projects).unwrap();
    assert_eq!(
        methods["execute.p"][0].output_contract.as_ref(),
        Some(&contract)
    );
    projects["projects"][0]["actions"]["execute"]["output_contract"]["commit"] = json!("");
    assert!(
        chrono_judge_registration::execution::methods(&projects)
            .unwrap_err()
            .contains("output contract rejected by fixture")
    );
}

#[test]
fn input_queries_reject_duplicate_registration_members_before_planning() {
    let profile =
        br#"{"config":{"environment":null,"environment":{}},"inspect_execution_units":false}"#;
    let err = chrono_judge_registration::inputs::input_profile(profile.as_slice()).unwrap_err();
    assert!(err.contains("duplicate JSON member environment"), "{err}");

    for (documents, key) in [
        (r#"{"config.json":null,"config.json":{}}"#, "config.json"),
        (
            r#"{"config.json":{"environment":null,"environment":{}}}"#,
            "environment",
        ),
    ] {
        let input = format!(r#"{{"config":"config.json","documents":{documents}}}"#);
        let err = chrono_judge_registration::inputs::capture_plan(input.as_bytes()).unwrap_err();
        assert!(
            err.contains(&format!("duplicate JSON member {key}")),
            "{err}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fresh_base_and_delta_require_only_checkout_files() {
    use chrono_judge_registration::inputs::{
        capture_plan_at, collection_required_files, endpoint_required_files,
    };
    let mut docs = current_documents();
    let cfg = docs.get_mut(support::CONFIG).unwrap();
    cfg["environment"]["inputs"] = json!([
        {"id":"book","location":"book.env","presence":"present"},
        {"id":"host","location":"/opt/bin/compiler","presence":"present"},
        {"id":"optional","location":"/opt/bin/optional","presence":"absent"}
    ]);
    cfg["execution_units"] = json!({"units":{
        "one":{"tests":["test:t"],"report_path":".chrono-harness/state/one.json"}
    },"shared_operations":{},"collection_limits":{"manifest_bytes":1024,"report_bytes":1024},
       "report_path":".chrono-harness/state/collected.json"});
    let map = docs.get_mut(support::FM).unwrap();
    map["schema_version"] = json!(2);
    map["execution_plans"] = json!({
        "test:t":{"operations":["execute.t"],"timeout_seconds":1,"output_limit_bytes":1024}
    });
    for id in ["input:book", "input:host", "input:optional"] {
        map["project_edges"]
            .as_array_mut()
            .unwrap()
            .push(support::edge(id, "test-execution", "test:t"));
    }
    let r = support::load(&docs);
    let unit = chrono_judge_registration::wire::Scope::Unit { unit: "one".into() };
    let selected = ["test:t".to_owned()].into_iter().collect();
    for (name, expected) in [
        ("base", json!(["book"])),
        ("candidate", json!(["book", "host", "optional"])),
    ] {
        for scope in [None, Some(&unit)] {
            assert_eq!(
                json!(endpoint_required_files(name, &r, &r, scope).unwrap()),
                expected
            );
        }
        for explicit in [None, Some("one")] {
            assert_eq!(
                json!(collection_required_files(name, &r, &r, &selected, explicit).unwrap()),
                expected
            );
        }
    }
    let host = TempDir::new().unwrap();
    let mut request = json!({"config":support::CONFIG,"documents":docs,"baseline":true,
        "endpoint":{"base":"a".repeat(40),"candidate":"b".repeat(40),"commit":"a".repeat(40)}});
    let capture = |q: &Value| capture_plan_at(q.to_string().as_bytes(), host.path()).unwrap();
    assert_eq!(capture(&request)["required"], json!(["book"]));
    request["required"] = json!(["host", "optional"]);
    assert_eq!(capture(&request)["required"], json!([]));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn collection_query_projects_requested_units_through_both_fixed_endpoints() {
    let mut original = support::values();
    support::script_pair(&mut original, "st");
    let config = original.get_mut(support::CONFIG).unwrap();
    config["schema_version"] = json!(3);
    config["facts_git"] = json!({"tool":"sh"});
    config["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    config["execution_units"] = json!({"units":{
        "one":{"tests":["test:t"],"report_path":".chrono-harness/state/one.json"},
        "two":{"tests":["test:t"],"report_path":".chrono-harness/state/two.json"}
    },"shared_operations":{},"collection_limits":{"manifest_bytes":1024,"report_bytes":1024},
       "report_path":".chrono-harness/state/collected.json"});
    config["environment"]["inputs"] = json!([
        {"id":"book","location":"book.env","presence":"present","sha256":"a".repeat(64)},
        {"id":"sdk","location":"sdk.env","presence":"present","sha256":"b".repeat(64)}
    ]);
    let filemap = original.get_mut(support::FM).unwrap();
    filemap["schema_version"] = json!(2);
    filemap["execution_plans"] = json!({
        "test:t":{"operations":["execute.t"],"timeout_seconds":1,"output_limit_bytes":1024},
        "test:st":{"operations":["script.st"],"timeout_seconds":1,"output_limit_bytes":1024}
    });
    let edges = filemap["project_edges"].as_array_mut().unwrap();
    edges.push(support::edge("input:book", "test-execution", "test:t"));
    edges.push(support::edge("input:sdk", "test-execution", "test:st"));
    let mut candidate = original.clone();
    candidate.get_mut(support::CONFIG).unwrap()["execution_units"]["units"]["two"]["tests"] =
        json!(["test:st"]);
    let unit = chrono_judge_registration::wire::Scope::Unit {
        unit: "two".to_owned(),
    };
    let endpoint = |name, docs: &support::Values| {
        chrono_judge_registration::inputs::endpoint_required_files(
            name,
            &support::load(docs),
            &support::load(&candidate),
            Some(&unit),
        )
        .unwrap()
        .into_iter()
        .collect::<Vec<_>>()
    };
    assert_eq!(endpoint("base", &original), ["book", "sdk"]);
    assert_eq!(endpoint("candidate", &original), ["sdk"]);
    let mut before_addition = original.clone();
    before_addition.get_mut(support::FM).unwrap()["execution_plans"]
        .as_object_mut()
        .unwrap()
        .remove("test:st");
    assert_eq!(endpoint("base", &before_addition), ["book"]);
    let mut query = json!({"config":support::CONFIG,"base":original,"candidate":candidate,
                           "selected":["test:t"]});
    let run = |q: &Value| {
        let output = filemap_cli("collection-inputs-v1", q);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice::<Value>(&output.stdout).unwrap()
    };
    let ordinary = json!({"base":["book"],"candidate":["book"]});
    assert_eq!(run(&query), ordinary);
    query["unit"] = Value::Null;
    assert_eq!(run(&query), ordinary);
    query["unit"] = json!("one");
    assert_eq!(run(&query), ordinary);
    let mut empty = query.clone();
    empty["selected"] = json!([]);
    empty["unit"] = Value::Null;
    assert_eq!(run(&empty), json!({"base":[],"candidate":[]}));
    query["unit"] = json!("two");
    assert_eq!(
        run(&query),
        json!({"base":["book","sdk"],"candidate":["book","sdk"]})
    );
    query["selected"] = json!([]);
    assert_eq!(
        run(&query),
        json!({"base":["book","sdk"],"candidate":["sdk"]})
    );
    query["base"][support::CONFIG]["environment"]["inputs"][0]["location"] =
        json!("/retired/book.env");
    query["candidate"][support::CONFIG]["environment"]["inputs"] = json!([
        {"id":"sdk","location":"sdk.env","presence":"present","sha256":"b".repeat(64)}
    ]);
    query["candidate"][support::FM]["project_edges"]
        .as_array_mut()
        .unwrap()
        .retain(|edge| edge["from"] != "input:book");
    assert_eq!(run(&query), json!({"base":["sdk"],"candidate":["sdk"]}));
    query["candidate"][support::CONFIG]["environment"]["inputs"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id":"renamed","location":"/retired/book.env","presence":"present","sha256":"a".repeat(64)}));
    assert_eq!(
        run(&query),
        json!({"base":["book","sdk"],"candidate":["sdk"]})
    );
    query["base"][support::CONFIG]["environment"]["inputs"][0]["location"] = json!("book.env");
    assert_eq!(
        run(&query),
        json!({"base":["book","sdk"],"candidate":["sdk"]})
    );
    query["base"][support::CONFIG]["execution_units"]["units"]
        .as_object_mut()
        .unwrap()
        .remove("two");
    assert_eq!(run(&query), json!({"base":["sdk"],"candidate":["sdk"]}));
    query["unit"] = json!("absent");
    let output = filemap_cli("collection-inputs-v1", &query);
    assert_eq!(output.status.code(), Some(2));
    assert!(
        String::from_utf8(output.stderr)
            .unwrap()
            .contains("unknown candidate execution unit absent")
    );
}

#[cfg(unix)]
#[test]
fn capture_plan_preserves_sdk_identity_across_xcode_prefixes() {
    use std::os::unix::fs::symlink;
    let host = TempDir::new().unwrap();
    let host = host.path().canonicalize().unwrap();
    let state = host.join(".chrono-harness/state");
    fs::create_dir_all(&state).unwrap();
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let config = ".chrono-harness/selector.json";
    let mut documents = support::values();
    documents.insert(
        config.into(),
        json!({"schema":"chrono-git-configs/v1","platforms":{platform.as_str():support::CONFIG}}),
    );
    let cfg = documents.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(4);
    cfg["facts_git"] = json!({"tool":"git"});
    cfg["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    cfg["environment"] = json!({"inherit":["DEVELOPER_DIR","SDKROOT"],"values":{},"inputs":[
        {"id":"sdk","presence":"present","location":"Selected.sdk/usr/lib.tbd","sha256":sha256(b"library"),
        "sdk_alias":{"platform":"macos-aarch64","sdk_root":"Selected.sdk","resolved":"Current.sdk/usr/real.tbd",
          "links":[{"path":"Selected.sdk","target":"Current.sdk"},{"path":"Current.sdk/usr/lib.tbd","target":"real.tbd"}]}},
        {"id":"compiler","xcrun_tool":true,"presence":"present","location":"clang","sha256":sha256(b"compiler")}
    ]});
    let mut request = json!({"config":config,"documents":documents,"unit":null});
    let collect = |q: &Value| {
        chrono_judge_registration::inputs::capture_plan_at(q.to_string().as_bytes(), &host)
    };
    for bad in [
        "../Selected.sdk/usr/lib.tbd",
        "Other.sdk/usr/lib.tbd",
        "Selected.sdk//usr/lib.tbd",
        "Selected.sdk/./usr/lib.tbd",
        "Selected.sdk/usr/lib.tbd/",
        "Selected.sdk",
        "/SDKs/Selected.sdk/usr/lib.tbd",
    ] {
        let mut invalid = request.clone();
        invalid["documents"][support::CONFIG]["environment"]["inputs"][0]["location"] = json!(bad);
        assert!(
            collect(&invalid)
                .unwrap_err()
                .contains("outside selected SDK")
        );
    }
    for (target, expected) in [
        ("Selected.sdk", "repeated SDK alias path"),
        ("Other.sdk", "unobserved SDK alias"),
        ("Current", "invalid SDK directory alias"),
        ("../Current.sdk", "invalid SDK alias declaration"),
    ] {
        let mut bad = request.clone();
        let alias = &mut bad["documents"][support::CONFIG]["environment"]["inputs"][0]["sdk_alias"];
        alias["links"][0]["target"] = json!(target);
        alias["resolved"] = json!("Different.sdk/usr/missing.tbd");
        let error = collect(&bad).unwrap_err();
        assert!(error.contains(expected), "{target}: {error}");
    }
    if platform != "macos-aarch64" {
        assert!(collect(&request).unwrap_err().contains("platform"));
        return;
    }
    let fresh = |q: &Value| {
        let mut base = q.clone();
        base["baseline"] = json!(true);
        base["endpoint"] =
            json!({"base":"a".repeat(40),"candidate":"b".repeat(40),"commit":"a".repeat(40)});
        let projection = collect(&base).unwrap();
        assert_eq!(projection["required"], json!([]));
        assert!(projection.get("sdk_aliases").is_none());
        assert!(projection.get("installed_paths").is_none());
    };
    fresh(&request);
    assert!(
        collect(&request)
            .unwrap_err()
            .contains("inherited_environment")
    );
    for prefix in ["first", "second prefix"] {
        let developer = host.join(prefix);
        let selected = developer.join("SDKs/Selected.sdk");
        let sdk = developer.join("SDKs/Current.sdk");
        let member = sdk.join("usr/real.tbd");
        let compiler = developer.join("Toolchains/bin/clang");
        fs::create_dir_all(member.parent().unwrap()).unwrap();
        fs::create_dir_all(compiler.parent().unwrap()).unwrap();
        fs::write(&member, b"library").unwrap();
        fs::write(&compiler, b"compiler").unwrap();
        symlink("Current.sdk", &selected).unwrap();
        symlink("real.tbd", sdk.join("usr/lib.tbd")).unwrap();
        request["inherited_environment"] = json!({"DEVELOPER_DIR":developer,"SDKROOT":selected});
        let receipt = |name: &str, path: &Path| {
            let output = format!("{}\n", path.display());
            fs::write(state.join(format!("{name}-receipt.json")), json!({
                "exit_code":0,"failure":null,"executable":"/usr/bin/xcrun","sha256":sha256(&fs::read("/usr/bin/xcrun").unwrap()),
                "cwd":host,"argv":[],"environment":{},"stdin_sha256":sha256(b""),
                "stdout_bytes":output.as_bytes(),"stdout_sha256":sha256(output.as_bytes()),"stdout":output,"stderr":""
            }).to_string()).unwrap();
        };
        receipt("sdk", &selected);
        receipt("clang", &compiler);
        let result = collect(&request).unwrap();
        assert_eq!(result["installed_paths"]["compiler"], json!(compiler));
        let observed = &result["sdk_aliases"]["sdk"];
        assert_eq!(observed["alias"]["sdk_root"], json!(selected));
        assert_eq!(observed["alias"]["resolved"], json!(member));
        assert_eq!(observed["sha256"], sha256(b"library"));
        assert_eq!(observed["length"], 7);

        let mut historical = request.clone();
        let old = &mut historical["documents"][support::CONFIG]["environment"]["inputs"][0];
        old["location"] = json!("Old.sdk/usr/lib.tbd");
        old["sdk_alias"]["sdk_root"] = json!("Old.sdk");
        old["sdk_alias"]["links"][0]["path"] = json!("Old.sdk");
        fresh(&historical);
        assert!(
            collect(&historical)
                .unwrap_err()
                .contains("selected SDK differs")
        );

        let mut current = current_documents();
        current.insert(config.into(), request["documents"][config].clone());
        let mut prior =
            historical["documents"][support::CONFIG]["environment"]["inputs"][0].clone();
        prior.as_object_mut().unwrap().remove("sha256");
        current.get_mut(support::CONFIG).unwrap()["environment"] = json!({
            "inherit":["DEVELOPER_DIR","SDKROOT"],"values":{},"inputs":[prior]
        });
        let portable = json!({"config":config,"documents":current,
            "inherited_environment":request["inherited_environment"]});
        fresh(&portable);
        let actual = collect(&portable).unwrap();
        assert_eq!(&actual["sdk_aliases"]["sdk"], observed);
        assert_eq!(observed["alias"]["links"][0]["path"], json!(selected));
        assert_eq!(observed["alias"]["links"][0]["target"], "Current.sdk");
        let mut wrong_end = portable.clone();
        wrong_end["documents"][support::CONFIG]["environment"]["inputs"][0]["sdk_alias"]["resolved"] =
            json!("Current.sdk/usr/wrong.tbd");
        assert!(
            collect(&wrong_end)
                .unwrap_err()
                .contains("SDK resolved path differs")
        );
        let mut similar = portable.clone();
        similar["documents"][support::CONFIG]["environment"]["inputs"][0]["location"] =
            json!("Old.sdkOther.sdk/usr/lib.tbd");
        assert!(
            collect(&similar)
                .unwrap_err()
                .contains("outside selected SDK")
        );
        let mut absolute = portable.clone();
        let declaration = &mut absolute["documents"][support::CONFIG]["environment"]["inputs"][0];
        declaration["location"] = json!("/SDKs/Old.sdk/usr/lib.tbd");
        declaration["sdk_alias"]["sdk_root"] = json!("/SDKs/Old.sdk");
        declaration["sdk_alias"]["links"][0]["path"] = json!("/SDKs/Old.sdk");
        declaration["sdk_alias"]["links"][1]["path"] = json!("/SDKs/Current.sdk/usr/lib.tbd");
        declaration["sdk_alias"]["resolved"] = json!("/SDKs/Current.sdk/usr/real.tbd");
        assert!(
            collect(&absolute)
                .unwrap_err()
                .contains("selected SDK differs")
        );

        symlink("lib.tbd", sdk.join("usr/entry.tbd")).unwrap();
        let mut chained = request.clone();
        let input = &mut chained["documents"][support::CONFIG]["environment"]["inputs"][0];
        input["location"] = json!("Selected.sdk/usr/entry.tbd");
        input["sdk_alias"]["links"].as_array_mut().unwrap().insert(
            1,
            json!({"path":"Current.sdk/usr/entry.tbd","target":"lib.tbd"}),
        );
        let chain = collect(&chained).unwrap();
        assert_eq!(
            chain["sdk_aliases"]["sdk"]["alias"]["resolved"],
            json!(member)
        );
        assert_eq!(chain["sdk_aliases"]["sdk"]["sha256"], sha256(b"library"));
        chained["documents"][support::CONFIG]["environment"]["inputs"][0]["sdk_alias"]["links"]
            .as_array_mut()
            .unwrap()
            .remove(1);
        assert!(
            collect(&chained)
                .unwrap_err()
                .contains("unobserved SDK alias")
        );
        for name in ["sdk", "clang"] {
            let header: Value = serde_json::from_slice(
                &fs::read(state.join(format!("{name}-observed.json"))).unwrap(),
            )
            .unwrap();
            assert_eq!(header["env"], request["inherited_environment"]);
            assert_eq!(header["program"], "/usr/bin/xcrun");
        }
        fs::write(&compiler, b"other").unwrap();
        assert!(
            collect(&request)
                .unwrap_err()
                .contains("Xcode tool digest differs")
        );
        fs::write(&compiler, b"compiler").unwrap();
        fs::write(&member, b"changed").unwrap();
        assert!(
            collect(&request)
                .unwrap_err()
                .contains("SDK input digest differs")
        );
        fs::write(sdk.join("usr/other.tbd"), b"library").unwrap();
        fs::remove_file(sdk.join("usr/lib.tbd")).unwrap();
        symlink("other.tbd", sdk.join("usr/lib.tbd")).unwrap();
        assert!(
            collect(&portable)
                .unwrap_err()
                .contains("SDK alias target differs")
        );
        assert!(
            collect(&request)
                .unwrap_err()
                .contains("SDK alias target differs")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sdk_alias_records_require_a_selected_v3_blob() {
    use chrono_judge_registration::inputs::snapshot_shape;

    let digest = "a".repeat(64);
    let alias = json!({
        "platform":"macos-aarch64","sdk_root":"/SDKs/Selected.sdk",
        "resolved":"/SDKs/Installed.sdk/lib.tbd",
        "links":[{"path":"/SDKs/Selected.sdk","target":"Installed.sdk"}]
    });
    let snapshot = json!({
        "schema":"chrono-input-snapshot/v3","commit":"b".repeat(40),
        "config_path":"config.json","effective_config_path":"macos.json",
        "config_digest":digest,"environment":{},
        "selection":{"schema":"chrono-registry-selection/v1","path":"config.json",
            "platform":"macos-aarch64","config_path":"macos.json"},
        "files":{"sdk":{"blob":".chrono-harness/state/inputs/blobs/example",
            "sha256":digest,"length":7,"sdk_alias":alias}}
    });
    assert!(snapshot_shape(&snapshot).is_ok());

    let mut faults = snapshot.clone();
    faults["config_digest"] = json!("broken");
    faults["environment"] = json!({"PATH":false});
    faults["files"][""] = json!(null);
    assert_eq!(
        snapshot_shape(&faults).unwrap_err(),
        "E_INPUT_SNAPSHOT: invalid config digest"
    );
    faults["config_digest"] = snapshot["config_digest"].clone();
    assert_eq!(
        snapshot_shape(&faults).unwrap_err(),
        "E_INPUT_SNAPSHOT: environment values must be strings or null"
    );
    faults["environment"] = json!({});
    assert_eq!(
        snapshot_shape(&faults).unwrap_err(),
        "E_INPUT_SNAPSHOT: empty file ID"
    );

    let mut both = snapshot.clone();
    both["files"]["sdk"]["system_alias"] = json!({});
    assert_eq!(
        snapshot_shape(&both).unwrap_err(),
        "E_INPUT_SNAPSHOT: system alias evidence requires a single v3 origin"
    );
    for environment in [json!({"":"x"}), json!({"SDKROOT":true})] {
        both["environment"] = environment;
        assert_eq!(
            snapshot_shape(&both).unwrap_err(),
            "E_INPUT_SNAPSHOT: environment values must be strings or null"
        );
    }

    let mut wrong = snapshot.clone();
    wrong["selection"]["platform"] = json!("linux-x86_64");
    assert!(
        snapshot_shape(&wrong)
            .unwrap_err()
            .contains("SDK platform mismatch")
    );

    let mut wrong = snapshot.clone();
    wrong["files"]["sdk"]["sdk_alias"]["links"][0]["target"] = json!("../Outside.sdk");
    assert!(
        snapshot_shape(&wrong)
            .unwrap_err()
            .contains("invalid SDK alias")
    );

    for file in [json!({"absent":true}), json!({"bytes":[1]})] {
        let mut wrong = snapshot.clone();
        wrong["files"]["sdk"] = file;
        wrong["files"]["sdk"]["sdk_alias"] = alias.clone();
        assert!(snapshot_shape(&wrong).is_err());
    }

    let mut old = snapshot;
    old["schema"] = json!("chrono-input-snapshot/v2");
    let fields = old.as_object_mut().unwrap();
    fields.remove("selection");
    fields.remove("effective_config_path");
    assert!(
        snapshot_shape(&old)
            .unwrap_err()
            .contains("SDK alias evidence requires v3")
    );
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn linux_system_alias_binds_ordered_directory_and_file_links_to_exact_bytes() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let bin = root.join("usr/bin");
    let lib = root.join("usr/lib");
    fs::create_dir_all(&bin).unwrap();
    fs::create_dir_all(&lib).unwrap();
    let directory_link = root.join("bin");
    let file_link = bin.join("tool");
    let indirect = lib.join("tool");
    let terminal = lib.join("tool-1");
    symlink("usr/bin", &directory_link).unwrap();
    symlink("../lib/tool", &file_link).unwrap();
    symlink(&terminal, &indirect).unwrap();
    let bytes = b"tool bytes";
    fs::write(&terminal, bytes).unwrap();

    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let entry = ".chrono-harness/platforms.json";
    let mut documents = support::values();
    documents.insert(
        entry.into(),
        json!({"schema":"chrono-git-configs/v1","platforms":{platform.as_str():support::CONFIG}}),
    );
    let cfg = documents.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(4);
    cfg["facts_git"] = json!({"tool":"git"});
    cfg["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    let alias = json!({"platform":"linux-x86_64","resolved":terminal,"links":[
        {"path":directory_link,"target":"usr/bin"},{"path":file_link,"target":"../lib/tool"},
        {"path":indirect,"target":terminal}]});
    cfg["environment"]["inputs"] = json!([{"id":"compiler","presence":"present",
        "location":directory_link.join("tool"),"sha256":sha256(bytes),"length":bytes.len(),"system_alias":alias}]);
    let request = json!({"config":entry,"documents":documents,"unit":null});
    let collect = |q: &Value| {
        chrono_judge_registration::inputs::capture_plan_at(q.to_string().as_bytes(), &root)
    };
    let mut malformed = request.clone();
    let bad =
        &mut malformed["documents"][support::CONFIG]["environment"]["inputs"][0]["system_alias"];
    bad["resolved"] = json!("relative");
    bad["links"][0]["target"] = json!(".");
    let error = collect(&malformed).unwrap_err();
    assert!(
        error.contains("invalid Linux system alias platform, endpoint or link count"),
        "{error}"
    );

    // An absolute directory target replaces the prefix but leaves the pending file name.
    let absolute = root.join("absolute");
    symlink(&bin, &absolute).unwrap();
    let mut alternate = request.clone();
    let input = &mut alternate["documents"][support::CONFIG]["environment"]["inputs"][0];
    input["location"] = json!(absolute.join("tool"));
    input["system_alias"]["links"][0] = json!({"path":absolute,"target":bin});
    if platform == "linux-x86_64" {
        let mut base = request.clone();
        base["baseline"] = json!(true);
        base["endpoint"] =
            json!({"base":"a".repeat(40),"candidate":"b".repeat(40),"commit":"a".repeat(40)});
        let projected = collect(&base).unwrap();
        assert_eq!(projected["required"], json!([]));
        assert!(projected.get("system_aliases").is_none());
        let result = collect(&alternate).unwrap();
        assert_eq!(
            result["system_aliases"]["compiler"]["sha256"],
            sha256(bytes)
        );
    } else {
        let error = collect(&alternate).unwrap_err();
        assert!(error.contains("platform"), "{error}");
    }
    let mut relative = request.clone();
    relative["documents"][support::CONFIG]["environment"]["inputs"][0]["location"] =
        json!("bin/tool");
    assert!(
        collect(&relative)
            .unwrap_err()
            .contains("invalid Linux system input: bin/tool")
    );
    let mut relative_link = request.clone();
    relative_link["documents"][support::CONFIG]["environment"]["inputs"][0]["system_alias"]["links"]
        [0]["path"] = json!("bin");
    assert!(
        collect(&relative_link)
            .unwrap_err()
            .contains("invalid Linux system link: bin")
    );
    let mut above = request.clone();
    let entry = &mut above["documents"][support::CONFIG]["environment"]["inputs"][0];
    entry["location"] = json!("/link/bin");
    entry["system_alias"]["links"] = json!([{"path":"/link","target":"../outside"}]);
    assert!(
        collect(&above)
            .unwrap_err()
            .contains("system link target goes above root")
    );
    let mut bad_order = request.clone();
    bad_order["documents"][support::CONFIG]["environment"]["inputs"][0]["system_alias"]["links"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    assert!(
        collect(&bad_order)
            .unwrap_err()
            .contains("declared endpoint")
    );
    for invalid in [
        "",
        ".",
        "/usr//bin",
        "usr/./bin",
        "usr/bin/",
        "../.git/config",
    ] {
        let mut bad = request.clone();
        let links = &mut bad["documents"][support::CONFIG]["environment"]["inputs"][0]["system_alias"]
            ["links"];
        links[0]["target"] = json!(invalid);
        links[1]["target"] = json!(".");
        let error = collect(&bad).unwrap_err();
        assert!(
            error.contains(&format!(
                "invalid Linux system link: {}",
                directory_link.display()
            )),
            "target {invalid:?}: {error}"
        );
    }
    for count in [0, 40, 41] {
        let mut bad = request.clone();
        let links = &mut bad["documents"][support::CONFIG]["environment"]["inputs"][0]["system_alias"]
            ["links"];
        *links = json!(vec![links[0].clone(); count]);
        let error = collect(&bad).unwrap_err();
        // Exactly 40 links must reach endpoint validation, despite an unused suffix.
        let expected = if count == 40 {
            "declared endpoint"
        } else {
            "link count"
        };
        assert!(error.contains(expected), "count {count}: {error}");
    }
    if platform != "linux-x86_64" {
        assert!(collect(&request).unwrap_err().contains("platform"));
        return;
    }
    let reply = collect(&request).unwrap();
    assert_eq!(
        reply["system_aliases"]["compiler"],
        json!({"alias":alias,"sha256":sha256(bytes),"length":bytes.len()})
    );
    let mut missing = request.clone();
    missing["documents"][support::CONFIG]["environment"]["inputs"][0]
        .as_object_mut()
        .unwrap()
        .remove("length");
    let error = collect(&missing).unwrap_err();
    assert!(
        error.ends_with(&format!(
            "{}: Linux system alias requires its own origin",
            directory_link.join("tool").display()
        )),
        "{error}"
    );
    missing["documents"][support::CONFIG]["environment"]["inputs"][0]["length"] =
        json!(bytes.len());
    assert_eq!(collect(&missing).unwrap(), reply);
    let mut wrong = request.clone();
    wrong["documents"][support::CONFIG]["environment"]["inputs"][0]["length"] =
        json!(bytes.len() + 1);
    assert!(
        collect(&wrong)
            .unwrap_err()
            .contains("digest or length changed")
    );
    fs::write(&terminal, b"fake bytes").unwrap();
    assert!(
        collect(&request)
            .unwrap_err()
            .contains("digest or length changed")
    );
    fs::write(&terminal, bytes).unwrap();
    fs::remove_file(&file_link).unwrap();
    symlink(&indirect, &file_link).unwrap();
    assert!(collect(&request).unwrap_err().contains("target changed"));
    fs::remove_file(&file_link).unwrap();
    symlink("../lib/tool", &file_link).unwrap();
    fs::rename(&lib, root.join("other")).unwrap();
    symlink(root.join("other"), &lib).unwrap();
    assert!(collect(&request).unwrap_err().contains("node type"));
}

#[test]
fn canonical_operations_are_consumers_only_at_the_endpoint_that_declares_them() {
    use support::{CONFIG, FM, load, values};
    let base = values();
    let mut candidate = base.clone();
    let cfg = candidate.get_mut(CONFIG).unwrap();
    cfg["schema_version"] = json!(4);
    cfg["facts_git"] = json!({"tool":"sh","input":"git"});
    let check = &mut cfg["canonical_check"];
    check["profile"] = json!(CONFIG);
    check["inputs"] = json!({
        "local":{"operation":"prepare.check.local","tool":"sh","argv":["local"]},
        "ci":{"operation":"prepare.check.ci","tool":"sh","argv":["ci"]}
    });
    cfg["environment"]["inputs"] = json!([{"id":"git","location":"/git","presence":"present","sha256":"a".repeat(64)},
        {"id":"local-only","location":"/local","presence":"absent"}]);
    cfg["input_closure"] = json!({"status":"incomplete","unresolved":["fixture limits its declared domains"],
        "bindings":[{"id":"local","consumer":"operation:prepare.check.local","kind":"runtime-input","inputs":["input:local-only"]}]});
    candidate.get_mut(FM).unwrap()["schema_version"] = json!(2);
    candidate.get_mut(FM).unwrap()["execution_plans"] = json!({});
    candidate.get_mut(FM).unwrap()["project_edges"].as_array_mut().unwrap().push(
        json!({"from":"input:local-only","kind":"runtime-input","to":"operation:prepare.check.local"})
    );
    for consumer in ["operation:validate.delta", "operation:prepare.check.ci"] {
        candidate.get_mut(FM).unwrap()["project_edges"]
            .as_array_mut()
            .unwrap()
            .push(json!({"from":"tool:sh","kind":"runtime-input","to":consumer}));
    }
    let old = load(&base);
    let new = load(&candidate);
    let old_nodes = old.node_data();
    let nodes = new.node_data();
    for (name, pointer) in [
        ("validate.delta", "/canonical_check"),
        ("prepare.check.local", "/canonical_check/inputs/local"),
        ("prepare.check.ci", "/canonical_check/inputs/ci"),
    ] {
        let key = format!("operation:{name}");
        let definition = nodes.get(&key).and_then(|n| n.unique()).expect(&key);
        assert_eq!(definition.identity, key);
        assert_eq!(
            definition.value,
            candidate[CONFIG].pointer(pointer).unwrap()
        );
        assert!(!old_nodes.contains_key(&key));
    }
    // Each reference source must select a declaration on its own.
    let mut isolated = candidate.clone();
    isolated.get_mut(FM).unwrap()["project_edges"] = json!([]);
    let local = "operation:prepare.check.local";
    let canonical = "operation:validate.delta";
    let ci = "operation:prepare.check.ci";
    let check_references = |docs: &support::Values, expected: &[&str]| {
        let registry = load(docs);
        let actual = registry.node_data();
        for key in [canonical, local, ci, "operation:unknown"] {
            assert_eq!(actual.contains_key(key), expected.contains(&key), "{key}");
        }
    };
    check_references(&isolated, &[local]);
    isolated.get_mut(CONFIG).unwrap()["input_closure"]["bindings"] = json!([]);
    check_references(&isolated, &[]);
    isolated.get_mut(FM).unwrap()["project_edges"] =
        json!([{"from":ci,"kind":"runtime-input","to":canonical}]);
    check_references(&isolated, &[ci, canonical]);
    isolated.get_mut(FM).unwrap()["project_edges"] = json!([]);
    isolated.get_mut(FM).unwrap()["files"][0]["edges"] = json!([
        {"kind":"runtime-input","to":ci},
        {"kind":"runtime-input","to":"operation:unknown"}
    ]);
    check_references(&isolated, &[ci]);

    let scoped = |values: &support::Values| {
        chrono_judge_registration::inputs::required_plan_files(
            &load(values),
            Some(&Default::default()),
        )
    };
    assert_eq!(scoped(&candidate).unwrap(), ["git".to_string()].into());
    for (consumer, inputs, reason) in [
        (
            "operation:missing",
            json!(["input:local-only"]),
            "unknown input closure consumer",
        ),
        (
            "input:local-only",
            json!(["input:local-only"]),
            "not an executable node",
        ),
        (
            "operation:prepare.check.ci",
            json!(["input:local-only"]),
            "lacks explicit project edge",
        ),
        (
            "operation:prepare.check.local",
            json!(["operation:prepare.check.local"]),
            "not an external input node",
        ),
    ] {
        let mut invalid = candidate.clone();
        let binding = &mut invalid.get_mut(CONFIG).unwrap()["input_closure"]["bindings"][0];
        binding["consumer"] = consumer.into();
        binding["inputs"] = inputs;
        let message = scoped(&invalid).unwrap_err();
        assert!(message.contains(reason), "{message}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn environment_nodes_describe_each_variables_own_declaration() {
    use support::{CONFIG, values};
    let mut base = values();
    let config = base.get_mut(CONFIG).unwrap();
    config["schema_version"] = json!(4);
    config["facts_git"] = json!({"tool":"git"});
    config["input_closure"] = json!({"status":"incomplete","unresolved":["fixture"]});
    config["environment"] = json!({"inherit":["PATH","MODE","TOKEN"],
        "values":{"MODE":"", "FIXED":"old"}, "credential_environment":["TOKEN"], "inputs":[]});
    let mut candidate = base.clone();
    let env = &mut candidate.get_mut(CONFIG).unwrap()["environment"];
    env["values"]["FIXED"] = json!("new");
    for n in 0..200 {
        env["values"][format!("OTHER_{n}")] = json!("unrelated");
        env["inputs"].as_array_mut().unwrap().push(json!({
            "id":format!("file-{n}"),"location":format!("/example/{n}"),"presence":"absent"
        }));
    }
    let originals = |values: &support::Values| {
        values
            .iter()
            .map(|(k, v)| (k.clone(), v.to_string()))
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let query = json!({"operation":{"mode":"endpoints","base":"1".repeat(40),
        "candidate":"2".repeat(40),"config":CONFIG}, "originals":[originals(&base), originals(&candidate)]});
    let view = chrono_judge_registration::impact_views::query(
        Path::new("."),
        query.to_string().as_bytes(),
    )
    .unwrap();
    for side in ["base", "candidate"] {
        for (key, inherit, value, credential) in [
            ("PATH", true, None, false),
            ("MODE", true, Some(""), false),
            ("TOKEN", true, None, true),
            (
                "FIXED",
                false,
                Some(if side == "base" { "old" } else { "new" }),
                false,
            ),
        ] {
            let id = format!("environment:{key}");
            assert_eq!(
                view[side]["nodes"][&id],
                json!({"kind":"environment","definitions":[
                    {"identity":id,"value":{"inherit":inherit,"value":value,"credential":credential}}
                ]})
            );
        }
    }
    assert_eq!(
        view["candidate"]["nodes"]["input:file-199"]["definitions"][0]["value"],
        candidate[CONFIG]["environment"]["inputs"][199]
    );
    assert_eq!(
        view["candidate"]["config"]["environment"],
        candidate[CONFIG]["environment"]
    );
}

#[test]
fn project_input_coverage_belongs_to_its_fixed_endpoint_and_own_plan() {
    let fragment = ".chrono-harness/filemap.lab.json";
    let profile = ".chrono-harness/config-linux.json";
    let mut query = json!({"path":support::FM,"config_path":profile,"documents":{
        (support::FM):{"files":[],"execution_plans":{}},
        (profile):{"schema_version":4,"input_closure":{"scope":"selected-tests","status":"incomplete",
            "unresolved":["existing reason"],"bindings":[],"coverage":{"schema":"chrono-input-coverage/v1",
            "required":[{"consumer":"test:other","domains":["existing"]}],
            "rows":[{"consumer":"test:other","domain":"existing","state":"unresolved",
                     "bindings":[],"reason":"existing reason"}]}}},
        (fragment):{"files":[],"execution_plans":{"test:lab":{"operations":["check.lab"]}}}
    }});
    let read = |q: &Value| chrono_judge_registration::filemap_view(q.to_string().as_bytes());
    let original = read(&query).unwrap()["config"]["input_closure"].clone();
    let host = json!({"bindings":[{"id":"lab-runtime","consumer":"test:lab","kind":"launcher","inputs":["tool:sh"]}],
        "coverage":{"schema":"chrono-input-coverage/v1","required":[{"consumer":"test:lab","domains":["runtime","wheels"]}],
        "rows":[{"consumer":"test:lab","domain":"runtime","state":"bound","bindings":["lab-runtime"],"reason":"fixed shell"},
                {"consumer":"test:lab","domain":"wheels","state":"unresolved","bindings":[],"reason":"wheel hashes unknown"}]}});
    query["documents"][fragment]["test_input_closure"] = host.clone();
    let closure = read(&query).unwrap()["config"]["input_closure"].clone();
    assert_eq!(closure["bindings"], host["bindings"]);
    assert_eq!(
        closure["coverage"]["required"][1],
        host["coverage"]["required"][0]
    );
    assert_eq!(closure["coverage"]["rows"][2], host["coverage"]["rows"][1]);
    assert_eq!(
        closure["unresolved"],
        json!(["existing reason", "wheel hashes unknown"])
    );
    assert_eq!(original["bindings"], json!([]));

    let mut repeated = query.clone();
    repeated["documents"][fragment]["test_input_closure"]["coverage"]["rows"][1]["reason"] =
        json!("existing reason");
    assert_eq!(
        read(&repeated).unwrap()["config"]["input_closure"]["unresolved"],
        json!(["existing reason"])
    );

    let mut incomplete = query.clone();
    let declaration = &mut incomplete["documents"][fragment]["test_input_closure"];
    declaration["coverage"]["rows"]
        .as_array_mut()
        .unwrap()
        .remove(0);
    let error = read(&incomplete).unwrap_err();
    assert!(
        error.contains("missing coverage rows") && error.contains("runtime"),
        "{error}"
    );
    let mut ordered = query.clone();
    let bindings = &mut ordered["documents"][fragment]["test_input_closure"]["bindings"];
    for id in ["z-last", "a-first"] {
        let mut binding = host["bindings"][0].clone();
        binding["id"] = json!(id);
        bindings.as_array_mut().unwrap().push(binding);
    }
    let error = read(&ordered).unwrap_err();
    assert!(error.contains("coverage omits binding a-first"), "{error}");

    let mut omitted = query.clone();
    let runtime = &mut omitted["documents"][fragment]["test_input_closure"]["coverage"]["rows"][0];
    runtime["state"] = json!("not-applicable");
    runtime["bindings"] = json!([]);
    let error = read(&omitted).unwrap_err();
    assert!(
        error.contains("coverage omits binding lab-runtime"),
        "{error}"
    );

    for (field, value) in [
        ("/bindings/0/consumer", json!("test:other")),
        ("/coverage/required/0/consumer", json!("test:other")),
        ("/coverage/rows/1/reason", json!(null)),
        ("/coverage/rows/0/bindings", json!(["missing"])),
        ("/coverage/rows/1/domain", json!("runtime")),
    ] {
        let mut bad = query.clone();
        *bad["documents"][fragment]["test_input_closure"]
            .pointer_mut(field)
            .unwrap() = value;
        let error = read(&bad).unwrap_err();
        assert!(error.contains(fragment), "{field}: {error}");
    }
    query["documents"][profile]["input_closure"]["coverage"]["required"]
        .as_array_mut()
        .unwrap()
        .push(host["coverage"]["required"][0].clone());
    let duplicate = read(&query).unwrap_err();
    assert!(
        duplicate.contains("duplicate consumer test:lab"),
        "{duplicate}"
    );
    query["documents"][profile]["input_closure"]["bindings"] = host["bindings"].clone();
    let collision = read(&query).unwrap_err();
    assert!(collision.contains(&format!(
        "duplicate id lab-runtime: {profile}#/input_closure/bindings/0 and {fragment}#/test_input_closure/bindings/0"
    )), "{collision}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn joint_retirements_belong_to_the_fragment_that_owned_the_fixed_pair() {
    use chrono_judge_registration::Registrations;
    let source = ".chrono-harness/filemap.host.json";
    let foreign = ".chrono-harness/filemap.foreign.json";
    let mut base = support::values();
    let pair = base.get_mut(support::PROJECTS).unwrap()["projects"].take();
    base.get_mut(support::PROJECTS).unwrap()["projects"] = json!([]);
    base.insert(source.to_owned(), json!({"files":[],"projects":pair}));
    let old = support::load(&base);
    let rows = json!([
        {"kind":"test","id":"t","replacement":null,"reason":"verified externally"},
        {"kind":"project","id":"p","replacement":null,"reason":"project transferred"}
    ]);
    let mut current = base.clone();
    current.insert(source.to_owned(), json!({"files":[],"retirements":rows}));
    let mut invalid = current.clone();
    invalid.get_mut(source).unwrap()["retirements"][0]["kind"] = json!("judge");
    let rejection = Registrations::load(&invalid, support::CONFIG)
        .err()
        .unwrap();
    assert!(
        rejection.contains("fragment retirement requires") && rejection.contains("judge:t"),
        "{rejection}"
    );
    let retired = chrono_judge_registration::validate_test_retirement;
    assert_eq!(retired(&old, &support::load(&current), "test:t"), Ok(None));
    let mut wrong = current.clone();
    let moved = wrong.remove(source).unwrap();
    wrong.insert(foreign.to_owned(), moved);
    assert!(
        retired(&old, &support::load(&wrong), "test:t")
            .unwrap_err()
            .contains("did not own")
    );
    let mut still = current.clone();
    still.get_mut(source).unwrap()["projects"] = json!([pair[0]]);
    assert!(
        retired(&old, &support::load(&still), "test:t")
            .unwrap_err()
            .contains("survives")
    );
    let mut duplicate = current.clone();
    duplicate.get_mut(support::WORKFLOW).unwrap()["retirements"] = rows;
    assert!(
        Registrations::load(&duplicate, support::CONFIG)
            .err()
            .unwrap()
            .contains("duplicate")
    );
    let mut replacement = current;
    replacement.get_mut(source).unwrap()["retirements"][0]["replacement"] = json!("other");
    assert!(Registrations::load(&replacement, support::CONFIG).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retired_domains_remain_unknown_and_other_selected_domains_still_block() {
    use std::collections::BTreeSet;
    let mut base = support::values();
    let cfg = base.get_mut(support::CONFIG).unwrap();
    cfg["schema_version"] = json!(4);
    cfg["facts_git"] = json!({"tool":"sh"});
    cfg["canonical_check"]["profile"] = json!(support::CONFIG);
    cfg["canonical_check"]["inputs"] = json!({
        "local":{"operation":"prepare.local","tool":"sh","argv":["local"]},
        "ci":{"operation":"prepare.ci","tool":"sh","argv":["ci"]}
    });
    let consumers = [
        "test:t",
        "judge:registration",
        "judge:filemap",
        "operation:validate.delta",
        "operation:prepare.local",
        "operation:prepare.ci",
    ];
    let required: Vec<_> = consumers
        .iter()
        .map(|id| json!({"consumer":id,"domains":["runtime"]}))
        .collect();
    let mut rows:Vec<_>=consumers.iter().map(|id|json!({"consumer":id,"domain":"runtime","state":"not-applicable","bindings":[],"reason":"fixture domain"})).collect();
    rows[0]["state"] = json!("unresolved");
    rows[0]["reason"] = json!("original interpreter unknown");
    cfg["input_closure"] = json!({"scope":"selected-tests","status":"incomplete","unresolved":["original interpreter unknown"],"bindings":[],"coverage":{"schema":"chrono-input-coverage/v1","required":required,"rows":rows}});
    base.get_mut(support::FM).unwrap()["schema_version"] = json!(2);
    base.get_mut(support::FM).unwrap()["execution_plans"] =
        json!({"test:t":{"operations":["test.t"],"timeout_seconds":30,"output_limit_bytes":100}});
    let mut candidate = base.clone();
    candidate.get_mut(support::PROJECTS).unwrap()["projects"] = json!([]);
    candidate.get_mut(support::WORKFLOW).unwrap()["retirements"] = json!([
        {"kind":"test","id":"t","replacement":null,"reason":"joint retirement"},
        {"kind":"project","id":"p","replacement":null,"reason":"joint retirement"}
    ]);
    let old = support::load(&base);
    let new = support::load(&candidate);
    let nodes = old.node_data();
    for id in [
        "operation:validate.delta",
        "operation:prepare.local",
        "operation:prepare.ci",
    ] {
        assert_eq!(nodes[id].unique().unwrap().identity, id);
    }
    let retired = BTreeSet::from(["test:t".to_owned()]);
    let selected = BTreeSet::new();
    for (omitted, first) in [
        (vec!["judge:registration", "judge:filemap"], "judge:filemap"),
        (
            vec!["operation:prepare.local", "operation:prepare.ci"],
            "operation:prepare.ci",
        ),
        (vec!["operation:validate.delta"], "operation:validate.delta"),
    ] {
        let mut missing = base.clone();
        let coverage = &mut missing.get_mut(support::CONFIG).unwrap()["input_closure"]["coverage"];
        for key in ["required", "rows"] {
            coverage[key]
                .as_array_mut()
                .unwrap()
                .retain(|row| !omitted.contains(&row["consumer"].as_str().unwrap()));
        }
        assert_eq!(
            chrono_judge_registration::historical_obligations(
                &support::load(&missing),
                &new,
                &selected,
                &retired
            )
            .unwrap_err(),
            format!("base: missing selected-tests coverage for {first}")
        );
    }
    let mut wrong_reasons = base.clone();
    wrong_reasons.get_mut(support::CONFIG).unwrap()["input_closure"]["unresolved"] =
        json!(["other"]);
    let wrong = support::load(&wrong_reasons);
    let error =
        chrono_judge_registration::historical_obligations(&wrong, &new, &selected, &retired)
            .unwrap_err();
    assert_eq!(
        error,
        "base: unresolved declarations must match the reasons of unresolved coverage rows"
    );
    let error =
        chrono_judge_registration::historical_obligations(&wrong, &wrong, &retired, &selected)
            .unwrap_err();
    assert!(
        error.contains("unresolved selected input test:t/runtime"),
        "{error}"
    );
    let result =
        chrono_judge_registration::historical_obligations(&old, &new, &selected, &retired).unwrap();
    assert_eq!(result["test:t"], vec![rows[0].clone()]);
    assert!(
        chrono_judge_registration::historical_obligations(&old, &old, &retired, &selected)
            .unwrap_err()
            .contains("unresolved selected input test:t/runtime")
    );
    let closure = &mut base.get_mut(support::CONFIG).unwrap()["input_closure"];
    closure["coverage"]["rows"][1]["state"] = json!("unresolved");
    closure["unresolved"]
        .as_array_mut()
        .unwrap()
        .push(json!("fixture domain"));
    assert!(
        chrono_judge_registration::historical_obligations(
            &support::load(&base),
            &new,
            &selected,
            &retired
        )
        .unwrap_err()
        .contains("judge:registration/runtime")
    );
}
