use super::*;

#[cfg(verus_keep_ghost)]
verus! {
fn coverage_requires_distinct_bindings_with_actual_inputs() {
    use super::super::registration::input_coverage::{binding_inputs, consumer_valid, requires_all_bindings};
    use super::super::expect;
    let fresh = || -> (r:bool) ensures r, { true };
    let duplicate = || -> (r:bool) ensures !r, { false };
    let skip = || -> (r:Result<usize,u8>) requires false, { Ok(1) };
    let denied = || -> (r:u8) ensures r == 2, { 2 };
    let empty = || -> (r:u8) ensures r == 3, { 3 };
    let zero = || -> (r:Result<usize,u8>) ensures r == Ok::<usize,u8>(0), { Ok(0) };
    let one = || -> (r:Result<usize,u8>) ensures r == Ok::<usize,u8>(1), { Ok(1) };
    let broken = || -> (r:Result<usize,u8>) ensures r == Err::<usize,u8>(4), { Err(4) };
    expect(matches!(binding_inputs(false, fresh, skip, denied, empty), Err(2)));
    expect(matches!(binding_inputs(true, duplicate, skip, denied, empty), Err(2)));
    expect(matches!(binding_inputs(true, fresh, zero, denied, empty), Err(3)));
    expect(binding_inputs(true, fresh, one, denied, empty).is_ok());
    expect(matches!(binding_inputs(true, fresh, broken, denied, empty), Err(4)));
    expect(requires_all_bindings("declared-complete", false));
    expect(requires_all_bindings("draft", true));
    expect(!requires_all_bindings("draft", false));
    expect(!consumer_valid(None));
    expect(!consumer_valid(Some(false)));
    expect(consumer_valid(Some(true)));
}
}

#[cfg(not(verus_keep_ghost))]
fn coverage() -> Value {
    json!({"schema":"chrono-input-coverage/v1",
    "required":[{"consumer":"judge:registration","domains":["git-facts","remote-response"]}],
    "rows":[
        {"consumer":"judge:registration","domain":"git-facts","state":"bound",
         "bindings":["registration-git-facts"],"reason":"registered executable and environment observations"},
        {"consumer":"judge:registration","domain":"remote-response","state":"not-applicable",
         "bindings":[],"reason":"fixture reads only local committed objects"}
    ]})
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn scoped_selectors_stop_at_the_first_error_and_forward_fixed_inputs() {
    let mut h = BoundHost::new();
    h.host.edit(".chrono-harness/FILEMAP.json", |map| {
        map["schema_version"] = json!(2);
        map["execution_plans"] = json!({});
    });
    h.host.edit(".chrono-harness/judges.json", |doc| {
        for name in ["filemap", "routes"] {
            let mut judge = doc["judges"][0].clone();
            judge["id"] = json!(name);
            judge["executable"] = json!(".chrono-harness/bin/chrono-harness");
            doc["judges"].as_array_mut().unwrap().push(judge);
        }
    });
    h.host.edit(CONFIG, |cfg| {
        let mut c = coverage();
        for consumer in [
            "judge:filemap".to_owned(), "judge:routes".to_owned(),
            format!("operation:{}", cfg["canonical_check"]["operation"].as_str().unwrap()),
            format!("operation:{}", cfg["canonical_check"]["inputs"]["local"]["operation"].as_str().unwrap()),
            format!("operation:{}", cfg["canonical_check"]["inputs"]["ci"]["operation"].as_str().unwrap()),
        ] {
            c["required"].as_array_mut().unwrap().push(json!({"consumer":consumer,"domains":["runtime"]}));
            c["rows"].as_array_mut().unwrap().push(json!({"consumer":consumer,"domain":"runtime","state":"not-applicable","bindings":[],"reason":"fixture"}));
        }
        cfg["input_closure"]["status"] = json!("incomplete");
        cfg["input_closure"]["scope"] = json!("selected-tests");
        cfg["input_closure"]["coverage"] = c;
    });
    let state = h.host.root().join(".chrono-harness/state");
    let routes = state.join("routes-request.json");
    let mut impact = json!({"tests":["test:chosen"],"retired_tests":[],"findings":[
        {"level":"warning"},{"level":"error","message":"first failure"},{"level":"error","message":"later failure"}
    ]});
    write(&state, "endpoint-impact.json", &impact);
    let (exit, report) = h.run();
    let findings = report["findings"].to_string();
    assert_ne!(exit, 0);
    assert!(
        findings.contains("first failure") && !findings.contains("later failure"),
        "{findings}"
    );
    assert!(!routes.exists());
    impact["findings"] = json!([{"level":"warning"}]);
    write(&state, "endpoint-impact.json", &impact);
    let (exit, report) = h.run();
    assert_eq!(exit, 0, "{}", report["findings"]);
    let endpoint: Value =
        serde_json::from_slice(&fs::read(state.join("endpoint-request.json")).unwrap()).unwrap();
    assert_eq!(
        endpoint,
        json!({"config":CONFIG,"base":h.host.base,"candidate":h.host.candidate})
    );
    let received: Value = serde_json::from_slice(&fs::read(routes).unwrap()).unwrap();
    assert_eq!(received["tests"], impact["tests"]);
    assert_eq!(received["retired_tests"], impact["retired_tests"]);
    assert_eq!(
        received["base"][CONFIG]["input_closure"]["status"],
        "declared-complete"
    );
    assert_eq!(
        received["candidate"][CONFIG]["input_closure"]["scope"],
        "selected-tests"
    );
    assert_eq!(
        report["outputs"]["input_selection"]["selected_tests"],
        impact["tests"]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn optional_coverage_adopts_without_rewriting_legacy_v3_and_preserves_claim_boundary() {
    let mut h = BoundHost::new();
    let (exit, legacy) = h.run();
    assert_eq!(exit, 0, "{legacy}");
    assert!(legacy["outputs"].get("input_coverage").is_none());
    let old = request_fixture::blob(h.host.root(), &h.host.base, CONFIG);
    h.host.edit(CONFIG, |config| {
        config["input_closure"]["coverage"] = coverage()
    });
    let (exit, report) = run_with_endpoint_inputs(&h);
    assert_eq!(exit, 0, "{}", report["findings"]);
    let result = &report["outputs"]["input_coverage"];
    assert_eq!(result["scope"], "declared-domains");
    assert_eq!(result["declaration"], coverage());
    assert_eq!(result["completeness_proven"], false);
    assert_eq!(
        report["outputs"]["effective_inputs"]["completeness_proven"],
        false
    );
    assert_eq!(
        request_fixture::blob(h.host.root(), &h.host.base, CONFIG),
        old
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn incomplete_domain_accounting_cannot_claim_declared_complete() {
    for case in [
        "missing-row",
        "empty-binding",
        "empty-inputs",
        "unknown-binding",
        "wrong-consumer",
        "duplicate-row",
        "duplicate-binding",
        "missing-reason",
        "unresolved",
        "uncovered-binding",
        "empty-scope",
        "unknown-schema",
        "unknown-field",
        "duplicate-domain",
    ] {
        let mut h = BoundHost::new();
        h.host.edit(CONFIG, |config| {
            let mut c = coverage();
            match case {
                "missing-row" => {
                    c["rows"].as_array_mut().unwrap().pop();
                }
                "empty-binding" => c["rows"][0]["bindings"] = json!([]),
                "empty-inputs" => config["input_closure"]["bindings"][0]["inputs"] = json!([]),
                "unknown-binding" => c["rows"][0]["bindings"] = json!(["missing"]),
                "wrong-consumer" => {
                    config["input_closure"]["bindings"][0]["consumer"] = json!("test:other")
                }
                "duplicate-row" => {
                    let row = c["rows"][0].clone();
                    c["rows"].as_array_mut().unwrap().push(row);
                }
                "duplicate-binding" => {
                    c["rows"][0]["bindings"] =
                        json!(["registration-git-facts", "registration-git-facts"])
                }
                "missing-reason" => {
                    c["rows"][1].as_object_mut().unwrap().remove("reason");
                }
                "unresolved" => c["rows"][1]["state"] = json!("unresolved"),
                "uncovered-binding" => {
                    c["rows"][0]["state"] = json!("not-applicable");
                    c["rows"][0]["bindings"] = json!([]);
                }
                "empty-scope" => {
                    c["required"] = json!([]);
                    c["rows"] = json!([]);
                }
                "unknown-schema" => c["schema"] = json!("chrono-input-coverage/v999"),
                "unknown-field" => c["rows"][0]["complete"] = json!(true),
                "duplicate-domain" => {
                    c["required"][0]["domains"] = json!(["git-facts", "git-facts"])
                }
                _ => unreachable!(),
            }
            config["input_closure"]["coverage"] = c;
        });
        let (exit, report) = run_with_endpoint_inputs(&h);
        assert_eq!(exit, 2, "{case}: {}", report["findings"]);
        assert!(
            finding(&report, "E_SCHEMA"),
            "{case}: {}",
            report["findings"]
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn unresolved_draft_is_readable_but_not_activated_and_legacy_schemas_reject_coverage() {
    let mut h = BoundHost::new();
    h.host.edit(CONFIG, |config| {
        config["input_closure"]["coverage"] = coverage();
        config["input_closure"]["coverage"]["rows"][1]["state"] = json!("unresolved");
        config["input_closure"]["status"] = json!("incomplete");
        config["input_closure"]["unresolved"] = json!(["remote-response"]);
    });
    let (exit, report) = run_with_endpoint_inputs(&h);
    assert_eq!(exit, 2, "{}", report["findings"]);
    assert!(finding(&report, "E_EVIDENCE_UNRESOLVED"));
    assert!(!finding(&report, "E_SCHEMA"), "{}", report["findings"]);
    for version in [1, 2] {
        let mut host = Host::new();
        host.edit(CONFIG, |config| {
            config["schema_version"] = json!(version);
            config["input_closure"]["coverage"] = coverage();
        });
        assert!(finding(&host.run().1, "E_SCHEMA"));
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn coverage_never_admits_unknown_consumers_or_invents_absence() {
    for case in ["unknown-consumer", "file-consumer", "false-absence"] {
        let mut h = BoundHost::new();
        h.host.edit(CONFIG, |config| {
            let mut c = coverage();
            if case == "false-absence" {
                c["rows"][0]["state"] = json!("absent");
            } else {
                let consumer = if case == "file-consumer" {
                    "file:document.txt"
                } else {
                    "judge:missing"
                };
                c["required"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"consumer":consumer,"domains":["none"]}));
                c["rows"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"consumer":consumer,"domain":"none",
                    "state":"not-applicable","bindings":[],"reason":"explicit fixture assertion"}));
            }
            config["input_closure"]["coverage"] = c;
        });
        let (exit, report) = run_with_endpoint_inputs(&h);
        assert_eq!(exit, 1, "{case}: {}", report["findings"]);
        let code = if case == "false-absence" {
            "E_INPUT_UNDECLARED"
        } else {
            "E_REFERENCE"
        };
        assert!(finding(&report, code), "{case}: {}", report["findings"]);
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn absent_domain_uses_retained_file_absence_and_detects_new_bytes() {
    let mut h = BoundHost::new();
    let absent = fs::canonicalize(h.host.root())
        .unwrap()
        .join(".chrono-harness/state/credential.json");
    h.host.edit(CONFIG, |config| {
        config["environment"]["inputs"].as_array_mut().unwrap().push(json!({
            "id":"credential","location":absent,"presence":"absent"}));
        config["input_closure"]["bindings"].as_array_mut().unwrap().push(json!({
            "id":"credential-absence","consumer":"judge:registration","kind":"credential",
            "inputs":["input:credential"]}));
        let mut c = coverage();
        c["required"][0]["domains"].as_array_mut().unwrap().push(json!("credential"));
        c["rows"].as_array_mut().unwrap().push(json!({"consumer":"judge:registration","domain":"credential",
            "state":"absent","bindings":["credential-absence"],"reason":"no credential file is present"}));
        config["input_closure"]["coverage"] = c;
    });
    h.host.edit(".chrono-harness/FILEMAP.json", |map| {
        map["project_edges"].as_array_mut().unwrap().push(
            json!({"from":"input:credential","kind":"runtime-input","to":"judge:registration"}),
        )
    });
    let (exit, report) = run_with_endpoint_inputs(&h);
    assert_eq!(exit, 0, "{}", report["findings"]);
    fs::write(&absent, b"not-secret-fixture").unwrap();
    let (exit, report) = run_with_endpoint_inputs(&h);
    assert_eq!(exit, 2, "{}", report["findings"]);
    assert!(
        finding(&report, "E_EVIDENCE_UNRESOLVED"),
        "{}",
        report["findings"]
    );
}
