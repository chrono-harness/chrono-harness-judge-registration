use chrono_judge_registration::Registrations;
use chrono_registration_fixture as support;
use serde_json::{Value, json};

fn validate(projects: &Value) -> Result<(), String> {
    let mut values = support::values();
    values.insert(support::PROJECTS.into(), projects.clone());
    Registrations::load(&values, support::CONFIG).map(|_| ())
}

fn registry(version: u64) -> Value {
    let action = json!({"execute":{"operation":"host.action","tool":"host","argv":[]}});
    json!({
        "schema_version":version,"status":"active","owners":["p","t","s","st"],
        "projects":[
            {"id":"p","kind":"production","test_project":"t","actions":action},
            {"id":"t","kind":"test","tests_for":"p","actions":action}
        ],
        "scripts":[
            {"id":"s","path":"arbitrary/input.bin","test_script":"st","actions":action},
            {"id":"st","path":"elsewhere/assertions.data","tests_for":"s","actions":action}
        ]
    })
}

#[test]
fn absent_or_ambiguous_pair_names_the_registered_owner() {
    for (collection, field, label) in [
        ("projects", "test_project", "project"),
        ("scripts", "test_script", "script"),
    ] {
        for has_both in [false, true] {
            let mut projects = registry(1);
            let row = &mut projects[collection][0];
            let id = row["id"].as_str().unwrap().to_owned();
            if has_both {
                row["tests_for"] = json!("other");
            } else {
                row.as_object_mut().unwrap().remove(field);
            }
            let message = validate(&projects).unwrap_err();
            assert!(
                message.contains(&format!("E_TEST_PAIR: {label}:{id}")),
                "{message}"
            );
        }
    }
}

#[test]
fn v2_requires_language_for_every_project_and_script() {
    let mut values = registry(2);
    for collection in ["projects", "scripts"] {
        for row in values[collection].as_array_mut().unwrap() {
            row["language"] = json!("host-language");
        }
    }
    validate(&values).unwrap();
    for collection in ["projects", "scripts"] {
        for index in 0..2 {
            let mut missing = values.clone();
            missing[collection][index]
                .as_object_mut()
                .unwrap()
                .remove("language");
            let entry = match collection {
                "projects" => format!("project {}", missing[collection][index]["id"]),
                _ => format!(
                    "script {} at {}",
                    missing[collection][index]["id"], missing[collection][index]["path"]
                ),
            };
            assert_eq!(
                validate(&missing).unwrap_err(),
                format!("projects: {entry}: missing field language")
            );
            for bad in [Value::Null, json!(""), json!(["rust"]), json!(2)] {
                let mut invalid = values.clone();
                invalid[collection][index]["language"] = bad;
                assert_eq!(
                    validate(&invalid).unwrap_err(),
                    format!("projects: {entry}: language: expected nonempty string")
                );
            }
        }
    }
}

#[test]
fn v1_keeps_its_original_contract_and_rejects_v2_fields() {
    let mut values = registry(1);
    validate(&values).unwrap();
    values["projects"][0]["language"] = json!("rust");
    assert!(
        validate(&values)
            .unwrap_err()
            .contains("unknown field language")
    );
    values["schema_version"] = json!(3);
    assert!(
        validate(&values)
            .unwrap_err()
            .contains("unsupported schema_version")
    );
}

#[test]
fn retirement_structure_accepts_joint_pair_removal_and_rejects_a_surviving_producer() {
    let old = support::values();
    let a = support::load(&old);
    let mut candidate = old.clone();
    candidate.get_mut(support::PROJECTS).unwrap()["projects"] = json!([]);
    candidate.get_mut(support::WORKFLOW).unwrap()["retirements"] = json!([
        {"kind":"test","id":"t","replacement":null,"reason":"pair retired"},
        {"kind":"project","id":"p","replacement":null,"reason":"product retired"}
    ]);
    let b = support::load(&candidate);
    assert_eq!(
        chrono_judge_registration::validate_test_retirement(&a, &b, "test:t").unwrap(),
        None
    );
    candidate.get_mut(support::PROJECTS).unwrap()["projects"] =
        json!([old[support::PROJECTS]["projects"][0]]);
    let b = support::load(&candidate);
    assert_eq!(
        chrono_judge_registration::validate_test_retirement(&a, &b, "test:t").unwrap_err(),
        "E_REQUIRED_TEST_REMOVED: joint producer/test removal required: test:t"
    );
}

#[test]
fn retirement_structure_resolves_grouped_alias_owner_and_requires_producer_declaration() {
    let mut old = support::values();
    let mut grouped = old[support::PROJECTS]["projects"][1]["actions"]["execute"].clone();
    grouped["operation"] = json!("execute.grouped");
    old.get_mut(support::PROJECTS).unwrap()["projects"][1]["actions"]["grouped"] = grouped;
    old.get_mut(support::PROJECTS).unwrap()["projects"][1]["test_groups"] =
        json!({"t":"execute","opaque/suffix":"grouped"});
    let a = support::load(&old);
    let mut candidate = old.clone();
    candidate.get_mut(support::PROJECTS).unwrap()["projects"] = json!([]);
    candidate.get_mut(support::WORKFLOW).unwrap()["retirements"] = json!([
        {"kind":"test","id":"opaque/suffix","replacement":null,"reason":"pair retired"}
    ]);
    let b = support::load(&candidate);
    assert_eq!(
        chrono_judge_registration::validate_test_retirement(&a, &b, "test:opaque/suffix")
            .unwrap_err(),
        "E_REQUIRED_TEST_REMOVED: missing/ambiguous project:p for test:opaque/suffix"
    );
    candidate.get_mut(support::WORKFLOW).unwrap()["retirements"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":"project","id":"p","replacement":null,"reason":"product retired"}));
    let b = support::load(&candidate);
    assert_eq!(
        chrono_judge_registration::validate_test_retirement(&a, &b, "test:opaque/suffix").unwrap(),
        None
    );
}

#[test]
fn retirement_structure_requires_a_declared_unique_current_replacement() {
    let old = support::values();
    let a = support::load(&old);
    let mut candidate = old.clone();
    candidate.get_mut(support::PROJECTS).unwrap()["owners"]
        .as_array_mut()
        .unwrap()
        .push(json!("current"));
    candidate.get_mut(support::PROJECTS).unwrap()["projects"][1]["id"] = json!("current");
    candidate.get_mut(support::PROJECTS).unwrap()["projects"][0]["test_project"] = json!("current");
    let b = support::load(&candidate);
    assert!(
        chrono_judge_registration::validate_test_retirement(&a, &b, "test:t")
            .unwrap_err()
            .contains("E_REQUIRED_TEST_REMOVED")
    );
    candidate.get_mut(support::WORKFLOW).unwrap()["retirements"] = json!([
        {"kind":"test","id":"t","replacement":"current","reason":"current consumer migrated"}
    ]);
    let b = support::load(&candidate);
    assert_eq!(
        chrono_judge_registration::validate_test_retirement(&a, &b, "test:t").unwrap(),
        Some("test:current".into())
    );
    let mut ambiguous = candidate.clone();
    support::script_pair(&mut ambiguous, "current");
    let b = support::load(&ambiguous);
    assert!(
        chrono_judge_registration::validate_test_retirement(&a, &b, "test:t")
            .unwrap_err()
            .contains("replacement missing/ambiguous")
    );
    candidate.get_mut(support::PROJECTS).unwrap()["projects"] = json!([]);
    let b = support::load(&candidate);
    assert!(
        chrono_judge_registration::validate_test_retirement(&a, &b, "test:t")
            .unwrap_err()
            .contains("replacement missing/ambiguous")
    );
}

#[test]
fn retirement_query_binds_each_requested_test_to_its_original_decision() {
    let old = support::values();
    let mut candidate = old.clone();
    candidate.get_mut(support::PROJECTS).unwrap()["projects"] = json!([]);
    candidate.get_mut(support::WORKFLOW).unwrap()["retirements"] = json!([
        {"kind":"test","id":"t","replacement":null,"reason":"pair retired"},
        {"kind":"project","id":"p","replacement":null,"reason":"product retired"}
    ]);
    let run = |candidate: &support::Values| {
        let input = json!({"endpoints":{"mode":"documents","config":support::CONFIG,
            "base":old,"candidate":candidate},"judge":"routes","retired_tests":["test:t","test:absent","test:t"]});
        chrono_judge_registration::test_retirements::query(
            std::path::Path::new("."),
            input.to_string().as_bytes(),
        )
        .unwrap()
    };
    let reply = run(&candidate);
    assert_eq!(reply["request_id"], Value::Null);
    assert_eq!(
        reply["downstream"],
        json!(chrono_judge_registration::downstream_validator(
            &support::load(&candidate),
            "routes"
        ))
    );
    assert_eq!(
        reply["retirements"],
        json!({"test:t":{"Ok":null},"test:absent":{"Err":"E_RETIREMENT: test is not a removed baseline identity: test:absent"}})
    );
    assert_eq!(
        run(&old)["retirements"]["test:t"]["Err"],
        "E_RETIREMENT: test is not a removed baseline identity: test:t"
    );
}

#[test]
fn scoped_ci_receives_only_requested_retirements_with_the_old_cost_and_definitions() {
    let old = support::values();
    let mut candidate = old.clone();
    candidate.get_mut(support::PROJECTS).unwrap()["projects"] = json!([]);
    candidate.get_mut(support::WORKFLOW).unwrap()["retirements"] = json!([
        {"kind":"test","id":"t","replacement":null,"reason":"pair retired"},
        {"kind":"project","id":"p","replacement":null,"reason":"product retired"}
    ]);
    let base = "a".repeat(40);
    let head = "b".repeat(40);
    let run = |retired: &[&str]| {
        let input = json!({"config":support::CONFIG,"base":base,"candidate":head,"git":null,
            "mode":"schedule","documents":[old,candidate],"retired":retired});
        chrono_judge_registration::ci_transition::query(
            std::path::Path::new("."),
            input.to_string().as_bytes(),
        )
        .unwrap()
    };
    let none = run(&[]);
    assert_eq!(
        none["result"]["Ok"]["tools"],
        candidate[support::CONFIG]["tools"]
    );
    assert_eq!(none["result"]["Ok"]["retirements"], json!({}));
    let reply = run(&["test:t"]);
    assert_eq!(reply["previous"], base);
    assert_eq!(reply["candidate"], head);
    assert_eq!(reply["git_facts"], Value::Null);
    let row = &reply["result"]["Ok"]["retirements"]["test:t"];
    assert_eq!(row["replacement"], Value::Null, "{reply}");
    let cost = old[support::FM]["test_costs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["test"] == "t")
        .unwrap();
    assert_eq!(row["context"]["cost"]["reference"], cost["cost"]);
    assert_eq!(
        row["context"]["cost"]["value"],
        old[support::FM]["cost_models"][cost["cost"].as_str().unwrap()]
    );
    assert!(!row["context"]["definitions"].as_array().unwrap().is_empty());
    assert!(
        run(&["test:unknown"])["result"]["Err"]
            .as_str()
            .unwrap()
            .contains("E_RETIREMENT")
    );
}

#[test]
fn assertion_responsibility_belongs_to_the_owning_v2_test() {
    let mut r = registry(2);
    for key in ["projects", "scripts"] {
        for row in r[key].as_array_mut().unwrap() {
            row["language"] = json!("rust");
        }
    }
    r["scripts"][1]["assertion_helpers"] = json!({"test:st":["probe"]});
    assert!(validate(&r).is_ok());
    for invalid in [
        json!({"test:t":["probe"]}),
        json!({"test:st":["probe","probe"]}),
        json!({"test:st":[]}),
    ] {
        r["scripts"][1]["assertion_helpers"] = invalid;
        assert!(validate(&r).is_err());
    }
    r["scripts"][1]
        .as_object_mut()
        .unwrap()
        .remove("assertion_helpers");
    r["scripts"][0]["assertion_helpers"] = json!({"test:st":["probe"]});
    assert!(validate(&r).is_err());
    let mut legacy = registry(1);
    legacy["projects"][1]["assertion_helpers"] = json!({"test:t":["probe"]});
    assert!(validate(&legacy).is_err());
}

#[test]
fn joint_retirements_belong_to_the_fragment_that_owned_the_fixed_pair() {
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
    let retired = BTreeSet::from(["test:t".to_owned()]);
    let selected = BTreeSet::new();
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
