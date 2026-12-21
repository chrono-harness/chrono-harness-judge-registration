#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn cost_lookup_requires_one_old_row_and_preserves_its_reference() {
    use super::registration::ci_transition::old_cost;
    let key = |r:u8| -> (k: Option<u8>) ensures k == Some(r), { Some(r) };
    let model = |k:&u8| -> (v: Option<bool>) ensures v == Some(*k == 34u8), { Some(*k == 34u8) };
    let missing = || -> (e:String) ensures e@ == "missing or ambiguous"@, {
        "missing or ambiguous".to_string()
    };
    let value = old_cost(Some(34u8), false, key, model, missing);
    super::expect(matches!(value, Ok((34, true))));
    let duplicate = old_cost(Some(34u8), true, key, model, missing);
    assert(duplicate matches Err(e) && e@ == "missing or ambiguous"@);
    let absent = old_cost(None, false, key, model, missing);
    assert(absent matches Err(e) && e@ == "missing or ambiguous"@);
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_judge_registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use chrono_registration_fixture as support;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};

#[cfg(not(verus_keep_ghost))]
fn validate(projects: &Value) -> Result<(), String> {
    let mut values = support::values();
    values.insert(support::PROJECTS.into(), projects.clone());
    Registrations::load(&values, support::CONFIG).map(|_| ())
}

#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
fn repair_requires_one_matching_record_and_the_exact_definition_set() {
    use chrono_judge_registration::ambiguity_repaired;
    let mut docs = support::values();
    support::script_pair(&mut docs, "st");
    let workflow = docs.get_mut(support::WORKFLOW).unwrap();
    workflow["schema_version"] = json!(3);
    let repair =
        json!({"node":"test:t","definitions":["project:t","script:old"],"replacement":"test:t"});
    workflow["historical_profiles"] = json!([{
        "id":"test","script":"s","test":"st","mappings":[],"legacy_records":[],
        "ambiguities":[{"node":"test:unrelated","definitions":["other"],"replacement":"test:st"},repair],
        "from_versions":{"config":1,"projects":1,"workflow":1,"filemap":1,"judges":1},
        "to_versions":{"config":5,"projects":1,"workflow":3,"filemap":1,"judges":2}
    }]);
    let ids = ["script:old".to_owned(), "project:t".to_owned()];
    let run = |docs: &support::Values, definitions: &[String]| {
        ambiguity_repaired(&support::load(docs), "test:t", definitions)
    };
    assert!(run(&docs, &ids));
    assert!(!run(&docs, &ids[..1]));
    let mut missing = docs.clone();
    missing.get_mut(support::WORKFLOW).unwrap()["historical_profiles"][0]["ambiguities"][1]["replacement"] =
        json!("test:st");
    assert!(!run(&missing, &ids));
    docs.get_mut(support::WORKFLOW).unwrap()["historical_profiles"][0]["ambiguities"]
        .as_array_mut()
        .unwrap()
        .push(repair);
    assert!(!run(&docs, &ids));
}

#[test]
#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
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
    let schedule = |old: &support::Values, retired: &[&str], mode: &str| {
        let input = json!({"config":support::CONFIG,"base":base,"candidate":head,"git":null,
            "mode":mode,"documents":[old,candidate],"retired":retired});
        chrono_judge_registration::ci_transition::query(
            std::path::Path::new("."),
            input.to_string().as_bytes(),
        )
        .unwrap()
    };
    let run = |retired: &[&str]| schedule(&old, retired, "schedule");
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
    assert_eq!(
        schedule(&old, &["test:t"], "full-schedule")["result"]["Err"],
        "full scheduling determines retirements after registration"
    );
    let mut altered = old.clone();
    altered.get_mut(support::FM).unwrap()["test_costs"] = json!([]);
    assert_eq!(
        schedule(&altered, &["test:t"], "schedule")["result"]["Err"],
        "E_RETIREMENT: old test cost missing/ambiguous: test:t"
    );
    assert_eq!(
        schedule(&altered, &[], "schedule")["result"]["Ok"]["retirements"],
        json!({})
    );
    let mut unrelated = cost.clone();
    unrelated["test"] = json!("other");
    altered.get_mut(support::FM).unwrap()["test_costs"] = json!([unrelated, cost]);
    let later = schedule(&altered, &["test:t"], "schedule");
    assert_eq!(later["result"]["Ok"]["retirements"]["test:t"], *row);
    altered.get_mut(support::FM).unwrap()["test_costs"] = json!([cost, cost]);
    for selected in [&["test:t"][..], &[]] {
        assert_eq!(
            schedule(&altered, selected, "schedule")["result"]["Err"],
            "base: filemap: duplicate ID t"
        );
    }
    for (key, error) in [
        (Value::Null, "base: filemap: expected nonempty string"),
        (json!("absent-model"), "old cost model missing"),
    ] {
        altered.get_mut(support::FM).unwrap()["test_costs"] = json!([{"test":"t","cost":key}]);
        assert_eq!(
            schedule(&altered, &["test:t"], "schedule")["result"]["Err"],
            error
        );
    }
    assert!(
        run(&["test:unknown"])["result"]["Err"]
            .as_str()
            .unwrap()
            .contains("E_RETIREMENT")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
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
