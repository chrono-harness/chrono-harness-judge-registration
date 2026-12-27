//! FILEMAP and CI consume these registration responses at the process boundary.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn ambiguous_or_incomplete_test_aliases() {
    use super::registration::registrations::{bindings_complete, unique_definition};
    let pair = [1u8, 2u8];
    let single = [2u8];
    let absent: [u8; 0] = [];
    super::expect(unique_definition(&pair).is_none());
    super::expect(unique_definition(&absent).is_none());
    let chosen = unique_definition(&single);
    assert(chosen matches Some(value) && *value == 2u8);
    super::expect(bindings_complete(2, 2));
    super::expect(!bindings_complete(2, 1));
    super::expect(!bindings_complete(1, 2));
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_judge_registration::impact_views;
#[cfg(not(verus_keep_ghost))]
use chrono_registration_fixture::{CONFIG, FM, Values, load, script_pair, values};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, path::Path};

#[cfg(not(verus_keep_ghost))]
#[expect(dead_code, reason = "Exercise query output without launching the CLI")]
#[path = "../../judge-registration/src/main.rs"]
mod cli;

#[cfg(not(verus_keep_ghost))]
fn originals(values: &Values) -> BTreeMap<&str, String> {
    values
        .iter()
        .map(|(path, value)| (path.as_str(), value.to_string()))
        .collect()
}

#[cfg(not(verus_keep_ghost))]
fn fixed(base: &Values, candidate: &Values) -> Result<Value, String> {
    let query = json!({
        "operation":{"mode":"endpoints","base":"1".repeat(40),"candidate":"2".repeat(40),"config":CONFIG},
        "originals":[originals(base),originals(candidate)]
    });
    impact_views::query(Path::new("."), query.to_string().as_bytes())
}

#[cfg(not(verus_keep_ghost))]
fn seal(request: &mut chrono_judge_registration::wire::Request) {
    let mut payload = serde_json::to_value(&*request).unwrap();
    payload.as_object_mut().unwrap().remove("request_id");
    request.request_id = chrono_judge_registration::wire::digest(&payload).unwrap();
}

#[test]
fn invalid_registration_cannot_be_interpreted_as_empty_impact() {
    let valid = values();
    let mut absent = valid.clone();
    absent.remove(FM);
    assert!(fixed(&absent, &valid).is_err());
    let mut wrong_files = valid.clone();
    wrong_files.get_mut(FM).unwrap()["files"] = json!({});
    assert!(fixed(&valid, &wrong_files).is_err());
    let mut guessed = valid.clone();
    guessed.get_mut(FM).unwrap()["files"][0]["edges"][0]["kind"] = json!("guessed");
    assert!(fixed(&guessed, &valid).is_err());
}

#[test]
fn endpoints_distinguish_absent_conflicting_and_invalid_claims() {
    let mut base = values();
    script_pair(&mut base, "st");
    let mut current = base.clone();
    let fm = current.get_mut(FM).unwrap();
    fm["schema_version"] = json!(2);
    fm["execution_plans"] = json!({});
    fm["execution_scheduling"] = json!({
        "max_running":2, "resources":["shared"], "claims":{
            "execute.p":{"resources":["shared"],"outputs":[]},
            "script.s":{"resources":[],"outputs":[]},
            "execute.t":{"resources":["shared"],"outputs":[]}
        }
    });
    let out = fixed(&base, &current).unwrap();
    assert_eq!(out["base"]["claim_conflicts"], json!({}));
    assert_eq!(
        out["candidate"]["claim_conflicts"],
        json!({
            "script.s":["script.s"],
            "execute.p":["execute.p","execute.t"],
            "execute.t":["execute.p","execute.t"]
        })
    );
    let mut unknown = current.clone();
    unknown.get_mut(FM).unwrap()["execution_scheduling"]["claims"]["other"] =
        json!({"resources":[],"outputs":[]});
    let missing = fixed(&base, &unknown).unwrap_err();
    assert!(
        missing.contains("unknown or ambiguous operation other"),
        "{missing}"
    );
    current.get_mut(FM).unwrap()["execution_scheduling"]["max_running"] = json!(0);
    let failure = fixed(&base, &current).unwrap_err();
    assert!(failure.contains("positive max_running"), "{failure}");
    let mut bad_base = base.clone();
    bad_base.get_mut(FM).unwrap()["files"] = json!({});
    assert_eq!(
        fixed(&bad_base, &current).unwrap_err(),
        fixed(&bad_base, &base).unwrap_err()
    );
}

#[test]
fn projection_preserves_colliding_and_unique_test_definitions() {
    let mut base = values();
    script_pair(&mut base, "t");
    let mut candidate = base.clone();
    script_pair(&mut candidate, "st2");
    let data = fixed(&base, &candidate).unwrap();
    let old = &data["base"];
    let new = &data["candidate"];
    assert_eq!(old["active_test_aliases"]["project:t"], json!(["test:t"]));
    assert_eq!(old["active_test_aliases"]["script:t"], json!(["test:t"]));
    assert_eq!(new["active_test_aliases"]["project:t"], json!(["test:t"]));
    assert_eq!(
        new["active_test_aliases"]["script:st2"],
        json!(["test:st2"])
    );
    assert_eq!(old["nodes"]["test:t"]["kind"], "test");
    let actions = |view: &Value, id: &str| {
        view["nodes"][id]["definitions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|definition| {
                (
                    definition["identity"].as_str().unwrap().to_owned(),
                    definition["value"]["actions"]["execute"]["operation"]
                        .as_str()
                        .unwrap()
                        .to_owned(),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        actions(old, "test:t"),
        [
            ("project:t".into(), "execute.t".into()),
            ("script:t".into(), "script.st".into())
        ]
    );
    assert_eq!(
        actions(new, "test:t"),
        [("project:t".into(), "execute.t".into())]
    );
    assert_eq!(
        actions(new, "test:st2"),
        [("script:st2".into(), "script.st".into())]
    );
    let original = load(&base);
    let repaired = load(&candidate);
    let old_nodes = original.node_data();
    assert!(old_nodes["test:t"].unique().is_none());
    assert_eq!(original.test_bindings()["test:t"].len(), 2);
    let mut new_nodes = repaired.node_data();
    let single = new_nodes.get_mut("test:t").unwrap();
    assert_eq!(single.unique().unwrap().identity, "project:t");
    assert_eq!(repaired.test_bindings()["test:t"][0].operation, "execute.t");
    single.definitions.clear();
    assert!(single.unique().is_none());
    for (registrations, encoded) in [(original, old), (repaired, new)] {
        for (id, view) in registrations.node_data() {
            let wire = &encoded["nodes"][&id]["definitions"];
            assert_eq!(
                wire.as_array().unwrap().len(),
                view.definitions.len(),
                "{id}"
            );
            for (n, definition) in view.definitions.iter().enumerate() {
                assert_eq!(wire[n]["identity"], definition.identity);
                assert_eq!(&wire[n]["value"], definition.value);
            }
            assert_eq!(wire.as_array().unwrap().len() == 1, view.unique().is_some());
        }
    }
    assert_eq!(data["repaired"], json!([]));
    assert!(data.get("git_facts").is_none());
}

#[test]
fn retained_environment_excludes_undeclared_entries_even_with_a_matching_digest() {
    let mut before = values();
    before.get_mut(CONFIG).unwrap()["environment"]["inherit"] = json!(["MODE"]);
    let mut after = before.clone();
    after.get_mut(CONFIG).unwrap()["environment"]["inherit"] = json!([]);
    let (old, new) = (load(&before), load(&after));
    let mut endpoints = json!({"base":{"inherited":{"MODE":"old"},"environment":{"MODE":"old"}},
        "candidate":{"inherited":{},"environment":{}}});
    let environments = |endpoints: &Value| {
        let evidence = json!({"schema":"chrono-effective-inputs/v1",
            "identity":chrono_judge_registration::wire::digest(endpoints).unwrap(), "endpoints":endpoints});
        chrono_judge_registration::inputs::effective_environments(&evidence, &old, &new)
    };
    let [base, candidate] = environments(&endpoints).unwrap().unwrap();
    assert_eq!(base["MODE"], "old");
    assert!(candidate.is_empty());
    endpoints["candidate"]["environment"]["UNKNOWN"] = json!("unrepresented");
    assert!(
        environments(&endpoints)
            .unwrap_err()
            .contains("candidate: effective environment differs")
    );
}

#[test]
fn workflow_views_bind_originals_and_preserve_retirement_failures_until_demanded() {
    use chrono_judge_registration::wire::{Request, Status};
    use chrono_registration_fixture::{JUDGES, PROJECTS, WORKFLOW, script_pair};
    let mut base = values();
    script_pair(&mut base, "st");
    let mut current = base.clone();
    current.get_mut(PROJECTS).unwrap()["projects"] = json!([]);
    current.get_mut(PROJECTS).unwrap()["scripts"] = json!([]);
    current.get_mut(JUDGES).unwrap()["judges"]
        .as_array_mut()
        .unwrap()
        .pop();
    current.get_mut(WORKFLOW).unwrap()["retirements"] = json!([
        {"kind":"test","id":"t","replacement":"missing","reason":"exercise an unresolved replacement"}
    ]);
    let base_id = "1".repeat(40);
    let head_id = "2".repeat(40);
    let context = "a".repeat(64);
    let digest =
        chrono_judge_registration::wire::digest(&json!({"base":base,"candidate":current})).unwrap();
    let mut request: Request = serde_json::from_value(json!({
        "protocol":"chrono-judge/v1","request_id":"","judge_id":"workflow","mode":"evaluate",
        "base":{"commit":base_id,"tree":base_id,"root":"."},
        "candidate":{"commit":head_id,"tree":head_id,"root":"."},
        "delta":[],"registries":{"base":"before","candidate":"after","digest":digest},
        "context":{"path":"context","sha256":context},"impact":{},"prior_results":[],
        "config_path":CONFIG,"checkout":{"head":head_id,"tracked":[],"untracked":[],"index_flags":[]},
        "runner":{"path":"runner","sha256":context,"version":"fixture"}
    })).unwrap();
    let mut previous = request.response(Status::Pass);
    previous.judge_id = "registration".into();
    previous.outputs.insert(
        "registration_view".into(),
        json!({
            "binding":{"base":base_id,"candidate":head_id,"registry":digest,"context":context},
            "base":base,"candidate":current,"historical":{}
        }),
    );
    request.prior_results.push(previous);
    seal(&mut request);
    let run = |request: &Request, replay| {
        let body = json!({"request":request,"replay":replay,
            "originals":[originals(&base),originals(&current)]});
        chrono_judge_registration::workflow_views::query(
            Path::new("."),
            body.to_string().as_bytes(),
        )
    };
    let full = run(&request, false).unwrap();
    assert_eq!(full["request_id"], request.request_id);
    assert_eq!(full["commits"], json!([base_id, head_id]));
    assert_eq!(full["changes"]["requests"]["Ok"]["test:t"], "test:missing");
    assert!(
        full["changes"]["removed_tests"]["test:t"]["Err"]
            .as_str()
            .unwrap()
            .contains("replacement missing/ambiguous")
    );
    let removed = full["changes"]["removed_owners"].as_array().unwrap();
    assert_eq!(removed.len(), 3);
    assert_eq!(removed[0]["kind"], "project");
    assert_eq!(removed[0]["id"], "p");
    assert_eq!(removed[1]["kind"], "script");
    assert_eq!(removed[1]["id"], "s");
    assert_eq!(removed[2]["kind"], "judge");
    assert_eq!(removed[2]["id"], "filemap");
    assert!(full["changes"]["removed_tests"]["test:st"]["Err"].is_string());
    assert!(
        full["changes"]["removed_owners"][0]["replacement"]["Err"]
            .as_str()
            .unwrap()
            .contains("missing/ambiguous project:p")
    );
    assert_eq!(full["effective_inputs"], json!({"Ok":null}));
    assert_eq!(run(&request, true).unwrap()["replayed"], true);
    request.scope = Some(chrono_judge_registration::wire::Scope::Unit {
        unit: "example".into(),
    });
    seal(&mut request);
    assert!(run(&request, false).unwrap()["changes"].is_null());
    request.judge_id = "another".into();
    assert!(run(&request, true).unwrap_err().contains("identity"));
}

#[test]
fn route_inputs_replay_the_checked_view_at_the_sealed_endpoints() {
    use chrono_judge_registration::wire::Request;
    let docs = values();
    let registry =
        chrono_judge_registration::wire::digest(&json!({"base":docs,"candidate":docs})).unwrap();
    let endpoint = json!({"commit":"1".repeat(40),"tree":"2".repeat(40),"root":"."});
    let context = "3".repeat(64);
    let mut request: Request=serde_json::from_value(json!({
        "request_id":"","protocol":"chrono-judge/v1","judge_id":"routes","mode":"evaluate",
        "base":endpoint,"candidate":endpoint,"delta":[],"registries":{"base":"before","candidate":"after","digest":registry},
        "context":{"path":"context","sha256":context},"impact":{},"prior_results":[],"config_path":CONFIG,
        "checkout":{"head":"1".repeat(40),"tracked":[],"untracked":[],"index_flags":[]},
        "runner":{"path":"runner","sha256":context,"version":"fixture"}
    })).unwrap();
    seal(&mut request);
    let view = json!({"binding":{"base":endpoint["commit"],"candidate":endpoint["commit"],"context":context,"registry":registry},
        "base":docs,"candidate":docs,"historical":{}});
    let mut body = json!({"request":request,"view":view,"selected":[]});
    let read = |q: &Value| {
        chrono_judge_registration::route_views::effective_inputs(q.to_string().as_bytes())
    };
    assert_eq!(
        read(&body).unwrap(),
        json!({"request_id":request.request_id,"effective_inputs":null})
    );
    for path in [".", "relative/checkout", "/original/checkout"] {
        let mut located = request.clone();
        located.candidate.root = path.into();
        seal(&mut located);
        body["request"] = json!(located);
        assert_eq!(read(&body).unwrap()["request_id"], located.request_id);
    }
    body["request"] = json!(request);
    body["view"]["binding"]["registry"] = json!("different");
    assert!(read(&body).unwrap_err().contains("binding mismatch"));
    body["view"] = view.clone();
    body["request"]["scope"] = json!({"kind":"collect","manifest":"reports.json"});
    assert!(read(&body).unwrap_err().contains("request identity"));
    request.scope = Some(chrono_judge_registration::wire::Scope::Collect {
        manifest: "reports.json".into(),
    });
    seal(&mut request);
    body["request"] = json!(request);
    assert!(
        read(&body)
            .unwrap_err()
            .contains("collection execution units missing")
    );
    let retirement = json!({"endpoints":{"mode":"view","view":view,"config":CONFIG},"judge":"routes","retired_tests":["test:t"]});
    let response = chrono_judge_registration::test_retirements::query(
        Path::new("."),
        retirement.to_string().as_bytes(),
    )
    .unwrap();
    assert_eq!(
        response["retirements"]["test:t"]["Err"],
        "E_RETIREMENT: test is not a removed baseline identity: test:t"
    );
}

#[test]
fn full_ci_schedule_retains_all_operations_for_a_colliding_test_id() {
    let mut after = values();
    let before = after.clone();
    script_pair(&mut after, "t");
    let input = json!({"base":"1".repeat(40),"candidate":"2".repeat(40),"config":CONFIG,
        "mode":"full-schedule","retired":[],"documents":[before,after]});
    let reply = chrono_judge_registration::ci_transition::query(
        Path::new("."),
        input.to_string().as_bytes(),
    )
    .unwrap();
    assert_eq!(reply["git_facts"], Value::Null);
    let plans = &reply["result"]["Ok"];
    assert_eq!(plans["previous"]["filemap"], *load(&before).filemap());
    assert_eq!(plans["candidate"]["projects"], *load(&after).projects());
    assert_eq!(
        plans["test_operations"]["test:t"],
        json!(["execute.t", "script.st"])
    );
}

#[cfg(not(verus_keep_ghost))]
fn send_reply(
    name: &str,
    value: &Value,
    read: impl Fn(&'static str) -> Option<Vec<u8>>,
    out: impl std::io::Write,
) -> Result<u8, String> {
    let cli::Route::Query(query) = cli::route(Some(name), false) else {
        panic!("missing query {name}");
    };
    cli::write_query_reply(&query, Some(name), Ok(value.clone()), read, out)
}

#[test]
fn query_transport_small_replies_stay_plain_and_keep_legacy_stdout_when_unset() {
    use chrono_registration_fixture::PROJECTS;
    use std::{fs, io::Read, os::unix::fs::PermissionsExt};
    let docs = values();
    let endpoint = json!({"config":docs[CONFIG],"filemap":docs[FM],"projects":docs[PROJECTS]});
    let ci = json!({
        "previous":"1".repeat(40), "candidate":"2".repeat(40),
        "git_facts":{"evidence":"Δ"},
        "result":{"Ok":{"previous":endpoint,"candidate":endpoint,
            "test_operations":{"test:t":["execute.t"]}}}
    });
    let impact = json!({"base":endpoint,"candidate":endpoint});
    for (name, key, reply) in [
        ("ci-transition-v1", "CHRONO_CI_TRANSITION_FILE", ci),
        ("impact-views-v1", "CHRONO_CI_COLLECTION_FILE", impact),
    ] {
        let mut plain = Vec::new();
        assert_eq!(send_reply(name, &reply, |_| None, &mut plain), Ok(0));
        assert_eq!(plain, serde_json::to_vec(&reply).unwrap());
        for flag in ["1", "01", "1 ", "true", ""] {
            let mut bytes = Vec::new();
            let lookup = |k: &'static str| match k {
                k if k == key => None,
                "CHRONO_IMPACT_VIEWS_GZIP" if name == "impact-views-v1" => {
                    Some(flag.as_bytes().to_vec())
                }
                _ => panic!("unexpected setting {k}"),
            };
            assert_eq!(send_reply(name, &reply, lookup, &mut bytes), Ok(0));
            if name == "impact-views-v1" && flag == "1" {
                let mut decoder = flate2::bufread::GzDecoder::new(bytes.as_slice());
                let mut decoded = Vec::new();
                decoder.read_to_end(&mut decoded).unwrap();
                assert_eq!(decoded, plain);
                assert!(decoder.into_inner().is_empty());
            } else {
                assert_eq!(bytes, plain);
            }
        }
        let dir = tempfile::tempdir().unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let path = dir.path().join("reply.json");
        let mut stdout = Vec::new();
        let read = |k: &'static str| {
            assert_eq!(k, key, "the file setting takes precedence over gzip");
            Some(path.as_os_str().as_encoded_bytes().to_vec())
        };
        assert_eq!(send_reply(name, &reply, read, &mut stdout), Ok(0));
        assert_eq!(stdout, plain);
        assert!(!path.exists());
    }
    let mut plain = Vec::new();
    assert_eq!(
        send_reply(
            "filemap-view-v1",
            &json!({}),
            |_| panic!("unrelated query"),
            &mut plain
        ),
        Ok(0)
    );
    assert_eq!(plain, b"{}");
}

#[test]
fn query_transport_rejects_bad_paths_then_recovers_to_the_pipe() {
    use std::{fs, os::unix::fs::PermissionsExt};
    let dir = tempfile::tempdir().unwrap();
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let path = dir.path().join("reply.json");
    let bytes = path.as_os_str().as_encoded_bytes();
    let refusal = json!({"result":{"Err":"refused"}});
    let send = |raw: &[u8], out: &mut Vec<u8>| {
        send_reply(
            "impact-views-v1",
            &refusal,
            |key| {
                assert_eq!(key, "CHRONO_CI_COLLECTION_FILE");
                Some(raw.to_vec())
            },
            out,
        )
    };
    let reject = |raw: &[u8]| {
        let mut out = Vec::new();
        assert_eq!(cli::cli_exit(send(raw, &mut out), |_| {}), 2);
        assert!(out.is_empty());
    };
    for raw in [
        b"".as_slice(),
        b"reply.json",
        b"relative/reply.json",
        b"/bad\0/reply.json",
    ] {
        reject(raw);
    }
    for name in ["other.json", "xreply.json", "reply.json/", "reply.json/."] {
        reject(dir.path().join(name).as_os_str().as_encoded_bytes());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    let mut stdout = Vec::new();
    assert_eq!(send(bytes, &mut stdout), Ok(0));
    assert_eq!(stdout, serde_json::to_vec(&refusal).unwrap());
    assert!(!path.exists());
}

#[test]
fn query_transport_never_reports_success_on_write_or_flush_failure() {
    use std::io::{self, Write};
    struct Sink {
        left: usize,
        flush_error: bool,
    }
    impl Write for Sink {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            if self.left == 0 {
                return Err(io::Error::other("output full"));
            }
            let n = self.left.min(buf.len()).min(3);
            self.left -= n;
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            if self.flush_error {
                return Err(io::Error::other("flush failed"));
            }
            Ok(())
        }
    }
    let mut stdout = Vec::new();
    let failed = cli::write_query_reply(
        &cli::Query::CiTransition,
        Some("ci-transition-v1"),
        Err("bad request".into()),
        |_| panic!("failed query read a switch"),
        &mut stdout,
    );
    assert_eq!(failed, Err("bad request".into()));
    assert!(stdout.is_empty());
    let value = json!({"result":{"Err":"refused"}});
    let plain = serde_json::to_vec(&value).unwrap();
    for (left, flush_error, error) in [
        (0, false, "output full"),
        (plain.len() - 1, false, "output full"),
        (usize::MAX, true, "flush failed"),
    ] {
        let sink = || Sink { left, flush_error };
        assert_eq!(
            cli::write_file_reply(&plain, Ok(sink()), &mut stdout),
            Err(error.into())
        );
        assert!(stdout.is_empty());
        let mut file = Vec::new();
        assert_eq!(
            cli::write_file_reply(&plain, Ok(&mut file), sink()),
            Err(error.into())
        );
        assert_eq!(file, plain);
        assert_eq!(
            send_reply("ci-transition-v1", &value, |_| None, sink()),
            Err(error.into())
        );
        assert_eq!(
            send_reply(
                "ci-transition-v1",
                &value,
                |_| Some(b"/reply.json".to_vec()),
                sink()
            ),
            Err(error.into())
        );
    }
    let mut file = Vec::new();
    assert_eq!(
        cli::write_file_reply(&plain, Ok(&mut file), &mut stdout),
        Ok(0)
    );
    assert_eq!(file, plain);
    assert_eq!(
        stdout,
        format!(
            "chrono-ci-file-v1 {}\n",
            chrono_judge_registration::wire::sha256(&plain)
        )
        .as_bytes()
    );
}

#[test]
fn query_transport_selects_by_encoded_bytes_and_never_overwrites_a_file() {
    use std::{
        fs,
        os::unix::fs::{PermissionsExt, symlink},
    };
    const CUT: usize = 67_108_864;
    const LIMIT: usize = 134_217_728;
    let dir = tempfile::tempdir().unwrap();
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let path = dir.path().join("reply.json");
    let other = dir.path().join("other");
    let send = |n: usize, name: &str, key: &str, out: &mut Vec<u8>| {
        let cli::Route::Query(query) = cli::route(Some(name), false) else {
            panic!()
        };
        // Quotation marks, UTF-8 delta and an escaped newline occupy six encoded bytes.
        let mut text = "x".repeat(n - 6);
        text.push_str("Δ\n");
        cli::write_query_reply(
            &query,
            Some(name),
            Ok(Value::String(text)),
            |k| {
                assert_eq!(k, key);
                Some(path.as_os_str().as_encoded_bytes().to_vec())
            },
            out,
        )
    };
    let reject = |n| {
        let mut out = Vec::new();
        let code = send(n, "ci-transition-v1", "CHRONO_CI_TRANSITION_FILE", &mut out);
        assert_eq!(cli::cli_exit(code, |_| {}), 2);
        assert!(out.is_empty());
    };
    reject(LIMIT + 1);
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    symlink(&other, &path).unwrap();
    reject(CUT);
    assert!(!other.exists());
    assert_eq!(fs::read_link(&path).unwrap(), other);
    fs::remove_file(&path).unwrap();
    fs::write(&path, b"keep").unwrap();
    reject(CUT);
    assert_eq!(fs::read(&path).unwrap(), b"keep");
    fs::remove_file(&path).unwrap();

    for (size, name, key) in [
        (CUT - 1, "ci-transition-v1", "CHRONO_CI_TRANSITION_FILE"),
        (CUT, "ci-transition-v1", "CHRONO_CI_TRANSITION_FILE"),
        (CUT + 1, "impact-views-v1", "CHRONO_CI_COLLECTION_FILE"),
        (LIMIT, "impact-views-v1", "CHRONO_CI_COLLECTION_FILE"),
    ] {
        let mut out = Vec::new();
        assert_eq!(send(size, name, key, &mut out), Ok(0));
        let body = if size == CUT - 1 {
            assert!(!path.exists());
            out
        } else {
            let metadata = fs::metadata(&path).unwrap();
            assert_eq!(metadata.permissions().mode() & 0o777, 0o600);
            assert_eq!(metadata.len(), size as u64);
            let body = fs::read(&path).unwrap();
            fs::remove_file(&path).unwrap();
            let digest = chrono_judge_registration::wire::sha256(&body);
            assert_eq!(out, format!("chrono-ci-file-v1 {digest}\n").as_bytes());
            body
        };
        assert_eq!(body.len(), size);
        assert_eq!(body[0], b'"');
        assert!(body[1..size - 5].iter().all(|&c| c == b'x'));
        assert_eq!(&body[size - 5..], "Δ\\n\"".as_bytes());
    }
}

#[test]
fn scoped_scheduling_selects_both_ends_of_changed_claims_and_preserves_unrelated_tests() {
    let old = json!({"scheduling":{"max_running":2,"resources":["lock"],"claims":{
        "writer":{"resources":["lock"],"outputs":["out/left"]},
        "reader":{"resources":["lock"],"outputs":[]},
        "nested":{"resources":[],"outputs":["out/right/file"]},
        "unrelated":{"resources":[],"outputs":[]}
    }},"operations":{"test:writer":["writer"],"test:old-reader":["reader"],
        "test:nested":["nested"],"test:unrelated":["unrelated"]}});
    let mut new = old.clone();
    new["scheduling"]["claims"]["writer"] = json!({"resources":[],"outputs":["out/right/"]});
    new["operations"]
        .as_object_mut()
        .unwrap()
        .remove("test:old-reader");
    let selected = |a: &Value, b: &Value| {
        chrono_judge_registration::execution::scheduling_tests(json!([a, b]).to_string().as_bytes())
            .unwrap()
    };
    assert!(selected(&old, &old).is_empty());
    assert_eq!(
        selected(&old, &new),
        ["test:nested", "test:old-reader", "test:writer"]
            .map(String::from)
            .into_iter()
            .collect()
    );
    new["scheduling"]["max_running"] = json!(1);
    assert!(selected(&old, &new).contains("test:unrelated"));
}

#[test]
fn legacy_startup_defers_an_unused_plan_error_and_retains_method_and_binding_owners() {
    let docs = values();
    let projects = &docs[chrono_registration_fixture::PROJECTS];
    let query = json!({"filemap":{"schema_version":1},"projects":projects,"artifacts":[]});
    let reply =
        chrono_judge_registration::execution::scoped_startup(query.to_string().as_bytes()).unwrap();
    assert_eq!(
        reply["startup"]["owners"]["Ok"]["test:t"],
        json!(["project:t"])
    );
    assert_eq!(
        reply["startup"]["methods"]["Ok"]["execute.t"][0]["owner"],
        "project:t"
    );
    assert!(
        reply["startup"]["plans"]["Err"]
            .as_str()
            .unwrap()
            .contains("E_EXECUTION_PLAN")
    );
}
