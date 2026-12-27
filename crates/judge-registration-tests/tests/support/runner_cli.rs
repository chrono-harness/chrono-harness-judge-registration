#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn accepts_version_events(protocol: &str, tool: &str, operation: &str) -> (accepted: bool)
    ensures accepted == (protocol@ == "cli-events-v1"@ && tool@ == "chrono-judge-registration"@ && operation@ == "--version"@),
{
    protocol == "cli-events-v1" && tool == "chrono-judge-registration" && operation == "--version"
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_judge_registration::wire;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{BufRead, Write},
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};
#[cfg(not(verus_keep_ghost))]
fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str, String> {
    row[key]
        .as_str()
        .ok_or_else(|| format!("missing fixture field {key}"))
}

#[cfg(not(verus_keep_ghost))]
fn reply(out: &mut impl Write, value: Result<Value, String>) -> std::io::Result<()> {
    serde_json::to_writer(&mut *out, &value)?;
    out.write_all(b"\n")?;
    out.flush()
}

#[cfg(not(verus_keep_ghost))]
fn checked(root: &Path, path: &str) -> Result<PathBuf, String> {
    let mut current = root.to_path_buf();
    for component in Path::new(path).components() {
        let std::path::Component::Normal(piece) = component else {
            return Err("invalid fixture path".into());
        };
        current.push(piece);
        if fs::symlink_metadata(&current).is_ok_and(|meta| meta.is_symlink()) {
            return Err("symlink in fixture path".into());
        }
    }
    Ok(current)
}

#[cfg(not(verus_keep_ghost))]
fn facts_session() -> Result<(), Box<dyn std::error::Error>> {
    let mut lines = std::io::stdin().lock().lines();
    let open: Value = serde_json::from_str(&lines.next().ok_or("missing facts header")??)?;
    let root = if open["mode"] == "request" {
        PathBuf::from(field(&open["request"]["candidate"], "root")?)
    } else {
        std::env::current_dir()?
    };
    let facts: Value = serde_json::from_slice(&fs::read(
        root.join(".chrono-harness/state/fixture-facts.json"),
    )?)?;
    let bound = !facts["observation"].is_null();
    let mut out = std::io::stdout().lock();
    reply(&mut out, Ok(json!({"bound":bound})))?;
    for line in lines {
        let q: Value = serde_json::from_str(&line?)?;
        let result = (|| {
            let endpoint = || match field(&q, "endpoint")? {
                "base" => Ok("base"),
                "candidate" => Ok("candidate"),
                _ => Err("invalid fixture endpoint".to_owned()),
            };
            match field(&q, "op")? {
                "checkout-root" => Ok(json!(root)),
                "tree-entries" if q["retain_output_modes"] == false => facts[endpoint()?]
                    .get("entries")
                    .cloned()
                    .ok_or_else(|| "missing fixture endpoint tree".into()),
                "delta" => facts
                    .get("delta")
                    .cloned()
                    .ok_or_else(|| "missing fixture delta".into()),
                "candidate-inventory" => {
                    Ok(json!({"entries":facts["entries"],"delta":facts["delta"]}))
                }
                "observation" => Ok(facts["observation"].clone()),
                "verify-tree" => Ok(facts[endpoint()?]["tree"].clone()),
                "verify-commit" => {
                    let oid = field(&q, "commit")?;
                    let ep = ["base", "candidate"]
                        .into_iter()
                        .find(|k| facts[*k]["commit"] == oid)
                        .ok_or("unknown fixture commit")?;
                    Ok(facts[ep]["tree"].clone())
                }
                "verify-config" => Ok(Value::Null),
                "parents" => {
                    let data = git(&root, &["cat-file", "commit", field(&q, "commit")?])?;
                    Ok(json!(
                        std::str::from_utf8(&data)
                            .map_err(|e| e.to_string())?
                            .lines()
                            .take_while(|l| !l.is_empty())
                            .filter_map(|l| l.strip_prefix("parent "))
                            .collect::<Vec<_>>()
                    ))
                }
                "blob-bytes" => Ok(json!(git(
                    &root,
                    &[
                        "show",
                        &format!("{}:{}", field(&q, "commit")?, field(&q, "path")?)
                    ]
                )?)),
                "checkout-excluding" => Ok(facts["checkout"].clone()),
                "registry-snapshot" => {
                    let key = if endpoint()? == "base" {
                        "before"
                    } else {
                        "after"
                    };
                    let mut snapshot = facts[key].clone();
                    if root
                        .join(".chrono-harness/state/mock-inconsistent-registry")
                        .exists()
                    {
                        let effective = field(&snapshot, "effective_path")?.to_owned();
                        snapshot["values"][effective]["status"] = json!("forged");
                    }
                    Ok(snapshot)
                }
                other => Err(format!("unexpected fixture Git operation {other}")),
            }
        })();
        reply(&mut out, result)?;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let result = Command::new(env!("CHRONO_TEST_GIT"))
        .arg("--no-replace-objects")
        .arg("-C")
        .arg(root)
        .args(args)
        .output()
        .map_err(|e| e.to_string())?;
    if result.status.success() {
        Ok(result.stdout)
    } else {
        Err(String::from_utf8_lossy(&result.stderr).into_owned())
    }
}
#[cfg(not(verus_keep_ghost))]
fn retained_session() -> Result<(), Box<dyn std::error::Error>> {
    let root = std::env::current_dir()?;
    let mut out = std::io::stdout().lock();
    for frame in std::io::stdin().lock().lines() {
        let query: Value = serde_json::from_str(&frame?)?;
        let result = (|| {
            let path = || field(&query, "path");
            match field(&query, "operation")? {
                "read-original" => {
                    let original = &query["original"];
                    let bytes = std::fs::read(checked(&root, field(original, "path")?)?)
                        .map_err(|e| e.to_string())?;
                    if wire::sha256(&bytes) != field(original, "sha256")? {
                        return Err("fixture original digest mismatch".into());
                    }
                    Ok(Value::String(
                        String::from_utf8(bytes).map_err(|e| e.to_string())?,
                    ))
                }
                "read-bounded-text" => {
                    let limit = query["limit"]
                        .as_u64()
                        .ok_or("missing fixture size limit")?;
                    let text =
                        std::fs::read_to_string(root.join(path()?)).map_err(|e| e.to_string())?;
                    if text.len() as u64 > limit {
                        return Err("fixture input exceeds collection limit".into());
                    }
                    Ok(Value::String(text))
                }
                "resolve-original" => {
                    let original = field(&query["original"], "path")?;
                    let relocated = if query["transport"].is_null() {
                        original.to_owned()
                    } else {
                        let transport = &query["transport"];
                        let suffix = original
                            .strip_prefix(field(transport, "source_directory")?)
                            .ok_or("fixture path outside source directory")?;
                        format!("{}{suffix}", field(transport, "directory")?)
                    };
                    Ok(Value::String(relocated))
                }
                "retain-read" => {
                    checked(&root, path()?)?;
                    Ok(Value::Null)
                }
                "checked-path" => Ok(json!(checked(&root, path()?)?)),
                "artifact-identity" => {
                    let transport = &query["transport"];
                    let relative = path()?;
                    let target = if transport.is_null() {
                        relative.to_owned()
                    } else {
                        let suffix = relative
                            .strip_prefix(field(transport, "source_directory")?)
                            .ok_or("fixture source mismatch")?;
                        format!("{}{suffix}", field(transport, "directory")?)
                    };
                    let bytes =
                        std::fs::read(checked(&root, &target)?).map_err(|e| e.to_string())?;
                    let digest = wire::sha256(&bytes);
                    let original = &query["artifacts"][relative];
                    if original["sha256"] != digest || original["length"] != bytes.len() {
                        return Err("fixture original digest/length mismatch".into());
                    }
                    Ok(json!({"sha256":digest,"length":bytes.len()}))
                }
                op => Err(format!("unexpected fixture custody operation {op}")),
            }
        })();
        reply(&mut out, result)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn compiler_fixture() -> Result<(), Box<dyn std::error::Error>> {
    let cap = chrono_judge_registration::VIEW_BYTES;
    let receiver = chrono_bulk::Receiver::from_env("compiler-output-v1", cap, cap)?;
    let query: Value = match &receiver {
        Some(receiver) => serde_json::from_slice(&receiver.read(std::io::stdin().lock())?)?,
        None => serde_json::from_reader(std::io::stdin().lock())?,
    };
    assert_eq!(
        query["operation"] == "source-declarations",
        receiver.is_some()
    );
    let reply = match query["operation"].as_str() {
        Some("source-declarations")
            if query["files"] == json!([]) && query["operations"] == json!([]) =>
        {
            let paths = query["reference_paths"]
                .as_array()
                .ok_or("missing reference paths")?;
            let values = paths
                .iter()
                .map(|path| match path.as_str() {
                    Some("x") => Ok(true),
                    Some("./x") => Ok(false),
                    _ => Err("unexpected reference fixture path"),
                })
                .collect::<Result<Vec<_>, _>>()?;
            json!(values)
        }
        Some("source-declarations")
            if query["operations"] == json!([]) && query["reference_paths"] == json!([]) =>
        {
            let files = &query["files"];
            if files
                == &json!([{"path":"declaration.rs","verification":{"role":"data","roots":[]}}])
            {
                json!([])
            } else if files
                == &json!([{"path":"declaration.rs","verification":{"role":"program","roots":[]}}])
            {
                return Err("declaration.rs: source declaration rejected by fixture".into());
            } else {
                return Err("unexpected source declaration fixture".into());
            }
        }
        Some("source-declarations")
            if query
                == json!({
                    "operation":"source-declarations","reference_paths":[],
                    "operations":["verify.chair44","test.chair44","publisher.test"],
                    "files":[{"path":"books/quantum-geometry/replay/chair44-hull-equality-replay.py",
                        "verification":{"role":"program","roots":[{"operation":"verify.chair44","path":"books/quantum-geometry/replay/chair44.rs"}]}}]
                }) =>
        {
            json!([])
        }
        Some("validate-contract")
            if query
                == json!({"operation":"validate-contract","contract":{"version":"fixture","commit":"valid"}}) =>
        {
            Value::Null
        }
        Some("validate-contract")
            if query
                == json!({"operation":"validate-contract","contract":{"version":"fixture","commit":""}}) =>
        {
            return Err("output contract rejected by fixture".into());
        }
        _ => return Err(format!("unexpected compiler fixture request: {query}").into()),
    };
    match receiver {
        Some(receiver) => receiver.write(std::io::stdout().lock(), &serde_json::to_vec(&reply)?)?,
        None => serde_json::to_writer(std::io::stdout().lock(), &reply)?,
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn evidence_session() -> Result<(), Box<dyn std::error::Error>> {
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let query: Value = serde_json::from_str(&line?)?;
        let result = (|| match field(&query, "operation")? {
            "validate-request" | "validate-initial-request" => {
                let mut request = query["request"].clone();
                let id = request
                    .as_object_mut()
                    .ok_or("request object")?
                    .remove("request_id")
                    .ok_or("request id")?;
                if wire::digest(&request)? != id {
                    return Err("fixture: request identity mismatch".into());
                }
                Ok(Value::Null)
            }
            "bound-judge-path" => {
                let binding = &query["binding"];
                let path = std::env::current_dir()
                    .map_err(|e| e.to_string())?
                    .join(field(binding, "executable")?);
                let image = fs::canonicalize(path).map_err(|e| e.to_string())?;
                if binding.get("sha256").is_some()
                    && binding["sha256"]
                        != wire::sha256(&fs::read(&image).map_err(|e| e.to_string())?)
                {
                    return Err("fixture: judge digest differs".into());
                }
                Ok(json!(image))
            }
            "report-paths" => {
                let block = &query["profile"]["execution_units"];
                let collection = field(block, "report_path")?;
                let one = field(&block["units"]["one"], "report_path")?;
                if block["units"]
                    .as_object()
                    .is_some_and(|units| units.len() == 1)
                    && collection == ".chrono-harness/state/collected.json"
                    && one == ".chrono-harness/state/one.json"
                {
                    return Ok(Value::Null);
                }
                let two = field(&block["units"]["two"], "report_path")?;
                let paths =
                    [collection, one, two].map(|p| p.strip_prefix(".chrono-harness/state/"));
                match paths {
                    [Some("report.json"), _, _]
                    | [_, Some("report.json"), _]
                    | [Some("one.json"), Some("one.json"), _]
                    | [Some("reports"), Some("reports/one.json"), _]
                    | [Some("reports/all.json"), Some("reports"), _]
                    | [_, Some("one.json"), Some("one.json")]
                    | [_, Some("reports"), Some("reports/two.json")]
                    | [_, Some("reports/one.json"), Some("reports")] => {
                        Err("fixture rejects overlapping unit report paths".into())
                    }
                    [Some(_), Some(_), Some(_)] => Ok(Value::Null),
                    _ => Err("unrecognized fixture report path scope".into()),
                }
            }
            "credential-environment" => {
                match &query["config"]["environment"]["credential_environment"] {
                    names if names == &json!(["TOKEN"]) => Ok(names.clone()),
                    names if names == &json!(["UNDECLARED"]) => {
                        Err("invalid acquisition credential environment binding".into())
                    }
                    names if names.is_null() => Ok(json!([])),
                    _ => Err("unexpected credentials fixture".into()),
                }
            }
            "validate-schedule" if query["bindings"].is_array() => Ok(Value::Null),
            "validate-git-declaration" if query["config"]["facts_git"]["tool"].is_string() => {
                Ok(Value::Null)
            }
            "validate-preparation-declaration"
                if matches!(query["config"]["schema_version"].as_u64(), Some(4 | 5)) =>
            {
                Ok(Value::Null)
            }
            "validate-initial-profile"
                if query["profile"]["schema"] == "chrono-initial-check/v2" =>
            {
                Ok(Value::Null)
            }
            "full-execution-units" if query["profile"]["execution_units"].is_object() => {
                Ok(query["profile"]["execution_units"].clone())
            }
            "required-units" => {
                let selected = query["selected"]
                    .as_array()
                    .ok_or("missing selected tests")?;
                let units = query["units"]
                    .as_object()
                    .ok_or("missing execution units")?;
                Ok(json!(
                    units
                        .iter()
                        .filter_map(|(unit, definition)| {
                            definition["tests"]
                                .as_array()?
                                .iter()
                                .any(|test| selected.contains(test))
                                .then_some(unit)
                        })
                        .collect::<Vec<_>>()
                ))
            }
            "unit-tests" => {
                let unit = field(&query, "unit")?;
                let tests = query["units"][unit]["tests"]
                    .as_array()
                    .ok_or("missing unit tests")?;
                let selected = query["selected"]
                    .as_array()
                    .ok_or("missing selected tests")?;
                Ok(json!(
                    tests
                        .iter()
                        .filter(|test| selected.contains(test))
                        .collect::<Vec<_>>()
                ))
            }
            "registry-identity"
                if query["documents"][field(&query, "entry")?]["schema"]
                    == "chrono-git-configs/v1" =>
            {
                let entry = &query["entry"];
                let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
                let target = &query["documents"][entry.as_str().unwrap()]["platforms"][&platform];
                Ok(
                    json!({"entry_path":entry,"effective_path":target,"selection":{"schema":"chrono-registry-selection/v1","path":entry,"platform":platform,"config_path":target}}),
                )
            }
            "artifact-directories" => Ok(json!(
                query["config"]["artifacts"]
                    .as_array()
                    .ok_or("artifacts array")?
                    .iter()
                    .map(|r| r["path"].clone())
                    .collect::<Vec<_>>()
            )),
            "retained-judges" => {
                let request = &query["request"];
                let records = query["records"]
                    .as_array()
                    .ok_or("expected original records")?;
                let bindings = query["bindings"]
                    .as_array()
                    .ok_or("expected candidate bindings")?;
                if query["judge"] != "registration"
                    || !bindings.iter().any(|b| b["id"] == "registration")
                    || records.len() != 1
                    || records[0]["id"] != "registration"
                    || records[0]["response"]["request_id"] != request["request_id"]
                {
                    return Err("fixture original schedule mismatch".into());
                }
                let mut original = request.clone();
                let id = original
                    .as_object_mut()
                    .ok_or("request object")?
                    .remove("request_id")
                    .ok_or("request id")?;
                if wire::digest(&original)? != id {
                    return Err("fixture original identity mismatch".into());
                }
                Ok(json!({"request":request}))
            }
            "check-process" => {
                let p = &query["process"];
                let bytes: Vec<u8> =
                    serde_json::from_value(p["stdout_bytes"].clone()).map_err(|e| e.to_string())?;
                if p["stdout_sha256"] != wire::sha256(&bytes) {
                    return Err(format!("fixture process stdout mismatch {}", p["argv"]));
                }
                Ok(Value::Null)
            }
            "observe-record" => {
                let record = &query["record"];
                let process = &record["process"];
                if process["exit_code"] != 0 || !process["failure"].is_null() {
                    return Err("fixture process failed".into());
                }
                Ok(
                    json!({"record":record,"stdout_matches":process["stdout_sha256"]==wire::digest(&record["response"])?}),
                )
            }
            op => Err(format!("unexpected fixture evidence operation {op}")),
        })();
        reply(&mut out, result)?;
    }
    Ok(())
}
// Emulate the runner boundary and return exactly the preregistered selector reply.
#[cfg(not(verus_keep_ghost))]
fn record_classification() -> Result<(), Box<dyn std::error::Error>> {
    use std::io::Read;
    let mut input = std::io::stdin().lock();
    let mut line = String::new();
    input.read_line(&mut line)?;
    let header: Value = serde_json::from_str(&line)?;
    let mut payload = Vec::new();
    input.read_to_end(&mut payload)?;
    if payload.is_empty() {
        let args = &header["args"];
        let state = Path::new(".chrono-harness/state");
        let kind = if *args == json!(["--version"]) {
            "version"
        } else if *args == json!(["--print", "sysroot", "--print", "target-libdir"]) {
            "sysroot"
        } else if *args == json!(["--no-cache", "--sdk", "macosx", "--show-sdk-path"]) {
            "sdk"
        } else if *args == json!(["--no-cache", "--sdk", "macosx", "--find", "clang"]) {
            "clang"
        } else {
            return Err(format!("unexpected toolchain probe {args}").into());
        };
        fs::write(state.join(format!("{kind}-observed.json")), line)?;
        let process = fs::read(state.join(format!("{kind}-receipt.json")))?;
        std::io::stdout().write_all(&process)?;
        return Ok(());
    }
    let cap = chrono_judge_registration::VIEW_BYTES;
    let receiver = header["env"][chrono_bulk::ENV]
        .as_str()
        .map(|offer| chrono_bulk::Receiver::parse("plan-classification-v1", offer, cap, cap))
        .transpose()?;
    let message: Value = match &receiver {
        Some(receiver) => serde_json::from_slice(&receiver.read(&payload[..])?)?,
        None => serde_json::from_slice(&payload)?,
    };
    let state = Path::new(".chrono-harness/state");
    fs::write(
        state.join("selector-observed.json"),
        serde_json::to_vec(&json!({"header":header, "payload":message}))?,
    )?;
    let plan = fs::read(state.join("selector-plan.json"))?;
    let receipt = match fs::read(state.join("selector-exit.json")) {
        Ok(bytes) => serde_json::from_slice::<(i32, Option<String>, String)>(&bytes)?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (0, None, String::new()),
        Err(e) => return Err(e.into()),
    };
    let plan = match receiver {
        Some(receiver) if receipt.0 == 0 && receipt.1.is_none() => {
            let mut stdout = Vec::new();
            receiver.write(&mut stdout, &plan)?;
            assert!(stdout.len() as u64 <= header["output_limit_bytes"].as_u64().unwrap());
            stdout
        }
        _ => plan,
    };
    let mut invocation = vec![header["program"].clone()];
    invocation.extend_from_slice(header["args"].as_array().ok_or("command arguments")?);
    let process = json!({
        "exit_code":receipt.0, "failure":receipt.1, "executable":header["program"], "sha256":header["expected_sha256"],
        "cwd":std::env::current_dir()?, "argv":invocation, "environment":header["env"],
        "stdin_sha256":wire::sha256(&payload), "stdout_bytes":plan,
        "stdout_sha256":wire::sha256(&plan), "stdout":std::str::from_utf8(&plan)?, "stderr":receipt.2
    });
    serde_json::to_writer(std::io::stdout().lock(), &process)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn record_cli_events(root: &Path) -> Result<(), Box<dyn std::error::Error>> {
    let mut out = std::io::stdout().lock();
    out.write_all(b"{\"ready\":true}\n")?;
    out.flush()?;
    let events = std::io::stdin()
        .lock()
        .lines()
        .map(|line| Ok(serde_json::from_str::<Value>(&line?)?))
        .collect::<Result<Vec<_>, Box<dyn std::error::Error>>>()?;
    fs::write(root.join("events.json"), serde_json::to_vec(&events)?)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn migration_tool() -> Result<(), Box<dyn std::error::Error>> {
    let request: Value = serde_json::from_reader(std::io::stdin().lock())?;
    let root = std::env::current_dir()?;
    if request
        != json!({"root":root,"program":"/bin/sh","version_argv":["--version"],
        "environment":{},"timeout_seconds":30,"output_limit_bytes":1048576})
    {
        return Err("unexpected migration probe".into());
    }
    let probe = fs::read_to_string(".chrono-harness/state/migration-probe")?;
    let digest = "a".repeat(64);
    let tool = json!({"program":"/bin/sh","path":"/bin/sh","basename":"sh","sha256":digest,
        "version":{"executable":"/bin/sh","sha256":digest,"cwd":root,"argv":["/bin/sh","--version"],
        "environment":{},"stdin_sha256":wire::sha256(&[]),"stdout":probe,"stdout_bytes":probe.as_bytes(),
        "stdout_sha256":wire::sha256(probe.as_bytes()),"exit_code":if probe.is_empty(){7}else{0},
        "failure":null,"stderr":if probe.is_empty(){"probe failed"}else{""}}});
    serde_json::to_writer(std::io::stdout().lock(), &tool)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn version_contract() -> Result<(), Box<dyn std::error::Error>> {
    let request: Value = serde_json::from_reader(std::io::stdin().lock())?;
    let requirements = &request["requirements"];
    if request
        == json!({"requirements":[{"consumer":"script.s","feature":"mapfile","minimum":"4.0.0"}],
        "consumers":["script.s"],"stdout":"sh 3.5.1\n"})
    {
        return Err("script.s requires mapfile 4.0.0".into());
    }
    if request != json!({"requirements":requirements,"consumers":[],"stdout":""})
        && request
            != json!({"requirements":requirements,"consumers":["script.s"],"stdout":"sh 4.2.1\n"})
    {
        return Err("unexpected tool-version-v1 request".into());
    }
    for row in requirements
        .as_array()
        .ok_or("expected version requirements")?
    {
        let consumer = field(row, "consumer")?;
        if row != &json!({"consumer":consumer,"feature":"switch","minimum":"2.23.0"})
            && row != &json!({"consumer":consumer,"feature":"pipefail","minimum":"3.0.0"})
            && row != &json!({"consumer":consumer,"feature":"mapfile","minimum":"4.0.0"})
        {
            return Err("version requirement rejected by fixture".into());
        }
    }
    serde_json::to_writer(std::io::stdout().lock(), &json!({"ok":true}))?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn view(operation: &str) -> Result<(), Box<dyn std::error::Error>> {
    let cap = chrono_judge_registration::VIEW_BYTES;
    let receiver = chrono_bulk::Receiver::from_env(operation, cap, cap)?.ok_or("no view offer")?;
    let query: Value = serde_json::from_slice(&receiver.read(std::io::stdin().lock())?)?;
    let state = Path::new(".chrono-harness/state");
    let bytes = match operation {
        "endpoint-tests" => {
            assert_eq!(query["config"], ".chrono-harness/config.json");
            assert_ne!(query["base"], query["candidate"]);
            fs::write(state.join("endpoint-request.json"), query.to_string())?;
            fs::read(state.join("endpoint-impact.json"))?
        }
        "global-selection" => {
            assert_eq!(query["config"], ".chrono-harness/config.json");
            assert!(query["base"].is_object() && query["candidate"].is_object());
            fs::write(state.join("routes-request.json"), query.to_string())?;
            serde_json::to_vec(&query["tests"])?
        }
        "check-unit-assignments-v1" => {
            assert_eq!(query["plans"], json!({}));
            assert_eq!(query["execution_units"]["units"]["one"]["tests"], json!([]));
            b"null".to_vec()
        }
        _ => unreachable!(),
    };
    receiver.write(std::io::stdout().lock(), &bytes)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let result = match args.as_slice() {
        [op, root, judge, operation, _pid]
            if accepts_version_events(
                op.to_str().unwrap_or_default(),
                judge.to_str().unwrap_or_default(),
                operation.to_str().unwrap_or_default(),
            ) =>
        {
            match record_cli_events(Path::new(root)) {
                Ok(()) => return ExitCode::from(70),
                Err(error) => Err(error),
            }
        }
        [op] if op == "record-command-v1" => record_classification(),
        [op] if op == "endpoint-tests"
            || op == "global-selection"
            || op == "check-unit-assignments-v1" =>
        {
            view(op.to_str().unwrap())
        }
        [op] if op == "tool-version-v1" => version_contract(),
        [op] if op == "observed-tool-v1" => migration_tool(),
        [op] if op == "compiler-output-v1" => compiler_fixture(),
        [op] if op == "git-facts-v1" => facts_session(),
        [op] if op == "judge-evidence-v1" => evidence_session(),
        [op] if op == "retained-artifacts-v1" => retained_session(),
        _ => Err("unexpected runner fixture argv".into()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("registration fixture: {error}");
            ExitCode::FAILURE
        }
    }
}
