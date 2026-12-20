#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Choose this entry only for its literal command and a single selector argument.
pub(crate) fn classification_selector<T>(command: Option<&str>, selector: Option<T>, extra: usize)
    -> (answer: Option<Result<T, &'static str>>)
    ensures if command matches Some(name) && name@ == "classification-inputs-v1"@ {
        match selector {
            Some(argument) if extra == 0 => answer == Some(Ok::<T, &str>(argument)),
            _ => answer matches Some(Err(message)) && message@ == "E_USAGE: classification-inputs-v1 SELECTOR"@,
        }
    } else { answer.is_none() },
{
    let Some(name) = command else { return None; };
    if name != "classification-inputs-v1" { return None; }
    match selector {
        Some(argument) if extra == 0 => Some(Ok(argument)),
        _ => Some(Err("E_USAGE: classification-inputs-v1 SELECTOR")),
    }
}

pub(crate) fn bounded_request(bytes: Vec<u8>, limit: usize) -> (answer: Result<Vec<u8>, usize>)
    ensures if bytes@.len() <= limit { answer == Ok::<Vec<u8>, usize>(bytes) }
        else { answer == Err::<Vec<u8>, usize>(limit) },
{
    if bytes.len() > limit { Err(limit) } else { Ok(bytes) }
}

/// Interpret a trailing candidate pair before matching CONFIG and optional UNIT.
pub(crate) fn contract_arguments(args: &[String])
    -> (answer: Result<(&String, Option<&String>, Option<&String>), &'static str>)
    ensures ({
        let n = args@.len();
        let flag = "--candidate"@;
        let valid = n == 1
            || (n == 2 && args@[0]@ != flag && args@[1]@ != flag)
            || (n == 3 && args@[1]@ == flag)
            || (n == 4 && args@[1]@ != flag && args@[2]@ == flag);
        if valid {
            answer matches Ok((config, unit, candidate))
                && *config == args@[0]
                && unit == (if n == 2 || n == 4 { Some(&args@[1]) } else { None })
                && candidate == (if n >= 3 { Some(&args@[n-1]) } else { None })
        } else {
            answer matches Err(e) && e@ == "E_USAGE: rust-contracts CONFIG [UNIT] [--candidate OID]"@
        }
    }),
{
    let n = args.len();
    let (count, candidate) = if n >= 2 && args[n - 2].as_str() == "--candidate" {
        (n - 2, Some(&args[n - 1]))
    } else { (n, None) };
    if count == 1 {
        Ok((&args[0], None, candidate))
    } else if count == 2 && args[1].as_str() != "--candidate" {
        Ok((&args[0], Some(&args[1]), candidate))
    } else { Err("E_USAGE: rust-contracts CONFIG [UNIT] [--candidate OID]") }
}

pub(crate) fn contract_exit(findings: usize) -> (exit: u8)
    ensures exit == (if findings == 0 { 0u8 } else { 1u8 }),
{ if findings == 0 { 0 } else { 1 } }

pub(crate) enum Action<'a> {
    Help, Version, Contracts, Filemap(&'a String), Protocol(bool), Invalid,
}

pub(crate) fn command<'a>(args: &'a [String], initial: &str, current: &str) -> (action: Action<'a>)
    ensures ({
        let n = args@.len();
        if n == 0 { action == Action::Invalid }
        else if n == 1 && args@[0]@ == "--help"@ { action == Action::Help }
        else if n == 1 && args@[0]@ == "--version"@ { action == Action::Version }
        else if args@[0]@ == "rust-contracts"@ { action == Action::Contracts }
        else if n == 2 && args@[0]@ == "filemap"@ { action == Action::Filemap(&args@[1]) }
        else if n == 2 && args@[0]@ == "--protocol"@
            && (args@[1]@ == initial@ || args@[1]@ == current@) {
            action == Action::Protocol(args@[1]@ == initial@)
        } else { action == Action::Invalid }
    }),
{
    if args.len() == 0 { return Action::Invalid; }
    let name = args[0].as_str();
    if args.len() == 1 && name == "--help" { return Action::Help; }
    if args.len() == 1 && name == "--version" { return Action::Version; }
    if name == "rust-contracts" { return Action::Contracts; }
    if args.len() == 2 {
        if name == "filemap" { return Action::Filemap(&args[1]); }
        if name == "--protocol" {
            let protocol = args[1].as_str();
            if protocol == initial { return Action::Protocol(true); }
            if protocol == current { return Action::Protocol(false); }
        }
    }
    Action::Invalid
}

/// Diagnostics may report their own error, but cannot turn a business failure into success.
pub(crate) fn diagnostic_exit(business: u8, status: Option<i32>) -> (exit: Option<u8>)
    ensures exit == (if status == Some(2i32) { Some(2u8) }
        else if status == Some(business as i32) { Some(business) } else { None }),
{
    match status {
        Some(2) => Some(2),
        Some(code) if code == business as i32 => Some(business),
        _ => None,
    }
}
}

#[cfg(not(verus_keep_ghost))]
use std::io::{Read, Write};
#[cfg(not(verus_keep_ghost))]
// verus-boundary 37bc25498054e9bbe99ff4df686cb03bb834777dc7759ff5f1121f0f005f26c3 Read up to one extra byte from stdin and render the size rejection from bounded_request.
fn read_request() -> Result<Vec<u8>, String> {
    let limit = chrono_judge_registration::PROJECTS_INPUT_LIMIT;
    let mut bytes = Vec::new();
    std::io::stdin()
        .take(limit as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|error| format!("E_PROTOCOL: stdin read failed: {error}"))?;
    bounded_request(bytes, limit)
        .map_err(|limit| format!("E_PROTOCOL: request exceeds {limit} bytes"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d88d47c88bf1ddc6fb9b26dd89375f4400ae625df0c2db2ce258716971e8b84a Invoke the action selected by command, supply contract_arguments to the native checker and serialize its diagnostics or the selected wire response.
fn run(args: &[String]) -> Result<u8, String> {
    use chrono_judge_registration::wire::{INITIAL_PROTOCOL, PROTOCOL};
    let initial = match command(args, INITIAL_PROTOCOL, PROTOCOL) {
    Action::Help => {
        let mut out = std::io::stdout().lock();
        return out
            .write_all(
                "chrono-judge-registration COMMAND\n\
                 filemap PATH                       Read a FILEMAP and its fragments.\n\
                 execution-methods | test-owners    Read projects JSON from stdin.\n\
                 rust-contracts CONFIG [UNIT] [--candidate OID]  Check production function contracts.\n\
                 --protocol chrono-judge/v1         Check a sealed change request.\n\
                 --protocol chrono-initial-judge/v1 Check an initial inventory.\n\
                 Check the response for a rejection even when a query exits 0.\n\
                 For E_USAGE check arguments. For E_PROTOCOL check the input document.\n\
                 English: https://github.com/chrono-harness/chrono-harness-judge-registration/blob/dev/README.md\n\
                 中文: https://github.com/chrono-harness/chrono-harness-judge-registration/blob/dev/README.zh-CN.md\n"
                    .as_bytes(),
            )
            .and_then(|()| out.flush())
            .map(|()| 0)
            .map_err(|error| format!("E_OUTPUT: stdout write failed: {error}"));
    }
    Action::Version => {
        let mut out = std::io::stdout().lock();
        writeln!(
            out,
            "chrono-judge-registration {}",
            env!("CARGO_PKG_VERSION")
        )
        .and_then(|()| out.flush())
        .map_err(|error| format!("E_OUTPUT: stdout write failed: {error}"))?;
        return Ok(0);
    }
    Action::Contracts => {
        let (config, unit, candidate) = contract_arguments(&args[1..])?;
        let errors = chrono_judge_registration::rust_contracts::check_candidate(
            std::path::Path::new("."),
            config,
            unit.map(String::as_str),
            candidate.map(String::as_str),
        )?;
        for error in &errors {
            eprintln!("{error}");
        }
        return Ok(contract_exit(errors.len()));
    }
    Action::Filemap(path) => {
        let map = chrono_judge_registration::read_filemap(std::path::Path::new("."), path)?;
        let mut out = std::io::stdout().lock();
        serde_json::to_writer(&mut out, &map).map_err(|e| e.to_string())?;
        out.flush().map_err(|e| e.to_string())?;
        return Ok(0);
    }
    Action::Protocol(initial) => initial,
    Action::Invalid => return Err("E_USAGE: expected a command or --protocol. See chrono-judge-registration --help (English / 中文).".into()),
    };
    let bytes = read_request()?;
    let decoded = if initial {
        chrono_judge_registration::wire::decode(&bytes)
            .map(|r| chrono_judge_registration::initial::judge(&r))
    } else {
        chrono_judge_registration::wire::decode(&bytes)
            .map(|r| chrono_judge_registration::judge(&r))
    };
    let response = decoded.map_err(|e| format!("E_PROTOCOL: {e}"))?;
    let bytes = chrono_judge_registration::wire::canonical(&response)
        .map_err(|e| format!("E_PROTOCOL: {e}"))?;
    std::io::stdout()
        .write_all(&bytes)
        .map_err(|e| e.to_string())?;
    Ok(response.status.exit_code() as u8)
}

#[cfg(not(verus_keep_ghost))]
fn protocol_cli() -> Result<u8, String> {
    use serde_json::{Value, json};
    use std::{
        io::{BufRead, BufReader},
        path::PathBuf,
        process::{Command, Stdio},
    };

    let argv: Vec<_> = std::env::args_os().collect();
    let args = argv
        .iter()
        .enumerate()
        .map(|(index, arg)| {
            arg.to_str()
                .map(str::to_owned)
                .ok_or((index, arg.as_encoded_bytes()))
        })
        .collect::<Result<Vec<_>, _>>();
    let root = argv
        .iter()
        .skip(1)
        .zip(argv.iter().skip(2))
        .find(|(key, _)| *key == "--host-root")
        .map(|(_, value)| PathBuf::from(value))
        .map(Ok)
        .unwrap_or_else(std::env::current_dir)
        .map_err(|e| e.to_string())?;
    let policy = root.join(".chrono-harness/logging.json");
    if let Ok(args) = &args {
        if policy
            .symlink_metadata()
            .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
        {
            return run(&args[1..]);
        }
    }
    let operation = argv.get(1).and_then(|arg| arg.to_str()).unwrap_or("");
    let mut child = Command::new("chrono-diagnostics")
        .arg("cli-events-v1")
        .arg(&root)
        .args(["chrono-judge-registration", operation])
        .arg(std::process::id().to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("chrono-diagnostics: {e}"))?;
    let mut channel = child.stdin.take().unwrap();
    let mut reply = BufReader::new(child.stdout.take().unwrap());
    let business = (|| -> Result<u8, String> {
        let mut line = String::new();
        reply.read_line(&mut line).map_err(|e| e.to_string())?;
        if serde_json::from_str::<Value>(&line).map_err(|e| e.to_string())? != json!({"ready":true})
        {
            return Err("chrono-diagnostics: invalid ready reply".into());
        }
        let mut send = |event: Value| -> Result<(), String> {
            serde_json::to_writer(&mut channel, &event).map_err(|e| e.to_string())?;
            channel
                .write_all(b"\n")
                .and_then(|()| channel.flush())
                .map_err(|e| e.to_string())
        };
        let exit = match args {
            Err((index, bytes)) => {
                send(json!({"invalid_argument":{"argv_index":index,"bytes":bytes}}))?;
                2
            }
            Ok(args) => match run(&args[1..]) {
                Ok(exit) => exit,
                Err(message) => {
                    eprintln!("{message}");
                    send(json!({"diagnostic":message}))?;
                    2
                }
            },
        };
        send(json!({"exit_code":exit}))?;
        Ok(exit)
    })();
    drop(channel);
    let result = child.wait().map_err(|e| e.to_string())?;
    let exit = business?;
    diagnostic_exit(exit, result.code())
        .ok_or_else(|| format!("chrono-diagnostics exited {result} after business exit {exit}"))
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    use chrono_judge_registration::execution::ExecutionView;
    let mut args = std::env::args_os().skip(1);
    let operation = args.next();
    let argument = args.next();
    if let Some(selected) = classification_selector(
        operation.as_deref().and_then(std::ffi::OsStr::to_str),
        argument.as_ref(),
        args.len(),
    ) {
        let result = (|| {
            let selector = selected?;
            let request = chrono_judge_registration::wire::decode(&read_request()?)?;
            let output = chrono_judge_registration::classification_inputs::query(
                &request,
                std::path::Path::new(selector),
            );
            let mut out = std::io::stdout().lock();
            serde_json::to_writer(&mut out, &output).map_err(|e| e.to_string())?;
            out.flush().map_err(|e| e.to_string())
        })();
        return match result {
            Ok(()) => std::process::ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                2.into()
            }
        };
    }
    if argument.is_none() {
        let operation = operation.as_deref().and_then(std::ffi::OsStr::to_str);
        if matches!(
            operation,
            Some(
                "worktree-inputs-v1"
                    | "capture-plan-v1"
                    | "baseline-capture-plan-v1"
                    | "input-profile-v1"
                    | "collection-inputs-v1"
                    | "project-views-v1"
                    | "project-evidence-v1"
                    | "native-unit-view-v1"
                    | "check-project-registry-v1"
                    | "check-documents-v1"
                    | "filemap-view-v1"
                    | "filemap-tree-view-v1"
                    | "criterion-bindings-v1"
                    | "ci-transition-v1"
                    | "route-views-v1"
                    | "route-inputs-v1"
                    | "execution-declarations-v1"
                    | "configuration-edges-v1"
                    | "scoped-execution-v1"
                    | "scheduling-tests-v1"
                    | "scoped-startup-v1"
                    | "test-retirements-v1"
                    | "impact-views-v1"
                    | "workflow-views-v1"
            )
        ) {
            let input = std::io::stdin().lock();
            let result = match operation {
                Some("filemap-view-v1") => chrono_judge_registration::filemap_view(input),
                Some("filemap-tree-view-v1") => chrono_judge_registration::filemap_tree_view(input),
                Some("criterion-bindings-v1") => {
                    chrono_judge_registration::criterion_bindings(input)
                }
                Some("check-documents-v1") => {
                    chrono_judge_registration::check_documents(input).map(serde_json::Value::String)
                }
                Some("project-views-v1") => chrono_judge_registration::project_views::views(input),
                Some("check-project-registry-v1") => {
                    chrono_judge_registration::project_views::check_projects(input)
                }
                Some("native-unit-view-v1") => std::env::current_dir()
                    .map_err(|e| e.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::project_views::native_unit(&root, input)
                    }),
                Some("project-evidence-v1") => std::env::current_dir()
                    .map_err(|e| e.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::project_views::evidence(&root, input)
                    }),
                Some("ci-transition-v1") => std::env::current_dir()
                    .map_err(|e| e.to_string())
                    .and_then(|root| chrono_judge_registration::ci_transition::query(&root, input)),
                Some("route-views-v1") => chrono_judge_registration::route_views::views(input),
                Some("route-inputs-v1") => {
                    chrono_judge_registration::route_views::effective_inputs(input)
                }
                Some("configuration-edges-v1") => {
                    chrono_judge_registration::query_configuration_edges(input)
                }
                Some("scoped-startup-v1") => {
                    chrono_judge_registration::execution::scoped_startup(input)
                }
                Some("scheduling-tests-v1") => {
                    chrono_judge_registration::execution::scheduling_tests(input)
                        .map(|tests| serde_json::json!(tests))
                }
                Some("scoped-execution-v1") => {
                    chrono_judge_registration::execution::scoped_execution(input)
                }
                Some("execution-declarations-v1") => {
                    chrono_judge_registration::execution::plan_declarations(input)
                }
                Some("test-retirements-v1") => std::env::current_dir()
                    .map_err(|error| error.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::test_retirements::query(&root, input)
                    }),
                Some("impact-views-v1") => std::env::current_dir()
                    .map_err(|error| error.to_string())
                    .and_then(|root| chrono_judge_registration::impact_views::query(&root, input)),
                Some("workflow-views-v1") => std::env::current_dir()
                    .map_err(|error| error.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::workflow_views::query(&root, input)
                    }),
                Some("input-profile-v1") => chrono_judge_registration::inputs::input_profile(input),
                Some("capture-plan-v1") => chrono_judge_registration::inputs::capture_plan(input),
                Some("baseline-capture-plan-v1") => std::env::current_dir()
                    .map_err(|e| e.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::inputs::baseline_capture_plan_at(input, &root)
                    }),
                Some("collection-inputs-v1") => {
                    chrono_judge_registration::snapshot_queries::composition(input)
                }
                _ => chrono_judge_registration::worktree::query(input),
            }
            .and_then(|reply| {
                let mut out = std::io::stdout().lock();
                use chrono_judge_registration::impact_views::{gzip_reply, write_reply};
                let requested = std::env::var_os("CHRONO_IMPACT_VIEWS_GZIP").as_deref()
                    == Some(std::ffi::OsStr::new("1"));
                write_reply(&mut out, &reply, gzip_reply(operation, requested))?;
                out.flush().map_err(|e| e.to_string())
            });
            return match result {
                Ok(()) => std::process::ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("{error}");
                    2.into()
                }
            };
        }
        if matches!(
            operation,
            Some(
                "execution-methods"
                    | "test-owners"
                    | "test-bindings-v1"
                    | "scoped-test-bindings-v1"
                    | "filemap-views"
                    | "classification-views-v1"
            )
        ) {
            let result = read_request().and_then(|bytes| {
                let mut out = std::io::stdout().lock();
                match operation {
                    Some("execution-methods") => ExecutionView::Methods.write(&bytes, &mut out)?,
                    Some("test-bindings-v1") => {
                        ExecutionView::TestBindings.write(&bytes, &mut out)?
                    }
                    Some("scoped-test-bindings-v1") => {
                        ExecutionView::ScopedTestBindings.write(&bytes, &mut out)?
                    }
                    Some("test-owners") => ExecutionView::TestOwners.write(&bytes, &mut out)?,
                    _ => {
                        let request = chrono_judge_registration::wire::decode(&bytes)?;
                        let views = if operation == Some("classification-views-v1") {
                            chrono_judge_registration::classification_views(&request)
                        } else {
                            chrono_judge_registration::filemap_views(&request)
                        };
                        serde_json::to_writer(&mut out, &views)
                            .map_err(|error| error.to_string())?;
                    }
                }
                out.flush().map_err(|error| error.to_string())
            });
            return match result {
                Ok(()) => std::process::ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("{error}");
                    2.into()
                }
            };
        }
    }
    protocol_cli()
        .unwrap_or_else(|message| {
            eprintln!("{message}");
            2
        })
        .into()
}
