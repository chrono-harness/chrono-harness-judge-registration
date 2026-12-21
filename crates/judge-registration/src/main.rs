#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) enum Query {
    WorktreeInputs,
    CapturePlan,
    BaselineCapturePlan,
    InputProfile,
    CollectionInputs,
    ProjectViews,
    ProjectEvidence,
    NativeUnitView,
    CheckProjectRegistry,
    CheckDocuments,
    FilemapView,
    FilemapTreeView,
    CriterionBindings,
    CiTransition,
    RouteViews,
    RouteInputs,
    ExecutionDeclarations,
    ConfigurationEdges,
    ScopedExecution,
    SchedulingTests,
    ScopedStartup,
    TestRetirements,
    ImpactViews,
    WorkflowViews,
}

pub(crate) enum InputView {
    ExecutionMethods,
    TestOwners,
    TestBindings,
    ScopedTestBindings,
    FilemapViews,
    ClassificationViews,
}

pub(crate) enum Route { Query(Query), InputView(InputView), Protocol }

pub(crate) fn route(name: Option<&str>, argument: bool) -> (out: Route)
    ensures match name {
        None => out == Route::Protocol,
        Some(s) => out == if argument { Route::Protocol }
            else if s@ == "worktree-inputs-v1"@ { Route::Query(Query::WorktreeInputs) }
            else if s@ == "capture-plan-v1"@ { Route::Query(Query::CapturePlan) }
            else if s@ == "baseline-capture-plan-v1"@ { Route::Query(Query::BaselineCapturePlan) }
            else if s@ == "input-profile-v1"@ { Route::Query(Query::InputProfile) }
            else if s@ == "collection-inputs-v1"@ { Route::Query(Query::CollectionInputs) }
            else if s@ == "project-views-v1"@ { Route::Query(Query::ProjectViews) }
            else if s@ == "project-evidence-v1"@ { Route::Query(Query::ProjectEvidence) }
            else if s@ == "native-unit-view-v1"@ { Route::Query(Query::NativeUnitView) }
            else if s@ == "check-project-registry-v1"@ { Route::Query(Query::CheckProjectRegistry) }
            else if s@ == "check-documents-v1"@ { Route::Query(Query::CheckDocuments) }
            else if s@ == "filemap-view-v1"@ { Route::Query(Query::FilemapView) }
            else if s@ == "filemap-tree-view-v1"@ { Route::Query(Query::FilemapTreeView) }
            else if s@ == "criterion-bindings-v1"@ { Route::Query(Query::CriterionBindings) }
            else if s@ == "ci-transition-v1"@ { Route::Query(Query::CiTransition) }
            else if s@ == "route-views-v1"@ { Route::Query(Query::RouteViews) }
            else if s@ == "route-inputs-v1"@ { Route::Query(Query::RouteInputs) }
            else if s@ == "execution-declarations-v1"@ { Route::Query(Query::ExecutionDeclarations) }
            else if s@ == "configuration-edges-v1"@ { Route::Query(Query::ConfigurationEdges) }
            else if s@ == "scoped-execution-v1"@ { Route::Query(Query::ScopedExecution) }
            else if s@ == "scheduling-tests-v1"@ { Route::Query(Query::SchedulingTests) }
            else if s@ == "scoped-startup-v1"@ { Route::Query(Query::ScopedStartup) }
            else if s@ == "test-retirements-v1"@ { Route::Query(Query::TestRetirements) }
            else if s@ == "impact-views-v1"@ { Route::Query(Query::ImpactViews) }
            else if s@ == "workflow-views-v1"@ { Route::Query(Query::WorkflowViews) }
            else if s@ == "execution-methods"@ { Route::InputView(InputView::ExecutionMethods) }
            else if s@ == "test-owners"@ { Route::InputView(InputView::TestOwners) }
            else if s@ == "test-bindings-v1"@ { Route::InputView(InputView::TestBindings) }
            else if s@ == "scoped-test-bindings-v1"@ { Route::InputView(InputView::ScopedTestBindings) }
            else if s@ == "filemap-views"@ { Route::InputView(InputView::FilemapViews) }
            else if s@ == "classification-views-v1"@ { Route::InputView(InputView::ClassificationViews) }
            else { Route::Protocol },
    },
{
    if argument { return Route::Protocol; }
    let Some(s) = name else { return Route::Protocol; };
    if s == "worktree-inputs-v1" { return Route::Query(Query::WorktreeInputs); }
    if s == "capture-plan-v1" { return Route::Query(Query::CapturePlan); }
    if s == "baseline-capture-plan-v1" { return Route::Query(Query::BaselineCapturePlan); }
    if s == "input-profile-v1" { return Route::Query(Query::InputProfile); }
    if s == "collection-inputs-v1" { return Route::Query(Query::CollectionInputs); }
    if s == "project-views-v1" { return Route::Query(Query::ProjectViews); }
    if s == "project-evidence-v1" { return Route::Query(Query::ProjectEvidence); }
    if s == "native-unit-view-v1" { return Route::Query(Query::NativeUnitView); }
    if s == "check-project-registry-v1" { return Route::Query(Query::CheckProjectRegistry); }
    if s == "check-documents-v1" { return Route::Query(Query::CheckDocuments); }
    if s == "filemap-view-v1" { return Route::Query(Query::FilemapView); }
    if s == "filemap-tree-view-v1" { return Route::Query(Query::FilemapTreeView); }
    if s == "criterion-bindings-v1" { return Route::Query(Query::CriterionBindings); }
    if s == "ci-transition-v1" { return Route::Query(Query::CiTransition); }
    if s == "route-views-v1" { return Route::Query(Query::RouteViews); }
    if s == "route-inputs-v1" { return Route::Query(Query::RouteInputs); }
    if s == "execution-declarations-v1" { return Route::Query(Query::ExecutionDeclarations); }
    if s == "configuration-edges-v1" { return Route::Query(Query::ConfigurationEdges); }
    if s == "scoped-execution-v1" { return Route::Query(Query::ScopedExecution); }
    if s == "scheduling-tests-v1" { return Route::Query(Query::SchedulingTests); }
    if s == "scoped-startup-v1" { return Route::Query(Query::ScopedStartup); }
    if s == "test-retirements-v1" { return Route::Query(Query::TestRetirements); }
    if s == "impact-views-v1" { return Route::Query(Query::ImpactViews); }
    if s == "workflow-views-v1" { return Route::Query(Query::WorkflowViews); }
    if s == "execution-methods" { return Route::InputView(InputView::ExecutionMethods); }
    if s == "test-owners" { return Route::InputView(InputView::TestOwners); }
    if s == "test-bindings-v1" { return Route::InputView(InputView::TestBindings); }
    if s == "scoped-test-bindings-v1" { return Route::InputView(InputView::ScopedTestBindings); }
    if s == "filemap-views" { return Route::InputView(InputView::FilemapViews); }
    if s == "classification-views-v1" { return Route::InputView(InputView::ClassificationViews); }
    Route::Protocol
}

fn direct_cli<'a,T,E,F: FnOnce() -> bool>(args: &'a std::result::Result<T,E>, missing: F) -> (out: Option<&'a T>)
    requires args.is_ok() ==> missing.requires(()),
    ensures match args {
        Ok(v) => (out == Some(v) && missing.ensures((), true)) || (out.is_none() && missing.ensures((), false)),
        Err(_) => out.is_none(),
    },
{
    if let Ok(args) = args { if missing() { return Some(args); } }
    None
}

fn diagnostics_ready(ready: bool) -> (out: std::result::Result<(), &'static str>)
    ensures out == if ready { Ok(()) } else { Err("chrono-diagnostics: invalid ready reply") },
{
    if ready { Ok(()) } else { Err("chrono-diagnostics: invalid ready reply") }
}

enum Business<A> { Invalid(A), Diagnostic(String), Finished(u8) }

fn business_result<T, A, F: FnOnce(T) -> std::result::Result<u8, String>>(args: std::result::Result<T, A>, run: F)
    -> (out: Business<A>)
    requires forall|v:T| args == Ok::<_, A>(v) ==> #[trigger] run.requires((v,)),
    ensures match args {
        Err(e) => out == Business::Invalid(e),
        Ok(v) => match out {
            Business::Finished(code) => run.ensures((v,), Ok(code)),
            Business::Diagnostic(message) => run.ensures((v,), Err(message)),
            _ => false,
        },
    },
{
    match args {
        Err(e) => Business::Invalid(e),
        Ok(value) => match run(value) {
            Ok(code) => Business::Finished(code),
            Err(e) => Business::Diagnostic(e),
        },
    }
}

fn cli_exit<T, F: FnOnce(T)>(outcome: std::result::Result<u8, T>, report: F) -> (code: u8)
    requires forall|e:T| outcome == Err::<u8,_>(e) ==> #[trigger] report.requires((e,)),
    ensures match outcome {
        Ok(exit) => code == exit,
        Err(error) => code == 2 && report.ensures((error,), ()),
    },
{
    match outcome { Ok(exit) => exit, Err(error) => { report(error); 2 } }
}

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

fn protocol_request<T, I: FnOnce() -> T, R: FnOnce() -> T>(
    initial: bool, inventory: I, regular: R,
) -> (out: T)
    requires initial ==> inventory.requires(()), !initial ==> regular.requires(()),
    ensures if initial { inventory.ensures((), out) } else { regular.ensures((), out) },
{
    if initial { inventory() } else { regular() }
}

// Skip argv[0] and a trailing flag without a value. Preserve non-UTF8 path bytes.
fn root_argument<T, F: Fn(&T) -> bool>(argv: &[T], is_flag: F) -> (out: Option<&T>)
    requires forall|arg: &T| #[trigger] is_flag.requires((arg,)),
    ensures match out {
        Some(path) => exists|i: int| 2 <= i < argv.len() && *path == argv@[i]
            && #[trigger] is_flag.ensures((&argv@[i - 1],), true)
            && forall|j: int| 1 <= j < i - 1 ==> is_flag.ensures((&#[trigger] argv@[j],), false),
        None => forall|j: int| 1 <= j && j + 1 < argv.len() ==> is_flag.ensures((&#[trigger] argv@[j],), false),
    },
{
    let mut i = 2usize;
    while i < argv.len()
        invariant
            2 <= i,
            forall|arg: &T| #[trigger] is_flag.requires((arg,)),
            forall|j: int| 1 <= j < i - 1 ==> is_flag.ensures((&#[trigger] argv@[j],), false),
        decreases argv.len() - i,
    {
        if is_flag(&argv[i - 1]) { return Some(&argv[i]); }
        i += 1;
    }
    None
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
// verus-boundary 956636b8c5d4612c4ed5cba378f203a53180192cb07a3374697c21b167d8941a Map command actions to native handlers. Supply the two wire decoders to protocol_request and serialize the selected response or contract diagnostics.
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
    let decoded = protocol_request(
        initial,
        || {
            chrono_judge_registration::wire::decode(&bytes)
                .map(|r| chrono_judge_registration::initial::judge(&r))
        },
        || {
            chrono_judge_registration::wire::decode(&bytes)
                .map(|r| chrono_judge_registration::judge(&r))
        },
    );
    let response = decoded.map_err(|e| format!("E_PROTOCOL: {e}"))?;
    let bytes = chrono_judge_registration::wire::canonical(&response)
        .map_err(|e| format!("E_PROTOCOL: {e}"))?;
    std::io::stdout()
        .write_all(&bytes)
        .map_err(|e| e.to_string())?;
    Ok(response.status.exit_code() as u8)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 32d8832bacae8303b67452d1e8be793ab7989680e7e07f63dc9837044c777a85 Pass OS argument comparisons to root_argument. Bind logging metadata, process pipes and status to direct_cli, diagnostics_ready, business_result and diagnostic_exit.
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
    let root = root_argument(&argv, |arg| arg == "--host-root")
        .map(PathBuf::from)
        .map(Ok)
        .unwrap_or_else(std::env::current_dir)
        .map_err(|e| e.to_string())?;
    let policy = root.join(".chrono-harness/logging.json");
    if let Some(args) = direct_cli(&args, || {
        policy
            .symlink_metadata()
            .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
    }) {
        return run(&args[1..]);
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
        diagnostics_ready(
            serde_json::from_str::<Value>(&line).map_err(|e| e.to_string())?
                == json!({"ready":true}),
        )?;
        let mut send = |event: Value| -> Result<(), String> {
            serde_json::to_writer(&mut channel, &event).map_err(|e| e.to_string())?;
            channel
                .write_all(b"\n")
                .and_then(|()| channel.flush())
                .map_err(|e| e.to_string())
        };
        let exit = match business_result(args, |args| run(&args[1..])) {
            Business::Invalid((index, bytes)) => {
                send(json!({"invalid_argument":{"argv_index":index,"bytes":bytes}}))?;
                2
            }
            Business::Finished(code) => code,
            Business::Diagnostic(message) => {
                eprintln!("{message}");
                send(json!({"diagnostic":message}))?;
                2
            }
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
// verus-boundary 87c08b47ba7e5744a8a9d5221226f2fb0e75373818a622061961f43ae4493d45 Run the handler selected by classification_selector or route, bridge stdin and stdout, and return cli_exit through the OS exit type.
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
        return cli_exit(result.map(|()| 0), |error| eprintln!("{error}")).into();
    }
    let operation = operation.as_deref().and_then(std::ffi::OsStr::to_str);
    match route(operation, argument.is_some()) {
        Route::Query(query) => {
            let input = std::io::stdin().lock();
            let result = match query {
                Query::FilemapView => chrono_judge_registration::filemap_view(input),
                Query::FilemapTreeView => chrono_judge_registration::filemap_tree_view(input),
                Query::CriterionBindings => chrono_judge_registration::criterion_bindings(input),
                Query::CheckDocuments => {
                    chrono_judge_registration::check_documents(input).map(serde_json::Value::String)
                }
                Query::ProjectViews => chrono_judge_registration::project_views::views(input),
                Query::CheckProjectRegistry => {
                    chrono_judge_registration::project_views::check_projects(input)
                }
                Query::NativeUnitView => std::env::current_dir()
                    .map_err(|e| e.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::project_views::native_unit(&root, input)
                    }),
                Query::ProjectEvidence => std::env::current_dir()
                    .map_err(|e| e.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::project_views::evidence(&root, input)
                    }),
                Query::CiTransition => std::env::current_dir()
                    .map_err(|e| e.to_string())
                    .and_then(|root| chrono_judge_registration::ci_transition::query(&root, input)),
                Query::RouteViews => chrono_judge_registration::route_views::views(input),
                Query::RouteInputs => {
                    chrono_judge_registration::route_views::effective_inputs(input)
                }
                Query::ConfigurationEdges => {
                    chrono_judge_registration::query_configuration_edges(input)
                }
                Query::ScopedStartup => chrono_judge_registration::execution::scoped_startup(input),
                Query::SchedulingTests => {
                    chrono_judge_registration::execution::scheduling_tests(input)
                        .map(|tests| serde_json::json!(tests))
                }
                Query::ScopedExecution => {
                    chrono_judge_registration::execution::scoped_execution(input)
                }
                Query::ExecutionDeclarations => {
                    chrono_judge_registration::execution::plan_declarations(input)
                }
                Query::TestRetirements => std::env::current_dir()
                    .map_err(|error| error.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::test_retirements::query(&root, input)
                    }),
                Query::ImpactViews => std::env::current_dir()
                    .map_err(|error| error.to_string())
                    .and_then(|root| chrono_judge_registration::impact_views::query(&root, input)),
                Query::WorkflowViews => std::env::current_dir()
                    .map_err(|error| error.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::workflow_views::query(&root, input)
                    }),
                Query::InputProfile => chrono_judge_registration::inputs::input_profile(input),
                Query::CapturePlan => chrono_judge_registration::inputs::capture_plan(input),
                Query::BaselineCapturePlan => std::env::current_dir()
                    .map_err(|e| e.to_string())
                    .and_then(|root| {
                        chrono_judge_registration::inputs::baseline_capture_plan_at(input, &root)
                    }),
                Query::CollectionInputs => {
                    chrono_judge_registration::snapshot_queries::composition(input)
                }
                Query::WorktreeInputs => chrono_judge_registration::worktree::query(input),
            }
            .and_then(|reply| {
                let mut out = std::io::stdout().lock();
                use chrono_judge_registration::impact_views::{gzip_reply, write_reply};
                let requested = std::env::var_os("CHRONO_IMPACT_VIEWS_GZIP").as_deref()
                    == Some(std::ffi::OsStr::new("1"));
                write_reply(&mut out, &reply, gzip_reply(operation, requested))?;
                out.flush().map_err(|e| e.to_string())
            });
            return cli_exit(result.map(|()| 0), |error| eprintln!("{error}")).into();
        }
        Route::InputView(view) => {
            let result = read_request().and_then(|bytes| {
                let mut out = std::io::stdout().lock();
                match view {
                    InputView::ExecutionMethods => {
                        ExecutionView::Methods.write(&bytes, &mut out)?
                    }
                    InputView::TestBindings => {
                        ExecutionView::TestBindings.write(&bytes, &mut out)?
                    }
                    InputView::ScopedTestBindings => {
                        ExecutionView::ScopedTestBindings.write(&bytes, &mut out)?
                    }
                    InputView::TestOwners => ExecutionView::TestOwners.write(&bytes, &mut out)?,
                    InputView::ClassificationViews | InputView::FilemapViews => {
                        let request = chrono_judge_registration::wire::decode(&bytes)?;
                        let views = if matches!(view, InputView::ClassificationViews) {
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
            return cli_exit(result.map(|()| 0), |error| eprintln!("{error}")).into();
        }
        Route::Protocol => cli_exit(protocol_cli(), |message| eprintln!("{message}")).into(),
    }
}
