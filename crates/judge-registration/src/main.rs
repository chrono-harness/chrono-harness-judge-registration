#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{VIEW_BYTES, impact_views::gzip_reply};
#[cfg(not(verus_keep_ghost))]
use chrono_judge_registration::{VIEW_BYTES, impact_views::gzip_reply};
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

pub(crate) open spec fn route_for(name: Option<&str>, argument: bool) -> Route {
    match name {
        None => Route::Protocol,
        Some(s) => if argument { Route::Protocol }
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
    }
}

pub(crate) fn route(name: Option<&str>, argument: bool) -> (out: Route)
    ensures out == route_for(name, argument),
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

// Carry the first error through native reads, decoders, writes and flushes.
fn cli_then<T, U, E, F: FnOnce(T) -> Result<U, E>>(previous: Result<T, E>, next: F)
    -> (out: Result<U, E>)
    requires forall|v:T| previous == Ok::<T,E>(v) ==> #[trigger] next.requires((v,)),
    ensures match previous {
        Err(e) => out == Err::<U,E>(e),
        Ok(v) => next.ensures((v,), out),
    },
{
    match previous { Ok(v) => next(v), Err(e) => Err(e) }
}

fn dispatch_cli<T, A, R, M, D, L>(args: Result<T, A>, missing: M, direct: D, logged: L)
    -> (out: R)
    where M: FnOnce() -> bool, D: FnOnce(T) -> R, L: FnOnce(Result<T, A>) -> R,
    requires
        args.is_ok() ==> missing.requires(()),
        forall|v:T| args == Ok::<T,A>(v) && missing.ensures((), true) ==> #[trigger] direct.requires((v,)),
        args.is_err() || missing.ensures((), false) ==> logged.requires((args,)),
    ensures match args {
        Ok(v) => (missing.ensures((), true) && direct.ensures((v,), out))
            || (missing.ensures((), false) && logged.ensures((args,), out)),
        Err(_) => logged.ensures((args,), out),
    },
{
    match args {
        Ok(v) if missing() => direct(v),
        other => logged(other),
    }
}

fn send_exit<F: FnOnce(u8) -> Result<(), String>>(code: u8, send: F) -> (out: Result<u8, String>)
    requires send.requires((code,)),
    ensures match out {
        Ok(n) => n == code && send.ensures((code,), Ok(())),
        Err(e) => send.ensures((code,), Err(e)),
    },
{
    send(code)?;
    Ok(code)
}

fn report_business<A, I, D, X>(business: Business<A>, invalid: I, diagnostic: D, exit: X)
    -> (out: Result<u8,String>)
    where I: FnOnce(A) -> Result<(),String>, D: FnOnce(String) -> Result<(),String>, X: FnOnce(u8) -> Result<(),String>,
    requires
        forall|a:A| business == Business::Invalid(a) ==> #[trigger] invalid.requires((a,)),
        forall|m:String| business == Business::Diagnostic(m) ==> #[trigger] diagnostic.requires((m,)),
        forall|n:u8| #[trigger] exit.requires((n,)),
    ensures ({
        let code = match business { Business::Finished(n) => n, _ => 2u8 };
        let delivered = match business {
            Business::Invalid(a) => invalid.ensures((a,), Ok(())),
            Business::Diagnostic(m) => diagnostic.ensures((m,), Ok(())),
            Business::Finished(_) => true,
        };
        match out {
            Ok(n) => delivered && n == code && exit.ensures((code,), Ok(())),
            Err(e) => (delivered && exit.ensures((code,), Err(e))) || match business {
                Business::Invalid(a) => invalid.ensures((a,), Err(e)),
                Business::Diagnostic(m) => diagnostic.ensures((m,), Err(e)),
                _ => false,
            },
        }
    }),
{
    match business {
        Business::Invalid(a) => invalid(a)?,
        Business::Diagnostic(m) => diagnostic(m)?,
        Business::Finished(n) => return send_exit(n, exit),
    }
    send_exit(2, exit)
}

// Always join the child, even when the handshake or an event failed.
fn finish_session<E, S, W, F>(business: Result<u8,E>, wait: W, mismatch: F) -> (out: Result<u8,E>)
    where W: FnOnce() -> Result<(Option<i32>, S), E>, F: FnOnce(S,u8) -> E,
    requires wait.requires(()), forall|s:S,n:u8| #[trigger] mismatch.requires((s,n)),
    ensures
        (out matches Err(e) && wait.ensures((), Err(e)))
        || exists|status:Option<i32>, s:S| #[trigger] wait.ensures((), Ok((status,s))) && match business {
            Err(e) => out == Err::<u8,E>(e),
            Ok(n) => if status == Some(2i32) { out == Ok::<u8,E>(2) }
                else if status == Some(n as i32) { out == Ok::<u8,E>(n) }
                else { out matches Err(e) && mismatch.ensures((s,n),e) },
        },
{
    let (status, detail) = match wait() { Ok(v) => v, Err(e) => return Err(e) };
    let code = match business { Ok(v) => v, Err(e) => return Err(e) };
    match diagnostic_exit(code, status) {
        Some(exit) => Ok(exit),
        None => Err(mismatch(detail, code)),
    }
}

fn dispatch_action<'a, R, H, V, C, F, P, U>(
    action: Action<'a>, help: H, version: V, contracts: C, filemap: F, protocol: P, usage: U,
) -> (out: R)
    where H: FnOnce() -> R, V: FnOnce() -> R, C: FnOnce() -> R,
        F: FnOnce(&'a String) -> R, P: FnOnce(bool) -> R, U: FnOnce() -> R,
    requires match action {
        Action::Help => help.requires(()), Action::Version => version.requires(()),
        Action::Contracts => contracts.requires(()), Action::Filemap(path) => filemap.requires((path,)),
        Action::Protocol(initial) => protocol.requires((initial,)), Action::Invalid => usage.requires(()),
    },
    ensures match action {
        Action::Help => help.ensures((), out), Action::Version => version.ensures((), out),
        Action::Contracts => contracts.ensures((), out), Action::Filemap(path) => filemap.ensures((path,), out),
        Action::Protocol(initial) => protocol.ensures((initial,), out), Action::Invalid => usage.ensures((), out),
    },
{
    match action {
        Action::Help => help(),
        Action::Version => version(),
        Action::Contracts => contracts(),
        Action::Filemap(path) => filemap(path),
        Action::Protocol(initial) => protocol(initial),
        Action::Invalid => usage(),
    }
}

fn report_findings<T, F: Fn(&T)>(findings: &Vec<T>, report: F) -> (code: u8)
    requires forall|v:&T| #[trigger] report.requires((v,)),
    ensures
        code == if findings.len() == 0 { 0u8 } else { 1u8 },
        forall|i:int| 0 <= i < findings.len() ==> report.ensures((&#[trigger] findings@[i],), ()),
{
    let mut i = 0;
    while i < findings.len()
        invariant i <= findings.len(),
            forall|v:&T| #[trigger] report.requires((v,)),
            forall|j:int| 0 <= j < i ==> report.ensures((&#[trigger] findings@[j],), ()),
        decreases findings.len() - i,
    {
        report(&findings[i]);
        i += 1;
    }
    contract_exit(findings.len())
}

spec fn reply_path(path: Seq<u8>) -> bool {
    let suffix = vstd::utf8::encode_utf8("/reply.json"@);
    path.len() > 0 && path[0] == 47 && path.len() >= suffix.len()
        && !path.contains(0)
        && path.skip((path.len() - suffix.len()) as int) =~= suffix
}

fn valid_reply_path(path: &[u8]) -> (valid: bool)
    ensures valid == reply_path(path@),
{
    let suffix = "/reply.json".as_bytes();
    if path.is_empty() || path[0] != b'/' || path.len() < suffix.len() || path.contains(&0) { return false; }
    let (_, tail) = path.split_at(path.len() - suffix.len());
    proof { assert(tail.deep_view() =~= tail@); assert(suffix.deep_view() =~= suffix@); }
    tail == suffix
}

#[verifier::prophetic]
spec fn selected_file<T, O, F: FnOnce(T, Vec<u8>, O) -> Result<u8, String>>(
    file: F, v: T, path: Vec<u8>, out: O, result: Result<u8, String>,
) -> bool {
    if reply_path(path@) { file.ensures((v, path, out), result) }
    else { result matches Err(e) && e@ == "expected an absolute path ending in /reply.json"@ }
}

fn dispatch_reply<T, O, R, F, S>(
    query: &Query, operation: Option<&str>, reply: Result<T, String>, read: R, out: O, file: F, stream: S,
) -> (result: Result<u8, String>)
    where R: Fn(&'static str) -> Option<Vec<u8>>,
        F: FnOnce(T, Vec<u8>, O) -> Result<u8, String>, S: FnOnce(T, bool, O) -> Result<u8, String>,
    requires
        reply.is_ok() && *query == Query::CiTransition ==> read.requires(("CHRONO_CI_TRANSITION_FILE",)),
        reply.is_ok() && *query == Query::ImpactViews ==> read.requires(("CHRONO_CI_COLLECTION_FILE",)),
        reply.is_ok() && *query == Query::ImpactViews && read.ensures(("CHRONO_CI_COLLECTION_FILE",), None)
            ==> read.requires(("CHRONO_IMPACT_VIEWS_GZIP",)),
        forall|v: T, path: Vec<u8>| reply == Ok::<T, String>(v) && reply_path(path@)
            ==> #[trigger] file.requires((v, path, out)),
        forall|v: T, gzip: bool| reply == Ok::<T, String>(v) ==> #[trigger] stream.requires((v, gzip, out)),
    ensures match reply {
        Err(e) => result == Err::<u8, String>(e),
        Ok(v) => match query {
            Query::CiTransition => exists|setting: Option<Vec<u8>>|
                #[trigger] read.ensures(("CHRONO_CI_TRANSITION_FILE",), setting) && match setting {
                    Some(path) => selected_file(file, v, path, out, result),
                    None => stream.ensures((v, false, out), result),
                },
            Query::ImpactViews => exists|setting: Option<Vec<u8>>|
                #[trigger] read.ensures(("CHRONO_CI_COLLECTION_FILE",), setting) && match setting {
                    Some(path) => selected_file(file, v, path, out, result),
                    None => exists|flag: Option<Vec<u8>>|
                        #[trigger] read.ensures(("CHRONO_IMPACT_VIEWS_GZIP",), flag)
                        && stream.ensures((v, (flag matches Some(s) && s@.len() == 1 && s@[0] == 49)
                            && (operation matches Some(name) && name@ == "impact-views-v1"@), out), result),
                },
            _ => stream.ensures((v, false, out), result),
        },
    },
{
    let value = reply?;
    let path = match query {
        Query::CiTransition => read("CHRONO_CI_TRANSITION_FILE"),
        Query::ImpactViews => read("CHRONO_CI_COLLECTION_FILE"),
        _ => None,
    };
    if let Some(path) = path {
        if !valid_reply_path(&path) {
            return Err("expected an absolute path ending in /reply.json".to_string());
        }
        return file(value, path, out);
    }
    let gzip = if matches!(query, Query::ImpactViews) {
        let flag = read("CHRONO_IMPACT_VIEWS_GZIP");
        let requested = match flag {
            Some(s) => s.len() == 1 && s[0] == b'1',
            None => false,
        };
        gzip_reply(operation, requested)
    } else { false };
    stream(value, gzip, out)
}

/// Keep the old CI reply ceiling, and permit wider projections for other readers.
pub(crate) const CI_REPLY_BYTES: u64 = 134_217_728;

pub(crate) fn response_bytes(query: &Query, collection: bool) -> (limit: u64)
    ensures limit == if *query == Query::CiTransition || (*query == Query::ImpactViews && collection) {
        134217728u64
    } else { 268435456u64 },
{
    match query {
        Query::CiTransition => CI_REPLY_BYTES,
        Query::ImpactViews if collection => CI_REPLY_BYTES,
        _ => VIEW_BYTES,
    }
}

/// The preparation adapter can replace itself with this command, keeping the original offer.
pub(crate) fn classification_limit(operation: &str) -> (limit: Result<u64, &'static str>)
    ensures limit == if operation@ == "prepare-command-v1"@ {
        Ok::<u64,&str>(268435456)
    } else if operation@ == "classification-inputs-v1"@ {
        Ok::<u64,&str>(67108864)
    } else { Err::<u64,&str>("invalid classification operation") },
{
    if operation == "prepare-command-v1" { return Ok(VIEW_BYTES); }
    if operation == "classification-inputs-v1" { return Ok(67_108_864); }
    Err("invalid classification operation")
}

fn negotiated<T>(offer: &Result<Option<T>, String>) -> (enabled: bool)
    ensures enabled == (*offer matches Ok(Some(_))),
{
    matches!(offer, Ok(Some(_)))
}

/// A malformed negotiation is terminal. Only an absent offer enables the ordinary protocol.
fn select_transport<R, T, P, B>(receiver: Result<Option<R>, String>, job: T, plain: P, bulk: B)
    -> (result: Result<u8, String>)
    where P: FnOnce(T) -> Result<u8, String>, B: FnOnce(R, T) -> Result<u8, String>,
    requires
        receiver == Ok::<Option<R>, String>(None) ==> plain.requires((job,)),
        forall|r:R| receiver == Ok::<Option<R>, String>(Some(r)) ==> #[trigger] bulk.requires((r, job)),
    ensures match receiver {
        Err(e) => result == Err::<u8, String>(e),
        Ok(None) => plain.ensures((job,), result),
        Ok(Some(r)) => bulk.ensures((r, job), result),
    },
{
    match receiver? {
        Some(r) => bulk(r, job),
        None => plain(job),
    }
}

/// Serialize once within the receiver's negotiated ceiling, including JSON escapes.
fn append_reply(bytes: &mut Vec<u8>, chunk: &[u8], limit: u64) -> (result: Result<usize, u64>)
    ensures if old(bytes)@.len() + chunk@.len() > limit {
        result == Err::<usize, u64>(limit)
            && final(bytes)@ == old(bytes)@
    } else {
        result == Ok::<usize, u64>(chunk.len())
            && final(bytes)@ == old(bytes)@ + chunk@ && final(bytes)@.len() <= limit
    },
{
    if bytes.len() as u64 > limit || chunk.len() as u64 > limit - bytes.len() as u64 {
        return Err(limit);
    }
    bytes.extend_from_slice(chunk);
    Ok(chunk.len())
}

/// Select delivery using the encoded JSON bytes, including escapes.
fn deliver_reply<O, P, F>(bytes: Vec<u8>, out: O, pipe: P, file: F) -> (result: Result<u8, String>)
    where P: FnOnce(Vec<u8>, O) -> Result<u8, String>, F: FnOnce(Vec<u8>, O) -> Result<u8, String>,
    requires
        bytes@.len() < 67108864 ==> pipe.requires((bytes, out)),
        bytes@.len() >= 67108864 ==> file.requires((bytes, out)),
    ensures if bytes@.len() < 67108864 { pipe.ensures((bytes, out), result) }
        else { file.ensures((bytes, out), result) },
{
    if bytes.len() < 67108864 { pipe(bytes, out) } else { file(bytes, out) }
}

/// Only a successful flush yields the receipt consumed by send.
fn publish_reply<P, Q, H, W, F, S>(opened: Result<P, String>, write: W, flush: F, send: S)
    -> (out: Result<u8, String>)
    where W: FnOnce(P) -> Result<Q, String>, F: FnOnce(Q) -> Result<H, String>,
        S: FnOnce(H) -> Result<u8, String>,
    requires
        forall|p: P| opened == Ok::<P, String>(p) ==> #[trigger] write.requires((p,)),
        forall|q: Q| #[trigger] flush.requires((q,)),
        forall|h: H| #[trigger] send.requires((h,)),
    ensures match opened {
        Err(e) => out == Err::<u8, String>(e),
        Ok(p) => (out matches Err(e) && write.ensures((p,), Err(e)))
            || exists|pending: Q| #[trigger] write.ensures((p,), Ok(pending))
                && ((out matches Err(e) && flush.ensures((pending,), Err(e)))
                    || exists|hash: H| #[trigger] flush.ensures((pending,), Ok(hash))
                        && send.ensures((hash,), out)),
    },
{
    let pending = write(opened?)?;
    let hash = flush(pending)?;
    send(hash)
}

fn dispatch_query<I, R, F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19, F20, F21, F22, F23>(
    choice: &Query, input: I,
        worktree_inputs: F0,
        capture_plan: F1,
        baseline_capture_plan: F2,
        input_profile: F3,
        collection_inputs: F4,
        project_views: F5,
        project_evidence: F6,
        native_unit_view: F7,
        check_project_registry: F8,
        check_documents: F9,
        filemap_view: F10,
        filemap_tree_view: F11,
        criterion_bindings: F12,
        ci_transition: F13,
        route_views: F14,
        route_inputs: F15,
        execution_declarations: F16,
        configuration_edges: F17,
        scoped_execution: F18,
        scheduling_tests: F19,
        scoped_startup: F20,
        test_retirements: F21,
        impact_views: F22,
        workflow_views: F23,
) -> (out: R)
    where
        F0: FnOnce(I) -> R,
        F1: FnOnce(I) -> R,
        F2: FnOnce(I) -> R,
        F3: FnOnce(I) -> R,
        F4: FnOnce(I) -> R,
        F5: FnOnce(I) -> R,
        F6: FnOnce(I) -> R,
        F7: FnOnce(I) -> R,
        F8: FnOnce(I) -> R,
        F9: FnOnce(I) -> R,
        F10: FnOnce(I) -> R,
        F11: FnOnce(I) -> R,
        F12: FnOnce(I) -> R,
        F13: FnOnce(I) -> R,
        F14: FnOnce(I) -> R,
        F15: FnOnce(I) -> R,
        F16: FnOnce(I) -> R,
        F17: FnOnce(I) -> R,
        F18: FnOnce(I) -> R,
        F19: FnOnce(I) -> R,
        F20: FnOnce(I) -> R,
        F21: FnOnce(I) -> R,
        F22: FnOnce(I) -> R,
        F23: FnOnce(I) -> R,
    requires match choice {
        Query::WorktreeInputs => worktree_inputs.requires((input,)),
        Query::CapturePlan => capture_plan.requires((input,)),
        Query::BaselineCapturePlan => baseline_capture_plan.requires((input,)),
        Query::InputProfile => input_profile.requires((input,)),
        Query::CollectionInputs => collection_inputs.requires((input,)),
        Query::ProjectViews => project_views.requires((input,)),
        Query::ProjectEvidence => project_evidence.requires((input,)),
        Query::NativeUnitView => native_unit_view.requires((input,)),
        Query::CheckProjectRegistry => check_project_registry.requires((input,)),
        Query::CheckDocuments => check_documents.requires((input,)),
        Query::FilemapView => filemap_view.requires((input,)),
        Query::FilemapTreeView => filemap_tree_view.requires((input,)),
        Query::CriterionBindings => criterion_bindings.requires((input,)),
        Query::CiTransition => ci_transition.requires((input,)),
        Query::RouteViews => route_views.requires((input,)),
        Query::RouteInputs => route_inputs.requires((input,)),
        Query::ExecutionDeclarations => execution_declarations.requires((input,)),
        Query::ConfigurationEdges => configuration_edges.requires((input,)),
        Query::ScopedExecution => scoped_execution.requires((input,)),
        Query::SchedulingTests => scheduling_tests.requires((input,)),
        Query::ScopedStartup => scoped_startup.requires((input,)),
        Query::TestRetirements => test_retirements.requires((input,)),
        Query::ImpactViews => impact_views.requires((input,)),
        Query::WorkflowViews => workflow_views.requires((input,)),
    },
    ensures match choice {
        Query::WorktreeInputs => worktree_inputs.ensures((input,), out),
        Query::CapturePlan => capture_plan.ensures((input,), out),
        Query::BaselineCapturePlan => baseline_capture_plan.ensures((input,), out),
        Query::InputProfile => input_profile.ensures((input,), out),
        Query::CollectionInputs => collection_inputs.ensures((input,), out),
        Query::ProjectViews => project_views.ensures((input,), out),
        Query::ProjectEvidence => project_evidence.ensures((input,), out),
        Query::NativeUnitView => native_unit_view.ensures((input,), out),
        Query::CheckProjectRegistry => check_project_registry.ensures((input,), out),
        Query::CheckDocuments => check_documents.ensures((input,), out),
        Query::FilemapView => filemap_view.ensures((input,), out),
        Query::FilemapTreeView => filemap_tree_view.ensures((input,), out),
        Query::CriterionBindings => criterion_bindings.ensures((input,), out),
        Query::CiTransition => ci_transition.ensures((input,), out),
        Query::RouteViews => route_views.ensures((input,), out),
        Query::RouteInputs => route_inputs.ensures((input,), out),
        Query::ExecutionDeclarations => execution_declarations.ensures((input,), out),
        Query::ConfigurationEdges => configuration_edges.ensures((input,), out),
        Query::ScopedExecution => scoped_execution.ensures((input,), out),
        Query::SchedulingTests => scheduling_tests.ensures((input,), out),
        Query::ScopedStartup => scoped_startup.ensures((input,), out),
        Query::TestRetirements => test_retirements.ensures((input,), out),
        Query::ImpactViews => impact_views.ensures((input,), out),
        Query::WorkflowViews => workflow_views.ensures((input,), out),
    },
{
    match choice {
        Query::WorktreeInputs => worktree_inputs(input),
        Query::CapturePlan => capture_plan(input),
        Query::BaselineCapturePlan => baseline_capture_plan(input),
        Query::InputProfile => input_profile(input),
        Query::CollectionInputs => collection_inputs(input),
        Query::ProjectViews => project_views(input),
        Query::ProjectEvidence => project_evidence(input),
        Query::NativeUnitView => native_unit_view(input),
        Query::CheckProjectRegistry => check_project_registry(input),
        Query::CheckDocuments => check_documents(input),
        Query::FilemapView => filemap_view(input),
        Query::FilemapTreeView => filemap_tree_view(input),
        Query::CriterionBindings => criterion_bindings(input),
        Query::CiTransition => ci_transition(input),
        Query::RouteViews => route_views(input),
        Query::RouteInputs => route_inputs(input),
        Query::ExecutionDeclarations => execution_declarations(input),
        Query::ConfigurationEdges => configuration_edges(input),
        Query::ScopedExecution => scoped_execution(input),
        Query::SchedulingTests => scheduling_tests(input),
        Query::ScopedStartup => scoped_startup(input),
        Query::TestRetirements => test_retirements(input),
        Query::ImpactViews => impact_views(input),
        Query::WorkflowViews => workflow_views(input),
    }
}

fn dispatch_input_view<I, R, F0, F1, F2, F3, F4, F5>(
    choice: InputView, input: I,
        execution_methods: F0,
        test_owners: F1,
        test_bindings: F2,
        scoped_test_bindings: F3,
        filemap_views: F4,
        classification_views: F5,
) -> (out: R)
    where
        F0: FnOnce(I) -> R,
        F1: FnOnce(I) -> R,
        F2: FnOnce(I) -> R,
        F3: FnOnce(I) -> R,
        F4: FnOnce(I) -> R,
        F5: FnOnce(I) -> R,
    requires match choice {
        InputView::ExecutionMethods => execution_methods.requires((input,)),
        InputView::TestOwners => test_owners.requires((input,)),
        InputView::TestBindings => test_bindings.requires((input,)),
        InputView::ScopedTestBindings => scoped_test_bindings.requires((input,)),
        InputView::FilemapViews => filemap_views.requires((input,)),
        InputView::ClassificationViews => classification_views.requires((input,)),
    },
    ensures match choice {
        InputView::ExecutionMethods => execution_methods.ensures((input,), out),
        InputView::TestOwners => test_owners.ensures((input,), out),
        InputView::TestBindings => test_bindings.ensures((input,), out),
        InputView::ScopedTestBindings => scoped_test_bindings.ensures((input,), out),
        InputView::FilemapViews => filemap_views.ensures((input,), out),
        InputView::ClassificationViews => classification_views.ensures((input,), out),
    },
{
    match choice {
        InputView::ExecutionMethods => execution_methods(input),
        InputView::TestOwners => test_owners(input),
        InputView::TestBindings => test_bindings(input),
        InputView::ScopedTestBindings => scoped_test_bindings(input),
        InputView::FilemapViews => filemap_views(input),
        InputView::ClassificationViews => classification_views(input),
    }
}

fn dispatch_entry<T, R, C, Q, V, P>(
    selected: Option<Result<T, &'static str>>, operation: Option<&str>, argument: bool,
    classification: C, query: Q, view: V, protocol: P,
) -> (out: R)
    where C: FnOnce(Result<T, &'static str>) -> R, Q: FnOnce(Query) -> R,
        V: FnOnce(InputView) -> R, P: FnOnce() -> R,
    requires
        forall|s:Result<T,&'static str>| #[trigger] classification.requires((s,)),
        forall|q:Query| #[trigger] query.requires((q,)),
        forall|v:InputView| #[trigger] view.requires((v,)),
        protocol.requires(()),
    ensures match selected {
        Some(s) => classification.ensures((s,), out),
        None => match route_for(operation,argument) {
            Route::Query(q) => query.ensures((q,), out),
            Route::InputView(v) => view.ensures((v,), out),
            Route::Protocol => protocol.ensures((), out),
        },
    },
{
    if let Some(s) = selected { return classification(s); }
    match route(operation, argument) {
        Route::Query(q) => query(q),
        Route::InputView(v) => view(v),
        Route::Protocol => protocol(),
    }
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

pub(crate) fn cli_exit<T, F: FnOnce(T)>(outcome: std::result::Result<u8, T>, report: F) -> (code: u8)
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
use chrono_bulk::Receiver;
#[cfg(not(verus_keep_ghost))]
use std::io::{Read, Write};
#[cfg(not(verus_keep_ghost))]
// verus-boundary a9169a28e22cd504b6067b6e2fe7333a45d431297ddd4445ba8b971b7685cf79 Read up to one extra byte from stdin and render the size rejection from bounded_request.
fn read_request(input: impl Read) -> Result<Vec<u8>, String> {
    let limit = chrono_judge_registration::PROJECTS_INPUT_LIMIT;
    let mut bytes = Vec::new();
    input
        .take(limit as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|error| format!("E_PROTOCOL: stdin read failed: {error}"))?;
    bounded_request(bytes, limit)
        .map_err(|limit| format!("E_PROTOCOL: request exceeds {limit} bytes"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0ea305fccdd1a4e667b23a808400a3980c2952f65a42f61faf82aa8b90832df4 Supply native contract, FILEMAP, wire and output callbacks to dispatch_action and cli_then. Bind findings to stderr in report_findings.
fn run(args: &[String]) -> Result<u8, String> {
    use chrono_judge_registration::wire::{INITIAL_PROTOCOL, PROTOCOL};
    dispatch_action(
        command(args, INITIAL_PROTOCOL, PROTOCOL),
        || {
            let mut out = std::io::stdout().lock();
            out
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
            .map_err(|error| format!("E_OUTPUT: stdout write failed: {error}"))
        },
        || {
            let mut out = std::io::stdout().lock();
            writeln!(
                out,
                "chrono-judge-registration {}",
                env!("CARGO_PKG_VERSION")
            )
            .and_then(|()| out.flush())
            .map_err(|error| format!("E_OUTPUT: stdout write failed: {error}"))?;
            Ok(0)
        },
        || {
            let parsed = contract_arguments(&args[1..]).map_err(String::from);
            let checked = cli_then(parsed, |(config, unit, candidate)| {
                chrono_judge_registration::rust_contracts::check_candidate(
                    std::path::Path::new("."),
                    config,
                    unit.map(String::as_str),
                    candidate.map(String::as_str),
                )
            });
            cli_then(checked, |errors| {
                Ok(report_findings(&errors, |error| eprintln!("{error}")))
            })
        },
        |path| {
            let map = chrono_judge_registration::read_filemap(std::path::Path::new("."), path);
            cli_then(map, |map| {
                let mut out = std::io::stdout().lock();
                let wrote = serde_json::to_writer(&mut out, &map).map_err(|e| e.to_string());
                cli_then(wrote, |()| {
                    out.flush().map(|()| 0).map_err(|e| e.to_string())
                })
            })
        },
        |initial| {
            let judged = cli_then(read_request(std::io::stdin().lock()), |bytes| {
                protocol_request(
                    initial,
                    || {
                        cli_then(chrono_judge_registration::wire::decode(&bytes), |r| {
                            Ok(chrono_judge_registration::initial::judge(&r))
                        })
                    },
                    || {
                        cli_then(chrono_judge_registration::wire::decode(&bytes), |r| {
                            Ok(chrono_judge_registration::judge(&r))
                        })
                    },
                )
                .map_err(|e| format!("E_PROTOCOL: {e}"))
            });
            cli_then(judged, |response| {
                let encoded = chrono_judge_registration::wire::canonical(&response)
                    .map_err(|e| format!("E_PROTOCOL: {e}"));
                cli_then(encoded, |bytes| {
                    let wrote = std::io::stdout()
                        .write_all(&bytes)
                        .map_err(|e| e.to_string());
                    cli_then(wrote, |()| Ok(response.status.exit_code() as u8))
                })
            })
        },
        || {
            Err("E_USAGE: expected a command or --protocol. See chrono-judge-registration --help (English / 中文).".into())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 685bd0dbdf6ab426b2e3b5d8f1c05515211adef6cfa4f17b17d7a7f17c13a9a6 Bind OS arguments, metadata and diagnostics pipes to dispatch_cli, report_business and finish_session.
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
    dispatch_cli(
        args,
        || {
            policy
                .symlink_metadata()
                .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
        },
        |args| run(&args[1..]),
        |args| {
            let operation = argv.get(1).and_then(|arg| arg.to_str()).unwrap_or("");
            let mut child = Command::new("chrono-diagnostics")
                .env_remove(chrono_bulk::ENV)
                .arg("cli-events-v1")
                .arg(&root)
                .args(["chrono-judge-registration", operation])
                .arg(std::process::id().to_string())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .map_err(|e| format!("chrono-diagnostics: {e}"))?;
            let channel = child.stdin.take().unwrap();
            let mut reply = BufReader::new(child.stdout.take().unwrap());
            let mut line = String::new();
            let read = reply.read_line(&mut line).map_err(|e| e.to_string());
            let parsed = cli_then(read, |_| {
                serde_json::from_str::<Value>(&line).map_err(|e| e.to_string())
            });
            let ready = cli_then(parsed, |value| {
                diagnostics_ready(value == json!({"ready":true})).map_err(String::from)
            });
            let business = cli_then(ready, |()| {
                let send = |event: Value| -> Result<(), String> {
                    let mut pipe = &channel;
                    let encoded =
                        serde_json::to_writer(&mut pipe, &event).map_err(|e| e.to_string());
                    let wrote = cli_then(encoded, |()| {
                        pipe.write_all(b"\n").map_err(|e| e.to_string())
                    });
                    cli_then(wrote, |()| pipe.flush().map_err(|e| e.to_string()))
                };
                report_business(
                    business_result(args, |args| run(&args[1..])),
                    |(index, bytes)| {
                        send(json!({"invalid_argument":{"argv_index":index,"bytes":bytes}}))
                    },
                    |message| {
                        eprintln!("{message}");
                        send(json!({"diagnostic":message}))
                    },
                    |exit| send(json!({"exit_code":exit})),
                )
            });
            drop(channel);
            finish_session(
                business,
                || {
                    child
                        .wait()
                        .map(|result| (result.code(), result))
                        .map_err(|e| e.to_string())
                },
                |result, exit| {
                    format!("chrono-diagnostics exited {result} after business exit {exit}")
                },
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
struct ReplyBuffer {
    bytes: Vec<u8>,
    limit: u64,
    label: &'static str,
}

#[cfg(not(verus_keep_ghost))]
impl Write for ReplyBuffer {
    // verus-boundary 657857faa5e3ba3fba2f53e2e5808c41382e8a4978550ff527eb2a748dcda500 Pass each plain JSON chunk to the bounded buffer and map a rejected append to an I/O error.
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        append_reply(&mut self.bytes, bytes, self.limit).map_err(|limit| {
            std::io::Error::other(format!("{} reply exceeds {limit} bytes", self.label))
        })
    }

    // verus-boundary 1bd2e63291413aeda08e2410f484132245ec88733773942981a095fb49cc00de Forward the in-memory writer's flush result.
    fn flush(&mut self) -> std::io::Result<()> {
        self.bytes.flush()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9e67e581ecf806f3f7452309c0acb517cb9bb1b97dc8d89efb25abb417be360a Bind publish_reply to write_all, file flush, SHA-256 of the same bytes and the stdout receipt.
pub(crate) fn write_file_reply(
    bytes: &[u8],
    opened: Result<impl Write, String>,
    mut out: impl Write,
) -> Result<u8, String> {
    publish_reply(
        opened,
        |mut file| {
            file.write_all(bytes).map_err(|e| e.to_string())?;
            Ok((file, bytes))
        },
        |(mut file, body)| {
            file.flush().map_err(|e| e.to_string())?;
            Ok(chrono_judge_registration::wire::sha256(body))
        },
        |digest| {
            writeln!(out, "chrono-ci-file-v1 {digest}").map_err(|e| e.to_string())?;
            out.flush().map(|()| 0).map_err(|e| e.to_string())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 24e5c426a13cec00182e009ecc853e298c176fd4562c5dab70e81dd5623133f5 Serialize plain JSON once and bind deliver_reply to stdout or exclusive creation at the selected path.
fn write_ci_reply(value: serde_json::Value, path: Vec<u8>, out: impl Write) -> Result<u8, String> {
    use std::os::unix::{ffi::OsStrExt, fs::OpenOptionsExt};
    let mut buffer = ReplyBuffer {
        bytes: Vec::new(),
        limit: CI_REPLY_BYTES,
        label: "CI",
    };
    chrono_judge_registration::impact_views::write_reply(&mut buffer, &value, false)?;
    drop(value);
    deliver_reply(
        buffer.bytes,
        out,
        |bytes, mut out| {
            out.write_all(&bytes).map_err(|e| e.to_string())?;
            out.flush().map(|()| 0).map_err(|e| e.to_string())
        },
        |bytes, out| {
            let opened = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(std::ffi::OsStr::from_bytes(&path))
                .map_err(|e| e.to_string());
            write_file_reply(&bytes, opened, out)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 60c5c74321eafebf1b10b42950a67a55a5db8f2f329a05cf2b36617b56d1b03e Bind dispatch_reply to bounded CI delivery or the existing stdout writer.
pub(crate) fn write_query_reply(
    query: &Query,
    operation: Option<&str>,
    reply: Result<serde_json::Value, String>,
    read: impl Fn(&'static str) -> Option<Vec<u8>>,
    out: impl Write,
) -> Result<u8, String> {
    dispatch_reply(
        query,
        operation,
        reply,
        read,
        out,
        write_ci_reply,
        |value, gzip, mut out| {
            let wrote =
                chrono_judge_registration::impact_views::write_reply(&mut out, &value, gzip);
            cli_then(wrote, |()| {
                out.flush().map(|()| 0).map_err(|e| e.to_string())
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 73ae84f8a50fc787812f0b192f3ea24f47d0295a4b27304e1f786f17c70eebce Bind dispatch_query to the product decoders, native Git root lookup and JSON result constructors.
fn evaluate_query(query: &Query, input: impl Read) -> Result<serde_json::Value, String> {
    use chrono_judge_registration as reg;
    let cwd = || std::env::current_dir().map_err(|e| e.to_string());
    dispatch_query(
        query,
        input,
        |input| reg::worktree::query(input),
        |input| reg::inputs::capture_plan(input),
        |input| {
            cli_then(cwd(), |root| {
                reg::inputs::baseline_capture_plan_at(input, &root)
            })
        },
        |input| reg::inputs::input_profile(input),
        |input| reg::snapshot_queries::composition(input),
        |input| reg::project_views::views(input),
        |input| cli_then(cwd(), |root| reg::project_views::evidence(&root, input)),
        |input| cli_then(cwd(), |root| reg::project_views::native_unit(&root, input)),
        |input| reg::project_views::check_projects(input),
        |input| reg::check_documents(input).map(serde_json::Value::String),
        |input| reg::filemap_view(input),
        |input| reg::filemap_tree_view(input),
        |input| reg::criterion_bindings(input),
        |input| cli_then(cwd(), |root| reg::ci_transition::query(&root, input)),
        |input| reg::route_views::views(input),
        |input| reg::route_views::effective_inputs(input),
        |input| reg::execution::plan_declarations(input),
        |input| reg::query_configuration_edges(input),
        |input| reg::execution::scoped_execution(input),
        |input| reg::execution::scheduling_tests(input).map(|tests| serde_json::json!(tests)),
        |input| reg::execution::scoped_startup(input),
        |input| cli_then(cwd(), |root| reg::test_retirements::query(&root, input)),
        |input| cli_then(cwd(), |root| reg::impact_views::query(&root, input)),
        |input| cli_then(cwd(), |root| reg::workflow_views::query(&root, input)),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e271ae40f0bda31ee18143bad0a7a00b02b3fecdf1fae3e1e93f7971a9813567 Bind dispatch_input_view to the bounded project and request decoders and the JSON output writer.
pub(crate) fn write_view(view: InputView, bytes: &[u8], out: &mut dyn Write) -> Result<(), String> {
    use chrono_judge_registration as reg;
    use reg::execution::ExecutionView;
    dispatch_input_view(
        view,
        out,
        |writer| ExecutionView::Methods.write(bytes, writer),
        |writer| ExecutionView::TestOwners.write(bytes, writer),
        |writer| ExecutionView::TestBindings.write(bytes, writer),
        |writer| ExecutionView::ScopedTestBindings.write(bytes, writer),
        |writer| {
            cli_then(reg::wire::decode(bytes), |request| {
                serde_json::to_writer(writer, &reg::filemap_views(&request))
                    .map_err(|e| e.to_string())
            })
        },
        |writer| {
            cli_then(reg::wire::decode(bytes), |request| {
                serde_json::to_writer(writer, &reg::classification_views(&request))
                    .map_err(|e| e.to_string())
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b09c50a888a480108f0c6bdda56581fb2f86607d9ca4fa5b696f0ed0f86dab07 Connect Receiver read and write to the bounded serializer. cli_then forwards the first error before any response is published.
pub(crate) fn bulk_reply(
    receiver: Receiver,
    input: impl Read,
    out: impl Write,
    encode: impl FnOnce(&[u8], &mut dyn Write) -> Result<(), String>,
) -> Result<u8, String> {
    let mut buffer = ReplyBuffer {
        bytes: Vec::new(),
        limit: receiver.response_limit(),
        label: "registration",
    };
    let encoded = cli_then(receiver.read(input), |bytes| encode(&bytes, &mut buffer));
    cli_then(encoded, |()| receiver.write(out, &buffer.bytes).map(|()| 0))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 14665d6fa5a5803db10add951d234c9a07c259334c2598b502412e060eccfd93 Bind select_transport to legacy output switches and plain JSON encoding through the verified exchange.
pub(crate) fn serve_query(
    query: &Query,
    operation: Option<&str>,
    receiver: Result<Option<Receiver>, String>,
    input: impl Read,
    out: impl Write,
    read: impl Fn(&'static str) -> Option<Vec<u8>>,
) -> Result<u8, String> {
    select_transport(
        receiver,
        (input, out),
        |(input, out)| write_query_reply(query, operation, evaluate_query(query, input), read, out),
        |receiver, (input, out)| {
            bulk_reply(receiver, input, out, |bytes, buffer| {
                cli_then(evaluate_query(query, bytes), |value| {
                    chrono_judge_registration::impact_views::write_reply(buffer, &value, false)
                })
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 33809a47730d49c1c79d84d017701ebe5f830a47fdacb4ae88cda277d94b053c Bind select_transport to read_request, native flush and exchange I/O for bounded input views.
pub(crate) fn serve_bounded(
    receiver: Result<Option<Receiver>, String>,
    input: impl Read,
    out: impl Write,
    encode: impl FnOnce(&[u8], &mut dyn Write) -> Result<(), String>,
) -> Result<u8, String> {
    select_transport(
        receiver,
        (input, out, encode),
        |(input, mut out, encode)| {
            let wrote = cli_then(read_request(input), |bytes| encode(&bytes, &mut out));
            cli_then(wrote, |()| {
                out.flush().map(|()| 0).map_err(|e| e.to_string())
            })
        },
        |receiver, (input, out, encode)| bulk_reply(receiver, input, out, encode),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 63a3c70d4ff1cb2525dcbcadc7cf04ad9cfc6b723a53e5d353443d1c5119c97d Read the OS offer and extract its operation for classification_limit before full Receiver validation.
pub(crate) fn classification_receiver(
    offer: Option<std::ffi::OsString>,
) -> Result<Option<Receiver>, String> {
    offer
        .map(|raw| {
            let text = raw.to_str().ok_or("non-UTF8 bulk offer")?;
            #[derive(serde::Deserialize)]
            struct Binding {
                operation: String,
            }
            let binding: Binding = serde_json::from_str(text).map_err(|e| e.to_string())?;
            let limit = classification_limit(&binding.operation)?;
            Receiver::parse(&binding.operation, text, limit, VIEW_BYTES)
        })
        .transpose()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b9ed78fbdfd1312400d8b2b555bca9508f9fa0717109c9fac7b651eee60cd88f Bind dispatch_entry to CLI arguments, per-operation offers, native handlers, streams and cli_exit.
fn main() -> std::process::ExitCode {
    use chrono_judge_registration as reg;
    let mut args = std::env::args_os().skip(1);
    let operation = args.next();
    let argument = args.next();
    let operation = operation.as_deref().and_then(std::ffi::OsStr::to_str);
    let selected = classification_selector(operation, argument.as_ref(), args.len());
    let offer =
        |request, response| Receiver::from_env(operation.unwrap_or_default(), request, response);
    let bounded = || offer(reg::PROJECTS_INPUT_LIMIT as u64, VIEW_BYTES);
    let result = dispatch_entry(
        selected,
        operation,
        argument.is_some(),
        |selected| {
            cli_then(selected.map_err(String::from), |selector| {
                let receiver = classification_receiver(std::env::var_os(chrono_bulk::ENV));
                let negotiated = negotiated(&receiver);
                serve_bounded(
                    receiver,
                    std::io::stdin().lock(),
                    std::io::stdout().lock(),
                    |bytes, out| {
                        cli_then(reg::wire::decode(bytes), |request| {
                            let output = reg::classification_inputs::query_transport(
                                &request,
                                std::path::Path::new(selector),
                                negotiated,
                            );
                            serde_json::to_writer(out, &output).map_err(|e| e.to_string())
                        })
                    },
                )
            })
        },
        |query| {
            serve_query(
                &query,
                operation,
                offer(
                    VIEW_BYTES,
                    response_bytes(
                        &query,
                        std::env::var_os("CHRONO_CI_COLLECTION_FILE").is_some(),
                    ),
                ),
                std::io::stdin().lock(),
                std::io::stdout().lock(),
                |key| std::env::var_os(key).map(std::ffi::OsString::into_encoded_bytes),
            )
        },
        |view| {
            serve_bounded(
                bounded(),
                std::io::stdin().lock(),
                std::io::stdout().lock(),
                |bytes, out| write_view(view, bytes, out),
            )
        },
        protocol_cli,
    );
    cli_exit(result, |error| eprintln!("{error}")).into()
}
