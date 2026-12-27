#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub use input_coverage::historical_obligations;
#[cfg(not(verus_keep_ghost))]
pub use inputs::{Retained, RetainedError, RetainedObservation, parse_retained, select_retained};
#[cfg(not(verus_keep_ghost))]
pub use schema::validate_reference_syntax;
#[cfg(not(verus_keep_ghost))]
pub use schema::{ObjectFieldError, object_error_parts, reference_syntax, validate_object_fields};
// Registration owns full-format schema, snapshot and affected-reference admissibility.
pub mod classification_inputs;
pub mod collection;
#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub(crate) mod entry;
#[cfg(not(verus_keep_ghost))]
pub mod execution;
pub mod facts;
pub mod freeze;
pub(crate) mod historical_git;
pub mod impact_views;
pub(crate) mod input_coverage;
pub mod inputs;
pub mod project_views;
pub(crate) mod registrations;
pub(crate) mod runner_session;
pub mod rust_contract_source;
pub mod rust_contracts;
mod sdk_alias;
mod system_alias;
pub use sdk_alias::sdk_alias_at_component;
pub use system_alias::system_alias_node;
pub mod wire;
#[cfg(not(verus_keep_ghost))]
pub use registrations::{
    check_documents, criterion_bindings, filemap_tree_view, filemap_view, read_filemap,
};
pub mod ci_transition;
pub mod route_views;
pub mod snapshot_queries;
pub mod test_retirements;
pub(crate) mod transition;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_input_coverage;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_nodes;
pub mod verified_path_components;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_readiness;
#[allow(unexpected_cfgs)]
pub mod verified_scheduling;
pub mod workflow_views;
pub mod worktree;
#[cfg(not(verus_keep_ghost))]
pub use transition::{
    ambiguity_repaired, classification_views, downstream_validator, filemap_views, interpret,
    replacements, replay_conversion_request, retirement_declaration, retirement_requests,
    reused_tools, validate_test_retirement, views,
};
#[cfg(not(verus_keep_ghost))]
pub use verified_nodes::NodeKind;
pub mod initial;
pub(crate) mod schema;
#[cfg(not(verus_keep_ghost))]
use crate::inputs::checked_path;
#[cfg(not(verus_keep_ghost))]
use crate::wire::json;
#[cfg(not(verus_keep_ghost))]
use crate::wire::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::wire::{Finding, Request, Response, Status};
#[cfg(not(verus_keep_ghost))]
pub use registrations::{NodeDefinition, NodeView, Registrations};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
/// Maximum input bytes for the bounded protocol and project binding queries.
#[cfg(not(verus_keep_ghost))]
pub const PROJECTS_INPUT_LIMIT: usize = 64 * 1024 * 1024;

use vstd::prelude::*;

verus! {
/// Maximum negotiated bytes for query views that can contain both fixed endpoints.
pub const VIEW_BYTES: u64 = 268_435_456;

pub(crate) fn publication_status(passed: bool, previous: Option<&str>) -> (out: Option<&'static str>)
    ensures out == if !passed { None } else if facts::same_text(previous, "proposed") {
        Some("none")
    } else { Some("enabled") },
{
    if !passed { return None; }
    if previous == Some("proposed") { Some("none") } else { Some("enabled") }
}

fn expected_tool(version: Option<u64>, pinned: bool, git: bool, observed: bool) -> (ok: bool)
    ensures ok == (pinned || ((version == Some(4) || version == Some(5)) && (!git || observed))),
{ pinned || ((version == Some(4) || version == Some(5)) && (!git || observed)) }

fn finish_evaluation<S,T,R,F,P>(state: S, previous: Option<&str>, readiness: R, references: F, publish: P)
    -> (out: Result<()>)
    where R: FnOnce(S) -> Result<S>, F: FnOnce(S) -> Result<(bool,T)>,
        P: FnOnce(T, &'static str) -> Result<()>,
    requires readiness.requires((state,)), forall|s:S| #[trigger] references.requires((s,)),
        forall|v:T, key:&'static str| #[trigger] publish.requires((v,key)),
    ensures (out matches Err(e) && readiness.ensures((state,), Err(e))) ||
        exists|s:S| #[trigger] readiness.ensures((state,), Ok(s)) && (
            (out matches Err(e) && references.ensures((s,), Err(e))) ||
            exists|pass:bool,v:T| #[trigger] references.ensures((s,), Ok((pass,v))) &&
                if !pass { out == Ok(()) }
                else { publish.ensures((v, if facts::same_text(previous, "proposed") {
                    "none"
                } else { "enabled" }), out) }),
{
    let ready = readiness(state)?;
    let (passed, view) = references(ready)?;
    assert(references.ensures((ready,), Ok((passed,view))));
    if let Some(enforcement) = publication_status(passed, previous) {
        return publish(view, enforcement);
    }
    Ok(())
}

fn closure_passes<B,S,T,F,G>(bindings: Option<B>, version: Option<u64>, complete: bool, scoped: bool,
    inspect: F, omissions: G) -> (out: Vec<T>)
    where F: FnOnce(B) -> (Vec<T>,S), G: FnOnce(Vec<T>,S) -> Vec<T>,
    requires forall|b:B| bindings == Some(b) ==> #[trigger] inspect.requires((b,)),
        forall|v:Vec<T>,s:S| #[trigger] omissions.requires((v,s)),
    ensures match bindings {
        None => out.len() == 0,
        Some(b) => exists|v:Vec<T>,s:S| #[trigger] inspect.ensures((b,), (v,s)) &&
            if (version matches Some(n) && 3 <= n <= 5) && (complete || scoped) {
                omissions.ensures((v,s),out)
            } else { out == v },
    },
{
    let Some(rows) = bindings else { return Vec::new(); };
    let (findings, state) = inspect(rows);
    assert(inspect.ensures((rows,), (findings,state)));
    if check_all_inputs(version, complete, scoped) { omissions(findings, state) }
    else { findings }
}

#[verifier::prophetic]
spec fn role_reported<T,W,M>(before: Seq<T>, role: InputRole, wrong: W, missing: M, after: Seq<T>) -> bool
    where W: FnOnce() -> T, M: FnOnce() -> T,
{
    match role {
        InputRole::Valid => after == before,
        InputRole::Wrong => exists|e:T| #[trigger] wrong.ensures((),e) && after == before.push(e),
        InputRole::Missing => exists|e:T| #[trigger] missing.ensures((),e) && after == before.push(e),
    }
}

fn report_role<T,W,M>(mut findings: Vec<T>, role: InputRole, wrong: W, missing: M)
    -> (out: Vec<T>)
    where W: FnOnce() -> T, M: FnOnce() -> T,
    requires wrong.requires(()), missing.requires(()),
    ensures role_reported(findings@,role,wrong,missing,out@),
{
    match role {
        InputRole::Valid => {},
        InputRole::Wrong => findings.push(wrong()),
        InputRole::Missing => findings.push(missing()),
    }
    findings
}

fn report_input<T,W,M,E>(findings: Vec<T>, role: InputRole, missing_edge: bool,
    wrong: W, missing: M, edge: E) -> (out: Vec<T>)
    where W: FnOnce() -> T, M: FnOnce() -> T, E: FnOnce() -> T,
    requires wrong.requires(()), missing.requires(()), edge.requires(()),
    ensures exists|prior:Seq<T>| #[trigger] role_reported(findings@,role,wrong,missing,prior)
        && if missing_edge {
        exists|e:T| #[trigger] edge.ensures((),e) && out@ == prior.push(e)
    } else { out@ == prior },
{
    let mut result = report_role(findings, role, wrong, missing);
    if missing_edge { result.push(edge()); }
    result
}

fn closure_input(allowed: Option<bool>, edge: bool) -> (out: (InputRole, bool))
    ensures out.0 == match allowed {
        None => InputRole::Missing, Some(false) => InputRole::Wrong, Some(true) => InputRole::Valid,
    }, out.1 == !edge,
{
    (input_role(allowed), !edge)
}

fn unbound_input<F: FnOnce() -> bool>(external: bool, bound: F) -> (missing: bool)
    requires external ==> bound.requires(()),
    ensures if external { bound.ensures((), !missing) } else { !missing },
{
    external && !bound()
}

fn check_all_inputs(version: Option<u64>, complete: bool, scoped: bool) -> (ok: bool)
    ensures ok == ((version matches Some(v) && 3 <= v <= 5) && (complete || scoped)),
{ matches!(version, Some(3..=5)) && (complete || scoped) }

fn affected_path(changed:bool, old:bool, current:bool) -> (affected:bool)
    ensures affected == (changed || (old && !current)),
{ changed || removed_reference(old,current) }

fn input_fields(project:bool) -> (fields:Vec<&'static str>)
    ensures fields@ == if project { seq!["manifest","lockfile"] } else { seq!["path"] },
{
    if project { vec!["manifest","lockfile"] } else { vec!["path"] }
}

fn absent_path(in_tree:bool, registered:bool) -> (missing:bool)
    ensures missing == !(in_tree && registered),
{ !in_tree || !registered }

fn removed_reference(old: bool, present: bool) -> (ok: bool)
    ensures ok == (old && !present),
{ old && !present }

pub(crate) fn missing_reference(initial: bool, same: bool, old: bool, present: bool) -> (ok: bool)
    ensures ok == (!present && (initial || !same || old)),
{ !present && (initial || !same || old) }

fn missing_registration(registered: bool, changed: bool, in_tree: bool, has_owner: bool) -> (ok: bool)
    ensures ok == (!registered && !changed && in_tree && has_owner),
{ !registered && !changed && in_tree && has_owner }

fn affected_file(initial: bool, touched: bool, unchanged: bool, target: bool, owner: bool, cost: bool, projection: bool) -> (ok: bool)
    ensures ok == (initial || touched || !unchanged || target || owner || cost || projection),
{ initial || touched || !unchanged || target || owner || cost || projection }

pub(crate) fn affected_project(initial: bool, same: bool, tool: bool, pair: bool, input: bool, owner: bool) -> (ok: bool)
    ensures ok == (initial || !same || tool || pair || input || owner),
{ initial || !same || tool || pair || input || owner }

fn affected_declaration(initial: bool, changed: bool, removed: bool) -> (ok: bool)
    ensures ok == (initial || changed || removed),
{ initial || changed || removed }

fn broken_cost(initial: bool, same: bool, old_test: bool, test: bool, old_cost: bool, cost: bool) -> (ok: bool)
    ensures ok == ((!test || !cost) && (initial || !same || (old_test && !test) || (old_cost && !cost))),
{ (initial || !same || removed_reference(old_test,test) || removed_reference(old_cost,cost)) && (!test || !cost) }

fn unit_readiness<T, P, U, A>(declared: bool, paths: P, units: U, assignments: A)
    -> (out: std::result::Result<(), String>)
    where P: FnOnce() -> std::result::Result<(), String>,
        U: FnOnce() -> std::result::Result<Option<T>, String>,
        A: FnOnce(T) -> std::result::Result<(), String>,
    requires paths.requires(()), units.requires(()), forall|t: T| #[trigger] assignments.requires((t,)),
    ensures (declared && out.is_err() && paths.ensures((), out)) ||
        ((!declared || paths.ensures((), Ok(()))) &&
            ((out matches Err(e) && units.ensures((), Err(e))) ||
            (out == Ok(()) && units.ensures((), Ok(None))) ||
            (exists|t: T| #[trigger] units.ensures((), Ok(Some(t))) && assignments.ensures((t,), out)))),
{
    if declared { paths()?; }
    let block = units()?;
    assert(units.ensures((), Ok(block)));
    match block { Some(t) => assignments(t), None => Ok(()) }
}

fn needs_closure<F: FnOnce() -> bool>(scoped: bool, ready: F) -> (missing: bool)
    requires ready.requires(()),
    ensures if scoped { !missing } else { ready.ensures((), !missing) },
{
    !scoped && !ready()
}

fn selection_obligations<S, R, H, C, B>(selected: S, retired: R, candidate: C, base: B)
    -> (out: std::result::Result<(S, R, H), String>)
    where C: FnOnce(&S) -> std::result::Result<(), String>,
        B: FnOnce(&S, &R) -> std::result::Result<H, String>,
    requires candidate.requires((&selected,)), base.requires((&selected, &retired)),
    ensures match out {
        Err(e) => candidate.ensures((&selected,), Err(e)) ||
            (candidate.ensures((&selected,), Ok(())) && base.ensures((&selected, &retired), Err(e))),
        Ok((s, r, h)) => s == selected && r == retired && candidate.ensures((&selected,), Ok(()))
            && base.ensures((&selected, &retired), Ok(h)),
    },
{
    candidate(&selected)?;
    let history = base(&selected, &retired)?;
    Ok((selected, retired, history))
}

fn admit_evidence(passed: bool, available: bool) -> (ok: bool)
    ensures ok == (passed && available),
{ passed && available }

pub(crate) fn delta_gaps(kind: &str, base: bool, candidate: bool) -> (gaps: (bool,bool))
    ensures gaps.0 == (if kind@ == "D"@ { !base } else { !candidate }),
        gaps.1 == (kind@ != "A"@ && !base && !candidate),
{
    (if kind == "D" { !base } else { !candidate }, kind != "A" && !base && !candidate)
}

fn runner_matches<F: FnOnce() -> bool>(digest: Option<&str>, expected: &str, locations: F)
    -> (ok: bool)
    requires facts::same_text(digest, expected) ==> locations.requires(()),
    ensures if facts::same_text(digest, expected) { locations.ensures((), ok) } else { !ok },
{
    facts::matches_text(digest,expected) && locations()
}

// Successful observations are inserted in source order. Missing fields leave the index alone.
#[verifier::prophetic]
spec fn index_step<'a, T, K, S, F, I>(row: &'a T, before: S, after: S, key: F, insert: I) -> bool
    where F: Fn(&'a T) -> Option<K>, I: Fn(S, K, &'a T) -> S,
{
    (key.ensures((row,), None) && after == before) ||
    exists|k: K| #[trigger] key.ensures((row,), Some(k)) && insert.ensures((before, k, row), after)
}

fn index_rows<'a, T, K, S, F, I>(rows: Option<&'a Vec<T>>, initial: S, key: F, insert: I)
    -> (out: S)
    where F: Fn(&'a T) -> Option<K>, I: Fn(S, K, &'a T) -> S,
    requires forall|r:&'a T| #[trigger] key.requires((r,)),
        forall|s:S,k:K,r:&'a T| #[trigger] insert.requires((s,k,r)),
    ensures match rows {
        None => out == initial,
        Some(items) => exists|states:Seq<S>| states.len() == items.len()+1 &&
            states[0] == initial && states.last() == out &&
            forall|j:int| 0 <= j < items.len() ==> #[trigger] index_step(
                &items@[j], states[j], states[j+1], key, insert),
    },
{
    let Some(items) = rows else { return initial; };
    let mut state = initial;
    let ghost mut states = seq![initial];
    for i in 0..items.len()
        invariant
            forall|r:&'a T| #[trigger] key.requires((r,)),
            forall|s:S,k:K,r:&'a T| #[trigger] insert.requires((s,k,r)),
            states.len() == i+1, states[0] == initial, states.last() == state,
            forall|j:int| 0 <= j < i ==> #[trigger] index_step(
                &items@[j], states[j], states[j+1], key, insert),
    {
        let row = &items[i];
        if let Some(k) = key(row) {
            state = insert(state, k, row);
            assert(key.ensures((row,), Some(k)));
        }
        proof {
            assert forall|j:int| 0 <= j <= i implies #[trigger] index_step(
                &items@[j], states.push(state)[j], states.push(state)[j+1], key, insert) by {
                if j < i { assert(index_step(&items@[j], states[j], states[j+1], key, insert)); }
            }
            states = states.push(state);
        }
    }
    state
}

enum InputRole { Missing, Wrong, Valid }

fn input_role(allowed: Option<bool>) -> (role: InputRole)
    ensures role == match allowed {
        Some(true) => InputRole::Valid, Some(false) => InputRole::Wrong, None => InputRole::Missing,
    },
{
    match allowed { Some(true) => InputRole::Valid, Some(false) => InputRole::Wrong, None => InputRole::Missing }
}

fn check_target<T, F>(link: bool, declared: Option<Option<&str>>, read: F) -> (out: std::result::Result<bool,T>)
    where F: FnOnce() -> std::result::Result<String,T>,
    requires link ==> read.requires(()),
    ensures if link { match out {
        Err(e) => read.ensures((), Err(e)),
        Ok(ok) => exists|s:String| #[trigger] read.ensures((), Ok(s)) &&
            ok == (declared matches Some(Some(text)) && text@ == s@),
    } } else { out == Ok(declared.is_none()) },
{
    if !link { return Ok(declared.is_none()); }
    let actual = read()?;
    Ok(declared == Some(Some(actual.as_str())))
}

fn context_time(offset_seconds: i32) -> (out: std::result::Result<(), &'static str>)
    ensures out == if offset_seconds == 0 { Ok(()) } else { Err("context time must be UTC RFC3339") },
{
    if offset_seconds == 0 { Ok(()) } else { Err("context time must be UTC RFC3339") }
}

fn activity_id(id: Option<u64>) -> (valid: bool)
    ensures valid == (id matches Some(value) && value > 0),
{ match id { Some(value) => value != 0, None => false } }

fn head_publication<O, T>(shape: Result<()>, activity: Option<u64>, oid: O, time: T)
    -> (out: Result<()>)
    where O: FnOnce() -> Result<()>, T: FnOnce() -> Result<()>,
    requires oid.requires(()), time.requires(()),
    ensures if shape.is_err() { out == shape }
        else if activity matches Some(id) && id > 0 {
            (out.is_err() && oid.ensures((), out)) ||
            (oid.ensures((), Ok(())) && time.ensures((), out))
        } else { out matches Err(e) && e@ == "head publication activity requires a positive integer"@ },
{
    shape?;
    if !activity_id(activity) {
        return Err("head publication activity requires a positive integer".to_string());
    }
    oid()?;
    time()
}

spec fn publication_keys() -> Seq<&'static str> {
    seq!["repository", "target_repository", "source_ref", "target_ref", "published_at"]
}

fn publication_fields<F, O>(text: F, oid: O) -> (out: Result<()>)
    where F: Fn(&'static str) -> Result<()>, O: Fn(&'static str) -> Result<()>,
    requires forall|k: &'static str| #[trigger] text.requires((k,)),
        forall|k: &'static str| #[trigger] oid.requires((k,)),
    ensures (out.is_err() && exists|n: int| 0 <= n < 5 &&
        #[trigger] text.ensures((publication_keys()[n],), out) &&
        forall|j: int| 0 <= j < n ==> #[trigger] text.ensures((publication_keys()[j],), Ok(()))) ||
        ((forall|j: int| 0 <= j < 5 ==> #[trigger] text.ensures((publication_keys()[j],), Ok(()))) &&
            ((out.is_err() && oid.ensures(("first_remote_commit",), out)) ||
            (oid.ensures(("first_remote_commit",), Ok(())) && oid.ensures(("target_commit",), out)))),
{
    let keys = ["repository", "target_repository", "source_ref", "target_ref", "published_at"];
    assert(keys@ =~= publication_keys());
    for i in 0..5usize
        invariant
            keys@ == publication_keys(),
            forall|k: &'static str| #[trigger] text.requires((k,)),
            forall|j: int| 0 <= j < i ==> #[trigger] text.ensures((publication_keys()[j],), Ok(())),
    {
        let checked = text(keys[i]);
        assert(text.ensures((publication_keys()[i as int],), checked));
        checked?;
    }
    oid("first_remote_commit")?;
    oid("target_commit")
}

fn publication_binding(activity: Option<u64>, target: Option<u64>, kind: Option<&str>,
    branch: bool, started: bool) -> (out: Result<()>)
    ensures if !(activity matches Some(id) && id > 0) {
        out matches Err(e) && e@ == "publication publication_activity requires a positive integer"@
    } else if !(target matches Some(id) && id > 0) {
        out matches Err(e) && e@ == "publication target_activity requires a positive integer"@
    } else if facts::same_text(kind, "integration") && branch && started { out == Ok(()) }
    else { out matches Err(e) && e@ == "GitHub publication disagrees with enclosing context"@ },
{
    if !activity_id(activity) {
        return Err("publication publication_activity requires a positive integer".to_string());
    }
    if !activity_id(target) {
        return Err("publication target_activity requires a positive integer".to_string());
    }
    if !publication_matches(kind, branch, started) {
        return Err("GitHub publication disagrees with enclosing context".to_string());
    }
    Ok(())
}

fn publication_checks<P, H, F, B>(shape: Result<()>, push: Option<P>, head: H, fields: F, bind: B)
    -> (out: Result<()>)
    where H: FnOnce(P) -> Result<()>, F: FnOnce() -> Result<()>, B: FnOnce() -> Result<()>,
    requires forall|p: P| #[trigger] head.requires((p,)), fields.requires(()), bind.requires(()),
    ensures if shape.is_err() { out == shape } else {
        (push matches Some(p) && out.is_err() && head.ensures((p,), out)) ||
        ((push.is_none() || (push matches Some(p) && head.ensures((p,), Ok(())))) && (
            (out.is_err() && fields.ensures((), out)) ||
            (fields.ensures((), Ok(())) && bind.ensures((), out))))
    },
{
    shape?;
    if let Some(value) = push { head(value)?; }
    fields()?;
    bind()
}

fn validate_origin<P, N, G, L>(push: bool, native: N, publication: Option<P>, github: G, local: L)
    -> (out: Result<()>)
    where N: FnOnce() -> Result<()>, G: FnOnce(P) -> Result<()>, L: FnOnce() -> Result<()>,
    requires native.requires(()), forall|p: P| #[trigger] github.requires((p,)), local.requires(()),
    ensures if push { native.ensures((), out) } else { match publication {
        None => local.ensures((), out),
        Some(p) => (out.is_err() && github.ensures((p,), out)) ||
            (github.ensures((p,), Ok(())) && local.ensures((), out)),
    } },
{
    if push { return native(); }
    if let Some(value) = publication { github(value)?; }
    local()
}

fn publication_matches(kind: Option<&str>, branch: bool, started: bool) -> (ok: bool)
    ensures ok == (facts::same_text(kind, "integration") && branch && started),
{ kind == Some("integration") && branch && started }

fn push_origin(event: Option<&str>, source: Option<&str>, initial: Option<bool>,
    base: bool, candidate: bool) -> (ok: bool)
    ensures ok == (facts::same_text(event, "push") && facts::same_text(source, "push-before-after")
        && initial == Some(false) && base && candidate),
{
    event == Some("push") && source == Some("push-before-after") &&
        initial == Some(false) && base && candidate
}

fn prepared_context(schema: Option<&str>, source: Option<&str>, digest: bool, origin: bool)
    -> (ok: bool)
    ensures ok == (facts::same_text(schema,"chrono-check-inputs/v1") && facts::same_text(source,"ci")
        && digest && origin),
{ schema == Some("chrono-check-inputs/v1") && source == Some("ci") && digest && origin }

fn push_event<F: FnOnce() -> std::result::Result<bool, String>>(same_repo: bool, check: F,
    before: bool, after: bool, created: Option<bool>, deleted: Option<bool>) -> (out: std::result::Result<bool,String>)
    requires same_repo ==> check.requires(()),
    ensures if same_repo {
        match out {
            Err(e) => check.ensures((), Err(e)),
            Ok(yes) => exists|listed:bool| #[trigger] check.ensures((), Ok(listed))
                && yes == (listed && before && after && created == Some(false) && deleted == Some(false)),
        }
    } else { out == Ok(false) },
{
    if !same_repo { return Ok(false); }
    let listed = check()?;
    Ok(listed && before && after && created == Some(false) && deleted == Some(false))
}

enum Endpoint<T> { Root, Trees, Delta, Ready(T) }

fn check_endpoints<T, F, G>(same_root: bool, trees: F, inventory: G) -> (out: Result<Endpoint<T>>)
    where F: FnOnce() -> Result<bool>, G: FnOnce() -> Result<(bool, T)>,
    requires trees.requires(()), inventory.requires(()),
    ensures if !same_root { out == Ok(Endpoint::Root) }
        else { (out matches Err(e) && trees.ensures((), Err(e))) ||
            (trees.ensures((), Ok(false)) && out == Ok(Endpoint::Trees)) ||
            (trees.ensures((), Ok(true)) && (
                (out matches Err(e) && inventory.ensures((), Err(e))) ||
                exists|same:bool, entries:T| #[trigger] inventory.ensures((), Ok((same, entries)))
                    && out == if same { Ok(Endpoint::Ready(entries)) } else { Ok(Endpoint::Delta) })) },
{
    if !same_root { return Ok(Endpoint::Root); }
    if !trees()? { return Ok(Endpoint::Trees); }
    let (same, entries) = inventory()?;
    assert(inventory.ensures((), Ok((same, entries))));
    if !same { return Ok(Endpoint::Delta); }
    Ok(Endpoint::Ready(entries))
}

fn first_difference<'a, P, F>(files: &[(&'a P, &'a Vec<u8>)], compare: F)
    -> (out: Result<Option<&'a P>>)
    where F: Fn(&'a P, &'a Vec<u8>) -> Result<bool>,
    requires forall|p:&'a P, b:&'a Vec<u8>| #[trigger] compare.requires((p,b)),
    ensures (out == Ok(None) && forall|j:int| 0 <= j < files.len() ==>
            compare.ensures(#[trigger] files@[j], Ok(true))) ||
        exists|i:int| 0 <= i < files.len()
            && (forall|j:int| 0 <= j < i ==> compare.ensures(#[trigger] files@[j], Ok(true)))
            && match out {
                Err(e) => compare.ensures(#[trigger] files@[i], Err(e)),
                Ok(found) => found == Some(files@[i].0) && compare.ensures(files@[i], Ok(false)),
            },
{
    for i in 0..files.len()
        invariant
            forall|p:&'a P, b:&'a Vec<u8>| #[trigger] compare.requires((p,b)),
            forall|j:int| 0 <= j < i ==> compare.ensures(#[trigger] files@[j], Ok(true)),
    {
        let (path, original) = files[i];
        let observed = compare(path, original);
        assert(compare.ensures(files@[i as int], observed));
        if !observed? { return Ok(Some(path)); }
    }
    Ok(None)
}

enum Snapshot<'a, P> { Binding, Base, Candidate(&'a P), Ready }

fn check_snapshots<'a, P, B, C>(bound: bool, base: B, candidate: C)
    -> (out: Result<Snapshot<'a, P>>)
    where B: FnOnce() -> Result<Option<&'a P>>, C: FnOnce() -> Result<Option<&'a P>>,
    requires base.requires(()), candidate.requires(()),
    ensures if !bound { out == Ok(Snapshot::Binding) } else {
        (out matches Err(e) && base.ensures((), Err(e))) ||
        (exists|p:&'a P| #[trigger] base.ensures((), Ok(Some(p))) && out == Ok(Snapshot::Base)) ||
        (base.ensures((), Ok(None)) && match out {
            Err(e) => candidate.ensures((), Err(e)),
            Ok(Snapshot::Candidate(path)) => candidate.ensures((), Ok(Some(path))),
            Ok(Snapshot::Ready) => candidate.ensures((), Ok(None)),
            _ => false,
        })
    },
{
    if !bound { return Ok(Snapshot::Binding); }
    if let Some(_p) = base()? {
        assert(base.ensures((), Ok(Some(_p))));
        return Ok(Snapshot::Base);
    }
    if let Some(path) = candidate()? { return Ok(Snapshot::Candidate(path)); }
    Ok(Snapshot::Ready)
}

fn endpoint_trees<F: FnOnce() -> std::result::Result<String, String>>(actual: &str, base: &str,
    candidate: &str, read: F) -> (out: std::result::Result<bool,String>)
    requires actual@ == base@ ==> read.requires(()),
    ensures if actual@ != base@ { out == Ok(false) } else { match out {
        Err(e) => read.ensures((), Err(e)),
        Ok(yes) => exists|tree:String| #[trigger] read.ensures((), Ok(tree)) && yes == (tree@ == candidate@),
    } },
{
    if actual != base { return Ok(false); }
    let tree = read()?;
    Ok(tree.as_str() == candidate)
}

enum Context { Digest, Identity, Ready(bool) }

fn context_checks<P,R,L,I>(digest: bool, v2: bool, kind: Option<&str>,
    push: P, retained: R, local: L, identity: I) -> (out: Result<Context>)
    where P: FnOnce() -> Result<()>, R: FnOnce() -> Result<()>,
        L: FnOnce(bool) -> Result<()>, I: FnOnce() -> bool,
    requires push.requires(()), retained.requires(()), local.requires((v2,)), identity.requires(()),
    ensures if !digest { out == Ok(Context::Digest) } else {
        (out matches Err(e) && if facts::same_text(kind, "push") {
            push.ensures((), Err(e)) || (push.ensures((), Ok(())) && retained.ensures((), Err(e)))
        } else { local.ensures((v2,), Err(e)) }) ||
        ((if facts::same_text(kind, "push") {
            push.ensures((), Ok(())) && retained.ensures((), Ok(()))
        } else { local.ensures((v2,), Ok(())) }) &&
        ((identity.ensures((), false) && out == Ok(Context::Identity)) ||
        (identity.ensures((), true) && if facts::same_text(kind, "push") {
            if v2 { out == Ok(Context::Ready(true)) }
            else { out matches Err(e) && e@ == "native push requires context v2"@ }
        } else if !v2 || facts::same_text(kind, "integration") || facts::same_text(kind, "delivery") {
            out == Ok(Context::Ready(false))
        } else { out matches Err(e) && e@ == "context v2 requires integration/delivery run_kind"@ })))
    },
{
    if !digest { return Ok(Context::Digest); }
    if kind == Some("push") {
        push()?;
        retained()?;
    } else {
        local(v2)?;
    }
    if !identity() { return Ok(Context::Identity); }
    match context_route(v2, kind) {
        Ok(is_push) => Ok(Context::Ready(is_push)),
        Err(e) => Err(e.to_string()),
    }
}

fn local_origin<F,T>(branch: Result<()>, fork: F, time: T, null: bool, evidence: Option<&str>)
    -> (out: Result<()>)
    where F: FnOnce() -> Result<()>, T: Fn(&'static str) -> Result<()>,
    requires fork.requires(()), forall|key: &'static str| #[trigger] time.requires((key,)),
    ensures if branch.is_err() { out == branch } else {
        (out.is_err() && fork.ensures((), out)) ||
        (fork.ensures((), Ok(())) && (
            (out.is_err() && time.ensures(("branch_started_at",), out)) ||
            (time.ensures(("branch_started_at",), Ok(())) && (
                (out.is_err() && time.ensures(("observed_at",), out)) ||
                (time.ensures(("observed_at",), Ok(())) &&
                    if null || (evidence matches Some(s) && wire::digest_text(s@)) { out == Ok(()) }
                    else { out matches Err(e) && e@ == "invalid integration evidence digest"@ })
            ))))
    },
{
    branch?;
    fork()?;
    time("branch_started_at")?;
    time("observed_at")?;
    if !evidence_digest(null, evidence) {
        return Err("invalid integration evidence digest".to_string());
    }
    Ok(())
}

fn candidate_views<T, E, V>(v5: bool, error: E, views: V) -> (out: Result<T>)
    where E: FnOnce() -> String, V: FnOnce() -> Result<T>,
    requires error.requires(()), views.requires(()),
    ensures if v5 { views.ensures((), out) } else { out matches Err(e) && error.ensures((), e) },
{
    if !v5 { return Err(error()); }
    views()
}

fn context_route(v2: bool, kind: Option<&str>) -> (push: std::result::Result<bool, &'static str>)
    ensures push == if facts::same_text(kind, "push") {
        if v2 { Ok(true) } else { Err("native push requires context v2") }
    } else if !v2 || facts::same_text(kind, "integration") || facts::same_text(kind, "delivery") {
        Ok(false)
    } else { Err("context v2 requires integration/delivery run_kind") },
{
    if kind == Some("push") {
        if !v2 { return Err("native push requires context v2"); }
        return Ok(true);
    }
    if !context_mode_matches(v2, kind) { return Err("context v2 requires integration/delivery run_kind"); }
    Ok(false)
}

fn evidence_digest(null: bool, text: Option<&str>) -> (ok: bool)
    ensures ok == (null || (text matches Some(s) && wire::digest_text(s@))),
{ null || match text { Some(value) => wire::is_digest(value), None => false } }

fn selected_checkout<A,T,F,G>(bound: bool, artifacts: F, checkout: G)
    -> (out: Result<Option<(A,T)>>)
    where F: FnOnce() -> Result<A>, G: FnOnce(&A) -> Result<T>,
    requires artifacts.requires(()), forall|a:&A| #[trigger] checkout.requires((a,)),
    ensures if !bound { out == Ok(None) } else {
        (out matches Err(e) && artifacts.ensures((), Err(e))) ||
        exists|a:A| #[trigger] artifacts.ensures((), Ok(a)) && match out {
            Err(e) => checkout.ensures((&a,), Err(e)),
            Ok(Some((b,t))) => b == a && checkout.ensures((&a,), Ok(t)),
            _ => false,
        }
    },
{
    if !bound { return Ok(None); }
    let dirs = artifacts()?;
    let observed = checkout(&dirs)?;
    Ok(Some((dirs, observed)))
}

// Apply diagnostics and declarations to the state returned by the preceding step.
#[verifier::prophetic]
spec fn applied<S,F: FnOnce(S) -> S>(state: S, enabled: bool, apply: F, out: S) -> bool {
    if enabled { apply.ensures((state,), out) } else { out == state }
}

fn apply_if<S,F: FnOnce(S) -> S>(state: S, enabled: bool, apply: F) -> (out: S)
    requires enabled ==> apply.requires((state,)),
    ensures applied(state, enabled, apply, out),
{
    if enabled { apply(state) } else { state }
}

fn write_optional<S,T,F: FnOnce(S,T) -> S>(state: S, field: Option<T>, write: F) -> (out: S)
    requires forall|v:T| field == Some(v) ==> #[trigger] write.requires((state,v)),
    ensures match field {
        None => out == state, Some(v) => write.ensures((state,v), out),
    },
{
    match field { None => state, Some(v) => write(state,v) }
}

fn visit_rows<'a,T,S,F>(rows: &'a [T], initial: S, visit: F) -> (out: S)
    where F: Fn(S, usize, &'a T) -> S,
    requires forall|s:S,i:usize,t:&'a T| #[trigger] visit.requires((s,i,t)),
    ensures exists|states:Seq<S>| states.len() == rows.len()+1 &&
        states[0] == initial && states.last() == out &&
        forall|j:int| 0 <= j < rows.len() ==>
            #[trigger] visit.ensures((states[j],j as usize,&rows@[j]), states[j+1]),
{
    let mut state = initial;
    let ghost mut states = seq![initial];
    for i in 0..rows.len()
        invariant
            forall|s:S,k:usize,t:&'a T| #[trigger] visit.requires((s,k,t)),
            states.len() == i+1, states[0] == initial, states.last() == state,
            forall|j:int| 0 <= j < i ==>
                #[trigger] visit.ensures((states[j],j as usize,&rows@[j]), states[j+1]),
    {
        state = visit(state, i, &rows[i]);
        proof {
            assert forall|j:int| 0 <= j <= i implies #[trigger] visit.ensures(
                (states.push(state)[j],j as usize,&rows@[j]), states.push(state)[j+1]) by {
                if j < i { assert(visit.ensures((states[j],j as usize,&rows@[j]), states[j+1])); }
            }
            states = states.push(state);
        }
    }
    state
}

fn checkout_diagnostics<S,C,D,F,U>(state: S, same: bool, dirty: bool,
    changed: C, modified: D, flags: F, entries: U) -> (out: S)
    where C: FnOnce(S) -> S, D: FnOnce(S) -> S, F: FnOnce(S) -> S, U: FnOnce(S) -> S,
    requires changed.requires((state,)),
        forall|s:S| #[trigger] modified.requires((s,)),
        forall|s:S| #[trigger] flags.requires((s,)),
        forall|s:S| #[trigger] entries.requires((s,)),
    ensures exists|a:S,b:S,c:S|
        applied(state, !same, changed, a) &&
        #[trigger] applied(a, dirty, modified, b) &&
        #[trigger] flags.ensures((b,),c) && entries.ensures((c,),out),
{
    let a = apply_if(state, !same, changed);
    let b = apply_if(a, dirty, modified);
    let c = flags(b);
    entries(c)
}

fn unsupported_path<'a,T>(path: &'a T, kind: &str, mode: &str) -> (out: Option<&'a T>)
    ensures out == if kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@ || mode@ == "120000"@) {
        None
    } else { Some(path) },
{
    if supported_entry(kind,mode) { None } else { Some(path) }
}

fn checkout_matches(head: &str, expected: &str, same_tracked: bool, paths: bool, flags: bool) -> (ok: bool)
    ensures ok == (head@ == expected@ && same_tracked && paths && flags),
{ head == expected && same_tracked && paths && flags }

fn supported_entry(kind: &str, mode: &str) -> (ok: bool)
    ensures ok == (kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@ || mode@ == "120000"@)),
{ kind == "blob" && (mode == "100644" || mode == "100755" || mode == "120000") }

fn registration_output<T,U,S>(view: T, unit: bool, narrow: U, shared: S) -> (out: std::result::Result<T, String>)
    where U: FnOnce(T) -> std::result::Result<T, String>, S: FnOnce(T) -> T,
    requires unit ==> narrow.requires((view,)), !unit ==> shared.requires((view,)),
    ensures if unit { narrow.ensures((view,), out) }
        else { out matches Ok(v) && shared.ensures((view,), v) },
{
    if unit { narrow(view) } else { Ok(shared(view)) }
}

fn recorded_result<E>(evaluation: core::result::Result<(), E>, recording: core::result::Result<(), E>) -> (out: core::result::Result<(), E>)
    ensures out == if evaluation.is_err() { evaluation } else { recording },
{
    match evaluation { Err(error) => Err(error), Ok(()) => recording }
}

fn finding_status(error: bool) -> (out: wire::Status)
    ensures out == if error { wire::Status::Error } else { wire::Status::Fail },
{
    if error { wire::Status::Error } else { wire::Status::Fail }
}

/// Judge the observed checkout after removing the candidate's artifact directories.
pub fn checkout_is_dirty(observed: &str, candidate: &str, tracked_count: usize, nonartifact: usize)
    -> (dirty: bool)
    ensures dirty == (observed@ != candidate@ || tracked_count != 0 || nonartifact != 0),
{
    observed != candidate || tracked_count != 0 || nonartifact != 0
}

/// JSON supplies row identities and structural edge equality at the adapter boundary.
pub trait ConfigurationEntry {
    spec fn named(&self, config: &str) -> bool;
    fn matches_config(&self, config: &str) -> (yes: bool) ensures yes == self.named(config);
    spec fn same(&self, other: &Self) -> bool;
    fn same_edge(&self, other: &Self) -> (yes: bool) ensures yes == self.same(other);
}

pub fn active_configuration<T: ConfigurationEntry>(rows: &[T], config: &str) -> (found: Option<usize>)
    ensures match found {
        Some(i) => i < rows.len() && rows@[i as int].named(config)
            && forall|j: int| 0 <= j < i ==> !#[trigger] rows@[j].named(config),
        None => forall|j: int| 0 <= j < rows.len() ==> !#[trigger] rows@[j].named(config),
    },
{
    for i in 0..rows.len()
        invariant forall|j: int| 0 <= j < i ==> !#[trigger] rows@[j].named(config),
    {
        if rows[i].matches_config(config) { return Some(i); }
    }
    None
}

fn contains_edge<T: ConfigurationEntry>(prior: &[T], edge: &T) -> (present: bool)
    ensures present == (exists|i: int| 0 <= i < prior.len() && #[trigger] prior@[i].same(edge)),
{
    for i in 0..prior.len()
        invariant forall|j: int| 0 <= j < i ==> !#[trigger] prior@[j].same(edge),
    {
        if prior[i].same_edge(edge) { return true; }
    }
    false
}

pub open spec fn edge_is_new<T: ConfigurationEntry>(shared: Seq<T>, active: Seq<T>, i: int) -> bool {
    &&& forall|j: int| 0 <= j < shared.len() ==> !#[trigger] shared[j].same(&active[i])
    &&& forall|j: int| 0 <= j < i ==> !#[trigger] active[j].same(&active[i])
}

pub fn unique_active_edges<T: ConfigurationEntry>(shared: &[T], active: &[T]) -> (ok: bool)
    ensures ok == (forall|i: int| 0 <= i < active.len() ==> #[trigger] edge_is_new(shared@, active@, i)),
{
    for i in 0..active.len()
        invariant forall|j: int| 0 <= j < i ==> #[trigger] edge_is_new(shared@, active@, j),
    {
        let edge = &active[i];
        let (prior, _) = active.split_at(i);
        if contains_edge(shared, edge) || contains_edge(prior, edge) {
            assert(!edge_is_new(shared@, active@, i as int));
            return false;
        }
        assert forall|j: int| 0 <= j < i implies !#[trigger] active@[j].same(&active@[i as int]) by {
            assert(prior@[j] == active@[j]);
            assert(!prior@[j].same(edge));
        }
        assert(edge_is_new(shared@, active@, i as int));
    }
    true
}

fn configuration_scope<'a, T, F: FnOnce() -> core::result::Result<(), String>>(
    table: Option<T>, config: Option<&'a str>, validate: F,
) -> (out: core::result::Result<Option<(T, &'a str)>, String>)
    requires validate.requires(()),
    ensures match table {
        None => out == Ok(None),
        Some(rows) => match out {
            Err(e) => validate.ensures((), Err(e)) ||
                (validate.ensures((), Ok(())) && config.is_none() &&
                 e@ == "configuration edges require an effective registration configuration"@),
            Ok(scope) => validate.ensures((), Ok(())) && (config matches Some(path) && scope == Some((rows, path))),
        },
    },
{
    let Some(rows) = table else { return Ok(None); };
    validate()?;
    let Some(path) = config else {
        return Err("configuration edges require an effective registration configuration".to_string());
    };
    Ok(Some((rows, path)))
}

fn checked_edges<'a, T: ConfigurationEntry>(shared: &[T], selected: Option<&'a [T]>)
    -> (out: core::result::Result<&'a [T], &'static str>)
    ensures match selected {
        None => out matches Ok(edges) && edges.len() == 0,
        Some(edges) => if forall|i: int| 0 <= i < edges.len() ==> #[trigger] edge_is_new(shared@, edges@, i) {
            out == Ok(edges)
        } else { out == Err("duplicate active configuration edge") },
    },
{
    let Some(edges) = selected else { return Ok(&[]); };
    if !unique_active_edges(shared, edges) { return Err("duplicate active configuration edge"); }
    Ok(edges)
}

fn project_edges<T,F:Fn(&T)->T>(dest:&mut Vec<T>, extra:&[T], copy:F)
    requires forall|e:&T| #[trigger] copy.requires((e,)),
    ensures final(dest)@.len()==old(dest)@.len()+extra.len(),
        forall|i:int| 0<=i<old(dest)@.len() ==> #[trigger] final(dest)@[i]==old(dest)@[i],
        forall|i:int| 0<=i<extra.len() ==>
            #[trigger] copy.ensures((&extra[i],),final(dest)@[old(dest)@.len()+i]),
{
    for i in 0..extra.len()
        invariant
            forall|e:&T| #[trigger] copy.requires((e,)),
            dest@.len()==old(dest)@.len()+i,
            forall|j:int| 0<=j<old(dest)@.len() ==> #[trigger] dest@[j]==old(dest)@[j],
            forall|j:int| 0<=j<i ==> #[trigger] copy.ensures((&extra[j],),dest@[old(dest)@.len()+j]),
    {
        let edge=copy(&extra[i]);
        assert(copy.ensures((&extra[i as int],),edge));
        dest.push(edge);
    }
}

fn selection_required(base: bool, candidate: bool) -> (required: bool)
    ensures required == (base || candidate),
{ base || candidate }

pub fn registry_selection_matches(
    required: bool,
    base_entry: bool,
    base_effective: bool,
    base_selection: bool,
    candidate_entry: bool,
    candidate_effective: bool,
    candidate_selection: bool,
) -> (accepted: bool)
    ensures accepted == (!required || (base_entry && base_effective && base_selection
        && candidate_entry && candidate_effective && candidate_selection)),
{
    !required || (base_entry && base_effective && base_selection
        && candidate_entry && candidate_effective && candidate_selection)
}

pub fn registry_binding_matches(
    digest: &str, expected_digest: &str, base_root: bool, candidate_root: bool,
) -> (accepted: bool)
    ensures accepted == (digest@ == expected_digest@ && base_root && candidate_root),
{
    digest == expected_digest && base_root && candidate_root
}

pub fn registry_bytes_match(original: &[u8], disk: &[u8]) -> (accepted: bool)
    ensures accepted == (original@ == disk@),
{
    if original.len() != disk.len() {
        return false;
    }
    for i in 0..original.len()
        invariant
            original@.len() == disk@.len(),
            forall|j: int| 0 <= j < i ==> original@[j] == disk@[j],
    {
        if original[i] != disk[i] {
            return false;
        }
    }
    assert(original@ =~= disk@);
    true
}

pub(crate) fn context_identity_matches(
    supported_version: bool, base: Option<&str>, candidate: Option<&str>,
    dev_tip: Option<&str>, operation: Option<&str>, expected_base: &str, expected_candidate: &str,
) -> (accepted: bool)
    ensures accepted == (supported_version
        && facts::same_text(base, expected_base) && facts::same_text(candidate, expected_candidate)
        && facts::same_text(dev_tip, expected_base) && facts::same_text(operation, "validate.delta")),
{
    supported_version && facts::matches_text(base, expected_base)
        && facts::matches_text(candidate, expected_candidate)
        && facts::matches_text(dev_tip, expected_base)
        && facts::matches_text(operation, "validate.delta")
}

pub(crate) fn context_mode_matches(v2: bool, run_kind: Option<&str>) -> (accepted: bool)
    ensures accepted == (!v2 || facts::same_text(run_kind, "integration")
        || facts::same_text(run_kind, "delivery")),
{
    !v2 || facts::matches_text(run_kind, "integration") || facts::matches_text(run_kind, "delivery")
}

pub(crate) fn admit_push_preparation(
    scope_matches: bool,
    context_matches: bool,
    report_matches: bool,
    detection_matches: bool,
    event_matches: bool,
) -> (accepted: bool)
    ensures accepted == (scope_matches && context_matches && report_matches
        && detection_matches && event_matches),
{
    scope_matches && context_matches && report_matches && detection_matches && event_matches
}

// Thread the same stream through both reads. A bad report stops before the payload.
fn read_push_pair<S, K, T, F>(stream: S, report: K, payload: K, read: F) -> (out: Result<(T, T)>)
    where F: Fn(S, K) -> Result<(S, T)>,
    requires forall|s: S, k: K| #[trigger] read.requires((s, k)),
    ensures (out matches Err(e) && read.ensures((stream, report), Err(e))) ||
        exists|next: S, r: T| #[trigger] read.ensures((stream, report), Ok((next, r))) && (
            (out matches Err(e) && read.ensures((next, payload), Err(e))) ||
            exists|last: S, p: T| #[trigger] read.ensures((next, payload), Ok((last, p)))
                && out == Ok((r, p))),
{
    let (next, r) = read(stream, report)?;
    assert(read.ensures((stream, report), Ok((next, r))));
    let (_last, p) = read(next, payload)?;
    assert(read.ensures((next, payload), Ok((_last, p))));
    Ok((r, p))
}

fn push_preparation<T, R, V>(scope: bool, context: bool, originals: R, validate: V)
    -> (out: Result<()>)
    where R: FnOnce() -> Result<(T, T)>, V: FnOnce(T, T) -> Result<()>,
    requires originals.requires(()), forall|r:T, p:T| #[trigger] validate.requires((r, p)),
    ensures if !scope || !context {
        out matches Err(e) && e@ == "native push context differs from its CI preparation"@
    } else {
        (out matches Err(e) && originals.ensures((), Err(e))) ||
        exists|r:T, p:T| #[trigger] originals.ensures((), Ok((r, p))) && validate.ensures((r, p), out)
    },
{
    if !scope || !context {
        return Err("native push context differs from its CI preparation".to_string());
    }
    let (report, payload) = originals()?;
    assert(originals.ensures((), Ok((report, payload))));
    validate(report, payload)
}

fn push_record(schema: Option<&str>, origin: bool, head: bool, report_digest: Option<bool>)
    -> (ok: bool)
    ensures ok == (origin && head && match report_digest {
        None => facts::same_text(schema, "chrono-ci-detection/v2"),
        Some(digest) => facts::same_text(schema, "chrono-ci-inputs/v1") && digest,
    }),
{
    match report_digest {
        None => schema == Some("chrono-ci-detection/v2") && origin && head,
        Some(digest) => schema == Some("chrono-ci-inputs/v1") && origin && head && digest,
    }
}

// Read the repository and resolve the ref before returning a range mismatch.
fn push_originals<'a, F>(scope: bool, context: bool, report: bool, detection: bool,
    repository: Result<&'a str>, event: F) -> (out: Result<()>)
    where F: FnOnce(&'a str) -> Result<bool>,
    requires forall|repo: &'a str| #[trigger] event.requires((repo,)),
    ensures match repository {
        Err(e) => out == Err::<(), String>(e),
        Ok(repo) => (out matches Err(e) && event.ensures((repo,), Err(e))) ||
            exists|valid: bool| #[trigger] event.ensures((repo,), Ok(valid)) &&
                if scope && context && report && detection && valid { out == Ok(()) }
                else { out matches Err(e) && e@ == "native push originals differ from the CI preparation"@ },
    },
{
    let repo = repository?;
    let valid = event(repo)?;
    if !admit_push_preparation(scope, context, report, detection, valid) {
        return Err("native push originals differ from the CI preparation".to_string());
    }
    Ok(())
}

enum PushBranch<'a> { Reject, Direct, Provider(&'a str) }

fn push_branch<'a, 'b, T, I>(branch: Option<&'a str>, target: T, integration: I)
    -> (out: std::result::Result<PushBranch<'a>, String>)
    where T: FnOnce() -> std::result::Result<&'b str, String>,
        I: FnOnce() -> std::result::Result<&'b str, String>,
    requires target.requires(()), integration.requires(()),
    ensures match branch {
        None => out == Ok(PushBranch::Reject),
        Some(name) => (out matches Err(e) && target.ensures((), Err(e))) ||
            exists|direct: &str| #[trigger] target.ensures((), Ok(direct)) && (
                if name@ == direct@ { out == Ok(PushBranch::Direct) }
                else {
                    (out matches Err(e) && integration.ensures((), Err(e))) ||
                    exists|prefix: &str| #[trigger] integration.ensures((), Ok(prefix)) &&
                        out == if 0 < registrations::bytes(prefix).len() < registrations::bytes(name).len()
                            && verified_path_components::byte_prefix(registrations::bytes(name), registrations::bytes(prefix)) {
                            Ok(PushBranch::Provider(name))
                        } else { Ok(PushBranch::Reject) }
                }),
    },
{
    let Some(name) = branch else { return Ok(PushBranch::Reject); };
    let direct = target()?;
    assert(target.ensures((), Ok(direct)));
    if name == direct { return Ok(PushBranch::Direct); }
    let prefix = integration()?;
    assert(integration.ensures((), Ok(prefix)));
    if integration_target(name, prefix) { Ok(PushBranch::Provider(name)) } else { Ok(PushBranch::Reject) }
}

fn integration_target(target: &str, prefix: &str) -> (ok: bool)
    ensures ok == (0 < registrations::bytes(prefix).len() < registrations::bytes(target).len()
        && verified_path_components::byte_prefix(registrations::bytes(target), registrations::bytes(prefix))),
{
    let branch = target.as_bytes();
    let start = prefix.as_bytes();
    !start.is_empty() && start.len() < branch.len()
        && verified_path_components::has_byte_prefix(branch, start)
}

fn extra_config<T, F: Fn(&T) -> bool>(args: &[T], flag: F) -> (duplicate: bool)
    requires forall|v: &T| #[trigger] flag.requires((v,)),
    ensures if duplicate {
        exists|j: int| 3 <= j < args.len() && flag.ensures((&#[trigger] args@[j],), true)
    } else {
        forall|j: int| 3 <= j < args.len() ==> flag.ensures((&#[trigger] args@[j],), false)
    },
{
    let mut i = 3usize;
    while i < args.len()
        invariant
            i >= 3,
            forall|v: &T| #[trigger] flag.requires((v,)),
            forall|j: int| 3 <= j < i ==> flag.ensures((&#[trigger] args@[j],), false),
        decreases args.len() - i,
    {
        if flag(&args[i]) { return true; }
        i += 1;
    }
    false
}

fn provider_argument<'a, F: FnOnce() -> bool>(
    operation: Option<&str>, tool: Option<&str>, command: Option<&str>,
    flag: Option<&str>, path: Option<&'a str>, duplicate: F,
) -> (out: std::result::Result<Option<&'a str>, &'static str>)
    requires duplicate.requires(()),
    ensures if (operation matches Some(o) && o@ == "prepare.check.ci"@)
        && (tool matches Some(t) && t@ == "chrono-ci"@)
        && (command matches Some(c) && c@ == "check-inputs"@)
        && (flag matches Some(f) && f@ == "--config"@) {
        (duplicate.ensures((), true) && out == Ok(None)) ||
        (duplicate.ensures((), false) && out == match path {
            Some(p) => Ok(Some(p)),
            None => Err("missing CI provider path"),
        })
    } else { out == Ok(None) },
{
    if operation != Some("prepare.check.ci") || tool != Some("chrono-ci")
        || command != Some("check-inputs") || flag != Some("--config") || duplicate() {
        return Ok(None);
    }
    match path { Some(p) => Ok(Some(p)), None => Err("missing CI provider path") }
}

pub(crate) fn admit_registered_push(provider: bool, listed: bool, report: bool, detection: bool)
    -> (accepted: bool)
    ensures accepted == (provider && listed && report && detection),
{
    provider && listed && report && detection
}

pub fn admitted_registration<T>(passed: bool, completed: bool, output: T)
    -> (admitted: Option<T>)
    ensures admitted == if passed && completed { Some(output) } else { None },
{
    if passed && completed { Some(output) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4fa767cd896ec722710f8c2ac3714b859c334cc5264cd779e9e2c746409af225 Parse RFC3339 with time and supply the observed UTC offset to context_time.
fn validate_context_time(value: &Value) -> Result<()> {
    let dt = time::OffsetDateTime::parse(
        schema::string(value)?,
        &time::format_description::well_known::Rfc3339,
    )
    .map_err(|e| e.to_string())?;
    Ok(context_time(dt.offset().whole_seconds())?)
}

/// Resolve an additional push target only from the fixed candidate's native CI provider.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8f3ee8b302b79ea769ab854fa15db759ed2dd9744efdc2a128cb6694eb68d623 Strip the Git ref prefix, supply workflow and provider JSON to push_branch, provider_argument and first_match and read the selected bytes and digests.
pub fn registered_push_ref(
    config: &Value,
    workflow: &Value,
    report: &Value,
    reference: &str,
    read: impl FnOnce(&str) -> Result<Vec<u8>>,
) -> Result<bool> {
    let target = match push_branch(
        reference.strip_prefix("refs/heads/"),
        || schema::string(&workflow["target_branch"]),
        || schema::string(&workflow["integration_prefix"]),
    )? {
        PushBranch::Reject => return Ok(false),
        PushBranch::Direct => return Ok(true),
        PushBranch::Provider(name) => name,
    };
    let ci = &config["canonical_check"]["inputs"]["ci"];
    let argv = ci["argv"].as_array().map(Vec::as_slice).unwrap_or_default();
    let Some(path) = provider_argument(
        ci["operation"].as_str(),
        ci["tool"].as_str(),
        argv.first().and_then(Value::as_str),
        argv.get(1).and_then(Value::as_str),
        argv.get(2).and_then(Value::as_str),
        || extra_config(argv, |arg| arg == "--config"),
    )?
    else {
        return Ok(false);
    };
    schema::literal_path(path)?;
    let bytes = read(path)?;
    let digest = sha256(&bytes);
    let provider: Value = wire::decode(&bytes)?;
    let collection = &provider["collection"];
    Ok(admit_registered_push(
        provider["schema"] == "chrono-github-units/v2"
            && collection["schema"] == "chrono-github-ci/v4",
        inputs::first_match(
            collection["push_branches"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default(),
            |branch| branch == target,
        )
        .is_some(),
        report["provider_sha256"] == digest,
        report["detection"]["provider_sha256"] == digest,
    ))
}

/// Read the two originals through the retained-artifacts protocol.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1c75d07850296e1dbf8d9b718ed6fbd986cb0892695dc74cf5fb798771193cbe Serialize the scope and read JSON fields and retained bytes for push_preparation, read_push_pair, push_record and push_originals. Resolve the provider from candidate Git bytes.
fn validate_native_push(
    req: &Request,
    reader: &historical_git::InstalledGit<'_>,
    config: &Value,
    workflow: &Value,
) -> Result<()> {
    let preparation = &req.observations["preparation"]["result"];
    let evidence = &preparation["evidence"];
    let base = req.base.commit.as_str();
    let candidate = req.candidate.commit.as_str();
    let scope_matches = preparation["scope"]
        == serde_json::to_value(&req.scope).map_err(|error| error.to_string())?;
    let context_matches = prepared_context(
        preparation["schema"].as_str(),
        preparation["source"].as_str(),
        preparation["context"]["semantic_digest"] == req.context.sha256,
        push_origin(
            evidence["event"].as_str(),
            evidence["source"].as_str(),
            preparation["initial"].as_bool(),
            preparation["base"] == base,
            preparation["candidate"] == candidate,
        ),
    );
    push_preparation(
        scope_matches,
        context_matches,
        || {
            runner_session::Stream::with(
                "retained-artifacts-v1",
                Some(&req.candidate.root),
                |originals| {
                    let report = value!({
                        "path":evidence["report_path"], "sha256":evidence["report_sha256"]
                    });
                    read_push_pair(
                        originals,
                        &report,
                        &evidence["payload"],
                        |stream, reference| {
                            let text: String = stream.exchange(
                                &value!({"operation":"read-original","original":reference}),
                            )?;
                            Ok((stream, wire::decode::<Value>(text.as_bytes())?))
                        },
                    )
                },
            )
        },
        |report, payload| {
            let detection = &report["detection"];
            let origin = |record: &Value| {
                push_origin(
                    record["event"].as_str(),
                    record["source"].as_str(),
                    record["initial"].as_bool(),
                    record["base"] == base,
                    record["candidate"] == candidate,
                )
            };
            push_originals(
                scope_matches,
                context_matches,
                push_record(
                    report["schema"].as_str(),
                    origin(&report),
                    report["event_head"] == candidate,
                    Some(report["full_context"]["semantic_digest"] == req.context.sha256),
                ),
                push_record(
                    detection["schema"].as_str(),
                    origin(detection),
                    detection["event_head"] == candidate,
                    None,
                ),
                schema::string(&detection["repository"]),
                |repository| {
                    push_event(
                        payload["repository"]["full_name"] == repository,
                        || {
                            registered_push_ref(
                                config,
                                workflow,
                                &report,
                                schema::string(&payload["ref"])?,
                                |path| reader.blob(&req.candidate.root, candidate, path),
                            )
                        },
                        payload["before"] == base,
                        payload["after"] == candidate,
                        payload["created"].as_bool(),
                        payload["deleted"].as_bool(),
                    )
                },
            )
        },
    )
}

/// Validate the published origin's wire shape. Workflow binds the evidence to the native run.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1dfd2eed6e7ca219060c24af6c3c4eb614a4c2166618fd643baa205eaf10d851 Borrow publication JSON for publication_checks, head_publication, publication_fields and publication_binding. Parse head time with the native RFC3339 reader.
fn validate_github_branch_publication(context: &Value, publication: &Value) -> Result<()> {
    let shape = schema::object(
        publication,
        &[
            "repository",
            "target_repository",
            "source_ref",
            "target_ref",
            "publication_activity",
            "first_remote_commit",
            "published_at",
            "target_activity",
            "target_commit",
        ],
        &["head_publication"],
    )
    .map(|_| ());
    publication_checks(
        shape,
        publication.get("head_publication"),
        |push| {
            head_publication(
                schema::object(push, &["activity", "head", "published_at"], &[]).map(|_| ()),
                push["activity"].as_u64(),
                || facts::full_oid(schema::string(&push["head"])?),
                || validate_context_time(&push["published_at"]),
            )
        },
        || {
            publication_fields(
                |key| schema::string(&publication[key]).map(|_| ()),
                |key| facts::full_oid(schema::string(&publication[key])?),
            )
        },
        || {
            publication_binding(
                publication["publication_activity"].as_u64(),
                publication["target_activity"].as_u64(),
                context["run_kind"].as_str(),
                publication["source_ref"] == context["branch_ref"],
                publication["published_at"] == context["branch_started_at"],
            )
        },
    )
}

/// Validate the explicit projects document without requiring a full-governance host.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 96927832127eecd1f3b59e8b637379ff612993693bddbfa178beb4be8b325d8f Expose the schema projects validator through the public JSON interface.
pub fn validate_projects(projects: &Value) -> std::result::Result<(), String> {
    schema::projects(projects)
}

/// Project explicitly scoped edges for one effective direct policy. Retained
/// registry bytes remain source data; all graph consumers use this projection.
/// Unqualified legacy FILEMAP documents keep their existing interpretation.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4b035452a33b6f3c14354b50b8bf9c06df0636eb2ba7161082021b70f314441d Remove the native configuration table and supply the selected JSON slice and clone operation to project_edges.
pub fn select_filemap(filemap: &Value, config: Option<&str>) -> std::result::Result<Value, String> {
    let extra = configuration_edges(filemap, config)?;
    let mut selected = filemap.clone();
    if let Some(fields) = selected.as_object_mut() {
        fields.remove("configuration_edges");
    }
    if !extra.is_empty() {
        project_edges(
            selected["project_edges"].as_array_mut().unwrap(),
            extra,
            Value::clone,
        );
    }
    Ok(selected)
}

#[cfg(not(verus_keep_ghost))]
impl ConfigurationEntry for Value {
    // verus-boundary 8285cf6a7703dff17bbcaa97f6a8a6f1d5ce81eff07e5ef506b273e8c0262029 Supply configuration name equality from the JSON row to active_configuration.
    fn matches_config(&self, config: &str) -> bool {
        self["config"] == config
    }
    // verus-boundary 170b05a6030d1e7146b234e9ae8b10eeb79d8a4f802182ca41f985b1dad90e25 Supply structural JSON equality to the shared and selected edge comparisons in unique_active_edges.
    fn same_edge(&self, other: &Self) -> bool {
        self == other
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 86ee75fc943bdfc75abf7da4a23e75af52f234fd0a2e244118ec54bd36aa2d5e Read concrete JSON slices at the index chosen by active_configuration under configuration_scope and return checked_edges.
fn configuration_edges<'a>(filemap: &'a Value, config: Option<&str>) -> Result<&'a [Value]> {
    schema::require_concrete_filemap(filemap)?;
    let Some((table, config)) =
        configuration_scope(filemap.get("configuration_edges"), config, || {
            schema::filemap(filemap)
        })?
    else {
        return Ok(&[]);
    };
    let shared = filemap["project_edges"].as_array().unwrap();
    let rows = table["configurations"].as_array().unwrap();
    let selected = active_configuration(rows, config)
        .map(|index| rows[index]["edges"].as_array().unwrap().as_slice());
    Ok(checked_edges(shared, selected)?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5ddcf86150af82890149bf506cf85fb3a768b92f2e1e9a12e02f81066c6877f8 Decode the strict request from the caller's reader and serialize the result of configuration_edges.
pub fn query_configuration_edges(input: impl std::io::Read) -> std::result::Result<Value, String> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        #[serde(deserialize_with = "crate::wire::strict_value")]
        filemap: Value,
        effective_config: Option<String>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    Ok(value!(configuration_edges(
        &query.filemap,
        query.effective_config.as_deref()
    )?))
}

type Result<T> = std::result::Result<T, String>;
#[cfg(not(verus_keep_ghost))]
// verus-boundary ef51733e4ebad743e1447f7fb934e33fa399172db64eac4d52f37ba1aaeded2c Read native bytes with path diagnostics and use the duplicate-checking wire JSON decoder.
fn read(path: &Path) -> Result<Value> {
    json(&fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6017bb54f4cf58ac92f8b71433902532567c7d9a6f86f3698f0dc8f291cdf505 Attach finding_status to a native protocol finding and pass it to the response severity accumulator.
fn issue(
    r: &mut Response,
    code: &str,
    message: impl Into<String>,
    reference: impl Into<String>,
    error: bool,
) {
    r.add_finding(
        finding_status(error),
        Finding {
            code: code.into(),
            level: "error".into(),
            message: message.into(),
            delta_refs: vec![reference.into()],
            causes: vec![],
        },
    );
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f0b3ad527abe0edad021b8afd82ba6668de5832b0694ef31ab86ba7cbbd47fc6 Supply JSON keys and BTreeMap insertion to index_rows for files, projects, judges and stability.
fn rows(v: &Value, key: &str, id: &str) -> BTreeMap<String, Value> {
    index_rows(
        v[key].as_array(),
        BTreeMap::new(),
        |row| row[id].as_str(),
        |mut map, name, row| {
            map.insert(name.to_owned(), row.clone());
            map
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b36b0c3251c27f1a63bccc751c8e9240ebe2ae0acc3eaa0820796d2fedec65c1 Supply borrowed JSON strings and BTreeSet insertion to index_rows for owner and test lookups.
fn strings(v: &Value) -> BTreeSet<String> {
    index_rows(
        v.as_array(),
        BTreeSet::new(),
        Value::as_str,
        |mut set, name, _| {
            set.insert(name.to_owned());
            set
        },
    )
}
/// Classify observed untracked paths using an already schema-validated host configuration.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 42f52af7e9e8a53cd44c5f7637d3b655df23282d000a80fbc1378c7a15c0b03f Resolve the validated artifact declarations and classify the supplied paths through outside_artifacts.
pub fn nonartifact_paths(config: &Value, paths: &[String]) -> Vec<String> {
    let artifacts = facts::artifact_directories(config).expect("validated artifact declarations");
    outside_artifacts(&artifacts, paths)
}

#[cfg(not(verus_keep_ghost))]
use verified_path_components::outside_artifacts;
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7928fb1cdaac3b2afd49b0f8e836486d0de598c4148c0561bf6be470a5534e3f Open and record the native reader and publish only the admitted_registration result after recorded_result.
pub fn judge(req: &Request) -> Response {
    let mut r = req.response(Status::Pass);
    let mut admitted = BTreeMap::new();
    let result = historical_git::InstalledGit::open(req).and_then(|reader| {
        let result = evaluate(req, &mut r, &reader, &mut admitted);
        let recorded = reader.record(&mut r);
        recorded_result(result, recorded)
    });
    let admitted = admitted_registration(r.status == Status::Pass, result.is_ok(), admitted);
    if let Err(e) = result {
        issue(&mut r, "E_INPUT", e, "/request", true);
    }
    if let Some(admitted) = admitted {
        r.outputs.extend(admitted);
    }
    r
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7131ba1c21dc27ddb3bb6a52c3941306a3fb6f97be8ffa0ab9b48a1d9a24085c Read both native selector options and JSON path equalities for selection_required and registry_selection_matches.
pub(crate) fn endpoint_bindings_match(
    binding: &Value,
    base_snapshot: &facts::RegistrySnapshot,
    candidate_snapshot: &facts::RegistrySnapshot,
) -> bool {
    let selector_required = selection_required(
        base_snapshot.selection.is_some(),
        candidate_snapshot.selection.is_some(),
    );
    registry_selection_matches(
        selector_required,
        binding["base"]["entry_path"] == base_snapshot.entry_path,
        binding["base"]["effective_path"] == base_snapshot.effective_path,
        &binding["base"]["selection"] == base_snapshot.selection.as_ref().unwrap_or(&Value::Null),
        binding["candidate"]["entry_path"] == candidate_snapshot.entry_path,
        binding["candidate"]["effective_path"] == candidate_snapshot.effective_path,
        &binding["candidate"]["selection"]
            == candidate_snapshot
                .selection
                .as_ref()
                .unwrap_or(&Value::Null),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 90b8b7f6e93ccf94f11657a8ad890b60a1731f8fdaa7780a244bb9be61d2c7fa Supply Git, disk and JSON observations to the endpoint, selected_checkout, snapshot and context checks. Format checkout_diagnostics and write finish_evaluation outputs via write_optional.
fn evaluate(
    req: &Request,
    r: &mut Response,
    reader: &historical_git::InstalledGit<'_>,
    admitted: &mut BTreeMap<String, Value>,
) -> Result<()> {
    req.validate()?;
    let root = &req.candidate.root;
    let actual_root: std::path::PathBuf = reader.query(value!({"op":"checkout-root"}))?;
    let ct = match check_endpoints(
        actual_root == *root,
        || {
            endpoint_trees(
                &reader.query::<String>(value!({"op":"verify-tree","endpoint":"base"}))?,
                &req.base.tree,
                &req.candidate.tree,
                || reader.query(value!({"op":"verify-tree","endpoint":"candidate"})),
            )
        },
        || {
            let inventory = reader.inventory()?;
            Ok((
                inventory.delta.as_ref() == Some(&req.delta),
                inventory.entries,
            ))
        },
    )? {
        Endpoint::Root => {
            issue(
                r,
                "E_SNAPSHOT_DIRTY",
                "candidate.root must be actual checkout root",
                "/candidate/root",
                false,
            );
            return Ok(());
        }
        Endpoint::Trees => {
            issue(
                r,
                "E_IDENTITY",
                "tree/commit disagreement",
                "/candidate",
                true,
            );
            return Ok(());
        }
        Endpoint::Delta => {
            issue(
                r,
                "E_IDENTITY",
                "DELTA does not match fixed endpoints",
                "/delta",
                true,
            );
            return Ok(());
        }
        Endpoint::Ready(entries) => entries,
    };
    // Newly written state artifacts may differ since acquisition; compare all governed dirt below.
    let base_snapshot = reader.snapshot("base")?;
    let bv = &base_snapshot.values;
    let candidate_snapshot = reader.snapshot("candidate")?;
    let cv = &candidate_snapshot.values;
    let candidate_identity = facts::registry_identity(cv, &req.config_path)?;
    let Some((artifact_directories, observed)) = selected_checkout(
        endpoint_bindings_match(
            &req.observations["registry_bindings"],
            &base_snapshot,
            &candidate_snapshot,
        ),
        || {
            facts::artifact_directories(
                cv.get(&candidate_identity.effective_path)
                    .ok_or("missing effective candidate config")?,
            )
        },
        |dirs| reader.checkout_excluding(root, &req.candidate.commit, dirs),
    )?
    else {
        issue(
            r,
            "E_IDENTITY",
            "registry endpoint selection binding mismatch",
            "/observations/registry_bindings",
            true,
        );
        return Ok(());
    };
    let compare = |root: &Path, p: &String, original: &Vec<u8>| {
        let disk = fs::read(checked_path(root, p)?).map_err(|e| e.to_string())?;
        Ok(registry_bytes_match(original, &disk))
    };
    match check_snapshots(
        registry_binding_matches(
            &facts::registry_digest(bv, cv)?,
            &req.registries.digest,
            req.registries.base == req.base.root.join(".chrono-harness"),
            req.registries.candidate == root.join(".chrono-harness"),
        ),
        || {
            first_difference(
                &base_snapshot.bytes.iter().collect::<Vec<_>>(),
                |p, original| compare(&req.base.root, p, original),
            )
        },
        || {
            first_difference(
                &candidate_snapshot.bytes.iter().collect::<Vec<_>>(),
                |p, original| compare(root, p, original),
            )
        },
    )? {
        Snapshot::Binding => {
            issue(
                r,
                "E_IDENTITY",
                "registry digest/root mismatch",
                "/registries",
                true,
            );
            return Ok(());
        }
        Snapshot::Base => {
            issue(
                r,
                "E_IDENTITY",
                "base snapshot differs from fixed Git data",
                "/base",
                true,
            );
            return Ok(());
        }
        Snapshot::Candidate(p) => {
            issue(
                r,
                "E_CONFIG_MISMATCH",
                format!("checkout registry differs from candidate: {p}"),
                "/registries",
                true,
            );
            return Ok(());
        }
        Snapshot::Ready => {}
    }
    let context = read(&req.context.path)?;
    let context_v2 = context["schema_version"] == 2;
    let push = match context_checks(
        facts::matches_text(Some(&wire::digest(&context)?), &req.context.sha256),
        context_v2,
        context["run_kind"].as_str(),
        || {
            schema::object(
                &context,
                &[
                    "schema_version",
                    "base",
                    "candidate",
                    "dev_tip",
                    "operation",
                    "run_kind",
                    "retained_inputs",
                ],
                &[],
            )
            .map(|_| ())
        },
        || schema::string(&context["retained_inputs"]).map(|_| ()),
        |context_v2| {
            schema::object(
                &context,
                &[
                    "schema_version",
                    "base",
                    "candidate",
                    "dev_tip",
                    "branch_ref",
                    "fork_point",
                    "branch_started_at",
                    "observed_at",
                    "operation",
                    "integration_evidence",
                ],
                if context_v2 {
                    &["retained_inputs", "run_kind", "github_branch_publication"]
                } else {
                    &["retained_inputs"]
                },
            )
            .map(|_| ())
        },
        || {
            context_identity_matches(
                context["schema_version"] == 1 || context_v2,
                context["base"].as_str(),
                context["candidate"].as_str(),
                context["dev_tip"].as_str(),
                context["operation"].as_str(),
                &req.base.commit,
                &req.candidate.commit,
            )
        },
    )? {
        Context::Digest => {
            issue(
                r,
                "E_CONTEXT_MISMATCH",
                "context digest mismatch",
                "/context",
                true,
            );
            return Ok(());
        }
        Context::Identity => {
            issue(
                r,
                "E_CONTEXT_MISMATCH",
                "context/CLI identities disagree",
                "/context",
                true,
            );
            return Ok(());
        }
        Context::Ready(push) => push,
    };
    validate_origin(
        push,
        || {
            let config = &cv[&candidate_identity.effective_path];
            let workflow_path = schema::string(&config["registries"]["workflow"])?;
            let workflow = cv.get(workflow_path).ok_or("missing candidate workflow")?;
            validate_native_push(req, reader, config, workflow)
        },
        context.get("github_branch_publication"),
        |publication| validate_github_branch_publication(&context, publication),
        || {
            local_origin(
                schema::string(&context["branch_ref"]).map(|_| ()),
                || {
                    reader.query::<String>(
                value!({"op":"verify-commit","commit":schema::string(&context["fork_point"])?}),
            ).map(|_| ())
                },
                |key| validate_context_time(&context[key]),
                context["integration_evidence"].is_null(),
                context["integration_evidence"].as_str(),
            )
        },
    )?;
    let path = candidate_snapshot.effective_path.clone();
    let cfg = candidate_snapshot
        .values
        .get(&path)
        .ok_or("missing candidate configuration")?;
    let version = cfg["schema_version"].clone();
    let views = candidate_views(
        version == 5,
        || {
            format!(
                "{path}#/schema_version: migrate active configuration to v5 and judges to v2, got {version}"
            )
        },
        || {
            transition::views_from_snapshots(
                req,
                base_snapshot,
                candidate_snapshot,
                None,
                || Ok(reader),
                true,
            )
        },
    );
    let (old, new, view) = match views {
        Ok(v) => v,
        Err(e) => {
            issue(r, "E_SCHEMA", e, "/registries", true);
            return Ok(());
        }
    };
    let observed_paths = outside_artifacts(&artifact_directories, &observed.untracked);
    let r = checkout_diagnostics(
        r,
        checkout_matches(
            &observed.head,
            &req.checkout.head,
            observed.tracked == req.checkout.tracked,
            observed_paths == outside_artifacts(&artifact_directories, &req.checkout.untracked),
            observed.index_flags == req.checkout.index_flags,
        ),
        checkout_is_dirty(
            &observed.head,
            &req.candidate.commit,
            observed.tracked.len(),
            observed_paths.len(),
        ),
        |response| {
            issue(
                response,
                "E_IDENTITY",
                "checkout observations changed since request",
                "/checkout",
                true,
            );
            response
        },
        |response| {
            issue(
                response,
                "E_SNAPSHOT_DIRTY",
                format!(
                    "head={}, tracked={:?}, nonartifact={:?}",
                    observed.head, observed.tracked, observed_paths
                ),
                "/checkout",
                false,
            );
            response
        },
        |response| {
            visit_rows(&observed.index_flags, response, |response, _, flag| {
                apply_if(response, flag.hides_changes(), |response| {
                    issue(
                        response,
                        "E_INPUT_UNSUPPORTED",
                        format!("unsupported index flag {}: {}", flag.tag, flag.path),
                        "/checkout/index_flags",
                        true,
                    );
                    response
                })
            })
        },
        |response| {
            let unsupported: Vec<_> = ct
                .iter()
                .filter_map(|(path, e)| unsupported_path(path, &e.kind, &e.mode))
                .collect();
            apply_if(response, !unsupported.is_empty(), |response| {
                issue(
                    response,
                    "E_INPUT_UNSUPPORTED",
                    format!("unsupported entries: {:?}", unsupported),
                    "/candidate/tree",
                    true,
                );
                response
            })
        },
    );
    finish_evaluation(
        (r, view),
        old.config["status"].as_str(),
        |(response, view)| {
            readiness(req, &old, &new, &view, response)?;
            Ok((response, view))
        },
        |(response, view)| {
            references(
                reader,
                root,
                &req.candidate.commit,
                Some(&old),
                &new,
                &req.delta,
                &ct,
                response,
            )?;
            Ok((response.status == Status::Pass, view))
        },
        |view, enforcement| {
            let admitted = write_optional(
                admitted,
                new.config["input_closure"].get("coverage"),
                |admitted, coverage| {
                    admitted.insert(
                        "input_coverage".into(),
                        value!({
                            "schema": "chrono-input-coverage-result/v1",
                            "scope": "declared-domains", "declaration": coverage,
                            "completeness_proven": false
                        }),
                    );
                    admitted
                },
            );
            let admitted = write_optional(
                admitted,
                new.config().get("execution_units"),
                |admitted, units| {
                    admitted.insert("execution_units".into(), units.clone());
                    admitted
                },
            );
            admitted.insert(
                "registration_view".into(),
                registration_output(
                    view,
                    matches!(req.scope, Some(wire::Scope::Unit { .. })),
                    transition::unit_view,
                    transition::shared_base_documents,
                )?,
            );
            admitted.insert("registration".into(),value!({"scope":"registration-only","base":req.base.commit,"candidate":req.candidate.commit,"registry_digest":req.registries.digest,"input_closure":new.config["input_closure"]["status"],"completeness_proven":false,"previous_enforcement":enforcement}));
            Ok(())
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 368194997acda40cc10d2f982d22ba9fb6e8ae8766061dcb04d2a7dde419e22b Supply native registry, tool and snapshot observations and route evidence calls through unit_readiness, needs_closure and selection_obligations.
fn readiness(
    req: &Request,
    old: &Registrations,
    n: &Registrations,
    view: &Value,
    r: &mut Response,
) -> Result<()> {
    unit_readiness(
        n.config().get("execution_units").is_some(),
        || {
            wire::evidence::<()>(value!({"operation":"report-paths","profile":n.config(),
            "evidence":n.workflow()["integration"]["evidence"].as_str()}))
        },
        || crate::collection::execution_units(n.config()),
        |block| {
            let plans = execution::plans(n.filemap())?;
            crate::runner_session::view::<()>(
                "chrono-judge-routes",
                "check-unit-assignments-v1",
                None,
                &n.config()["protocol"],
                &value!({"execution_units":block,"plans":plans}),
            )
        },
    )?;
    for (name, v) in [
        ("config", &n.config),
        ("judges", &n.judges),
        ("projects", &n.projects),
        ("filemap", &n.filemap),
        ("workflow", &n.workflow),
    ] {
        if !verified_readiness::registry_active(v["status"].as_str()) {
            issue(
                r,
                "E_ACTIVATION",
                format!("{name} is proposed"),
                format!("/registries/{name}/status"),
                true,
            );
        }
    }
    let scoped = n.config["input_closure"]["scope"] == "selected-tests";
    if needs_closure(scoped, || {
        verified_readiness::input_ready(
            n.config["enforcement"].as_str(),
            n.config["input_closure"]["status"].as_str(),
            n.config["input_closure"]["unresolved"].as_array(),
        )
    }) {
        issue(
            r,
            "E_EVIDENCE_UNRESOLVED",
            "activation requires enabled enforcement and declared-complete input closure without unresolved inputs",
            "/config/input_closure",
            true,
        );
    }
    let root = &req.candidate.root;
    let runner = &n.config["runner"];
    if !runner_matches(
        fs::read(&req.runner.path)
            .ok()
            .map(|bytes| sha256(&bytes))
            .as_deref(),
        &req.runner.sha256,
        || {
            fs::canonicalize(root.join(runner["path"].as_str().unwrap())).ok()
                == fs::canonicalize(&req.runner.path).ok()
        },
    ) {
        issue(
            r,
            "E_EXECUTABLE_BINDING",
            "runner binding differs from actual process",
            "/config/runner",
            true,
        );
    }
    for j in n.judges["judges"].as_array().unwrap() {
        if let Err(error) = wire::bound_judge_path(root, j) {
            issue(
                r,
                "E_EXECUTABLE_BINDING",
                format!("candidate executable {}: {error}", j["id"]),
                "/judges",
                true,
            );
        }
    }
    // The request-bound Git facts reader has already opened this binding and
    // executed its registered version command. Its process receipt is retained
    // when the session closes, including for v4 hosts without a version pin.
    let git_binding = &req.observations["git_facts"]["binding"];
    for t in n.config["tools"].as_array().unwrap() {
        if !expected_tool(
            n.config["schema_version"].as_u64(),
            !t["expected_version"].is_null(),
            n.config["facts_git"]["tool"] == t["id"],
            git_binding["tool"] == t["id"],
        ) {
            issue(
                r,
                "E_INPUT_UNDECLARED",
                format!("tool {} has no expected version", t["id"]),
                "/config/tools",
                true,
            );
        }
    }
    match inputs::validate(req, old, n) {
        Ok(evidence) => {
            if admit_evidence(r.status == Status::Pass, !evidence.is_null()) {
                r.outputs.insert("effective_inputs".into(), evidence);
            }
        }
        Err(e) => issue(
            r,
            "E_EVIDENCE_UNRESOLVED",
            e,
            "/config/environment/inputs",
            true,
        ),
    }
    for finding in input_closure_findings(n) {
        r.add_finding(Status::Fail, finding);
    }
    input_coverage::validate(n, r);
    if admit_evidence(r.status == Status::Pass, scoped) {
        match input_coverage::selection(req, old, n, view).and_then(|(selected, retired)| {
            let (selected, retired, joint_retirements) = selection_obligations(
                selected, retired,
                |tests| input_coverage::require_selected(n, tests).map_err(|e| format!("candidate: {e}")),
                |tests, dropped| input_coverage::historical_obligations(old, n, tests, dropped),
            )?;
            Ok(value!({"base":req.base.commit,"candidate":req.candidate.commit,"selected_tests":selected,"retired_tests":retired,"joint_retirements":joint_retirements}))
        }) {
            Ok(selection) => { r.outputs.insert("input_selection".into(), selection); }
            Err(e) => issue(r, "E_EVIDENCE_UNRESOLVED", e, "/config/input_closure/coverage", true),
        }
    }
    Ok(())
}

/// Validate only the explicit closure whitelist. The registration owns the
/// node inventory, but it never discovers additional dependencies from the
/// filesystem, commands, language or directory layout.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bf66316a5ca1e255bfe9a03ae0aeba1ce891c92d712b2f3ebd7ee26823a5851a Supply JSON and BTreeMap observations to closure_passes and visit_rows, and format the role, edge and omission findings.
pub(crate) fn input_closure_findings(n: &Registrations) -> Vec<Finding> {
    let issue = |code: &str, message: String, reference: String| Finding {
        code: code.into(),
        level: "error".into(),
        message,
        delta_refs: vec![reference],
        causes: vec![],
    };
    let closure = &n.config["input_closure"];
    closure_passes(
        closure.get("bindings").and_then(Value::as_array),
        n.config["schema_version"].as_u64(),
        closure["status"] == "declared-complete",
        closure["scope"] == "selected-tests",
        |bindings| {
            let nodes = n.node_data();
            // The explicit incoming edge is required independently of the binding's kind.
            let project_edges = index_rows(
                n.filemap["project_edges"].as_array(),
                BTreeSet::new(),
                |edge| edge["from"].as_str().zip(edge["to"].as_str()),
                |mut set, (from, to), _| {
                    set.insert((from.to_owned(), to.to_owned()));
                    set
                },
            );
            let (findings, bound) = visit_rows(
                bindings,
                (Vec::new(), BTreeSet::new()),
                |(findings, bound), i, binding| {
                    let consumer = binding["consumer"].as_str().unwrap_or_default();
                    let reference = || format!("/config/input_closure/bindings/{i}/consumer");
                    let findings = report_role(
                        findings,
                        input_role(nodes.get(consumer).map(|view| view.kind.input_consumer())),
                        || {
                            issue(
                                "E_REFERENCE",
                                format!(
                                    "input closure consumer is not an executable node: {consumer}"
                                ),
                                reference(),
                            )
                        },
                        || {
                            issue(
                                "E_REFERENCE",
                                format!("unknown input closure consumer {consumer}"),
                                reference(),
                            )
                        },
                    );
                    let inputs = index_rows(
                        binding["inputs"].as_array(),
                        Vec::new(),
                        Value::as_str,
                        |mut inputs, input, _| {
                            inputs.push(input);
                            inputs
                        },
                    );
                    visit_rows(
                        &inputs,
                        (findings, bound),
                        |(findings, mut bound), j, &input| {
                            let reference =
                                || format!("/config/input_closure/bindings/{i}/inputs/{j}");
                            bound.insert(input.to_owned());
                            let (role, missing_edge) = closure_input(
                                nodes.get(input).map(|view| view.kind.external_input()),
                                project_edges.contains(&(input.to_owned(), consumer.to_owned())),
                            );
                            let findings = report_input(
                                findings,
                                role,
                                missing_edge,
                                || {
                                    issue(
                                        "E_REFERENCE",
                                        format!(
                                            "input closure reference is not an external input node: {input}"
                                        ),
                                        reference(),
                                    )
                                },
                                || {
                                    issue(
                                        "E_REFERENCE",
                                        format!("unknown input closure reference {input}"),
                                        reference(),
                                    )
                                },
                                || {
                                    issue(
                                        "E_REFERENCE",
                                        format!(
                                            "input closure binding lacks explicit project edge {input} -> {consumer}"
                                        ),
                                        reference(),
                                    )
                                },
                            );
                            (findings, bound)
                        },
                    )
                },
            );
            (findings, (nodes, bound))
        },
        |findings, (nodes, bound)| {
            let entries = nodes.iter().collect::<Vec<_>>();
            visit_rows(&entries, findings, |findings, _, &(identity, view)| {
                apply_if(
                    findings,
                    unbound_input(view.kind.external_input(), || bound.contains(identity)),
                    |mut findings| {
                        findings.push(issue("E_INPUT_UNDECLARED", format!("declared-complete input closure omits external input node {identity}"), "/config/input_closure/bindings".into()));
                        findings
                    },
                )
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a4765f6a50911d4b04e39d5abbdf007153334fdfdfbf22b6992c4e8a33a437c8 Use native file maps, owners, cost tables, node sets and Git entries for affected_file, affected_project and missing_reference. Emit selected diagnostics through apply_if.
fn references(
    reader: &historical_git::InstalledGit<'_>,
    root: &Path,
    candidate: &str,
    old: Option<&Registrations>,
    new: &Registrations,
    changes: &[wire::Delta],
    ct: &BTreeMap<String, historical_git::Entry>,
    r: &mut Response,
) -> Result<()> {
    let initial = old.is_none();
    // Inventory has no historical endpoint. The old column is never used to
    // suppress a check in this mode; every current reference is selected.
    let old = old.unwrap_or(new);
    let a = rows(&old.filemap, "files", "path");
    let b = rows(&new.filemap, "files", "path");
    let nodes = new.nodes();
    let old_nodes = old.nodes();
    let changed_paths: BTreeSet<_> = changes.iter().map(|d| d.path.clone()).collect();
    for d in changes {
        let (unregistered, missing_base) =
            delta_gaps(&d.kind, a.contains_key(&d.path), b.contains_key(&d.path));
        apply_if(&mut *r, unregistered, |r| {
            issue(
                r,
                "E_UNREGISTERED",
                format!("{} lacks endpoint registration", d.path),
                d.path.clone(),
                false,
            );
            r
        });
        apply_if(&mut *r, missing_base, |r| {
            issue(
                r,
                "E_UNREGISTERED",
                "modified input lacks base registration or explicit registration addition",
                d.path.clone(),
                false,
            );
            r
        });
    }
    let owners = strings(&new.projects["owners"]);
    let old_owners = strings(&old.projects["owners"]);
    for (path, former) in &a {
        apply_if(
            &mut *r,
            missing_registration(
                b.contains_key(path),
                changed_paths.contains(path),
                ct.contains_key(path),
                owners.contains(former["owner"].as_str().unwrap()),
            ),
            |r| {
                issue(
                    r,
                    "E_UNREGISTERED",
                    format!(
                        "registration removed for a file still present in the candidate: {path}"
                    ),
                    "/filemap/files",
                    false,
                );
                r
            },
        );
    }
    apply_if(&mut *r, initial, |r| {
        visit_rows(&ct.keys().collect::<Vec<_>>(), r, |r, _, &path| {
            apply_if(&mut *r, !b.contains_key(path.as_str()), |r| {
                issue(
                    r,
                    "E_UNREGISTERED",
                    format!("initial file lacks registration: {}", path.as_str()),
                    "/candidate/tree",
                    false,
                );
                r
            });
            r
        })
    });
    let edge_check = |edge: &Value, reference: &str, r: &mut Response| {
        for k in ["from", "to"] {
            if let Some(id) = edge[k].as_str() {
                apply_if(&mut *r, !nodes.contains(id), |r| {
                    issue(
                        r,
                        "E_DANGLING_EDGE",
                        format!("missing node {id}"),
                        reference,
                        false,
                    );
                    r
                });
            }
        }
    };
    for (p, f) in &b {
        let removed_target = f["edges"].as_array().unwrap().iter().any(|e| {
            e["to"]
                .as_str()
                .is_some_and(|s| removed_reference(old_nodes.contains(s), nodes.contains(s)))
        });
        let owner = f["owner"].as_str().unwrap();
        let owner_removed = removed_reference(old_owners.contains(owner), owners.contains(owner));
        let cost = f["cost"].as_str().unwrap();
        let cost_removed = removed_reference(
            old.filemap["cost_models"].get(cost).is_some(),
            new.filemap["cost_models"].get(cost).is_some(),
        );
        let projection_removed = f.get("projection").is_some_and(|pr| {
            let producer = pr["producer"].as_str().unwrap();
            let removed = crate::inputs::first_match(pr["sources"].as_array().unwrap(), |v| {
                let source = v.as_str().unwrap();
                removed_reference(a.contains_key(source), b.contains_key(source))
            })
            .is_some();
            affected_path(
                removed,
                old_nodes.contains(producer),
                nodes.contains(producer),
            )
        });
        let affected = affected_file(
            initial,
            changed_paths.contains(p),
            a.get(p) == Some(f),
            removed_target,
            owner_removed,
            cost_removed,
            projection_removed,
        );
        crate::inputs::input_stage(&mut *r, affected, |r| {
            let reference = format!(
                "/filemap/files/{}",
                new.filemap["files"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .position(|row| row["path"] == *p)
                    .unwrap()
            );
            apply_if(
                &mut *r,
                !owners.contains(f["owner"].as_str().unwrap()),
                |r| {
                    issue(
                        r,
                        "E_REFERENCE",
                        format!("unknown owner {}", f["owner"]),
                        &reference,
                        false,
                    );
                    r
                },
            );
            apply_if(
                &mut *r,
                new.filemap["cost_models"]
                    .get(f["cost"].as_str().unwrap())
                    .is_none(),
                |r| {
                    issue(r, "E_REFERENCE", "unknown cost", &reference, false);
                    r
                },
            );
            apply_if(&mut *r, !ct.contains_key(p), |r| {
                issue(
                    r,
                    "E_REFERENCE",
                    format!("registered file missing from candidate: {p}"),
                    &reference,
                    false,
                );
                r
            });
            for e in f["edges"].as_array().unwrap() {
                edge_check(e, &reference, r);
            }
            if let Some(projection) = f.get("projection") {
                for src in projection["sources"].as_array().unwrap() {
                    apply_if(&mut *r, !b.contains_key(src.as_str().unwrap()), |r| {
                        issue(
                            r,
                            "E_REFERENCE",
                            "unregistered projection source",
                            &reference,
                            false,
                        );
                        r
                    });
                }
                apply_if(
                    &mut *r,
                    !nodes.contains(projection["producer"].as_str().unwrap()),
                    |r| {
                        issue(
                            r,
                            "E_REFERENCE",
                            "unknown projection producer",
                            &reference,
                            false,
                        );
                        r
                    },
                );
            }
            if let Some(e) = ct.get(p) {
                let link = e.mode == "120000";
                apply_if(
                    &mut *r,
                    !check_target(link, f.get("symlink").map(Value::as_str), || {
                        facts::utf8(reader.blob(root, candidate, p)?)
                    })?,
                    |r| {
                        issue(
                            r,
                            "E_REFERENCE",
                            if link {
                                "symlink literal differs from registration"
                            } else {
                                "registered symlink is ordinary file"
                            },
                            &reference,
                            false,
                        );
                        r
                    },
                );
            }
            Ok(r)
        })?;
    }
    for e in new.filemap["project_edges"].as_array().unwrap() {
        let added = !old.filemap["project_edges"].as_array().unwrap().contains(e);
        let removed_target = ["from", "to"].iter().any(|k| {
            e[k].as_str()
                .is_some_and(|s| removed_reference(old_nodes.contains(s), nodes.contains(s)))
        });
        apply_if(
            &mut *r,
            affected_declaration(initial, added, removed_target),
            |r| {
                edge_check(e, "/filemap/project_edges", r);
                r
            },
        );
    }
    for key in ["projects", "scripts"] {
        let before = rows(&old.projects, key, "id");
        let after = rows(&new.projects, key, "id");
        for (id, p) in &after {
            let tools = strings_ids(&new.config["tools"]);
            let old_tools = strings_ids(&old.config["tools"]);
            let removed_tool = p["actions"].as_object().unwrap().values().any(|a| {
                a["tool"]
                    .as_str()
                    .is_some_and(|s| removed_reference(old_tools.contains(s), tools.contains(s)))
            });
            let removed_pair = ["test_project", "tests_for", "test_script"]
                .iter()
                .any(|k| {
                    p[k].as_str().is_some_and(|s| {
                        removed_reference(before.contains_key(s), after.contains_key(s))
                    })
                });
            let affected_input = ["manifest", "lockfile", "path"].iter().any(|k| {
                p[k].as_str().is_some_and(|s| {
                    affected_path(
                        changed_paths.contains(s),
                        a.contains_key(s),
                        b.contains_key(s),
                    )
                })
            });
            apply_if(
                &mut *r,
                affected_project(
                    initial,
                    before.get(id) == Some(p),
                    removed_tool,
                    removed_pair,
                    affected_input,
                    removed_reference(old_owners.contains(id), owners.contains(id)),
                ),
                |r| {
                    apply_if(&mut *r, !owners.contains(id), |r| {
                        issue(
                            r,
                            "E_REFERENCE",
                            format!("project/script owner {id} is not declared"),
                            "/projects/owners",
                            false,
                        );
                        r
                    });
                    let reference = format!(
                        "/projects/{key}/{}",
                        new.projects[key]
                            .as_array()
                            .unwrap()
                            .iter()
                            .position(|row| row["id"] == *id)
                            .unwrap()
                    );
                    for field in input_fields(key == "projects") {
                        let Some(path) = p[field].as_str() else {
                            continue;
                        };
                        apply_if(
                            &mut *r,
                            absent_path(ct.contains_key(path), b.contains_key(path)),
                            |r| {
                                issue(
                                    r,
                                    "E_REFERENCE",
                                    format!("missing/unregistered {field}: {path}"),
                                    &reference,
                                    false,
                                );
                                r
                            },
                        );
                    }
                    for field in ["test_project", "tests_for", "test_script"] {
                        if let Some(target) = p[field].as_str() {
                            apply_if(&mut *r, !after.contains_key(target), |r| {
                                issue(
                                    r,
                                    "E_REFERENCE",
                                    format!("missing {field}: {target}"),
                                    &reference,
                                    false,
                                );
                                r
                            });
                        }
                    }
                    for action in p["actions"].as_object().unwrap().values() {
                        apply_if(
                            &mut *r,
                            !tools.contains(action["tool"].as_str().unwrap()),
                            |r| {
                                issue(
                                    r,
                                    "E_REFERENCE",
                                    format!(
                                        "undeclared tool {} for {}",
                                        action["tool"], action["operation"]
                                    ),
                                    &reference,
                                    false,
                                );
                                r
                            },
                        );
                    }
                    r
                },
            );
        }
    }
    if let Some(plans) = new
        .filemap
        .get("execution_plans")
        .and_then(Value::as_object)
    {
        let methods = execution::methods(new.projects())?;
        let old_methods = execution::methods(old.projects())?;
        for (test, plan) in plans {
            let removed_method = plan["operations"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(Value::as_str)
                .any(|op| {
                    removed_reference(old_methods.contains_key(op), methods.contains_key(op))
                });
            apply_if(
                &mut *r,
                affected_declaration(
                    initial,
                    old.filemap.get("execution_plans").and_then(|p| p.get(test)) != Some(plan),
                    removed_method,
                ),
                |r| {
                    apply_if(&mut *r, !nodes.contains(test), |r| {
                        issue(
                            r,
                            "E_REFERENCE",
                            format!("execution plan test missing: {test}"),
                            "/filemap/execution_plans",
                            false,
                        );
                        r
                    });
                    for op in plan["operations"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .filter_map(Value::as_str)
                    {
                        apply_if(&mut *r, !methods.contains_key(op), |r| {
                            issue(
                                r,
                                "E_REFERENCE",
                                format!("execution plan operation missing: {op}"),
                                "/filemap/execution_plans",
                                false,
                            );
                            r
                        });
                    }
                    r
                },
            );
        }
    }
    let judges = rows(&new.judges, "judges", "id");
    apply_if(
        &mut *r,
        !judges.contains_key(new.judges["migration_validator"].as_str().unwrap()),
        |r| {
            issue(
                r,
                "E_REFERENCE",
                "missing migration validator",
                "/judges/migration_validator",
                false,
            );
            r
        },
    );
    for cost in new.filemap["test_costs"].as_array().unwrap() {
        let test = format!("test:{}", cost["test"].as_str().unwrap());
        let name = cost["cost"].as_str().unwrap();
        apply_if(
            &mut *r,
            broken_cost(
                initial,
                old.filemap["test_costs"].as_array().unwrap().contains(cost),
                old_nodes.contains(&test),
                nodes.contains(&test),
                old.filemap["cost_models"].get(name).is_some(),
                new.filemap["cost_models"].get(name).is_some(),
            ),
            |r| {
                issue(
                    r,
                    "E_REFERENCE",
                    "test_costs target/cost missing",
                    "/filemap/test_costs",
                    false,
                );
                r
            },
        );
    }
    for artifact in new.config["artifacts"].as_array().unwrap() {
        let owner = artifact["owner"].as_str().unwrap();
        apply_if(
            &mut *r,
            missing_reference(
                initial,
                old.config["artifacts"]
                    .as_array()
                    .unwrap()
                    .contains(artifact),
                old_owners.contains(owner),
                owners.contains(owner),
            ),
            |r| {
                issue(
                    r,
                    "E_REFERENCE",
                    "unknown artifact owner",
                    "/config/artifacts",
                    false,
                );
                r
            },
        );
    }
    for field in new.config["semantic_fields"].as_array().unwrap() {
        let path = field["path"].as_str().unwrap();
        apply_if(
            &mut *r,
            missing_reference(
                initial,
                old.config["semantic_fields"]
                    .as_array()
                    .unwrap()
                    .contains(field),
                a.contains_key(path),
                b.contains_key(path),
            ),
            |r| {
                issue(
                    r,
                    "E_REFERENCE",
                    "semantic_fields path is not registered",
                    "/config/semantic_fields",
                    false,
                );
                r
            },
        );
    }
    let old_stability = rows(&old.workflow, "stability", "id");
    for rule in new.workflow["stability"].as_array().unwrap() {
        let changed = initial || old_stability.get(rule["id"].as_str().unwrap()) != Some(rule);
        for path in rule["paths"].as_array().unwrap() {
            let p = path.as_str().unwrap();
            apply_if(
                &mut *r,
                missing_reference(initial, !changed, a.contains_key(p), b.contains_key(p)),
                |r| {
                    issue(
                        r,
                        "E_REFERENCE",
                        format!("missing stability path {p}"),
                        "/workflow/stability",
                        false,
                    );
                    r
                },
            );
        }
        for test in strings(&rule["tests"]) {
            let id = format!("test:{test}");
            apply_if(
                &mut *r,
                missing_reference(
                    initial,
                    !changed,
                    old_nodes.contains(&id),
                    nodes.contains(&id),
                ),
                |r| {
                    issue(
                        r,
                        "E_REFERENCE",
                        format!("missing stability test {test}"),
                        "/workflow/stability",
                        false,
                    );
                    r
                },
            );
        }
    }
    let old_tests = strings(&old.workflow["integration"]["tests"]);
    for test in strings(&new.workflow["integration"]["tests"]) {
        let id = format!("test:{test}");
        apply_if(
            &mut *r,
            missing_reference(
                initial,
                old_tests.contains(&test),
                old_nodes.contains(&id),
                nodes.contains(&id),
            ),
            |r| {
                issue(
                    r,
                    "E_REFERENCE",
                    format!("missing workflow test {test}"),
                    "/workflow/integration/tests",
                    false,
                );
                r
            },
        );
    }
    for m in new.workflow["migrations"].as_array().unwrap() {
        for k in ["script", "test"] {
            let Some(script) = m.get(k).and_then(Value::as_str) else {
                continue;
            };
            let id = format!("script:{script}");
            apply_if(
                &mut *r,
                missing_reference(
                    initial,
                    old.workflow["migrations"].as_array().unwrap().contains(m),
                    old_nodes.contains(&id),
                    nodes.contains(&id),
                ),
                |r| {
                    issue(
                        r,
                        "E_REFERENCE",
                        format!("missing migration {k}"),
                        "/workflow/migrations",
                        false,
                    );
                    r
                },
            );
        }
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1e87c8c7a0066d4a9f55af42624025e33401e916e5c8a540f6ddfd61bea4b63c Supply JSON tool IDs and BTreeSet insertion to index_rows for tool lookups.
fn strings_ids(v: &Value) -> BTreeSet<String> {
    index_rows(
        v.as_array(),
        BTreeSet::new(),
        |row| row["id"].as_str(),
        |mut set, name, _| {
            set.insert(name.to_owned());
            set
        },
    )
}
