//! Registration facts used by FILEMAP for a pair of fixed endpoints.
#![allow(unexpected_cfgs)]
pub use super::snapshot_queries::{EndpointDocuments, interpret_pair};

use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields))]
enum Operation<R, M> {
    Endpoints {
        config: String,
        base: String,
        candidate: String,
        #[cfg_attr(not(verus_keep_ghost), serde(default))]
        scheduling: bool,
    },
    #[cfg_attr(not(verus_keep_ghost), serde(skip))]
    Projects { request: R, validate_inputs: bool },
    #[cfg_attr(not(verus_keep_ghost), serde(skip))]
    Workflow { request: R, replay: bool },
    Request { request: R },
    CiCollection { request: R, migration: Option<M> },
    Collection { request: R, migration: Option<M> },
}

enum Route { Projects(bool), Workflow(bool), Request, CiCollection, Collection }

fn dispatch<D, R, M, T, E, Q>(operation: Operation<R, M>, originals: D, endpoints: E, query: Q) -> (out: T)
    where E: FnOnce(D, String, String, String, bool) -> T, Q: FnOnce(D, R, Option<M>, Route) -> T,
    requires
        forall|a: String, b: String, c: String, s: bool| #[trigger] endpoints.requires((originals, a, b, c, s)),
        forall|r: R, m: Option<M>, route: Route| #[trigger] query.requires((originals, r, m, route)),
    ensures match operation {
        Operation::Endpoints { config, base, candidate, scheduling } =>
            endpoints.ensures((originals, config, base, candidate, scheduling), out),
        Operation::Projects { request, validate_inputs } =>
            query.ensures((originals, request, None, Route::Projects(validate_inputs)), out),
        Operation::Workflow { request, replay } =>
            query.ensures((originals, request, None, Route::Workflow(replay)), out),
        Operation::Request { request } => query.ensures((originals, request, None, Route::Request), out),
        Operation::CiCollection { request, migration } => query.ensures((originals, request, migration, Route::CiCollection), out),
        Operation::Collection { request, migration } => query.ensures((originals, request, migration, Route::Collection), out),
    },
{
    match operation {
        Operation::Endpoints { config, base, candidate, scheduling } => endpoints(originals, config, base, candidate, scheduling),
        Operation::Projects { request, validate_inputs } => query(originals, request, None, Route::Projects(validate_inputs)),
        Operation::Workflow { request, replay } => query(originals, request, None, Route::Workflow(replay)),
        Operation::Request { request } => query(originals, request, None, Route::Request),
        Operation::CiCollection { request, migration } => query(originals, request, migration, Route::CiCollection),
        Operation::Collection { request, migration } => query(originals, request, migration, Route::Collection),
    }
}

fn request_scope(route: &Route, checkout: bool, collect_scope: bool)
    -> (out: Result<(bool, bool), &'static str>)
    ensures ({
        let collection = route is Collection || route is CiCollection;
        out == if !checkout || (collection && !collect_scope) {
            Err("impact query requires its request checkout and matching scope")
        } else { Ok((collection, route is CiCollection)) }
    }),
{
    let collection = matches!(route, Route::Collection | Route::CiCollection);
    if !scope_matches(checkout, collection, collect_scope) {
        return Err("impact query requires its request checkout and matching scope");
    }
    Ok((collection, matches!(route, Route::CiCollection)))
}

fn render<V, T, C, P, R, W, I>(
    route: Route, view: V, planning: C, projects: P, replay: R, workflow: W, inputs: I,
) -> (out: Result<T, String>)
    where C: FnOnce() -> T, P: FnOnce(V, bool) -> T, R: FnOnce() -> T,
        W: FnOnce(V) -> T, I: FnOnce(Option<V>) -> Result<T, String>,
    requires planning.requires(()), replay.requires(()), workflow.requires((view,)),
        forall|flag: bool| #[trigger] projects.requires((view, flag)),
        forall|v: Option<V>| #[trigger] inputs.requires((v,)),
    ensures match route {
        Route::CiCollection => out.is_ok() && planning.ensures((), out->Ok_0),
        Route::Projects(validate) => out.is_ok() && projects.ensures((view, validate), out->Ok_0),
        Route::Workflow(true) => out.is_ok() && replay.ensures((), out->Ok_0),
        Route::Workflow(false) => out.is_ok() && workflow.ensures((view,), out->Ok_0),
        Route::Request => inputs.ensures((Some(view),), out),
        Route::Collection => inputs.ensures((None,), out),
    },
{
    match route {
        Route::CiCollection => Ok(planning()),
        Route::Projects(validate) => Ok(projects(view, validate)),
        Route::Workflow(true) => Ok(replay()),
        Route::Workflow(false) => Ok(workflow(view)),
        Route::Request => inputs(Some(view)),
        Route::Collection => inputs(None),
    }
}

fn migration_source<'a, T>(
    ci: bool, requested: &[String], supplied: Option<(&[String], &'a T)>,
) -> (out: Result<&'a T, bool>)
    ensures match supplied {
        None => out == Err(ci),
        Some((units, value)) => out == if units.len() == requested.len() &&
            (forall|i: int| 0 <= i < units.len() ==> #[trigger] units@[i]@ == requested@[i]@) {
            Ok(value)
        } else { Err(false) },
    },
{
    match supplied {
        None => Err(ci),
        Some((units, value)) if migration_units_match(units, requested) => Ok(value),
        Some(_) => Err(false),
    }
}

/// Open failure precedes projection failure, which precedes close failure.
fn finish_endpoints<T, F, E>(projection: Result<T, E>, facts: Result<Result<Option<F>, E>, E>)
    -> (out: Result<(T, Option<F>), E>)
    ensures out == match facts {
        Err(open) => Err(open),
        Ok(close) => match projection {
            Err(error) => Err(error),
            Ok(value) => match close { Err(error) => Err(error), Ok(record) => Ok((value, record)) },
        },
    },
{
    let closed = facts?;
    Ok((projection?, closed?))
}

fn selected<T>(enabled: bool, value: T) -> (out: Option<T>)
    ensures out == if enabled { Some(value) } else { None },
{
    if enabled { Some(value) } else { None }
}

fn ordered_pair<T, E, L, R>(left: L, right: R) -> (out: Result<(T, T), E>)
    where L: FnOnce() -> Result<T, E>, R: FnOnce() -> Result<T, E>,
    requires left.requires(()), right.requires(()),
    ensures match out {
        Ok((a,b)) => left.ensures((), Ok(a)) && right.ensures((), Ok(b)),
        Err(e) => left.ensures((), Err(e))
            || ((exists|a: T| left.ensures((), Ok(a))) && right.ensures((), Err(e))),
    },
{
    let a = left()?;
    let b = right()?;
    Ok((a,b))
}

fn endpoint_facts<R, T, E, F>(reader: Option<Result<R, E>>, close: F)
    -> (out: Result<Result<Option<T>, E>, E>)
    where F: FnOnce(R) -> Result<T, E>,
    requires forall|r: R| close.requires((r,)),
    ensures match reader {
        None => out == Ok(Ok(None)),
        Some(Err(e)) => out == Err(e),
        Some(Ok(r)) => match out {
            Ok(Ok(Some(t))) => close.ensures((r,), Ok(t)),
            Ok(Err(e)) => close.ensures((r,), Err(e)),
            _ => false,
        },
    },
{
    match reader {
        Some(Err(e)) => Err(e),
        other => Ok(request_facts(other, close)),
    }
}

fn claim_table<V, P, T, E, D, B>(raw: Option<V>, empty: T, decode: D, build: B)
    -> (out: Result<T,E>)
    where D: FnOnce(V) -> Result<P,E>, B: FnOnce(P) -> T,
    requires forall|v: V| decode.requires((v,)),
        forall|p: P| build.requires((p,)),
    ensures match raw {
        None => out == Ok(empty),
        Some(v) => match out {
            Err(e) => decode.ensures((v,), Err(e)),
            Ok(t) => exists|p: P| decode.ensures((v,), Ok(p)) && build.ensures((p,),t),
        },
    },
{
    match raw {
        Some(v) => Ok(build(decode(v)?)),
        None => Ok(empty),
    }
}

fn include_claim<'a>(operation: &str, other: &'a str, conflicts: impl FnOnce() -> bool)
    -> (out: Option<&'a str>)
    requires conflicts.requires(()),
    ensures if operation@ == other@ { out == Some(other) }
        else { (out == Some(other) && conflicts.ensures((), true))
            || (out.is_none() && conflicts.ensures((), false)) },
{
    if related_claim(operation, other, conflicts) { Some(other) } else { None }
}

fn related_claim(operation: &str, other: &str, conflicts: impl FnOnce() -> bool) -> (related: bool)
    requires conflicts.requires(()),
    ensures if operation@ == other@ { related } else { conflicts.ensures((), related) },
{
    operation == other || conflicts()
}

fn repaired_node(count: usize, repaired: impl FnOnce() -> bool) -> (keep: bool)
    requires repaired.requires(()),
    ensures if count <= 1 { !keep } else { repaired.ensures((), keep) },
{
    count > 1 && repaired()
}

fn choose<T, U, Y, N>(enabled: bool, input: T, yes: Y, no: N) -> (out: U)
    where Y: FnOnce(T) -> U, N: FnOnce(T) -> U,
    requires yes.requires((input,)), no.requires((input,)),
    ensures if enabled { yes.ensures((input,), out) } else { no.ensures((input,), out) },
{
    if enabled { yes(input) } else { no(input) }
}

fn publish<T, U, P, E, C, F>(
    ci: bool, needed: Option<U>, projected: Result<P, E>, collection: C, ordinary: F,
) -> (out: T)
    where C: FnOnce(CollectionOutcome<U, P, E>) -> T, F: FnOnce(Result<P, E>) -> T,
    requires forall|outcome: CollectionOutcome<U, P, E>| #[trigger] collection.requires((outcome,)),
        ordinary.requires((projected,)),
    ensures if ci {
        collection.ensures((match projected {
            Ok(plan) => CollectionOutcome::Ready(plan),
            Err(error) => match needed { Some(units) => CollectionOutcome::Needed(units), None => CollectionOutcome::Error(error) },
        },), out)
    } else { ordinary.ensures((projected,), out) },
{
    if ci { collection(collection_outcome(needed, projected)) } else { ordinary(projected) }
}

fn environment_field<V, E, T, S, F>(result: Result<V, E>, success: S, failure: F) -> (out: (&'static str, T))
    where S: FnOnce(V) -> T, F: FnOnce(E) -> T,
    requires forall|v: V| success.requires((v,)), forall|e: E| failure.requires((e,)),
    ensures match result {
        Ok(v) => out.0@ == "environments"@ && success.ensures((v,), out.1),
        Err(e) => out.0@ == "environment_error"@ && failure.ensures((e,), out.1),
    },
{
    match result {
        Ok(v) => ("environments", success(v)),
        Err(e) => ("environment_error", failure(e)),
    }
}

fn request_facts<R, T, E, F>(reader: Option<Result<R, E>>, close: F) -> (out: Result<Option<T>, E>)
    where F: FnOnce(R) -> Result<T, E>,
    requires forall|r: R| close.requires((r,)),
    ensures match reader {
        Some(Ok(r)) => match out {
            Ok(Some(facts)) => close.ensures((r,), Ok(facts)),
            Err(e) => close.ensures((r,), Err(e)),
            _ => false,
        },
        _ => out == Ok(None),
    },
{
    if let Some(Ok(r)) = reader { return Ok(Some(close(r)?)); }
    Ok(None)
}

/// Only the impact view producer accepts the FILEMAP transport opt-in.
pub fn gzip_reply(operation: Option<&str>, requested: bool) -> (enabled: bool)
    ensures enabled == (requested && (operation matches Some(name) && name@ == "impact-views-v1"@)),
{
    let Some(name) = operation else { return false; };
    requested && name == "impact-views-v1"
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "snake_case"))]
pub enum CollectionOutcome<U, P, E> {
    Needed(U),
    Ready(P),
    Error(E),
}

/// A completed projection publishes planning even if it previously requested originals.
/// Only a failed projection can request those exact units or return its original error.
pub fn collection_outcome<U, P, E>(needed: Option<U>, projection: Result<P, E>)
    -> (out: CollectionOutcome<U, P, E>)
    ensures out == match projection {
        Ok(planning) => CollectionOutcome::Ready(planning),
        Err(error) => match needed {
            Some(units) => CollectionOutcome::Needed(units),
            None => CollectionOutcome::Error(error),
        },
    },
{
    match (needed, projection) {
        (_, Ok(planning)) => CollectionOutcome::Ready(planning),
        (Some(units), Err(_)) => CollectionOutcome::Needed(units),
        (None, Err(error)) => CollectionOutcome::Error(error),
    }
}

pub fn scope_matches(checkout: bool, collection: bool, collect_scope: bool) -> (ok: bool)
    ensures ok == (checkout && (collection ==> collect_scope)),
{
    checkout && (!collection || collect_scope)
}

pub fn migration_units_match(original: &[String], requested: &[String]) -> (ok: bool)
    ensures ok == (original.len() == requested.len() && forall|j:int| 0 <= j < original.len()
        ==> #[trigger] original@[j]@ == requested@[j]@),
{
    if original.len() != requested.len() { return false; }
    for i in 0..original.len()
        invariant original.len() == requested.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] original@[j]@ == requested@[j]@,
    {
        if original[i].as_str() != requested[i].as_str() {
            assert(original@[i as int]@ != requested@[i as int]@);
            return false;
        }
    }
    true
}
}

#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::{Registrations, ambiguity_repaired, execution::Scheduling};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Read,
    path::Path,
};

#[cfg(not(verus_keep_ghost))]
type Documents = BTreeMap<String, String>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    operation: Operation<crate::wire::Request, MigrationInputs>,
    originals: (Documents, Documents),
}

#[cfg(not(verus_keep_ghost))]
impl EndpointDocuments for Documents {
    type Snapshot = facts::RegistrySnapshot;
    type Error = String;

    // verus-boundary d1b6ff2b2ac36d6efb027a8699acb3e531dccdedaf93f96c3ef087cfc91aeed0 Implement the native map conversion for the ordered interpret_pair reader.
    fn interpret(self, config: &str) -> Result<Self::Snapshot, Self::Error> {
        snapshot(config, self)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3e569bd817bf886afb1661d097aa40178df64dbbd464e63ff687cbb7436fe902 Supply unselected native documents to selected_snapshot.
pub(crate) fn snapshot(
    config: &str,
    documents: Documents,
) -> Result<facts::RegistrySnapshot, String> {
    selected_snapshot(config, documents, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 22f852d79ad9943114289e1616094ae5a4536b0321eccf379347e794ccc8f3cb Decode original JSON and retain its bytes alongside the selected registry identity.
pub(crate) fn selected_snapshot(
    config: &str,
    documents: Documents,
    selection: Option<&Value>,
) -> Result<facts::RegistrySnapshot, String> {
    let values: BTreeMap<_, _> = documents
        .iter()
        .map(|(path, original)| {
            Ok::<_, String>((path.clone(), crate::wire::json(original.as_bytes())?))
        })
        .collect::<Result<_, _>>()?;
    let identity = facts::selected_registry_identity(&values, config, selection)
        .map_err(|error| format!("configuration selection: {error}"))?;
    Ok(facts::RegistrySnapshot {
        bytes: documents
            .into_iter()
            .map(|(k, v)| (k, v.into_bytes()))
            .collect(),
        values,
        entry_path: identity.entry_path,
        effective_path: identity.effective_path,
        selection: identity.selection,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0ecf2cbc3f8d2a1ee9e92545ba4fd79a1f5061272df4a394b5686628b96a05a4 Observe native bindings, schedule bytes and file origins. Project owner aliases in visit_rows order and filter claim_table entries with include_claim.
fn endpoint(registry: &Registrations) -> Result<Value, String> {
    let nodes = registry.node_data();
    let bindings = crate::execution::test_bindings(registry.projects())?;
    let aliases = super::visit_rows(
        &bindings.iter().collect::<Vec<_>>(),
        BTreeMap::<String, BTreeSet<String>>::new(),
        |aliases, _, &(test, owners)| {
            super::visit_rows(owners, aliases, |mut aliases, _, binding| {
                aliases
                    .entry(binding.owner.clone())
                    .or_default()
                    .insert(test.clone());
                aliases
            })
        },
    );
    let conflicts = claim_table(
        registry.filemap().get("execution_scheduling"),
        BTreeMap::new(),
        |value| serde_json::from_value::<Scheduling>(value.clone()).map_err(|e| e.to_string()),
        |policy| {
            let claims = policy.claims.keys().collect::<Vec<_>>();
            super::visit_rows(&claims, BTreeMap::new(), |mut table, _, &operation| {
                let related = super::visit_rows(&claims, Vec::new(), |related, _, &other| {
                    let key =
                        include_claim(operation, other, || policy.conflicts(operation, other));
                    super::write_optional(related, key, |mut related, key| {
                        related.push(key.to_owned());
                        related
                    })
                });
                table.insert(operation.clone(), related);
                table
            })
        },
    )?;
    let endpoint = json!({
        "config":registry.config(), "effective_config_path":registry.effective_config_path(),
        "filemap":registry.filemap(), "projects":registry.projects(), "judges":registry.judges(),
        "workflow":registry.workflow(), "original_schemas":registry.original_schemas(),
        "nodes":nodes, "active_test_aliases":aliases, "claim_conflicts":conflicts,
    });
    Ok(super::apply_if(
        endpoint,
        !registry.file_origins.is_empty(),
        |mut endpoint| {
            endpoint["file_origins"] = json!(registry.file_origins);
            endpoint
        },
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3729ed90a7c796a224282eb94ff212b7b5f8091b084bbf13d1b3302d7ad871cf Iterate original definitions through repaired_node and serialize the ordered_pair with its repaired identifiers.
fn pair(old: &Registrations, current: &Registrations) -> Result<Value, String> {
    let repaired: BTreeSet<_> = old
        .node_data()
        .into_iter()
        .filter_map(|(id, view)| {
            repaired_node(view.definitions.len(), || {
                let definitions: Vec<_> =
                    view.definitions.into_iter().map(|d| d.identity).collect();
                ambiguity_repaired(current, &id, &definitions)
            })
            .then_some(id)
        })
        .collect();
    let (base, candidate) = ordered_pair(|| endpoint(old), || endpoint(current))?;
    Ok(json!({"base":base, "candidate":candidate, "repaired":repaired}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ae0b1675d38db000660a11309d572b86a42049241700666a22fed168fcbd6df8 Supply native environment observations and encode the field chosen by environment_field.
pub(crate) fn with_environments(
    old: &Registrations,
    current: &Registrations,
    inputs: &Value,
) -> Result<Value, String> {
    let mut out = pair(old, current)?;
    let (field, value) = environment_field(
        crate::inputs::effective_environments(inputs, old, current),
        |env| json!(env),
        |error| json!(error),
    );
    out[field] = value;
    Ok(out)
}

/// Use the original collection evidence only for the exact requested units.
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MigrationInputs {
    units: Vec<String>,
    originals: crate::collection::FullManifest,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 93288b03011d61973d735fa5200740895238f8ff7dc2e531ea5ecdbc433af765 Decode the tagged JSON operation and originals before invoking the shared projection.
pub fn query(root: &Path, input: impl Read) -> Result<Value, String> {
    let query = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    project(root, query)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 45ebbebcf95b105339b1ba451ab01389864c3ad4ca3f51b598274178babdfc19 Supply JSON writers and the gzip finalizer to choose.
pub fn write_reply(out: impl std::io::Write, reply: &Value, gzip: bool) -> Result<(), String> {
    choose(
        gzip,
        out,
        |out| {
            let mut member = flate2::write::GzEncoder::new(out, flate2::Compression::fast());
            serde_json::to_writer(&mut member, reply).map_err(|e| e.to_string())?;
            member.finish().map_err(|e| e.to_string())?;
            Ok(())
        },
        |out| serde_json::to_writer(out, reply).map_err(|e| e.to_string()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 34023644aeb9f6267a1669686ff1a6e9d380448e3aa83cc4f8c11cbedbbd3030 Construct the internal workflow variant from the native request and both document maps.
pub(crate) fn workflow(
    root: &Path,
    request: crate::wire::Request,
    replay: bool,
    originals: [Documents; 2],
) -> Result<Value, String> {
    project(
        root,
        Query {
            operation: Operation::Workflow { request, replay },
            originals: originals.into(),
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6eaf55f83235ffd6fc2f721ae91cf88535f7492e098cdd090947e8005a4458be Bind the internal projects variant to its native request and document maps.
pub(crate) fn projects(
    root: &Path,
    request: crate::wire::Request,
    originals: [Documents; 2],
    validate_inputs: bool,
) -> Result<Value, String> {
    project(
        root,
        Query {
            operation: Operation::Projects {
                request,
                validate_inputs,
            },
            originals: originals.into(),
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 042404aac85aa6e65031fb2a7e7da2541aa29ed7fc710911f2541d0ce1b666e7 Supply registry, Git and JSON operations to dispatch, ordered_pair, choose, endpoint_facts, finish_endpoints, request_scope, migration_source, render, publish and request_facts.
fn project(root: &Path, query: Query) -> Result<Value, String> {
    dispatch(
        query.operation,
        query.originals,
        |originals, config, base, candidate, scheduling| {
            ordered_pair(|| facts::full_oid(&base), || facts::full_oid(&candidate))?;
            let (before, after) = interpret_pair(originals, &config)?;
            let (before, after) = (before.values, after.values);
            let installed = std::cell::OnceCell::new();
            let get_reader = || {
                installed
                    .get_or_init(|| {
                        crate::historical_git::InstalledGit::configured(
                            root, &base, &candidate, &config,
                        )
                    })
                    .as_ref()
                    .map_err(Clone::clone)
            };
            let result: Result<_, String> = choose(
                scheduling,
                (before, after),
                |(before, after)| {
                    get_reader()?
                        .query::<()>(json!({"op":"verify-config","candidate":candidate}))?;
                    let (old, current, _) = crate::transition::interpret_ci_documents(
                        get_reader, root, &base, &candidate, &config, before, after, None,
                    )?;
                    Ok((old, current))
                },
                |(before, after)| {
                    let (old, current) = ordered_pair(
                        || {
                            Registrations::load_selected(&before, &config, None, || {
                                get_reader()?.tree_modes("base")
                            })
                        },
                        || {
                            Registrations::load_selected(&after, &config, None, || {
                                get_reader()?.tree_modes("candidate")
                            })
                        },
                    )?;
                    old.validate_reservation_delta(&current, || {
                        get_reader()?.query(json!({"op":"delta"}))
                    })?;
                    Ok((old, current))
                },
            );
            let facts = endpoint_facts(
                installed.into_inner(),
                crate::historical_git::InstalledGit::finish,
            );
            let ((old, current), facts) = finish_endpoints(result, facts)?;
            let mut reply = pair(&old, &current)?;
            reply["commits"] = json!([base, candidate]);
            Ok(super::write_optional(reply, facts, |mut reply, facts| {
                reply["git_facts"] = facts;
                reply
            }))
        },
        |originals, request, migration, route| {
            request.validate()?;
            let (collection, ci_collection) = request_scope(
                &route,
                root == request.candidate.root,
                matches!(request.scope, Some(crate::wire::Scope::Collect { .. })),
            )?;
            let installed = std::cell::OnceCell::new();
            let get_reader = || {
                installed
                    .get_or_init(|| crate::historical_git::InstalledGit::open(&request))
                    .as_ref()
                    .map_err(Clone::clone)
            };
            let needed = std::cell::RefCell::new(None);
            let load = |units: &[String]| {
                let supplied = migration
                    .as_ref()
                    .map(|m| (m.units.as_slice(), &m.originals));
                migration_source(ci_collection, units, supplied)
                    .cloned()
                    .map_err(|request_units| {
                        super::write_optional(
                            &needed,
                            selected(request_units, units),
                            |needed, units| {
                                needed.replace(Some(units.to_vec()));
                                needed
                            },
                        );
                        "missing original migration inputs for the selected units".to_owned()
                    })
            };
            let project = || {
                let (before, after) = interpret_pair(originals, &request.config_path)?;
                let (old, current, view) = crate::transition::views_from_snapshots(
                    &request,
                    before,
                    after,
                    selected(collection, &load),
                    get_reader,
                    !ci_collection,
                )?;
                render(
                    route,
                    view,
                    || crate::ci_transition::planning(&old, &current),
                    |view, validate| {
                        crate::project_views::project(&request, &old, &current, view, validate)
                    },
                    || json!({"replayed":true}),
                    |view| crate::workflow_views::project(&request, &old, &current, view),
                    |view| {
                        let inputs = crate::inputs::validate(&request, &old, &current)?;
                        let out = with_environments(&old, &current, &inputs)?;
                        Ok(super::write_optional(out, view, |mut out, view| {
                            out["registration_view"] = view;
                            out
                        }))
                    },
                )
            };
            let projected = project();
            let mut reply = publish(
                ci_collection,
                needed.into_inner(),
                projected,
                |outcome| json!({"outcome":outcome}),
                |value| value.unwrap_or_else(|error| json!({"error":error})),
            );
            reply["request_id"] = json!(request.request_id);
            reply["commits"] = json!([request.base.commit, request.candidate.commit]);
            let facts = request_facts(
                installed.into_inner(),
                crate::historical_git::InstalledGit::finish,
            )?;
            Ok(super::write_optional(reply, facts, |mut reply, facts| {
                reply["git_facts"] = facts;
                reply
            }))
        },
    )
}
