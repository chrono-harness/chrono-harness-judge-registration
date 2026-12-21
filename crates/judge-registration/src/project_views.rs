//! Registration declarations and retained inputs used by the project executor.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields))]
enum Evidence<V, T> {
    Live,
    Retained { artifacts: V, transport: Option<T> },
    Unit {
        supplied_view: V,
        effective_inputs: V,
        #[cfg_attr(not(verus_keep_ghost), serde(default))]
        include_impact: bool,
    },
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
enum NativeProjection { Projects, Impact }

fn validate_evidence<V, T, L, R, U>(
    evidence: Evidence<V, T>, live: L, retained: R, unit: U,
) -> (out: Result<V, String>)
    where L: FnOnce() -> Result<V, String>,
        R: FnOnce(V, Option<T>) -> Result<V, String>,
        U: FnOnce(V, V, bool) -> Result<V, String>,
    requires live.requires(()),
        forall|v: V, t: Option<T>| #[trigger] retained.requires((v, t)),
        forall|a: V, b: V, flag: bool| #[trigger] unit.requires((a, b, flag)),
    ensures match evidence {
        Evidence::Live => live.ensures((), out),
        Evidence::Retained { artifacts, transport } => retained.ensures((artifacts, transport), out),
        Evidence::Unit { supplied_view, effective_inputs, include_impact } =>
            unit.ensures((supplied_view, effective_inputs, include_impact), out),
    },
{
    match evidence {
        Evidence::Live => live(),
        Evidence::Retained { artifacts, transport } => retained(artifacts, transport),
        Evidence::Unit { supplied_view, effective_inputs, include_impact } =>
            unit(supplied_view, effective_inputs, include_impact),
    }
}

fn unit_reply<V, I: FnOnce(V) -> Result<V, String>, P: FnOnce(V) -> V>(
    include: bool, effective: V, impact: I, plain: P,
) -> (out: Result<V, String>)
    requires impact.requires((effective,)), plain.requires((effective,)),
    ensures if include { impact.ensures((effective,), out) }
        else { out.is_ok() && plain.ensures((effective,), out->Ok_0) },
{
    if include { impact(effective) } else { Ok(plain(effective)) }
}

fn unit_range(unit: bool, base: Option<&str>, old: &str, candidate: Option<&str>, new: &str)
    -> (out: Result<(), &'static str>)
    ensures out == if !unit { Err("E_COLLECTION_INPUT: same-platform impact requires a unit scope") }
        else if !(base matches Some(b) && b@ == old@) {
            Err("E_COLLECTION_INPUT: base unit inputs belong to a different commit")
        } else if !(candidate matches Some(c) && c@ == new@) {
            Err("E_COLLECTION_INPUT: candidate unit inputs belong to a different commit")
        } else { Ok(()) },
{
    if !unit { return Err("E_COLLECTION_INPUT: same-platform impact requires a unit scope"); }
    if base != Some(old) { return Err("E_COLLECTION_INPUT: base unit inputs belong to a different commit"); }
    if candidate != Some(new) { return Err("E_COLLECTION_INPUT: candidate unit inputs belong to a different commit"); }
    Ok(())
}

fn unit_environment(error: Option<&str>, array: bool, matches_entry: bool) -> (out: Result<(), &str>)
    ensures out == match error {
        Some(message) => Err(message),
        None if array && matches_entry => Ok(()),
        None => Err("E_COLLECTION_INPUT: unit inputs differ from original entry environment"),
    },
{
    if let Some(message) = error { return Err(message); }
    if !array || !matches_entry {
        return Err("E_COLLECTION_INPUT: unit inputs differ from original entry environment");
    }
    Ok(())
}

fn native_reply<V, I, P>(projection: NativeProjection, impact: V, only: I, both: P) -> (out: V)
    where I: FnOnce(V) -> V, P: FnOnce(V) -> V,
    requires only.requires((impact,)), both.requires((impact,)),
    ensures match projection {
        NativeProjection::Impact => only.ensures((impact,), out),
        NativeProjection::Projects => both.ensures((impact,), out),
    },
{
    match projection {
        NativeProjection::Impact => only(impact),
        NativeProjection::Projects => both(impact),
    }
}

fn require_binding(valid: bool, error: &'static str) -> (out: Result<(), &'static str>)
    ensures out == if valid { Ok(()) } else { Err(error) },
{
    if !valid { return Err(error); }
    Ok(())
}

fn optional<T, F: FnOnce() -> T>(enabled: bool, make: F) -> (out: Option<T>)
    requires make.requires(()),
    ensures if enabled { out.is_some() && make.ensures((), out->Some_0) } else { out.is_none() },
{
    if enabled { Some(make()) } else { None }
}

/// A retained report belongs to a native unit only when its source and original view agree.
pub fn source_unit_matches(unit: bool, selector_matches: bool, git_matches: bool, view_matches: bool) -> (accepted: bool)
    ensures accepted == (unit && selector_matches && git_matches && view_matches),
{
    unit && selector_matches && git_matches && view_matches
}

/// Only project and script definitions can own nodes in the project executor's view.
pub(crate) fn project_owner(identity: &[u8]) -> (selected: bool)
    ensures selected == (super::verified_path_components::byte_prefix(identity@, seq![b'p', b'r', b'o', b'j', b'e', b'c', b't', b':'])
        || super::verified_path_components::byte_prefix(identity@, seq![b's', b'c', b'r', b'i', b'p', b't', b':'])),
{
    let project = [b'p', b'r', b'o', b'j', b'e', b'c', b't', b':'];
    let script = [b's', b'c', b'r', b'i', b'p', b't', b':'];
    broadcast use vstd::array::group_array_axioms;
    assert(project@ =~= seq![b'p', b'r', b'o', b'j', b'e', b'c', b't', b':']);
    assert(script@ =~= seq![b's', b'c', b'r', b'i', b'p', b't', b':']);
    super::verified_path_components::has_byte_prefix(identity, &project)
        || super::verified_path_components::has_byte_prefix(identity, &script)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::collection::ArtifactTransport;
#[cfg(not(verus_keep_ghost))]
use crate::wire::Request;
#[cfg(not(verus_keep_ghost))]
use crate::{Registrations, execution, historical_git::InstalledGit, inputs, transition};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, io::Read, path::Path};

#[cfg(not(verus_keep_ghost))]
// verus-boundary dfbefcc906fc3964111bcae26d1e9bfab049a6ff7bdcc0a01042e6a4ee2b788f Filter native definitions through project_owner and optional and encode the project view and requested validation.
pub(crate) fn project(
    request: &Request,
    old: &Registrations,
    current: &Registrations,
    view: Value,
    validate_inputs: bool,
) -> Value {
    let definitions: BTreeMap<_, _> = current
        .node_data()
        .into_iter()
        .filter_map(|(name, row)| {
            let owners: Vec<_> = row
                .definitions
                .into_iter()
                .map(|d| d.identity)
                .filter(|id| project_owner(id.as_bytes()))
                .collect();
            optional(!owners.is_empty(), || (name, owners))
        })
        .collect();
    json!({
        "config_path": current.effective_config_path(),
        "filemap": current.filemap(),
        "projects": current.projects(),
        "definitions": definitions,
        "bindings": current.test_bindings(),
        "retirements": transition::retirement_requests(current),
        "downstream": transition::downstream_validator(current, &request.judge_id),
        "scheduling": execution::scheduling(current.filemap(), current.projects(), &current.config()["artifacts"]),
        "effective_inputs": optional(validate_inputs, || inputs::validate(request, old, current)),
        "view": view,
    })
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Views {
    request: Request,
    originals: [BTreeMap<String, String>; 2],
    validate_inputs: bool,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 14f0849c084b14f1d91323111c89cfe83392a7a8923280ebe0fe58e3302eeb3f Decode the request and bind the projects operation to its candidate checkout.
pub fn views(input: impl Read) -> Result<Value, String> {
    let data: Views = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let root = data.request.candidate.root.clone();
    crate::impact_views::projects(&root, data.request, data.originals, data.validate_inputs)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    request: Request,
    view: Value,
    evidence: Evidence<Value, ArtifactTransport>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e748e690a349d5aeb74d246944fca00fe036f4393916a2058ca0e1aa8cfedd58 Supply native checkout, snapshot and input readers to require_binding, validate_evidence, complete_read and unit_reply.
pub fn evidence(root: &Path, input: impl Read) -> Result<Value, String> {
    let Query {
        request,
        view,
        evidence,
    } = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    request.validate()?;
    require_binding(
        crate::facts::input_view_matches(&view, &request),
        "project input registration view binding mismatch",
    )?;
    let (old, current) = transition::load_checkout_view(root, &view, &request.config_path)?;
    let plain =
        |effective: Value| json!({"request_id":request.request_id,"effective_inputs":effective});
    validate_evidence(
        evidence,
        || inputs::validate(&request, &old, &current).map(plain),
        |artifacts, transport| {
            inputs::validate_retained_at(
                &request,
                &old,
                &current,
                &artifacts,
                root,
                transport.as_ref(),
            )
            .map(plain)
        },
        |supplied_view, effective_inputs, include_impact| {
            let reader = InstalledGit::configured(
                root,
                &request.base.commit,
                &request.candidate.commit,
                &request.config_path,
            )?;
            let base = reader.snapshot("base")?;
            let candidate = reader.snapshot("candidate")?;
            let result = transition::validate_retained_snapshots(
                &request,
                &reader,
                root,
                &supplied_view,
                base,
                candidate,
                false,
            );
            let closed = reader.finish();
            let (unit_old, unit_current) =
                super::historical_git::complete_read(result, closed, |_| None::<()>).0?;
            let projected = inputs::project_effective(
                &effective_inputs,
                &old,
                &current,
                request.scope.as_ref(),
            )?;
            unit_reply(
                include_impact,
                projected,
                |effective| {
                    unit_impact_reply(&request, &unit_old, &unit_current, supplied_view, effective)
                },
                plain,
            )
        },
    )
}

/// Bind the same-platform unit's reconstructed Filemap declarations to its original request.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6f0ff658a0535b62ce20501b34b01c7b506341cfaf30eab871c22d2d322928b3 Supply JSON commit and environment fields to unit_range and unit_environment before serializing the impact.
pub fn unit_impact_reply(
    req: &Request,
    old: &Registrations,
    current: &Registrations,
    view: Value,
    effective: Value,
) -> Result<Value, String> {
    unit_range(
        matches!(req.scope, Some(crate::wire::Scope::Unit { .. })),
        effective["endpoints"]["base"]["commit"].as_str(),
        &req.base.commit,
        effective["endpoints"]["candidate"]["commit"].as_str(),
        &req.candidate.commit,
    )?;
    let mut impact = crate::impact_views::with_environments(old, current, &effective)?;
    unit_environment(
        impact["environment_error"].as_str(),
        impact["environments"].is_array(),
        impact["environments"][1] == req.observations["environment"]["effective"],
    )?;
    let commits = json!([req.base.commit, req.candidate.commit]);
    impact["registration_view"] = view;
    impact["request_id"] = json!(req.request_id);
    impact["commits"] = commits.clone();
    Ok(
        json!({"request_id":req.request_id,"commits":commits,"effective_inputs":effective,"impact_views":impact}),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6ac70045f72434a6568a4c9a1846802cfcb11454845ca3cc2987b6076ec6606c Parse the supplied registry with serde and delegate validation to the canonical project validator.
pub fn check_projects(input: impl Read) -> Result<Value, String> {
    let registry: Value = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    crate::validate_projects(&registry)?;
    Ok(Value::Null)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NativeUnit {
    projection: NativeProjection,
    request: Request,
    supplied_view: Value,
    effective_inputs: Value,
    source_selection: Value,
    source_binding: Value,
    artifacts: Value,
    transport: Option<ArtifactTransport>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 37fd5e680babe7fec9727b558d688ff34d07b8372c11415e1ae557a2e25248d1 Supply original request bindings, Git snapshots and retained JSON to source_unit_matches, require_binding, complete_read and native_reply.
pub fn native_unit(root: &Path, input: impl Read) -> Result<Value, String> {
    let unit: NativeUnit = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let req = &unit.request;
    req.validate()?;
    let git = &req.observations["git_facts"];
    require_binding(
        source_unit_matches(
            matches!(req.scope, Some(crate::wire::Scope::Unit { .. })),
            unit.source_selection.is_object() && git["selection"] == unit.source_selection,
            unit.source_binding.is_object() && git["binding"] == unit.source_binding,
            crate::facts::input_view_matches(&unit.supplied_view, req),
        ),
        "E_COLLECTION_INPUT: native registration source differs from original unit request",
    )?;
    let reader = InstalledGit::configured(
        root,
        &req.base.commit,
        &req.candidate.commit,
        &req.config_path,
    )?;
    let snapshots = || {
        let base = reader.unit_snapshot("base", &unit.source_selection, &unit.source_binding)?;
        let candidate =
            reader.unit_snapshot("candidate", &unit.source_selection, &unit.source_binding)?;
        require_binding(
            crate::endpoint_bindings_match(
                &req.observations["registry_bindings"],
                &base,
                &candidate,
            ),
            "E_COLLECTION_INPUT: native registry endpoint selection binding mismatch",
        )?;
        transition::validate_retained_snapshots(
            req,
            &reader,
            root,
            &unit.supplied_view,
            base,
            candidate,
            true,
        )
    };
    let checked = snapshots();
    let (old, current) =
        super::historical_git::complete_read(checked, reader.finish(), |_| None::<()>).0?;
    let effective = inputs::validate_retained_at(
        req,
        &old,
        &current,
        &unit.artifacts,
        root,
        unit.transport.as_ref(),
    )?;
    require_binding(
        effective == unit.effective_inputs,
        "E_COLLECTION_INPUT: retained native unit inputs differ from its original",
    )?;
    let mut impact = crate::impact_views::with_environments(&old, &current, &effective)?;
    impact["registration_view"] = unit.supplied_view.clone();
    impact["request_id"] = json!(req.request_id);
    impact["commits"] = json!([req.base.commit, req.candidate.commit]);
    let reply = || json!({"request_id":req.request_id,"commits":[req.base.commit,req.candidate.commit],"effective_inputs":effective});
    Ok(native_reply(
        unit.projection,
        impact,
        |impact| {
            let mut reply = reply();
            reply["view"] = impact;
            reply
        },
        |impact| {
            let mut reply = reply();
            let mut projects = project(req, &old, &current, unit.supplied_view, false);
            projects["effective_inputs"] = json!({"Ok":effective});
            projects["request_id"] = reply["request_id"].clone();
            projects["commits"] = reply["commits"].clone();
            reply["view"] = projects;
            reply["impact_views"] = impact;
            reply
        },
    ))
}
