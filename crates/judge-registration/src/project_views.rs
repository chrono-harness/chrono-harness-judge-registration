//! Registration declarations and retained inputs used by the project executor.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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
            (!owners.is_empty()).then_some((name, owners))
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
        "effective_inputs": validate_inputs.then(|| inputs::validate(request, old, current)),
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
pub fn views(input: impl Read) -> Result<Value, String> {
    let data: Views = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let root = data.request.candidate.root.clone();
    crate::impact_views::projects(&root, data.request, data.originals, data.validate_inputs)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields)]
enum Evidence {
    Live,
    Retained {
        artifacts: Value,
        transport: Option<ArtifactTransport>,
    },
    Unit {
        supplied_view: Value,
        effective_inputs: Value,
        #[serde(default)]
        include_impact: bool,
    },
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    request: Request,
    view: Value,
    evidence: Evidence,
}

#[cfg(not(verus_keep_ghost))]
pub fn evidence(root: &Path, input: impl Read) -> Result<Value, String> {
    let Query {
        request,
        view,
        evidence,
    } = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    request.validate()?;
    if !crate::facts::input_view_matches(&view, &request) {
        return Err("project input registration view binding mismatch".into());
    }
    let (old, current) = transition::load_checkout_view(root, &view, &request.config_path)?;
    let effective = match evidence {
        Evidence::Live => inputs::validate(&request, &old, &current)?,
        Evidence::Retained {
            artifacts,
            transport,
        } => inputs::validate_retained_at(
            &request,
            &old,
            &current,
            &artifacts,
            root,
            transport.as_ref(),
        )?,
        Evidence::Unit {
            supplied_view,
            effective_inputs,
            include_impact,
        } => {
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
            if include_impact {
                return unit_impact_reply(
                    &request,
                    &unit_old,
                    &unit_current,
                    supplied_view,
                    projected,
                );
            }
            projected
        }
    };
    Ok(json!({"request_id":request.request_id,"effective_inputs":effective}))
}

/// Bind the same-platform unit's reconstructed Filemap declarations to its original request.
#[cfg(not(verus_keep_ghost))]
pub fn unit_impact_reply(
    req: &Request,
    old: &Registrations,
    current: &Registrations,
    view: Value,
    effective: Value,
) -> Result<Value, String> {
    if !matches!(req.scope, Some(crate::wire::Scope::Unit { .. })) {
        return Err("E_COLLECTION_INPUT: same-platform impact requires a unit scope".into());
    }
    for (side, commit) in [
        ("base", &req.base.commit),
        ("candidate", &req.candidate.commit),
    ] {
        if effective["endpoints"][side]["commit"].as_str() != Some(commit.as_str()) {
            return Err(format!(
                "E_COLLECTION_INPUT: {side} unit inputs belong to a different commit"
            ));
        }
    }
    let mut impact = crate::impact_views::with_environments(old, current, &effective)?;
    if let Some(error) = impact["environment_error"].as_str() {
        return Err(error.to_owned());
    }
    if !impact["environments"].is_array()
        || impact["environments"][1] != req.observations["environment"]["effective"]
    {
        return Err(
            "E_COLLECTION_INPUT: unit inputs differ from original entry environment".into(),
        );
    }
    let commits = json!([req.base.commit, req.candidate.commit]);
    impact["registration_view"] = view;
    impact["request_id"] = json!(req.request_id);
    impact["commits"] = commits.clone();
    Ok(
        json!({"request_id":req.request_id,"commits":commits,"effective_inputs":effective,"impact_views":impact}),
    )
}

#[cfg(not(verus_keep_ghost))]
pub fn check_projects(input: impl Read) -> Result<Value, String> {
    let registry: Value = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    crate::validate_projects(&registry)?;
    Ok(Value::Null)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
enum NativeProjection {
    Projects,
    Impact,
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
pub fn native_unit(root: &Path, input: impl Read) -> Result<Value, String> {
    let unit: NativeUnit = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let req = &unit.request;
    req.validate()?;
    let git = &req.observations["git_facts"];
    if !source_unit_matches(
        matches!(req.scope, Some(crate::wire::Scope::Unit { .. })),
        unit.source_selection.is_object() && git["selection"] == unit.source_selection,
        unit.source_binding.is_object() && git["binding"] == unit.source_binding,
        crate::facts::input_view_matches(&unit.supplied_view, req),
    ) {
        return Err(
            "E_COLLECTION_INPUT: native registration source differs from original unit request"
                .into(),
        );
    }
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
        if !crate::endpoint_bindings_match(
            &req.observations["registry_bindings"],
            &base,
            &candidate,
        ) {
            return Err(
                "E_COLLECTION_INPUT: native registry endpoint selection binding mismatch".into(),
            );
        }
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
    if effective != unit.effective_inputs {
        return Err(
            "E_COLLECTION_INPUT: retained native unit inputs differ from its original".into(),
        );
    }
    let mut impact = crate::impact_views::with_environments(&old, &current, &effective)?;
    impact["registration_view"] = unit.supplied_view.clone();
    impact["request_id"] = json!(req.request_id);
    impact["commits"] = json!([req.base.commit, req.candidate.commit]);
    let mut reply = json!({"request_id":req.request_id,"commits":[req.base.commit,req.candidate.commit],"effective_inputs":effective});
    match unit.projection {
        NativeProjection::Impact => reply["view"] = impact,
        NativeProjection::Projects => {
            let mut projects = project(req, &old, &current, unit.supplied_view, false);
            projects["effective_inputs"] = json!({"Ok":effective});
            projects["request_id"] = reply["request_id"].clone();
            projects["commits"] = reply["commits"].clone();
            reply["view"] = projects;
            reply["impact_views"] = impact;
        }
    }
    Ok(reply)
}
