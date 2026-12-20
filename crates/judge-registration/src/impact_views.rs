//! Registration facts used by FILEMAP for a pair of fixed endpoints.
#![allow(unexpected_cfgs)]
pub use super::snapshot_queries::{EndpointDocuments, interpret_pair};

use vstd::prelude::*;

verus! {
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
#[serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields)]
enum Operation {
    Endpoints {
        config: String,
        base: String,
        candidate: String,
        #[serde(default)]
        scheduling: bool,
    },
    #[serde(skip)]
    Projects {
        request: crate::wire::Request,
        validate_inputs: bool,
    },
    #[serde(skip)]
    Workflow {
        request: crate::wire::Request,
        #[serde(default)]
        replay: bool,
    },
    Request {
        request: crate::wire::Request,
    },
    CiCollection {
        request: crate::wire::Request,
        migration: Option<MigrationInputs>,
    },
    Collection {
        request: crate::wire::Request,
        migration: Option<MigrationInputs>,
    },
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    operation: Operation,
    originals: (Documents, Documents),
}

#[cfg(not(verus_keep_ghost))]
impl EndpointDocuments for Documents {
    type Snapshot = facts::RegistrySnapshot;
    type Error = String;

    fn interpret(self, config: &str) -> Result<Self::Snapshot, Self::Error> {
        snapshot(config, self)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn snapshot(
    config: &str,
    documents: Documents,
) -> Result<facts::RegistrySnapshot, String> {
    selected_snapshot(config, documents, None)
}

#[cfg(not(verus_keep_ghost))]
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
fn endpoint(registry: &Registrations) -> Result<Value, String> {
    let nodes = registry.node_data();
    let mut aliases = BTreeMap::<String, BTreeSet<String>>::new();
    for (test, bindings) in crate::execution::test_bindings(registry.projects())? {
        for binding in bindings {
            aliases
                .entry(binding.owner)
                .or_default()
                .insert(test.clone());
        }
    }
    let conflicts = registry
        .filemap()
        .get("execution_scheduling")
        .map(|value| serde_json::from_value::<Scheduling>(value.clone()))
        .transpose()
        .map_err(|error| error.to_string())?
        .map(|policy| {
            policy
                .claims
                .keys()
                .map(|operation| {
                    let related: Vec<_> = policy
                        .claims
                        .keys()
                        .filter(|other| *other == operation || policy.conflicts(operation, other))
                        .cloned()
                        .collect();
                    (operation.clone(), related)
                })
                .collect::<BTreeMap<_, _>>()
        })
        .unwrap_or_default();
    let mut endpoint = json!({
        "config":registry.config(), "effective_config_path":registry.effective_config_path(),
        "filemap":registry.filemap(), "projects":registry.projects(), "judges":registry.judges(),
        "workflow":registry.workflow(), "original_schemas":registry.original_schemas(),
        "nodes":nodes, "active_test_aliases":aliases, "claim_conflicts":conflicts,
    });
    if !registry.file_origins.is_empty() {
        endpoint["file_origins"] = json!(registry.file_origins);
    }
    Ok(endpoint)
}

#[cfg(not(verus_keep_ghost))]
fn pair(old: &Registrations, current: &Registrations) -> Result<Value, String> {
    let repaired: BTreeSet<_> = old
        .node_data()
        .into_iter()
        .filter(|(_, view)| view.definitions.len() > 1)
        .filter_map(|(id, view)| {
            let definitions: Vec<_> = view.definitions.into_iter().map(|d| d.identity).collect();
            ambiguity_repaired(current, &id, &definitions).then_some(id)
        })
        .collect();
    Ok(json!({"base":endpoint(old)?, "candidate":endpoint(current)?, "repaired":repaired}))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn with_environments(
    old: &Registrations,
    current: &Registrations,
    inputs: &Value,
) -> Result<Value, String> {
    let mut out = pair(old, current)?;
    match crate::inputs::effective_environments(inputs, old, current) {
        Ok(env) => out["environments"] = json!(env),
        Err(error) => out["environment_error"] = json!(error),
    }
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
pub fn query(root: &Path, input: impl Read) -> Result<Value, String> {
    let query = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    project(root, query)
}

#[cfg(not(verus_keep_ghost))]
pub fn write_reply(out: impl std::io::Write, reply: &Value, gzip: bool) -> Result<(), String> {
    if gzip {
        let mut member = flate2::write::GzEncoder::new(out, flate2::Compression::fast());
        serde_json::to_writer(&mut member, reply).map_err(|e| e.to_string())?;
        member.finish().map_err(|e| e.to_string())?;
        Ok(())
    } else {
        serde_json::to_writer(out, reply).map_err(|e| e.to_string())
    }
}

#[cfg(not(verus_keep_ghost))]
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
fn project(root: &Path, query: Query) -> Result<Value, String> {
    let Query {
        operation,
        originals,
    } = query;
    let project_inputs = match &operation {
        Operation::Projects {
            validate_inputs, ..
        } => Some(*validate_inputs),
        _ => None,
    };
    let ci_collection = matches!(operation, Operation::CiCollection { .. });
    let workflow = matches!(operation, Operation::Workflow { .. });
    let replay = matches!(operation, Operation::Workflow { replay: true, .. });
    let (request, migration, collection) = match operation {
        Operation::Endpoints {
            config,
            base,
            candidate,
            scheduling,
        } => {
            facts::full_oid(&base)?;
            facts::full_oid(&candidate)?;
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
            let result: Result<_, String> = (|| {
                if scheduling {
                    get_reader()?
                        .query::<()>(json!({"op":"verify-config","candidate":candidate}))?;
                    let (old, current, _) = crate::transition::interpret_ci_documents(
                        get_reader, root, &base, &candidate, &config, before, after, None,
                    )?;
                    Ok((old, current))
                } else {
                    let old = Registrations::load_selected(&before, &config, None, || {
                        get_reader()?.tree_modes("base")
                    })?;
                    let current = Registrations::load_selected(&after, &config, None, || {
                        get_reader()?.tree_modes("candidate")
                    })?;
                    old.validate_reservation_delta(&current, || {
                        get_reader()?.query(json!({"op":"delta"}))
                    })?;
                    Ok((old, current))
                }
            })();
            let facts = installed
                .into_inner()
                .transpose()?
                .map(crate::historical_git::InstalledGit::finish)
                .transpose();
            let (old, current) = result?;
            let facts = facts?;
            let mut reply = pair(&old, &current)?;
            reply["commits"] = json!([base, candidate]);
            if let Some(facts) = facts {
                reply["git_facts"] = facts;
            }
            return Ok(reply);
        }
        Operation::Projects { request, .. }
        | Operation::Workflow { request, .. }
        | Operation::Request { request } => (request, None, false),
        Operation::CiCollection { request, migration }
        | Operation::Collection { request, migration } => (request, migration, true),
    };
    request.validate()?;
    if !scope_matches(
        root == request.candidate.root,
        collection,
        matches!(request.scope, Some(crate::wire::Scope::Collect { .. })),
    ) {
        return Err("impact query requires its request checkout and matching scope".into());
    }
    let installed = std::cell::OnceCell::new();
    let get_reader = || {
        installed
            .get_or_init(|| crate::historical_git::InstalledGit::open(&request))
            .as_ref()
            .map_err(Clone::clone)
    };
    let needed = std::cell::RefCell::new(None);
    let load = |units: &[String]| {
        if ci_collection && migration.is_none() {
            needed.replace(Some(units.to_vec()));
        }
        migration
            .as_ref()
            .filter(|original| migration_units_match(&original.units, units))
            .map(|original| original.originals.clone())
            .ok_or_else(|| "missing original migration inputs for the selected units".to_owned())
    };
    let project = || {
        let (before, after) = interpret_pair(originals, &request.config_path)?;
        let (old, current, view) = crate::transition::views_from_snapshots(
            &request,
            before,
            after,
            if collection { Some(&load) } else { None },
            get_reader,
            !ci_collection,
        )?;
        if ci_collection {
            return Ok(crate::ci_transition::planning(&old, &current));
        }
        if let Some(validate_inputs) = project_inputs {
            return Ok(crate::project_views::project(
                &request,
                &old,
                &current,
                view,
                validate_inputs,
            ));
        }
        if workflow {
            return Ok(if replay {
                json!({"replayed":true})
            } else {
                crate::workflow_views::project(&request, &old, &current, view)
            });
        }
        let inputs = crate::inputs::validate(&request, &old, &current)?;
        let mut out = with_environments(&old, &current, &inputs)?;
        if !collection {
            out["registration_view"] = view;
        }
        Ok::<_, String>(out)
    };
    let projected = project();
    let mut reply = if ci_collection {
        json!({"outcome":collection_outcome(needed.into_inner(), projected)})
    } else {
        match projected {
            Ok(value) => value,
            Err(error) => json!({"error":error}),
        }
    };
    reply["request_id"] = json!(request.request_id);
    reply["commits"] = json!([request.base.commit, request.candidate.commit]);
    if let Some(Ok(installed)) = installed.into_inner() {
        reply["git_facts"] = installed.finish()?;
    }
    Ok(reply)
}
