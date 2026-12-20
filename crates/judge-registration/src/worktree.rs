//! Registration decisions consumed by a worktree that holds fixed Git inputs.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A selected snapshot must use its supplied tree, including an empty one.
pub(crate) fn snapshot_source<T, R, F, G>(tree: Option<T>, selected: F, direct: G) -> (out: R)
    where F: FnOnce(T) -> R, G: FnOnce() -> R,
    requires
        forall|t: T| tree == Some(t) ==> #[trigger] selected.requires((t,)),
        tree.is_none() ==> direct.requires(()),
    ensures match tree {
        Some(t) => selected.ensures((t,), out),
        None => direct.ensures((), out),
    },
{
    match tree { Some(t) => selected(t), None => direct() }
}

/// A valid config supplies the worktree's FILEMAP path; config errors have precedence.
pub(crate) fn admitted_filemap<'a>(validated: Result<(), String>, path: Option<&'a str>)
    -> (answer: Result<&'a str, String>)
    ensures match validated {
        Err(error) => answer == Err::<&str, _>(error),
        Ok(()) => match path {
            Some(name) => answer == Ok::<_, String>(name),
            None => answer matches Err(e) && e@ == "missing filemap registry path"@,
        }
    },
{
    match validated {
        Err(error) => Err(error),
        Ok(()) => match path {
            Some(name) => Ok(name),
            None => Err("missing filemap registry path".to_string()),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{Registrations, facts, registrations::TreeMode, schema};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "operation", rename_all = "kebab-case", deny_unknown_fields)]
enum Query {
    Snapshot {
        entry: String,
        documents: BTreeMap<String, Value>,
        tree: Option<BTreeMap<String, TreeMode>>,
    },
    CustodyConfig {
        config: Value,
    },
    CustodyFilemap {
        filemap: Value,
    },
    NonartifactPaths {
        config: Value,
        paths: Vec<String>,
    },
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c3dccaa51f72d730270c99a049c1f22cc644487b20af8adcb969b92a906e887 Pass schema validation and the JSON filemap path into admitted_filemap.
pub(super) fn custody_filemap_path(config: &Value) -> Result<&str, String> {
    let validated = schema::config(config).map_err(|error| format!("config: {error}"));
    admitted_filemap(validated, config["registries"]["filemap"].as_str())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 031a1c1b761eaa53dff170c111604adca9f9917ad051f61dd0de8baee2c14833 Forward the custody document to the FILEMAP validator and prefix its error.
pub(super) fn validate_custody_filemap(filemap: &Value) -> Result<(), String> {
    schema::filemap(filemap).map_err(|e| format!("filemap: {e}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 47b189972bc9dd66149087d9593b30e507ef31a64c0eeb98dfe5e95c3856f9fb Decode the custody request and provide native JSON loaders and path validation to snapshot_source.
pub fn query(mut input: impl std::io::Read) -> Result<Value, String> {
    let mut bytes = Vec::new();
    input.read_to_end(&mut bytes).map_err(|e| e.to_string())?;
    match crate::wire::decode(&bytes)? {
        Query::Snapshot {
            entry,
            documents,
            tree,
        } => {
            let admitted = snapshot_source(
                tree,
                |tree| {
                    for path in tree.keys() {
                        schema::literal_path(path).map_err(|e| format!("tree: {e}"))?;
                    }
                    Registrations::load_selected(&documents, &entry, None, || Ok(tree))
                },
                || Registrations::load(&documents, &entry),
            )?;
            // The caller already holds the source config, projects and workflow.
            // Only FILEMAP is transformed by registration's configuration selection.
            Ok(
                json!({"effective_config":admitted.effective_config_path(),"filemap":admitted.filemap()}),
            )
        }
        Query::CustodyConfig { config } => {
            Ok(json!({"filemap_path":custody_filemap_path(&config)?}))
        }
        Query::CustodyFilemap { filemap } => {
            validate_custody_filemap(&filemap)?;
            Ok(json!({"valid":true}))
        }
        Query::NonartifactPaths { config, paths } => {
            let directories = facts::artifact_directories(&config)?;
            Ok(json!({"paths":super::outside_artifacts(&directories,&paths)}))
        }
    }
}
