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

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "operation", rename_all = "kebab-case", deny_unknown_fields))]
enum Query<V,D,T> {
    Snapshot { entry:String, documents:D, tree:Option<T> },
    CustodyConfig { config:V },
    CustodyFilemap { filemap:V },
    NonartifactPaths { config:V, paths:Vec<String> },
}

fn dispatch<V,D,T,R,S,C,M,P>(request:Query<V,D,T>,snapshot:S,config:C,filemap:M,paths:P)
    -> (out:R)
    where S:FnOnce(String,D,Option<T>)->R, C:FnOnce(V)->R, M:FnOnce(V)->R,
        P:FnOnce(V,Vec<String>)->R,
    requires forall|e:String,d:D,t:Option<T>| #[trigger] snapshot.requires((e,d,t)),
        forall|v:V| #[trigger] config.requires((v,)),
        forall|v:V| #[trigger] filemap.requires((v,)),
        forall|v:V,p:Vec<String>| #[trigger] paths.requires((v,p)),
    ensures match request {
        Query::Snapshot{entry,documents,tree} => snapshot.ensures((entry,documents,tree),out),
        Query::CustodyConfig{config:v} => config.ensures((v,),out),
        Query::CustodyFilemap{filemap:v} => filemap.ensures((v,),out),
        Query::NonartifactPaths{config:v,paths:p} => paths.ensures((v,p),out),
    },
{
    match request {
        Query::Snapshot{entry,documents,tree} => snapshot(entry,documents,tree),
        Query::CustodyConfig{config:v} => config(v),
        Query::CustodyFilemap{filemap:v} => filemap(v),
        Query::NonartifactPaths{config:v,paths:p} => paths(v,p),
    }
}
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
// verus-boundary 61598bf49b10186c0d850f2123b87e8c49e6e342d7dfa5893fc3cfe93e2da130 Decode native worktree JSON and provide document, tree and custody adapters to dispatch, snapshot_source and ordered_rows.
pub fn query(mut input: impl std::io::Read) -> Result<Value, String> {
    let mut bytes = Vec::new();
    input.read_to_end(&mut bytes).map_err(|e| e.to_string())?;
    let request: Query<Value, BTreeMap<String, Value>, BTreeMap<String, TreeMode>> =
        crate::wire::decode(&bytes)?;
    dispatch(
        request,
        |entry, documents, tree| {
            let admitted = snapshot_source(
                tree,
                |tree| {
                    super::transition::ordered_rows(
                        &tree.keys().collect::<Vec<_>>(),
                        (),
                        |&path, ()| schema::literal_path(path).map_err(|e| format!("tree: {e}")),
                    )?;
                    Registrations::load_selected(&documents, &entry, None, || Ok(tree))
                },
                || Registrations::load(&documents, &entry),
            )?;
            Ok(
                json!({"effective_config":admitted.effective_config_path(),"filemap":admitted.filemap()}),
            )
        },
        |config| Ok(json!({"filemap_path":custody_filemap_path(&config)?})),
        |filemap| {
            validate_custody_filemap(&filemap)?;
            Ok(json!({"valid":true}))
        },
        |config, paths| {
            let directories = facts::artifact_directories(&config)?;
            Ok(json!({"paths":super::outside_artifacts(&directories,&paths)}))
        },
    )
}
