//! Resolve only the test retirements requested by a planner.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Retained collection reads are scoped to the candidate's checkout and collection request.
pub(crate) fn read_collection<T, F>(
    same_checkout: bool, collection_scope: bool, read: F,
) -> (out: Result<T, String>)
    where F: FnOnce() -> Result<T, String>,
    requires (same_checkout && collection_scope) ==> read.requires(()),
    ensures if same_checkout && collection_scope { read.ensures((), out) } else {
        out matches Err(error) && error@ == "route collection requires this checkout and a collection scope"@
    },
{
    if !same_checkout || !collection_scope {
        return Err("route collection requires this checkout and a collection scope".to_string());
    }
    read()
}

/// An original belongs to the exact requested unit list, including its order.
pub(crate) fn same_units(recorded: &[String], selected: &[String]) -> (same: bool)
    ensures same == (recorded@.len() == selected@.len()
        && forall|i: int| 0 <= i < selected@.len() ==> recorded@[i]@ == selected@[i]@),
{
    if recorded.len() != selected.len() { return false; }
    for i in 0..selected.len()
        invariant
            recorded.len() == selected.len(),
            forall|j: int| 0 <= j < i ==> recorded@[j]@ == selected@[j]@,
    {
        if recorded[i].as_str() != selected[i].as_str() { return false; }
    }
    true
}

pub(crate) fn migration_original<'a, T>(
    report: Option<(&[String], &'a T)>, selected: &[String],
) -> (out: Result<&'a T, &'static str>)
    ensures
        out.is_ok() == (report matches Some((units, _))
            && units@.len() == selected@.len()
            && forall|i: int| 0 <= i < selected@.len() ==> units@[i]@ == selected@[i]@),
        out matches Ok(value) ==> report matches Some((_, original)) && value == original,
        out matches Err(e) ==> e@ == "missing original migration inputs for the selected units"@,
{
    if let Some((units, original)) = report {
        if same_units(units, selected) { return Ok(original); }
    }
    Err("missing original migration inputs for the selected units")
}
}

#[cfg(not(verus_keep_ghost))]
use crate::collection;
#[cfg(not(verus_keep_ghost))]
use crate::wire::Request;
#[cfg(not(verus_keep_ghost))]
use crate::{downstream_validator, validate_test_retirement};
#[cfg(not(verus_keep_ghost))]
use crate::{historical_git::InstalledGit, transition::installed_views};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, io::Read, path::Path};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Migration {
    units: Vec<String>,
    originals: collection::FullManifest,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "lowercase", deny_unknown_fields)]
enum Endpoints {
    Documents {
        config: String,
        base: BTreeMap<String, Value>,
        candidate: BTreeMap<String, Value>,
    },
    View {
        config: String,
        view: Value,
    },
    Collection {
        request: Request,
        migration: Option<Migration>,
    },
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    endpoints: Endpoints,
    judge: String,
    retired_tests: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 98999a65d2a7dba4225106321fdd2713c5e5d4aa6da7f60d754eec41938320b9 Decode the endpoints, pass the retained manifest and ordered units to migration_original, and serialize the decisions keyed by test.
pub fn query(root: &Path, input: impl Read) -> Result<Value, String> {
    let Query {
        endpoints,
        judge,
        retired_tests,
    } = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let (old, current, request_id) = match endpoints {
        Endpoints::Documents {
            config,
            base,
            candidate,
        } => {
            let (old, current) =
                crate::snapshot_queries::interpret_pair((base, candidate), &config)?;
            (old, current, None)
        }
        Endpoints::View { config, view } => {
            let (old, current) = crate::transition::load_checkout_view(root, &view, &config)?;
            (old, current, None)
        }
        Endpoints::Collection { request, migration } => read_collection(
            request.candidate.root == root,
            matches!(request.scope, Some(crate::wire::Scope::Collect { .. })),
            || {
                let reports = |units: &[String]| {
                    migration_original(
                        migration
                            .as_ref()
                            .map(|m| (m.units.as_slice(), &m.originals)),
                        units,
                    )
                    .cloned()
                    .map_err(str::to_owned)
                };
                let (old, current, _) = InstalledGit::with_request(&request, |reader| {
                    installed_views(&request, reader, Some(&reports))
                })
                .0?;
                Ok((old, current, Some(request.request_id)))
            },
        )?,
    };
    let mut decisions = BTreeMap::new();
    for test in retired_tests {
        decisions
            .entry(test.clone())
            .or_insert_with(|| validate_test_retirement(&old, &current, &test));
    }
    Ok(
        json!({"request_id":request_id, "downstream":downstream_validator(&current, &judge), "retirements":decisions}),
    )
}
