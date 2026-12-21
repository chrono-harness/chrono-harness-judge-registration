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

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "mode", rename_all = "lowercase", deny_unknown_fields))]
enum Endpoints<D, V, R, M> {
    Documents { config: String, base: D, candidate: D },
    View { config: String, view: V },
    Collection { request: R, migration: Option<M> },
}

fn read_endpoints<D, V, R, M, T, A, B, C>(
    endpoints: Endpoints<D, V, R, M>, documents: A, view: B, collection: C,
) -> (out: Result<(T, T, Option<String>), String>)
    where A: FnOnce(String, D, D) -> Result<(T, T), String>,
        B: FnOnce(String, V) -> Result<(T, T), String>,
        C: FnOnce(R, Option<M>) -> Result<(T, T, String), String>,
    requires match endpoints {
        Endpoints::Documents { config, base, candidate } => documents.requires((config, base, candidate)),
        Endpoints::View { config, view: v } => view.requires((config, v)),
        Endpoints::Collection { request, migration } => collection.requires((request, migration)),
    },
    ensures match endpoints {
        Endpoints::Documents { config, base, candidate } => match out {
            Err(e) => documents.ensures((config, base, candidate), Err(e)),
            Ok((a, b, id)) => id.is_none() && documents.ensures((config, base, candidate), Ok((a, b))),
        },
        Endpoints::View { config, view: v } => match out {
            Err(e) => view.ensures((config, v), Err(e)),
            Ok((a, b, id)) => id.is_none() && view.ensures((config, v), Ok((a, b))),
        },
        Endpoints::Collection { request, migration } => match out {
            Err(e) => collection.ensures((request, migration), Err(e)),
            Ok((a, b, Some(id))) => collection.ensures((request, migration), Ok((a, b, id))),
            _ => false,
        },
    },
{
    let (old, current) = match endpoints {
        Endpoints::Documents { config, base, candidate } => documents(config, base, candidate)?,
        Endpoints::View { config, view: v } => view(config, v)?,
        Endpoints::Collection { request, migration } => {
            let (a, b, id) = collection(request, migration)?;
            return Ok((a, b, Some(id)));
        },
    };
    Ok((old, current, None))
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    endpoints: Endpoints<BTreeMap<String, Value>, Value, Request, Migration>,
    judge: String,
    retired_tests: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary aca8d139b03584a6ae6321f20975cf5f385679d83471a6b441b77b409d94baa3 Decode the tagged request, supply document, view and retained collection readers to read_endpoints and serialize per-test decisions.
pub fn query(root: &Path, input: impl Read) -> Result<Value, String> {
    let Query {
        endpoints,
        judge,
        retired_tests,
    } = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let (old, current, request_id) = read_endpoints(
        endpoints,
        |config, base, candidate| {
            crate::snapshot_queries::interpret_pair((base, candidate), &config)
        },
        |config, view| crate::transition::load_checkout_view(root, &view, &config),
        |request, migration| {
            read_collection(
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
                    Ok((old, current, request.request_id))
                },
            )
        },
    )?;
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
