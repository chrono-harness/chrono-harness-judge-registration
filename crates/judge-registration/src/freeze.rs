//! The previous FILEMAP fixes the protected targets for this entire transition.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn target_step(frozen: bool, thaw: bool, same: bool) -> (out: Result<Option<bool>, ()>)
    ensures out == if frozen { Ok(Some(true)) }
        else if !thaw { Ok(Some(false)) } else if same { Ok(None) } else { Err(()) },
{
    match transition(frozen, thaw, same) {
        Action::Compare => Ok(Some(true)),
        Action::Freeze => Ok(Some(false)),
        Action::Thawed => Ok(None),
        Action::Reject => Err(()),
    }
}

fn read_order<T>(candidate: T, base: T, compare: bool) -> (out: [Option<T>; 2])
    ensures out[0] == Some(candidate), out[1] == if compare { Some(base) } else { None },
{
    [Some(candidate), if compare { Some(base) } else { None }]
}

fn catalog_scope<'a>(requirement: Option<&'a str>, changed: bool, candidate: &'a str, base: &'a str)
    -> (out: Option<(&'a str, [Option<&'a str>; 2])>)
    ensures match requirement {
        None => out.is_none(),
        Some(id) => out matches Some((key, commits)) && key == id && commits[0] == Some(candidate)
            && commits[1] == if changed { Some(base) } else { None },
    },
{
    let Some(id) = requirement else { return None; };
    Some((id, read_order(candidate, base, changed)))
}

fn compare_prior<F: FnOnce() -> Result<(bool, bool, bool, bool), String>>(
    changed: bool, read: F,
) -> (out: Result<(), String>)
    requires read.requires(()),
    ensures if !changed { out == Ok(()) } else {
        (out.is_err() && read.ensures((), Err(out->Err_0))) ||
        exists|same: (bool, bool, bool, bool)| #[trigger] read.ensures((), Ok(same)) &&
            (if !same.0 { out matches Err(e) && e@ == "SPEC repository changed"@ }
            else if !same.1 { out matches Err(e) && e@ == "frozen behavior changed"@ }
            else if !same.2 { out matches Err(e) && e@ == "frozen acceptance changed"@ }
            else if !same.3 { out matches Err(e) && e@ == "frozen requires changed"@ }
            else { out == Ok(()) })
    },
{
    if !changed { return Ok(()); }
    let same = read()?;
    assert(read.ensures((), Ok(same)));
    match checked_requirement(same.0, same.1, same.2, same.3) {
        Ok(()) => Ok(()),
        Err(e) => Err(e.to_string()),
    }
}

fn catalog_schema(version_two: bool) -> (out: Result<(), &'static str>)
    ensures out == if version_two { Ok(()) } else { Err("expected a schema 2 SPEC catalog") },
{
    if version_two { Ok(()) } else { Err("expected a schema 2 SPEC catalog") }
}

fn unique_target<F: FnOnce() -> String>(duplicate: bool, error: F) -> (out: Result<(), String>)
    requires error.requires(()),
    ensures if duplicate { out.is_err() && error.ensures((), out->Err_0) } else { out == Ok(()) },
{
    if duplicate { return Err(error()); }
    Ok(())
}

fn check_declared<F: FnOnce() -> Result<(), String>>(declared: bool, check: F) -> (out: Result<(), String>)
    requires check.requires(()),
    ensures if declared { check.ensures((), out) } else { out == Ok(()) },
{
    if declared { check() } else { Ok(()) }
}

pub enum Action { Compare, Freeze, Thawed, Reject }

fn nonblank<'a>(original: &'a str, trimmed: &str) -> (out: Result<&'a str, &'static str>)
    ensures if trimmed@.len() == 0 { out matches Err(e) && e@ == "expected nonblank text"@ }
        else { out == Ok::<&str, &'static str>(original) },
{
    if trimmed.is_empty() { Err("expected nonblank text") } else { Ok(original) }
}

pub(crate) enum TargetError { Source, Unknown }

pub(crate) fn allowed_target(path: &str, source: &str, registered: bool)
    -> (out: Result<(), TargetError>)
    ensures if path@ == source@ { out matches Err(TargetError::Source) }
        else if !registered { out matches Err(TargetError::Unknown) } else { out.is_ok() },
{
    if path == source { Err(TargetError::Source) }
    else if !registered { Err(TargetError::Unknown) } else { Ok(()) }
}

pub(crate) fn unique_requirement<T>(first: Option<T>, repeated: bool)
    -> (out: Result<T, &'static str>)
    ensures match first {
        None => out matches Err(e) && e@ == "missing requirement"@,
        Some(row) => if repeated { out matches Err(e) && e@ == "duplicate requirement"@ }
            else { out == Ok::<T, &'static str>(row) },
    },
{
    match first {
        None => Err("missing requirement"),
        Some(row) => if repeated { Err("duplicate requirement") } else { Ok(row) },
    }
}

fn listed_required(field: &str, count: usize) -> (out: Result<(), &'static str>)
    ensures if field@ == "acceptance"@ && count == 0 {
        out matches Err(e) && e@ == "empty acceptance"@
    } else { out.is_ok() },
{
    if field == "acceptance" && count == 0 { Err("empty acceptance") } else { Ok(()) }
}

pub(crate) fn regular_file(kind: &str, mode: &str) -> (regular: bool)
    ensures regular == (kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@)),
{
    kind == "blob" && (mode == "100644" || mode == "100755")
}

pub(crate) fn removal_allowed(thawed: bool, retained: bool) -> (allowed: bool)
    ensures allowed == (thawed || retained),
{
    thawed || retained
}

pub(crate) fn checked_file(previous: Option<(&str, &str)>, mode: &str, oid: &str, selected: bool)
    -> (out: Result<bool, &'static str>)
    ensures match previous {
        None => out == Ok::<bool, &'static str>(false),
        Some((m, id)) => if m@ != mode@ {
            out matches Err(e) && e@ == "file mode changed"@
        } else if !selected && id@ != oid@ {
            out matches Err(e) && e@ == "file content changed"@
        } else { out == Ok::<bool, &'static str>(id@ != oid@) },
    },
{
    let Some((old_mode, old_oid)) = previous else { return Ok(false); };
    if old_mode != mode { return Err("file mode changed"); }
    let changed = old_oid != oid;
    if changed && !selected { Err("file content changed") } else { Ok(changed) }
}

pub(crate) fn checked_requirement(repository: bool, behavior: bool, acceptance: bool, requires_same: bool)
    -> (out: Result<(), &'static str>)
    ensures if !repository { out matches Err(e) && e@ == "SPEC repository changed"@ }
        else if !behavior { out matches Err(e) && e@ == "frozen behavior changed"@ }
        else if !acceptance { out matches Err(e) && e@ == "frozen acceptance changed"@ }
        else if !requires_same { out matches Err(e) && e@ == "frozen requires changed"@ }
        else { out.is_ok() },
{
    if !repository { return Err("SPEC repository changed"); }
    if !behavior { return Err("frozen behavior changed"); }
    if !acceptance { return Err("frozen acceptance changed"); }
    if !requires_same { return Err("frozen requires changed"); }
    Ok(())
}

/// Even a new thaw request must preserve a frozen baseline.
pub fn transition(frozen: bool, thaw: bool, same_thaw: bool) -> (action: Action)
    ensures
        (action is Compare) == frozen,
        (action is Freeze) == (!frozen && !thaw),
        (action is Thawed) == (!frozen && thaw && same_thaw),
        (action is Reject) == (!frozen && thaw && !same_thaw),
{
    if frozen { Action::Compare }
    else if !thaw { Action::Freeze }
    else if same_thaw { Action::Thawed }
    else { Action::Reject }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{facts, schema, wire};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
type Result<T, E = String> = std::result::Result<T, E>;
#[cfg(not(verus_keep_ghost))]
type Targets<'a> = BTreeMap<(&'a str, Option<&'a str>), Option<&'a Value>>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1f5088ce5313f139633bbef9ba5cfffb711268b0ce9562c0f724bee1c600a8b8 Supply the schema string and Unicode trim result to nonblank without changing the original value.
fn text(value: &Value) -> Result<&str> {
    let s = schema::string(value)?;
    nonblank(s, s.trim()).map_err(String::from)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cd7a4219467b25cd394bf1521128393e3acc2f2a5334db58bfaf55435fdba4f8 Parse paths, optional thaw fields and requirement IDs from JSON and supply ordered map insertion results to unique_target.
fn targets(map: &Value) -> Result<Targets<'_>> {
    let mut targets = Targets::new();
    if let Some(rows) = map.get("contract_freeze") {
        for (i, row) in schema::array(rows)?.iter().enumerate() {
            let parse = || {
                schema::object(row, &["path"], &["requirement", "thaw"])?;
                let path = text(&row["path"])?;
                schema::literal_path(path)?;
                let id = row.get("requirement").map(text).transpose()?;
                if let Some(thaw) = row.get("thaw") {
                    schema::object(thaw, &["reason", "impact"], &[])?;
                    text(&thaw["reason"])?;
                    text(&thaw["impact"])?;
                }
                Ok::<_, String>((path, id))
            };
            let key = parse().map_err(|e| format!("contract_freeze/{i}: {e}"))?;
            unique_target(targets.insert(key, row.get("thaw")).is_some(), || {
                format!("duplicate contract_freeze target {key:?}")
            })?;
        }
    }
    Ok(targets)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5e93c39fc81910c39e51b62bd346f201b5abbd093b33d89cec7e15f666a6d6fe Pass declaration presence to check_declared and each native FILEMAP membership to allowed_target, formatting source and lookup failures.
pub(crate) fn validate(map: &Value, source: &str) -> Result<()> {
    check_declared(map.get("contract_freeze").is_some(), || {
        let files: BTreeSet<_> = schema::array(&map["files"])?
            .iter()
            .filter_map(|f| f["path"].as_str())
            .collect();
        for (path, _) in targets(map)?.keys() {
            allowed_target(path, source, files.contains(path)).map_err(|error| match error {
                TargetError::Source => {
                    format!("contract_freeze: {source} must remain editable for thaw")
                }
                TargetError::Unknown => format!("contract_freeze: unregistered file {path}"),
            })?;
        }
        Ok(())
    })
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Entry {
    mode: String,
    kind: String,
    oid: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0d0026e58c5a2e3d3db57adf09e8d319db490a244b0645ac535d2980bb53fcf3 Look up a native tree entry, filter using regular_file, and check the object ID with full_oid.
fn entry<'a>(tree: &'a BTreeMap<String, Entry>, path: &str) -> Result<&'a Entry> {
    let file = tree
        .get(path)
        .filter(|e| regular_file(&e.kind, &e.mode))
        .ok_or_else(|| format!("{path}: missing regular file"))?;
    facts::full_oid(&file.oid)?;
    Ok(file)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d1dde8f207f7983429d0b2e1d72623ef34ae9464a687207e51cd73ad1375d4eb Bind catalog_schema, unique_requirement and listed_required to native SPEC fields and the ordered JSON row iterator.
fn requirement<'a>(catalog: &'a Value, id: &str) -> Result<&'a Value> {
    catalog_schema(catalog["schema"] == 2)?;
    text(&catalog["repository"])?;
    let mut rows = schema::array(&catalog["requirements"])?
        .iter()
        .filter(|r| r["id"] == id);
    let row = unique_requirement(rows.next(), rows.next().is_some())?;
    text(&row["behavior"])?;
    for field in ["acceptance", "requires"] {
        let items = schema::array(&row[field])?;
        listed_required(field, items.len())?;
        for item in items {
            text(item)?;
        }
    }
    Ok(row)
}

/// Read only fixed tree identities and selected catalogs via the input reader.
/// FILEMAP declarations come from the original endpoints, before any decoder.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f960629ecc56b707d4746dd8aa3a85ee8d85e56e36bbff9c6e9cb50ea4d13555 Use ordered target maps, Git queries and per-endpoint caches for removal_allowed, target_step, read_order, checked_file, catalog_scope and compare_prior.
pub fn check(
    previous: &Value,
    current: &Value,
    base: &str,
    candidate: &str,
    mut query: impl FnMut(Value) -> Result<Value>,
) -> Result<()> {
    let old = targets(previous)?;
    let new = targets(current)?;
    for (&(path, id), thaw) in &old {
        if !removal_allowed(thaw.is_some(), new.contains_key(&(path, id))) {
            return Err(format!(
                "{path} {}: frozen declaration removed; land a separate thaw with reason and impact first",
                id.unwrap_or("")
            ));
        }
    }
    let mut trees = BTreeMap::new();
    let mut catalogs = BTreeMap::new();
    for (&(path, id), thaw) in &new {
        let prior = old.get(&(path, id));
        let Some(enforce) = target_step(prior == Some(&None), thaw.is_some(), prior == Some(thaw))
            .map_err(|()| format!("{path} {id:?}: thaw needs a frozen baseline"))?
        else {
            continue;
        };
        let mut compare = || -> Result<()> {
            for side in read_order("candidate", "base", enforce)
                .into_iter()
                .flatten()
            {
                if !trees.contains_key(side) {
                    let reply = query(
                        json!({"op":"tree-entries","endpoint":side,"retain_output_modes":false}),
                    )?;
                    trees.insert(
                        side,
                        serde_json::from_value(reply).map_err(|e| e.to_string())?,
                    );
                }
                entry(&trees[side], path)?;
            }
            let after = &trees["candidate"][path];
            let previous = enforce.then(|| {
                let before = &trees["base"][path];
                (before.mode.as_str(), before.oid.as_str())
            });
            let changed = checked_file(previous, &after.mode, &after.oid, id.is_some())?;
            let Some((id, commits)) = catalog_scope(id, changed, candidate, base) else {
                return Ok(());
            };
            for commit in commits.into_iter().flatten() {
                if let std::collections::btree_map::Entry::Vacant(slot) =
                    catalogs.entry((commit, path))
                {
                    let reply = query(json!({"op":"blob-bytes","commit":commit,"path":path}))?;
                    let bytes: Vec<u8> =
                        serde_json::from_value(reply).map_err(|e| e.to_string())?;
                    slot.insert(wire::json(&bytes)?);
                }
            }
            let current = &catalogs[&(candidate, path)];
            let after = requirement(current, id)?;
            compare_prior(changed, || {
                let prior = &catalogs[&(base, path)];
                let before = requirement(prior, id)?;
                Ok((
                    prior["repository"] == current["repository"],
                    before["behavior"] == after["behavior"],
                    before["acceptance"] == after["acceptance"],
                    before["requires"] == after["requires"],
                ))
            })
        };
        compare().map_err(|e| format!("{path} {}: {e}", id.unwrap_or("")))?;
    }
    Ok(())
}
