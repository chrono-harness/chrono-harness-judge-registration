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

// Pass the actual query and cache through both reads. The base follows a successful candidate.
fn read_endpoints<S,T: Copy,F: Fn(S,T)->Result<S,String>>(
    state:S, candidate:T, base:T, compare:bool, read:F,
) -> (out:Result<S,String>)
    requires forall|s:S, t:T| #[trigger] read.requires((s,t)),
    ensures (out matches Err(e) && read.ensures((state,candidate), Err(e))) ||
        exists|next:S| #[trigger] read.ensures((state,candidate),Ok(next)) &&
            if compare { read.ensures((next,base),out) } else { out==Ok(next) },
{
    let next = read(state,candidate)?;
    assert(read.ensures((state,candidate),Ok(next)));
    if compare { read(next,base) } else { Ok(next) }
}

fn catalog_scope<T>(requirement:Option<T>, file:Result<bool,&'static str>)
    -> (out:Result<Option<(T,bool)>,&'static str>)
    ensures match file {
        Err(e) => out==Err(e),
        Ok(changed) => match requirement {
            None => out==Ok(None),
            Some(id) => out==Ok(Some((id,changed))),
        },
    },
{
    let changed = file?;
    match requirement {
        None => Ok(None),
        Some(id) => Ok(Some((id,changed))),
    }
}

fn read_miss<T,F: FnOnce()->Result<T,String>>(cached:bool, fetch:F)
    -> (out:Result<Option<T>,String>)
    requires fetch.requires(()),
    ensures if cached { out==Ok(None) } else { match out {
        Ok(Some(value)) => fetch.ensures((),Ok(value)),
        Err(e) => fetch.ensures((),Err(e)),
        _ => false,
    } },
{
    if cached { return Ok(None); }
    Ok(Some(fetch()?))
}

fn optional_field<T,U,F:FnOnce(T)->Result<U,String>>(field: Option<T>, read:F)
    -> (out: Result<Option<U>,String>)
    requires forall|t:T| #[trigger] read.requires((t,)),
    ensures match field {
        None => out==Ok(None),
        Some(value) => match out {
            Ok(Some(v)) => read.ensures((value,),Ok(v)),
            Err(e) => read.ensures((value,),Err(e)),
            _ => false,
        },
    },
{
    let Some(value) = field else { return Ok(None); };
    Ok(Some(read(value)?))
}

fn declaration<T,U,F,G>(id:Option<T>, thaw:Option<T>, read:F, validate:G)
    -> (out:Result<Option<U>,String>)
    where F:FnOnce(T)->Result<U,String>, G:FnOnce(T)->Result<(),String>,
    requires forall|t:T| #[trigger] read.requires((t,)), forall|t:T| #[trigger] validate.requires((t,)),
    ensures (id matches Some(t) && out matches Err(e) && read.ensures((t,),Err(e))) ||
        ((id.is_none() || (id matches Some(t) && exists|v:U| #[trigger] read.ensures((t,),Ok(v)))) &&
        match out {
            Err(e) => thaw matches Some(t) && validate.ensures((t,),Err(e)),
            Ok(value) => (thaw.is_none() || (thaw matches Some(t) && validate.ensures((t,),Ok(())))) &&
                match id {
                    None => value.is_none(),
                    Some(t) => value matches Some(v) && read.ensures((t,),Ok(v)),
                },
        }),
{
    let key = optional_field(id,read)?;
    optional_field(thaw,validate)?;
    Ok(key)
}

fn select_requirement<T,F:Fn(&T)->bool>(rows:&[T], matches_id:F)
    -> (out:Result<&T,&'static str>)
    requires forall|r:&T| #[trigger] matches_id.requires((r,)),
    ensures match out {
        Ok(row) => exists|i:int| 0 <= i < rows.len() && row == &rows[i] &&
            #[trigger] matches_id.ensures((&rows[i],),true) &&
            forall|j:int| 0 <= j < rows.len() && j!=i ==> #[trigger] matches_id.ensures((&rows[j],),false),
        Err(e) => (e@=="missing requirement"@ &&
                forall|i:int| 0 <= i < rows.len() ==> #[trigger] matches_id.ensures((&rows[i],),false)) ||
            (e@=="duplicate requirement"@ && exists|i:int,j:int| 0 <= i < j < rows.len()
                && #[trigger] matches_id.ensures((&rows[i],),true)
                && #[trigger] matches_id.ensures((&rows[j],),true)),
    },
{
    let mut found:Option<usize> = None;
    for i in 0..rows.len()
        invariant
            forall|r:&T| #[trigger] matches_id.requires((r,)),
            found matches Some(k) ==> k < i && matches_id.ensures((&rows[k as int],),true),
            forall|j:int| 0 <= j < i && !(found matches Some(k) && k==j) ==>
                #[trigger] matches_id.ensures((&rows[j],),false),
    {
        if matches_id(&rows[i]) {
            assert(matches_id.ensures((&rows[i as int],),true));
            if let Some(k) = found {
                return unique_requirement(Some(&rows[k]),true);
            }
            found=Some(i);
        }
    }
    match found {
        Some(k) => unique_requirement(Some(&rows[k]),false),
        None => unique_requirement(None,false),
    }
}

fn list_items<T,F:Fn(&T)->Result<(),String>>(field:&str, items:&[T], check:F)
    -> (out:Result<(),String>)
    requires forall|r:&T| #[trigger] check.requires((r,)),
    ensures if field@=="acceptance"@ && items.len()==0 { out matches Err(e) && e@=="empty acceptance"@ }
        else { match out {
            Ok(()) => forall|i:int| 0 <= i < items.len() ==> #[trigger] check.ensures((&items[i],),Ok(())),
            Err(e) => exists|i:int| 0 <= i < items.len() && #[trigger] check.ensures((&items[i],),Err(e)) &&
                forall|j:int| 0 <= j < i ==> #[trigger] check.ensures((&items[j],),Ok(())),
        } },
{
    if let Err(e)=listed_required(field,items.len()) { return Err(e.to_string()); }
    for i in 0..items.len()
        invariant
            forall|r:&T| #[trigger] check.requires((r,)),
            forall|j:int| 0 <= j < i ==> #[trigger] check.ensures((&items[j],),Ok(())),
    {
        let result = check(&items[i]);
        assert(check.ensures((&items[i as int],),result));
        result?;
    }
    Ok(())
}

fn fields<F:Fn(&'static str)->Result<(),String>>(thaw:bool, read:F)
    -> (out:Result<(),String>)
    requires forall|s:&'static str| #[trigger] read.requires((s,)),
    ensures if thaw {
        (out.is_err() && read.ensures(("reason",),out)) ||
        (read.ensures(("reason",),Ok(())) && read.ensures(("impact",),out))
    } else {
        (out.is_err() && read.ensures(("acceptance",),out)) ||
        (read.ensures(("acceptance",),Ok(())) && read.ensures(("requires",),out))
    },
{
    let (first, second) = if thaw { ("reason", "impact") } else { ("acceptance", "requires") };
    read(first)?;
    read(second)
}

fn retain_target<F:FnOnce()->String>(thawed:bool, retained:bool, removed:F)
    -> (out:Result<(),String>)
    requires removed.requires(()),
    ensures if thawed || retained { out==Ok(()) } else { out matches Err(e) && removed.ensures((),e) },
{
    if !removal_allowed(thawed,retained) { return Err(removed()); }
    Ok(())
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
// verus-boundary 67ec5ed34e7a73855451652e60a104a7c4768df750511cf472ff9e5aa2cb1f75 Decode JSON paths and optional fields for declaration and fields. Supply ordered insertion results to unique_target.
fn targets(map: &Value) -> Result<Targets<'_>> {
    let mut targets = Targets::new();
    if let Some(rows) = map.get("contract_freeze") {
        for (i, row) in schema::array(rows)?.iter().enumerate() {
            let parse = || {
                schema::object(row, &["path"], &["requirement", "thaw"])?;
                let path = text(&row["path"])?;
                schema::literal_path(path)?;
                let id = declaration(row.get("requirement"), row.get("thaw"), text, |thaw| {
                    schema::object(thaw, &["reason", "impact"], &[])?;
                    fields(true, |name| text(&thaw[name]).map(|_| ()))
                })?;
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
// verus-boundary 9b805b56aae9eff30230310223e9bf4698a5540f35d81993912790e50ca191a7 Supply JSON IDs, behavior and arrays to select_requirement, fields and list_items in source order.
fn requirement<'a>(catalog: &'a Value, id: &str) -> Result<&'a Value> {
    catalog_schema(catalog["schema"] == 2)?;
    text(&catalog["repository"])?;
    let row = select_requirement(schema::array(&catalog["requirements"])?, |r| r["id"] == id)?;
    text(&row["behavior"])?;
    fields(false, |field| {
        list_items(field, schema::array(&row[field])?, |item| {
            text(item).map(|_| ())
        })
    })?;
    Ok(row)
}

/// Read only fixed tree identities and selected catalogs via the input reader.
/// FILEMAP declarations come from the original endpoints, before any decoder.
#[cfg(not(verus_keep_ghost))]
// verus-boundary edcfe481c8ef71fe293c110b07b7e38bfa8b8647c63318d1ca3bca604c5061c5 Supply ordered target maps, Git queries and cache operations to retain_target, target_step, read_endpoints, read_miss, checked_file, catalog_scope and compare_prior.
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
        retain_target(thaw.is_some(), new.contains_key(&(path, id)), || {
            format!(
                "{path} {}: frozen declaration removed; land a separate thaw with reason and impact first",
                id.unwrap_or("")
            )
        })?;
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
            read_endpoints(
                (&mut query, &mut trees),
                "candidate",
                "base",
                enforce,
                |(query, trees), side| {
                    if let Some(tree) = read_miss(trees.contains_key(side), || {
                        let reply = query(
                            json!({"op":"tree-entries","endpoint":side,"retain_output_modes":false}),
                        )?;
                        serde_json::from_value(reply).map_err(|e| e.to_string())
                    })? {
                        trees.insert(side, tree);
                    }
                    entry(&trees[side], path)?;
                    Ok((query, trees))
                },
            )?;
            let after = &trees["candidate"][path];
            let previous = enforce.then(|| {
                let before = &trees["base"][path];
                (before.mode.as_str(), before.oid.as_str())
            });
            let file = checked_file(previous, &after.mode, &after.oid, id.is_some());
            let Some((id, changed)) = catalog_scope(id, file)? else {
                return Ok(());
            };
            read_endpoints(
                (&mut query, &mut catalogs),
                candidate,
                base,
                changed,
                |(query, catalogs), commit| {
                    let key = (commit, path);
                    if let Some(catalog) = read_miss(catalogs.contains_key(&key), || {
                        let reply = query(json!({"op":"blob-bytes","commit":commit,"path":path}))?;
                        let bytes: Vec<u8> =
                            serde_json::from_value(reply).map_err(|e| e.to_string())?;
                        wire::json(&bytes)
                    })? {
                        catalogs.insert(key, catalog);
                    }
                    Ok((query, catalogs))
                },
            )?;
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
