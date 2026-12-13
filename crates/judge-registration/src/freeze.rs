//! The previous FILEMAP fixes the protected targets for this entire transition.
use crate::{facts, schema, wire};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
type Targets<'a> = BTreeMap<(&'a str, Option<&'a str>), Option<&'a Value>>;

fn text(value: &Value) -> Result<&str> {
    let s = schema::string(value)?;
    if s.trim().is_empty() {
        return Err("expected nonblank text".into());
    }
    Ok(s)
}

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
            if targets.insert(key, row.get("thaw")).is_some() {
                return Err(format!("duplicate contract_freeze target {key:?}"));
            }
        }
    }
    Ok(targets)
}

pub(crate) fn validate(map: &Value, source: &str) -> Result<()> {
    if map.get("contract_freeze").is_none() {
        return Ok(());
    }
    let files: BTreeSet<_> = schema::array(&map["files"])?
        .iter()
        .filter_map(|f| f["path"].as_str())
        .collect();
    for (path, _) in targets(map)?.keys() {
        if *path == source {
            return Err(format!(
                "contract_freeze: {source} must remain editable for thaw"
            ));
        }
        if !files.contains(path) {
            return Err(format!("contract_freeze: unregistered file {path}"));
        }
    }
    Ok(())
}

#[derive(Deserialize)]
struct Entry {
    mode: String,
    kind: String,
    oid: String,
}

fn entry<'a>(tree: &'a BTreeMap<String, Entry>, path: &str) -> Result<&'a Entry> {
    let file = tree
        .get(path)
        .filter(|e| e.kind == "blob" && matches!(e.mode.as_str(), "100644" | "100755"))
        .ok_or_else(|| format!("{path}: missing regular file"))?;
    facts::full_oid(&file.oid)?;
    Ok(file)
}

fn requirement<'a>(catalog: &'a Value, id: &str) -> Result<&'a Value> {
    if catalog["schema"] != 2 {
        return Err("expected a schema 2 SPEC catalog".into());
    }
    text(&catalog["repository"])?;
    let mut rows = schema::array(&catalog["requirements"])?
        .iter()
        .filter(|r| r["id"] == id);
    let row = rows.next().ok_or("missing requirement")?;
    if rows.next().is_some() {
        return Err("duplicate requirement".into());
    }
    text(&row["behavior"])?;
    for field in ["acceptance", "requires"] {
        let items = schema::array(&row[field])?;
        if field == "acceptance" && items.is_empty() {
            return Err("empty acceptance".into());
        }
        for item in items {
            text(item)?;
        }
    }
    Ok(row)
}

/// Read only fixed tree identities and selected catalogs via the input reader.
/// FILEMAP declarations come from the original endpoints, before any decoder.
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
        if thaw.is_none() && !new.contains_key(&(path, id)) {
            return Err(format!(
                "{path} {}: frozen declaration removed; land a separate thaw with reason and impact first",
                id.unwrap_or("")
            ));
        }
    }
    let mut trees = BTreeMap::new();
    let mut catalogs = BTreeMap::new();
    for (&(path, id), thaw) in &new {
        let key = (path, id);
        let enforce = old.get(&key) == Some(&None);
        if thaw.is_some() && !enforce {
            if old.get(&key) != Some(thaw) {
                return Err(format!("{path} {id:?}: thaw needs a frozen baseline"));
            }
            continue;
        }
        let mut compare = || -> Result<()> {
            for side in ["candidate", "base"]
                .into_iter()
                .take(if enforce { 2 } else { 1 })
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
            if enforce && trees["base"][path].mode != after.mode {
                return Err("file mode changed".into());
            }
            let changed = enforce && trees["base"][path].oid != after.oid;
            let Some(id) = id else {
                return if changed {
                    Err("file content changed".into())
                } else {
                    Ok(())
                };
            };
            for commit in [candidate, base]
                .into_iter()
                .take(if changed { 2 } else { 1 })
            {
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
            if changed {
                let prior = &catalogs[&(base, path)];
                let before = requirement(prior, id)?;
                if prior["repository"] != current["repository"] {
                    return Err("SPEC repository changed".into());
                }
                for field in ["behavior", "acceptance", "requires"] {
                    if before[field] != after[field] {
                        return Err(format!("frozen {field} changed"));
                    }
                }
            }
            Ok(())
        };
        compare().map_err(|e| format!("{path} {}: {e}", id.unwrap_or("")))?;
    }
    Ok(())
}
