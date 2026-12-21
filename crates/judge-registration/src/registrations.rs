//! Shared strict registration data; loading does not assert readiness or semantic validity.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The configuration owns its own version. Other versions belong to the
/// original documents named by that configuration.
pub(crate) fn original_schema<'a, F>(
    key: &str, effective: &'a str, declared: Option<&'a str>, lookup: F,
) -> (result: std::result::Result<(&'a str, u64), &'static str>)
    where F: FnOnce(&'a str) -> Option<u64>,
    requires forall|path: &'a str| lookup.requires((path,)),
    ensures
        match (if key@ == "config"@ { Some(effective) } else { declared }) {
            None => result matches Err(e) && e@ == "original registry path"@,
            Some(path) => match result {
                Ok(pair) => pair.0 == path && lookup.ensures((path,), Some(pair.1)),
                Err(e) => e@ == "original schema version"@ && lookup.ensures((path,), None),
            },
        },
{
    let path = if key == "config" {
        effective
    } else {
        let Some(declared) = declared else { return Err("original registry path"); };
        declared
    };
    match lookup(path) {
        Some(version) => Ok((path, version)),
        None => Err("original schema version"),
    }
}

/// Resolve a single definition without choosing a winner among colliding aliases.
pub(crate) fn unique_definition<T>(definitions: &[T]) -> (selected: Option<&T>)
    ensures
        selected.is_some() == (definitions.len() == 1),
        selected matches Some(item) ==> *item == definitions@[0],
{
    if definitions.len() == 1 { Some(&definitions[0]) } else { None }
}

/// Missing historical actions must not hide ambiguous declarations.
pub(crate) fn bindings_complete(definitions: usize, operations: usize) -> (keep: bool)
    ensures keep == (definitions == operations),
{
    definitions == operations
}

/// Resolve the declared path first and keep the original document returned by that lookup.
pub(crate) fn registered_document<'a, T, F>(path: Option<&str>, lookup: F)
    -> (answer: std::result::Result<&'a T, &'static str>)
    where F: FnOnce(&str) -> Option<&'a T>,
    requires forall|name: &str| lookup.requires((name,)),
    ensures match path {
        None => answer matches Err(e) && e@ == "missing registry path"@,
        Some(name) => exists|value: Option<&'a T>| #[trigger] lookup.ensures((name,), value)
            && match value {
                Some(original) => answer == Ok::<_, &str>(original),
                None => answer matches Err(e) && e@ == "missing registry bytes"@,
            },
    },
{
    let Some(name) = path else { return Err("missing registry path"); };
    let value = lookup(name);
    assert(lookup.ensures((name,), value));
    match value { Some(original) => Ok(original), None => Err("missing registry bytes") }
}

/// Root ambiguity is preserved for its domain judge; a fragment cannot claim a taken identity.
pub(crate) fn fragment_conflict(original: bool, defined: bool) -> (reject: bool)
    ensures reject == (!original && defined),
{
    !original && defined
}

/// A second root entry stays with the domain judge. Never overwrite its first origin.
fn publish_origin<V, O, W, D>(
    slot: std::result::Result<V, O>, root: bool, write: W, duplicate: D,
) -> (out: std::result::Result<(), String>)
    where W: FnOnce(V), D: FnOnce(O) -> String,
    requires
        forall|v:V| slot == Ok::<_, O>(v) ==> #[trigger] write.requires((v,)),
        forall|o:O| slot == Err::<V, _>(o) && !root ==> #[trigger] duplicate.requires((o,)),
    ensures match slot {
        Ok(v) => out.is_ok() && write.ensures((v,), ()),
        Err(o) => if root { out.is_ok() } else { out matches Err(e) && duplicate.ensures((o,), e) },
    },
{
    match slot {
        Ok(v) => write(v),
        Err(o) => if fragment_conflict(root, true) { return Err(duplicate(o)); },
    }
    Ok(())
}

/// Use the exact rows accepted by the origin check for the subsequent append.
fn append_fragment<T, D, L, R, A>(
    input: Option<std::result::Result<T, String>>, destination: L, register: R, append: A,
) -> (out: std::result::Result<(), String>)
    where L: FnOnce() -> std::result::Result<D, String>,
        R: FnOnce(&T) -> std::result::Result<(), String>, A: FnOnce(D, T),
    requires destination.requires(()),
        forall|rows:T| register.requires((&rows,)),
        forall|dest:D, rows:T| append.requires((dest, rows)),
    ensures match input {
        None => out.is_ok(),
        Some(Err(e)) => out == Err::<(), String>(e),
        Some(Ok(rows)) => exists|target:std::result::Result<D, String>|
            #[trigger] destination.ensures((), target) && match target {
                Err(e) => out == Err::<(), String>(e),
                Ok(dest) => register.ensures((&rows,), out) &&
                    (out.is_ok() ==> append.ensures((dest, rows), ())),
            },
    },
{
    let Some(input) = input else { return Ok(()); };
    let rows = input?;
    let target = destination();
    assert(destination.ensures((), target));
    let dest = target?;
    register(&rows)?;
    append(dest, rows);
    Ok(())
}

/// A declaration cannot create an execution prerequisite.
pub(crate) fn binding_relation(kind: &str) -> (relation: Option<&'static str>)
    ensures
        match relation {
            Some(r) => r@ == "references"@ && kind@ == "document"@
                || r@ == "implements"@ && kind@ == "source"@
                || r@ == "checks"@ && (kind@ == "test"@ || kind@ == "proof"@)
                || r@ == "consumes"@ && (kind@ == "host"@ || kind@ == "rule"@),
            None => kind@ != "document"@ && kind@ != "source"@ && kind@ != "test"@
                && kind@ != "proof"@ && kind@ != "host"@ && kind@ != "rule"@,
        }
{
    if kind == "document" {
        Some("references")
    } else if kind == "source" {
        Some("implements")
    } else if kind == "test" || kind == "proof" {
        Some("checks")
    } else if kind == "host" || kind == "rule" {
        Some("consumes")
    } else {
        None
    }
}

pub(crate) enum ReservationSelector<'a> {
    Path(&'a str),
    Directory { directory: &'a str, suffix: &'a str },
}

pub(crate) open spec fn bytes(value: &str) -> Seq<u8> {
    vstd::utf8::encode_utf8(value@)
}

pub(crate) open spec fn below(path: Seq<u8>, directory: Seq<u8>) -> bool {
    path.len() > directory.len() + 1 && path[directory.len() as int] == 47
        && super::verified_path_components::byte_prefix(path, directory)
}

fn strictly_below(path: &str, directory: &str) -> (yes: bool)
    ensures yes == below(bytes(path), bytes(directory)),
{
    let path = path.as_bytes();
    let directory = directory.as_bytes();
    path.len() > directory.len() && path.len() - directory.len() > 1
        && path[directory.len()] == b'/'
        && super::verified_path_components::has_byte_prefix(path, directory)
}

pub(crate) open spec fn byte_suffix(path: Seq<u8>, suffix: Seq<u8>) -> bool {
    suffix.len() <= path.len() && path.skip((path.len() - suffix.len()) as int) =~= suffix
}

fn has_suffix(path: &str, suffix: &str) -> (yes: bool)
    ensures yes == byte_suffix(bytes(path), bytes(suffix)),
{
    let path = path.as_bytes();
    let suffix = suffix.as_bytes();
    if path.len() < suffix.len() { return false; }
    let (_, tail) = path.split_at(path.len() - suffix.len());
    proof { assert(tail.deep_view() =~= tail@); assert(suffix.deep_view() =~= suffix@); }
    tail == suffix
}

/// The prefix and suffix cannot share a dot, even when the middle is empty.
pub(crate) fn matches_filemap(name: &str) -> (yes: bool)
    ensures yes == (
        bytes(name).len() >= bytes("filemap.").len() + bytes(".json").len()
        && super::verified_path_components::byte_prefix(bytes(name), bytes("filemap."))
        && byte_suffix(bytes(name), bytes(".json"))
    ),
{
    let path = name.as_bytes();
    let prefix = "filemap.".as_bytes();
    super::verified_path_components::has_byte_prefix(path, prefix)
        && path.len() - prefix.len() >= ".json".as_bytes().len()
        && has_suffix(name, ".json")
}

pub(crate) enum RowIdentity {
    Edge,
    Owner,
    Test,
    Id { actions: bool },
}

pub(crate) fn row_identity(key: &str) -> (identity: RowIdentity)
    ensures match identity {
        RowIdentity::Edge => key@ == "project_edges"@,
        RowIdentity::Owner => key@ == "owners"@,
        RowIdentity::Test => key@ == "test_costs"@,
        RowIdentity::Id { actions } =>
            key@ != "project_edges"@ && key@ != "owners"@ && key@ != "test_costs"@
                && actions == (key@ == "projects"@ || key@ == "scripts"@),
    },
{
    if key == "project_edges" {
        RowIdentity::Edge
    } else if key == "owners" {
        RowIdentity::Owner
    } else if key == "test_costs" {
        RowIdentity::Test
    } else {
        RowIdentity::Id { actions: key == "projects" || key == "scripts" }
    }
}

pub(crate) fn unit_section(schema: Option<&str>) -> (section: &'static str)
    ensures
        if schema matches Some(s) && s@ == "chrono-ci-check/v3"@ {
            section@ == "policy"@
        } else {
            section@ == "execution_units"@
        },
{
    if let Some(s) = schema {
        if s == "chrono-ci-check/v3" { return "policy"; }
    }
    "execution_units"
}

pub(crate) fn missing_profile<'a>(section: &str, present: bool, profile: Option<&'a str>)
    -> (missing: Option<&'a str>)
    ensures missing == (if section@ == "execution_units"@ && !present { profile } else { None }),
{
    if section == "execution_units" && !present { profile } else { None }
}

pub(crate) enum AssignmentError<'a> {
    NotString,
    NoLocalPlan(&'a str),
}

pub(crate) fn local_test<'a, F>(name: Option<&'a str>, contains: F)
    -> (result: std::result::Result<&'a str, AssignmentError<'a>>)
    where F: FnOnce(&'a str) -> bool,
    requires forall|test: &'a str| contains.requires((test,)),
    ensures match name {
        None => result matches Err(AssignmentError::NotString),
        Some(test) => match result {
            Ok(chosen) => chosen == test && contains.ensures((test,), true),
            Err(AssignmentError::NoLocalPlan(missing)) =>
                missing == test && contains.ensures((test,), false),
            _ => false,
        },
    },
{
    let Some(test) = name else { return Err(AssignmentError::NotString); };
    if contains(test) { Ok(test) } else { Err(AssignmentError::NoLocalPlan(test)) }
}

impl<'a> ReservationSelector<'a> {
    pub(crate) open spec fn selects(&self, path: &str) -> bool {
        match self {
            Self::Path(exact) => path@ == exact@,
            Self::Directory { directory, suffix } =>
                below(bytes(path), bytes(directory)) && byte_suffix(bytes(path), bytes(suffix)),
        }
    }

    pub(crate) fn matches(&self, path: &str) -> (yes: bool)
        ensures yes == self.selects(path),
    {
        match self {
            Self::Path(exact) => path == *exact,
            Self::Directory { directory, suffix } =>
                strictly_below(path, directory) && has_suffix(path, suffix),
        }
    }

    pub(crate) open spec fn intersects(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Path(path), _) => other.selects(path),
            (_, Self::Path(path)) => self.selects(path),
            (Self::Directory { directory: a, suffix: x }, Self::Directory { directory: b, suffix: y }) =>
                (a@ == b@ || below(bytes(a), bytes(b)) || below(bytes(b), bytes(a)))
                    && (byte_suffix(bytes(x), bytes(y)) || byte_suffix(bytes(y), bytes(x))),
        }
    }

    /// Compare declaration scopes before consulting the inventory.
    pub(crate) fn overlaps(&self, other: &Self) -> (yes: bool)
        ensures yes == self.intersects(other),
    {
        match (self, other) {
            (Self::Path(path), _) => other.matches(path),
            (_, Self::Path(path)) => self.matches(path),
            (Self::Directory { directory: a, suffix: x }, Self::Directory { directory: b, suffix: y }) =>
                (*a == *b || strictly_below(a, b) || strictly_below(b, a))
                    && (has_suffix(x, y) || has_suffix(y, x)),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::{NodeKind, Result, schema};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Serialize)]
pub(crate) struct FileOrigin {
    path: String,
    pointer: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Serialize)]
struct FilemapView {
    filemap: Value,
    file_origins: BTreeMap<String, FileOrigin>,
    #[serde(skip)]
    definitions: Origins,
    #[serde(skip)]
    fragment_retirements: BTreeMap<(String, String), (String, Value)>,
    #[serde(skip)]
    test_input_closures: Vec<(String, Value)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    projects: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    config: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
pub(crate) enum TreeMode {
    #[serde(rename = "100644")]
    Regular,
    #[serde(rename = "100755")]
    Executable,
    #[serde(rename = "040000")]
    Directory,
    #[serde(rename = "120000")]
    Symlink,
    #[serde(rename = "160000")]
    Gitlink,
}

#[cfg(not(verus_keep_ghost))]
impl FilemapView {
    fn expand_reservations(
        &mut self,
        source: &str,
        tree: &BTreeMap<String, TreeMode>,
    ) -> Result<()> {
        let Some(declaration) = self
            .filemap
            .as_object_mut()
            .and_then(|root| root.remove("reserved_files"))
        else {
            return Ok(());
        };
        schema::filemap_header(&self.filemap).map_err(|e| format!("{source}: {e}"))?;
        let reserved =
            schema::array(&declaration).map_err(|e| format!("{source}#/reserved_files: {e}"))?;
        let mut selectors = Vec::with_capacity(reserved.len());
        for (index, row) in reserved.iter().enumerate() {
            let selector = schema::reservation(row)
                .map_err(|e| format!("{source}#/reserved_files/{index}: {e}"))?;
            for (prior, other) in selectors.iter().enumerate() {
                if selector.overlaps(other) {
                    return Err(format!(
                        "overlapping FILEMAP reservations: {source}#/reserved_files/{prior} and {source}#/reserved_files/{index}"
                    ));
                }
            }
            selectors.push(selector);
        }
        for (name, origin) in &self.file_origins {
            schema::literal_path(name)
                .map_err(|e| format!("{}#{}/path: {e}", origin.path, origin.pointer))?;
            if let Some(reservation) = selectors.iter().position(|selector| selector.matches(name))
            {
                return Err(format!(
                    "FILEMAP reservation overlaps literal file {name}: {}#{} and {source}#/reserved_files/{reservation}",
                    origin.path, origin.pointer
                ));
            }
        }
        let files = self.filemap["files"].as_array_mut().unwrap();
        for (name, mode) in tree {
            let Some(index) = selectors.iter().position(|selector| selector.matches(name)) else {
                continue;
            };
            match mode {
                TreeMode::Regular | TreeMode::Executable => {}
                TreeMode::Directory => continue,
                TreeMode::Symlink | TreeMode::Gitlink => {
                    return Err(format!(
                        "{source}#/reserved_files/{index}: reserved path {name} must be a regular Git blob (found {})",
                        if matches!(mode, TreeMode::Symlink) {
                            "symlink"
                        } else {
                            "gitlink"
                        }
                    ));
                }
            }
            let mut row = reserved[index].clone();
            let fields = row.as_object_mut().unwrap();
            fields.remove("selector");
            fields.insert("path".into(), Value::String(name.clone()));
            files.push(row);
            self.file_origins.insert(
                name.clone(),
                FileOrigin {
                    path: source.into(),
                    pointer: format!("/reserved_files/{index}"),
                },
            );
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
type Origins = BTreeMap<(String, String), String>;

#[cfg(not(verus_keep_ghost))]
fn pointer_key(key: &str) -> String {
    key.replace('~', "~0").replace('/', "~1")
}

// Preserve root-only ambiguities for the existing domain judge. A sibling may
// add a definition, but may never replace an existing declaration.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e1464b52d5e5d194f7fd61873e43b3e372e8b0d6a8cd4e8c9615896437ed83b6 Pass the BTreeMap entry and original location into publish_origin for insertion or conflict reporting.
fn record(
    origins: &mut Origins,
    kind: &str,
    name: &str,
    location: String,
    root: bool,
) -> Result<()> {
    let key = (kind.to_owned(), name.to_owned());
    use std::collections::btree_map::Entry;
    let slot = match origins.entry(key) {
        Entry::Occupied(first) => Err((first, location)),
        Entry::Vacant(entry) => Ok((entry, location)),
    };
    publish_origin(
        slot,
        root,
        |(entry, location)| {
            entry.insert(location);
        },
        |(first, location)| format!("duplicate {kind} {name}: {} and {location}", first.get()),
    )
}

#[cfg(not(verus_keep_ghost))]
fn record_rows(
    origins: &mut Origins,
    key: &str,
    rows: &[Value],
    source: &str,
    root: bool,
) -> Result<()> {
    let identity = row_identity(key);
    for (index, row) in rows.iter().enumerate() {
        let location = format!("{source}#/{key}/{index}");
        let (field, actions) = match identity {
            RowIdentity::Edge => {
                schema::edge(row, true).map_err(|error| format!("{location}: {error}"))?;
                let triple = serde_json::json!([row["from"], row["kind"], row["to"]]);
                record(origins, key, &triple.to_string(), location, root)?;
                continue;
            }
            RowIdentity::Owner => (row, false),
            RowIdentity::Test => (&row["test"], false),
            RowIdentity::Id { actions } => (&row["id"], actions),
        };
        let name = field
            .as_str()
            .ok_or_else(|| format!("{location}: missing {key} identity"))?;
        record(origins, key, name, location.clone(), root)?;
        if actions {
            let actions = row["actions"]
                .as_object()
                .ok_or_else(|| format!("{location}/actions must be an object"))?;
            for (action, method) in actions {
                let path = format!("{location}/actions/{}", pointer_key(action));
                let operation = method["operation"]
                    .as_str()
                    .ok_or_else(|| format!("{path}/operation must be a string"))?;
                record(origins, "operation", operation, path, root)?;
            }
            let mut entry = serde_json::json!({"projects":[],"scripts":[]});
            entry[key] = serde_json::json!([row]);
            for test in crate::execution::test_bindings(&entry)
                .map_err(|e| format!("{location}: {e}"))?
                .into_keys()
            {
                record(origins, "test binding", &test, location.clone(), root)?;
            }
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 72140a75a716f71ebb352a161a7813073dd603107597b6ba864731eca34d6a2c Supply raw JSON arrays, record_rows and the native Vec append to append_fragment.
fn extend_rows(
    root: &mut Value,
    key: &str,
    root_path: &str,
    fragment: &Value,
    source: &str,
    origins: &mut Origins,
) -> Result<()> {
    append_fragment(
        fragment.get(key).map(|declaration| {
            declaration
                .as_array()
                .ok_or_else(|| format!("{source}#/{key} must be an array"))
        }),
        move || {
            root[key]
                .as_array_mut()
                .ok_or_else(|| format!("{root_path}#/{key} must be an array"))
        },
        |rows| record_rows(origins, key, rows, source, false),
        |original, rows| original.extend(rows.iter().cloned()),
    )
}

#[cfg(not(verus_keep_ghost))]
fn assign_unit_tests(
    config: &mut Value,
    source: &str,
    fragment: &Value,
    origins: &mut Origins,
) -> Result<()> {
    let Some(assignments) = fragment.get("unit_tests") else {
        return Ok(());
    };
    for (unit, tests) in assignments
        .as_object()
        .ok_or_else(|| format!("{source}#/unit_tests must be an object"))?
    {
        let location = format!("{source}#/unit_tests/{}", pointer_key(unit));
        let section = unit_section(config["schema"].as_str());
        if let Some(profile) = missing_profile(
            section,
            config.get(section).is_some(),
            config["canonical_check"]["profile"].as_str(),
        ) {
            return Err(format!(
                "{location}: missing registered standalone unit profile {profile} (chrono-ci-check/v3)"
            ));
        }
        let dest = config
            .get_mut(section)
            .and_then(|block| block.get_mut("units"))
            .and_then(|units| units.get_mut(unit))
            .and_then(|row| row["tests"].as_array_mut())
            .ok_or_else(|| format!("{location}: unknown execution unit {unit}"))?;
        for (index, test) in tests
            .as_array()
            .ok_or_else(|| format!("{location} must be an array"))?
            .iter()
            .enumerate()
        {
            let name = local_test(test.as_str(), |id| {
                fragment["execution_plans"].get(id).is_some()
            })
            .map_err(|error| match error {
                AssignmentError::NotString => format!("{location}/{index}: test must be a string"),
                AssignmentError::NoLocalPlan(name) => format!(
                    "{location}/{index}: missing execution plan {name} in the same fragment"
                ),
            })?;
            record(
                origins,
                "unit test",
                name,
                format!("{location}/{index}"),
                false,
            )?;
            dest.push(test.clone());
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn compose_filemap(
    path: &str,
    siblings: Vec<String>,
    mut read: impl FnMut(&str) -> Result<Value>,
    tree: Option<&BTreeMap<String, TreeMode>>,
    projects_path: Option<&str>,
    config_path: Option<&str>,
) -> Result<FilemapView> {
    schema::relative_path(path)?;
    for projected in [projects_path, config_path].into_iter().flatten() {
        schema::relative_path(projected)?;
    }
    let mut root = read(path)?;
    let mut projects = projects_path.map(&mut read).transpose()?;
    let mut config = config_path.map(&mut read).transpose()?;
    let mut origins = BTreeMap::new();
    let mut definitions = Origins::new();
    let mut fragment_retirements = BTreeMap::new();
    let mut test_input_closures = Vec::new();
    if !siblings.is_empty() || (tree.is_some() && root.get("reserved_files").is_some()) {
        let files = root["files"]
            .as_array()
            .ok_or_else(|| format!("{path}#/files must be an array"))?;
        register_origins(path, files, &mut origins)?;
        if let Some(plans) = root["execution_plans"].as_object() {
            for test in plans.keys() {
                record(
                    &mut definitions,
                    "execution plan",
                    test,
                    format!("{path}#/execution_plans/{}", pointer_key(test)),
                    true,
                )?;
            }
        }
        for key in ["test_costs", "project_edges"] {
            if let Some(rows) = root[key].as_array() {
                record_rows(&mut definitions, key, rows, path, true)?;
            }
        }
        if let (Some(registry), Some(source)) = (&projects, projects_path) {
            for key in ["owners", "projects", "scripts"] {
                if let Some(rows) = registry[key].as_array() {
                    record_rows(&mut definitions, key, rows, source, true)?;
                }
            }
        }
        if let (Some(doc), Some(source)) = (&config, config_path) {
            let section = unit_section(doc["schema"].as_str());
            if let Some(units) = doc[section]["units"].as_object() {
                for (unit, row) in units {
                    if let Some(tests) = row["tests"].as_array() {
                        for (index, name) in tests.iter().enumerate() {
                            if let Some(name) = name.as_str() {
                                record(
                                    &mut definitions,
                                    "unit test",
                                    name,
                                    format!(
                                        "{source}#/{section}/units/{}/tests/{index}",
                                        pointer_key(unit)
                                    ),
                                    true,
                                )?;
                            }
                        }
                    }
                }
            }
        }
        for source in siblings {
            let document = read(&source)?;
            schema::object(
                &document,
                &["files"],
                &[
                    "execution_plans",
                    "project_edges",
                    "test_costs",
                    "owners",
                    "projects",
                    "scripts",
                    "unit_tests",
                    "test_input_closure",
                    "retirements",
                ],
            )
            .map_err(|e| format!("{source}: {e}"))?;
            let rows = document["files"]
                .as_array()
                .ok_or_else(|| format!("{source}#/files must be an array"))?;
            register_origins(&source, rows, &mut origins)?;
            root["files"]
                .as_array_mut()
                .unwrap()
                .extend(rows.iter().cloned());
            if let Some(plans) = document.get("execution_plans") {
                let plans = plans
                    .as_object()
                    .ok_or_else(|| format!("{source}#/execution_plans must be an object"))?;
                let original = root["execution_plans"]
                    .as_object_mut()
                    .ok_or_else(|| format!("{path}#/execution_plans must be an object"))?;
                for (test, plan) in plans {
                    record(
                        &mut definitions,
                        "execution plan",
                        test,
                        format!("{source}#/execution_plans/{}", pointer_key(test)),
                        false,
                    )?;
                    original.insert(test.clone(), plan.clone());
                }
            }
            for key in ["test_costs", "project_edges"] {
                extend_rows(&mut root, key, path, &document, &source, &mut definitions)?;
            }
            if let (Some(registry), Some(root_path)) = (&mut projects, projects_path) {
                for key in ["owners", "projects", "scripts"] {
                    extend_rows(
                        registry,
                        key,
                        root_path,
                        &document,
                        &source,
                        &mut definitions,
                    )?;
                }
            }
            if let Some(config) = &mut config {
                assign_unit_tests(config, &source, &document, &mut definitions)?;
            }
            if let Some(rows) = document.get("retirements") {
                for row in schema::array(rows)? {
                    schema::retirement(row)?;
                    let kind = schema::string(&row["kind"])?;
                    let id = schema::string(&row["id"])?;
                    if kind == "judge" || !row["replacement"].is_null() {
                        return Err(format!(
                            "{source}: fragment retirement requires a jointly removed project, script or test: {kind}:{id}"
                        ));
                    }
                    let key = (kind.to_owned(), id.to_owned());
                    if fragment_retirements
                        .insert(key, (source.clone(), row.clone()))
                        .is_some()
                    {
                        return Err(format!("duplicate fragment retirement {kind}:{id}"));
                    }
                }
            }
            if let Some(closure) = document.get("test_input_closure") {
                crate::input_coverage::project_declaration(closure, &document["execution_plans"])
                    .map_err(|e| format!("{source}#/test_input_closure: {e}"))?;
                test_input_closures.push((source, closure.clone()));
            }
        }
    }
    if let Some(target) = config
        .as_mut()
        .filter(|doc| doc["schema"] != "chrono-ci-check/v3")
    {
        crate::input_coverage::apply_project_declarations(
            target,
            config_path.unwrap(),
            &test_input_closures,
        )?;
    }
    let mut view = FilemapView {
        definitions,
        fragment_retirements,
        test_input_closures,
        filemap: root,
        file_origins: origins,
        projects,
        config,
    };
    if let Some(tree) = tree {
        view.expand_reservations(path, tree)?;
    } else {
        schema::require_concrete_filemap(&view.filemap).map_err(|e| format!("{path}: {e}"))?;
    }
    crate::freeze::validate(&view.filemap, path)?;
    Ok(view)
}

#[cfg(not(verus_keep_ghost))]
fn register_origins(
    source: &str,
    rows: &[Value],
    origins: &mut BTreeMap<String, FileOrigin>,
) -> Result<()> {
    for (index, row) in rows.iter().enumerate() {
        let pointer = format!("/files/{index}");
        let name = row["path"]
            .as_str()
            .ok_or_else(|| format!("{source}#{pointer}/path must be a string"))?;
        if let Some(first) = origins.get(name) {
            return Err(format!(
                "duplicate FILEMAP path {name}: {}#{} and {source}#{pointer}",
                first.path, first.pointer
            ));
        }
        origins.insert(
            name.into(),
            FileOrigin {
                path: source.into(),
                pointer,
            },
        );
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn from_documents(
    path: &str,
    documents: &BTreeMap<String, Value>,
    tree: Option<&BTreeMap<String, TreeMode>>,
    projects_path: Option<&str>,
    config_path: Option<&str>,
) -> Result<FilemapView> {
    let (parent, _) = path.rsplit_once('/').unwrap_or(("", path));
    let siblings = documents
        .keys()
        .filter(|source| {
            let (directory, name) = source.rsplit_once('/').unwrap_or(("", source.as_str()));
            source.as_str() != path && directory == parent && matches_filemap(name)
        })
        .cloned()
        .collect();
    compose_filemap(
        path,
        siblings,
        |source| {
            documents
                .get(source)
                .cloned()
                .ok_or_else(|| format!("missing FILEMAP {source}"))
        },
        tree,
        projects_path,
        config_path,
    )
}

/// Read matching files beside the root in lexical order.
#[cfg(not(verus_keep_ghost))]
pub fn read_filemap(directory: &std::path::Path, path: &str) -> Result<Value> {
    read_filemap_view(directory, path, None, None).map(|view| view.filemap)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn read_contract_registries(
    directory: &std::path::Path,
    filemap: &str,
    projects: &str,
    tree: Option<&BTreeMap<String, TreeMode>>,
) -> Result<(Value, Value)> {
    let view = read_filemap_view(directory, filemap, Some(projects), tree)?;
    Ok((view.filemap, view.projects.ok_or("missing projects view")?))
}

#[cfg(not(verus_keep_ghost))]
fn read_filemap_view(
    directory: &std::path::Path,
    path: &str,
    projects: Option<&str>,
    tree: Option<&BTreeMap<String, TreeMode>>,
) -> Result<FilemapView> {
    use std::path::Path;
    crate::inputs::checked_path(directory, path)?;
    let parent = Path::new(path).parent().unwrap_or(Path::new(""));
    let mut siblings = Vec::new();
    for entry in std::fs::read_dir(directory.join(parent))
        .map_err(|e| format!("{}: {e}", parent.display()))?
    {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if !matches_filemap(name) {
            continue;
        }
        let source = parent.join(name).to_string_lossy().into_owned();
        if source == path {
            continue;
        }
        let kind = entry.file_type().map_err(|e| format!("{source}: {e}"))?;
        if kind.is_dir() {
            continue;
        }
        if !kind.is_file() {
            return Err(format!("{source}: expected a regular JSON file"));
        }
        siblings.push(source);
    }
    siblings.sort();
    compose_filemap(
        path,
        siblings,
        |source| {
            if tree.is_some_and(|entries| {
                !matches!(
                    entries.get(source),
                    Some(TreeMode::Regular | TreeMode::Executable)
                )
            }) {
                return Err(format!("{source}: missing regular candidate registry"));
            }
            let bytes = std::fs::read(crate::inputs::checked_path(directory, source)?)
                .map_err(|e| format!("{source}: {e}"))?;
            crate::wire::json(&bytes).map_err(|e| format!("{source}: {e}"))
        },
        tree,
        projects,
        None,
    )
}

/// Compose the scoped CI endpoint from the exact documents supplied by its Git reader.
#[cfg(not(verus_keep_ghost))]
pub fn filemap_view(input: impl std::io::Read) -> Result<Value> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        path: String,
        projects_path: Option<String>,
        config_path: Option<String>,
        #[serde(deserialize_with = "crate::wire::strict_value")]
        documents: BTreeMap<String, Value>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    serde_json::to_value(from_documents(
        &query.path,
        &query.documents,
        None,
        query.projects_path.as_deref(),
        query.config_path.as_deref(),
    )?)
    .map_err(|e| e.to_string())
}

/// Resolve reservations against the caller's fixed Git tree inventory.
#[cfg(not(verus_keep_ghost))]
pub fn filemap_tree_view(input: impl std::io::Read) -> Result<Value> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        path: String,
        projects_path: Option<String>,
        config_path: Option<String>,
        #[serde(deserialize_with = "crate::wire::strict_value")]
        documents: BTreeMap<String, Value>,
        #[serde(deserialize_with = "crate::wire::strict_value")]
        tree: BTreeMap<String, TreeMode>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    schema::literal_path(&query.path)?;
    for path in query.tree.keys() {
        schema::literal_path(path).map_err(|e| format!("tree: {e}"))?;
    }
    serde_json::to_value(from_documents(
        &query.path,
        &query.documents,
        Some(&query.tree),
        query.projects_path.as_deref(),
        query.config_path.as_deref(),
    )?)
    .map_err(|e| e.to_string())
}

/// A trace describes generated bytes, not whether an agent obeyed the rule.
#[cfg(not(verus_keep_ghost))]
fn check_rule(
    trace: &Value,
    repository: &str,
    rule: &str,
    digest: &str,
    registered: impl Fn(&str) -> bool,
) -> Result<()> {
    if !trace.is_object() {
        return Err("missing rules_trace".into());
    }
    let catalog = &trace["source"];
    if repository != "chrono-harness/chrono-harness-instructions" {
        return Err(format!("wrong rule repository {repository}"));
    }
    let filename = match catalog["locale"].as_str() {
        Some("en") => "rules.en.json",
        Some("zh-CN") => "rules.json",
        _ => return Err("unknown rule source locale".into()),
    };
    let published =
        format!("https://raw.githubusercontent.com/{repository}/published-rules/{filename}");
    let embedded = format!("embedded:{filename}");
    if (catalog["url"] != published && catalog["url"] != embedded)
        || !catalog["sha256"]
            .as_str()
            .is_some_and(crate::wire::is_digest)
    {
        return Err("wrong rule source or missing catalog digest".into());
    }
    for key in ["selection", "guide"] {
        let document = &trace[key];
        if !document["path"].as_str().is_some_and(&registered)
            || !document["sha256"]
                .as_str()
                .is_some_and(crate::wire::is_digest)
        {
            return Err(format!("invalid {key} registration or digest"));
        }
    }
    if trace["guide"]["state"] != "current" {
        return Err("guide is not current".into());
    }
    let mut matching = trace["rules"]
        .as_array()
        .ok_or("missing rules")?
        .iter()
        .filter(|record| record["id"] == rule);
    let record = matching.next().ok_or("missing rule")?;
    if matching.next().is_some() {
        return Err("ambiguous rule identity".into());
    }
    if record["selected"] != true {
        return Err("rule not selected".into());
    }
    if !crate::wire::is_digest(digest) || record["sha256"] != digest {
        return Err("rule sha256 mismatch".into());
    }
    Ok(())
}

/// The catalog reader supplies fixed identities and the original documents.
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct BindingQuery {
    repository: String,
    commit: String,
    path: String,
    bindings_path: String,
    #[serde(default, deserialize_with = "crate::wire::strict_value")]
    rules_trace: Value,
    #[serde(deserialize_with = "crate::wire::strict_value")]
    documents: BTreeMap<String, Value>,
    #[serde(deserialize_with = "crate::wire::strict_value")]
    tree: BTreeMap<String, TreeMode>,
    criteria: Option<Vec<String>>,
    base: Option<Box<BindingQuery>>,
    #[serde(default)]
    successors: Vec<Successor>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct Successor {
    from: String,
    to: Vec<String>,
    reason: String,
}

/// Match unchanged obligations by owner, requirement and content, never array position.
#[cfg(not(verus_keep_ghost))]
fn criterion_scope(query: &BindingQuery) -> Result<BTreeMap<String, String>> {
    let mut scope = BTreeMap::new();
    let owner = query
        .repository
        .strip_prefix("chrono-harness/chrono-harness-")
        .ok_or("invalid repository")?;
    let version = format!("@{}:criterion:", query.commit);
    for id in query.criteria.as_ref().ok_or("expected fixed criteria")? {
        let (req, label) = id
            .split_once(&version)
            .ok_or_else(|| format!("criteria: wrong version for {id}"))?;
        if !req.split_once('/').is_some_and(|(product, name)| {
            product == owner
                && !name.is_empty()
                && name
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        }) || label.len() != 40
            || facts::full_oid(label).is_err()
        {
            return Err(format!("criteria: invalid endpoint {id}"));
        }
        if scope.insert(format!("{req}:{label}"), id.clone()).is_some() {
            return Err(format!("criteria: duplicate endpoint {id}"));
        }
    }
    Ok(scope)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
struct BoundGraph {
    nodes: Vec<Value>,
    edges: Vec<Value>,
    gaps: BTreeMap<String, Vec<String>>,
    // A file or rule endpoint excludes its commit so unrelated commits do not change obligations.
    endpoints: BTreeMap<String, BTreeSet<(String, String, String, Option<String>)>>,
}

#[cfg(not(verus_keep_ghost))]
impl BoundGraph {
    fn missing(&mut self, id: &str, reason: String) {
        self.gaps.entry(id.to_owned()).or_default().push(reason);
    }
}

#[cfg(not(verus_keep_ghost))]
fn reconcile(
    query: &BindingQuery,
    now: &BTreeMap<String, String>,
    current: &mut BoundGraph,
) -> Result<Value> {
    let mut added = Vec::new();
    let mut removed = BTreeSet::new();
    let mut changed = Vec::new();
    let mut prior_gaps = BTreeMap::new();
    if let Some(base) = query.base.as_deref() {
        if base.repository != query.repository || base.base.is_some() || !base.successors.is_empty()
        {
            return Err("expected a single base for the same repository".into());
        }
        let before = criterion_scope(base)?;
        let old = binding_graph(base, Some(&before))?;
        prior_gaps = old.gaps;
        for (key, id) in now {
            if let Some(previous) = before.get(key) {
                if old.endpoints.get(previous) != current.endpoints.get(id) {
                    changed.push(id);
                    for (kind, _, path, _) in old.endpoints.get(previous).into_iter().flatten() {
                        let retained = current.endpoints.get(id).is_some_and(|rows| {
                            rows.iter().any(|(role, _, key, _)| {
                                role == kind && (role != "rule" || key == path)
                            })
                        });
                        if !retained {
                            current
                                .missing(id, format!("lost {kind} binding {path} from {previous}"));
                        }
                    }
                }
            } else {
                added.push(id);
            }
        }
        for (key, id) in &before {
            if !now.contains_key(key) {
                removed.insert(id.clone());
            }
        }
    }
    let targets: BTreeSet<_> = now.values().collect();
    let mut mapped = BTreeSet::new();
    for mapping in &query.successors {
        if !removed.contains(&mapping.from)
            || !mapped.insert(mapping.from.clone())
            || mapping.reason.trim().is_empty()
            || mapping.to.iter().collect::<BTreeSet<_>>().len() != mapping.to.len()
        {
            return Err(format!(
                "invalid or duplicate disposition for {}",
                mapping.from
            ));
        }
        for id in &mapping.to {
            if !targets.contains(id) {
                return Err(format!("unknown successor {id} for {}", mapping.from));
            }
            if current.gaps.contains_key(id) {
                current.missing(
                    &mapping.from,
                    format!("successor {id} has unresolved bindings"),
                );
            }
        }
    }
    for id in removed.difference(&mapped) {
        current.missing(id, "missing retirement or successor".into());
    }
    Ok(
        serde_json::json!({"added":added, "removed":removed, "changed":changed,
        "successors":query.successors, "base_gaps":prior_gaps, "gaps":current.gaps}),
    )
}

#[cfg(not(verus_keep_ghost))]
pub fn criterion_bindings(input: impl std::io::Read) -> Result<Value> {
    let query: BindingQuery = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let scope = if query.criteria.is_some() || query.base.is_some() || !query.successors.is_empty()
    {
        Some(criterion_scope(&query)?)
    } else {
        None
    };
    let mut graph = binding_graph(&query, scope.as_ref())?;
    let mut fragment = serde_json::json!({"schema":"chrono-concepts/v1","repository":query.repository,
        "commit":query.commit,"nodes":graph.nodes,"edges":graph.edges});
    if let Some(scope) = scope {
        fragment["coverage"] = reconcile(&query, &scope, &mut graph)?;
    }
    Ok(fragment)
}

#[cfg(not(verus_keep_ghost))]
fn binding_graph(
    query: &BindingQuery,
    scope: Option<&BTreeMap<String, String>>,
) -> Result<BoundGraph> {
    use serde::Deserialize;
    use serde_json::json;
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Binding<'a> {
        requirement: &'a str,
        criterion: &'a str,
        path: &'a str,
        kind: &'a str,
        owner: &'a str,
        #[serde(default)]
        trace: Option<&'a str>,
    }
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Rule<'a> {
        requirement: &'a str,
        criterion: &'a str,
        rule: &'a str,
        kind: &'a str,
        repository: &'a str,
        sha256: &'a str,
    }
    facts::full_oid(&query.commit)?;
    let valid_id = |s: &str| {
        !s.is_empty()
            && s.split('-').all(|part| {
                !part.is_empty()
                    && part
                        .bytes()
                        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
            })
    };
    let product = query
        .repository
        .strip_prefix("chrono-harness/chrono-harness-")
        .filter(|s| valid_id(s))
        .ok_or("invalid repository")?;
    let regular = |path: &str| {
        matches!(
            query.tree.get(path),
            Some(TreeMode::Regular | TreeMode::Executable)
        )
    };
    for path in query.tree.keys() {
        schema::literal_path(path).map_err(|e| format!("tree: {e}"))?;
    }
    for path in query.documents.keys() {
        if !regular(path) {
            return Err(format!("{path}: missing regular registry document in tree"));
        }
    }
    let parent = std::path::Path::new(&query.path).parent();
    for path in query.tree.keys() {
        let file = std::path::Path::new(path);
        if file.parent() == parent
            && file
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(matches_filemap)
            && !query.documents.contains_key(path)
        {
            return Err(format!("{path}: missing FILEMAP fragment"));
        }
    }
    let links = &query.bindings_path;
    let bindings = query
        .documents
        .get(links)
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{links}: expected binding array"))?;
    let mut view = from_documents(&query.path, &query.documents, Some(&query.tree), None, None)?;
    let files =
        schema::array(&view.filemap["files"]).map_err(|e| format!("{}#/files: {e}", query.path))?;
    if view.file_origins.is_empty() {
        register_origins(&query.path, files, &mut view.file_origins)?;
    }
    let rows: BTreeMap<_, _> = files
        .iter()
        .filter_map(|row| Some((row["path"].as_str()?, row)))
        .collect();
    let mut nodes = BTreeMap::new();
    let mut edges = Vec::new();
    let mut seen = BTreeMap::new();
    let mut rules = Vec::new();
    let mut consumers = BTreeSet::new();
    let mut graph = BoundGraph::default();
    for (i, row) in bindings.iter().enumerate() {
        let locator = format!("{links}#/{i}");
        let current = format!(
            "{}@{}:criterion:{}",
            row["requirement"].as_str().unwrap_or("?"),
            query.commit,
            row["criterion"].as_str().unwrap_or("?")
        );
        let result = (|| -> Result<()> {
            let (requirement, criterion, kind, key, owner, rule_digest, contract) =
                if row["kind"] == "rule" {
                    let Rule {
                        requirement,
                        criterion,
                        kind,
                        rule,
                        repository,
                        sha256,
                    } = Rule::deserialize(row).map_err(|e| format!("{locator}: {e}"))?;
                    (
                        requirement,
                        criterion,
                        kind,
                        rule,
                        repository,
                        Some(sha256),
                        None,
                    )
                } else {
                    let Binding {
                        requirement,
                        criterion,
                        kind,
                        path,
                        owner,
                        trace,
                    } = Binding::deserialize(row).map_err(|e| format!("{locator}: {e}"))?;
                    if row.get("trace").is_some()
                        && (kind != "source" || trace.is_none_or(|s| s.trim().is_empty()))
                    {
                        return Err(format!(
                            "{locator}: trace requires a nonempty source contract"
                        ));
                    }
                    (requirement, criterion, kind, path, owner, None, trace)
                };
            if !requirement
                .split_once('/')
                .is_some_and(|(p, id)| p == product && valid_id(id))
            {
                return Err(format!(
                    "{locator}: invalid local requirement {requirement}"
                ));
            }
            if criterion.len() != 40 || facts::full_oid(criterion).is_err() {
                return Err(format!("{locator}: invalid criterion label {criterion}"));
            }
            let condition = format!("{requirement}@{}:criterion:{criterion}", query.commit);
            if scope
                .as_ref()
                .is_some_and(|entries| !entries.contains_key(&format!("{requirement}:{criterion}")))
            {
                return Err(format!("{locator}: stale binding {condition}"));
            }
            let relation = binding_relation(kind)
                .ok_or_else(|| format!("{locator}: unsupported kind {kind}"))?;
            if let Some(previous) = seen.insert((requirement, criterion, key, kind), i) {
                return Err(format!(
                    "{locator}: duplicate binding for {condition} {key} with {links}#/{previous}"
                ));
            }
            if let Some(sha256) = rule_digest {
                let (rule, repository) = (key, owner);
                let trace = &query.rules_trace;
                let context = format!("{locator}: {condition} rule {rule}");
                if !rule.split('.').all(valid_id) {
                    return Err(format!("{context}: invalid rule ID"));
                }
                check_rule(trace, repository, rule, sha256, |p| {
                    regular(p) && rows.contains_key(p)
                })
                .map_err(|e| format!("{context}: {e}"))?;
                let id = nodes.entry((kind, rule)).or_insert_with(|| {
                    let id = format!(
                        "{product}@{}:rule:registration:{sha256}:{rule}",
                        query.commit
                    );
                    (
                        id,
                        json!({"kind":kind,"stage":"registration","instance":sha256,"key":rule,
                        "source":locator,"repository":repository,"catalog":trace["source"],
                        "selection":trace["selection"],"guide":trace["guide"],"use":"unknown"}),
                    )
                });
                rules.push(((requirement, criterion), context));
                graph
                    .endpoints
                    .entry(condition.clone())
                    .or_default()
                    .insert((kind.into(), sha256.into(), rule.into(), None));
                edges
                    .push(json!({"from":condition,"to":id.0,"relation":relation,"source":locator}));
                return Ok(());
            }
            let path = key;
            let origin = view.file_origins.get(path).ok_or_else(|| {
                format!(
                    "{locator}: {}#/files has no registration for {path}",
                    query.path
                )
            })?;
            let source = format!("{}#{}", origin.path, origin.pointer);
            if !regular(path) {
                return Err(format!("{locator}: {source} missing regular file {path}"));
            }
            if owner.is_empty() || owner.contains(':') || rows[path]["owner"] != owner {
                return Err(format!(
                    "{locator}: owner {owner} disagrees with {source}/owner for {path}"
                ));
            }
            let id = nodes.entry((kind, path)).or_insert_with(|| {
                let id = format!("{product}@{}:{kind}:registration:{owner}:{path}",query.commit);
                (id, json!({"kind":kind,"stage":"registration","instance":owner,"key":path,"source":source}))
            });
            if kind != "document" {
                consumers.insert((requirement, criterion));
                graph
                    .endpoints
                    .entry(condition.clone())
                    .or_default()
                    .insert((
                        kind.into(),
                        owner.into(),
                        path.into(),
                        contract.map(str::to_owned),
                    ));
            }
            let mut edge = json!({"from":id.0,"to":condition,"relation":relation,"source":locator});
            if let Some(contract) = contract {
                edge["trace"] = json!(contract);
            }
            edges.push(edge);
            Ok(())
        })();
        if let Err(reason) = result {
            if scope.is_none() {
                return Err(reason);
            }
            graph.missing(&current, reason);
        }
    }
    if let Some(scope) = scope {
        for id in scope.values() {
            if !graph
                .endpoints
                .get(id)
                .is_some_and(|items| items.iter().any(|(kind, _, _, _)| kind != "rule"))
            {
                graph.missing(
                    id,
                    format!("{links}: missing file binding beyond documentation"),
                );
            }
        }
    } else {
        for (key, context) in rules {
            if !consumers.contains(&key) {
                return Err(format!(
                    "{context}: missing file binding beyond documentation"
                ));
            }
        }
    }
    graph.nodes = nodes.into_values().map(|(_, node)| node).collect();
    graph.edges = edges;
    Ok(graph)
}

#[cfg(not(verus_keep_ghost))]
pub struct Registrations {
    entry_path: String,
    effective_path: String,
    selection: Option<serde_json::Value>,
    entry: Value,
    pub(crate) config: Value,
    pub(crate) source_config_digest: String,
    environment_definitions: BTreeMap<String, Value>,
    pub(crate) judges: Value,
    pub(crate) projects: Value,
    pub(crate) filemap: Value,
    pub(crate) file_origins: BTreeMap<String, FileOrigin>,
    reservation_declarations: Option<Value>,
    pub(crate) workflow: Value,
    pub(crate) fragment_definitions: Origins,
    pub(crate) fragment_retirements: BTreeMap<(String, String), (String, Value)>,
    pub(crate) historical: BTreeMap<String, Vec<(String, Value)>>,
    pub(crate) original_schemas: BTreeMap<String, (String, u64)>,
}
#[cfg(not(verus_keep_ghost))]
/// Validate a caller's fixed registry documents and identify the admitted configuration.
pub fn check_documents(input: impl std::io::Read) -> Result<String> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        entry: String,
        documents: BTreeMap<String, Value>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let registered = Registrations::load(&query.documents, &query.entry)?;
    Ok(registered.effective_config_path().to_owned())
}

#[cfg(not(verus_keep_ghost))]
impl Registrations {
    pub fn load(v: &BTreeMap<String, Value>, config_path: &str) -> Result<Self> {
        Self::load_selected(v, config_path, None, || {
            Err("reserved_files requires filemap-tree-view-v1 with a fixed Git tree".into())
        })
    }

    pub(crate) fn load_selected(
        v: &BTreeMap<String, Value>,
        config_path: &str,
        selection: Option<&Value>,
        read_tree: impl FnOnce() -> Result<BTreeMap<String, TreeMode>>,
    ) -> Result<Self> {
        let identity = facts::selected_registry_identity(v, config_path, selection)
            .map_err(|e| format!("configuration selection: {e}"))?;
        let config = v
            .get(&identity.effective_path)
            .ok_or("missing effective config")?
            .clone();
        schema::config(&config).map_err(|e| format!("config: {}: {e}", identity.effective_path))?;
        let platform = identity
            .selection
            .as_ref()
            .and_then(|s| s["platform"].as_str());
        for input in config["environment"]["inputs"].as_array().unwrap() {
            if let Some(alias) = input.get("system_alias") {
                crate::system_alias::SystemAlias::parse(alias, platform)
                    .map_err(|e| format!("config: {}: {e}", input["location"]))?;
            }
            if input.get("xcrun_tool").is_some()
                && !matches!(platform, Some("macos-aarch64" | "macos-x86_64"))
            {
                return Err(format!(
                    "Xcode tool requires a selected macOS platform: {}",
                    input["location"]
                ));
            }
            if let Some(alias) = input.get("sdk_alias") {
                crate::sdk_alias::SdkAlias::parse(alias)?
                    .bind_platform(platform)
                    .map_err(|e| format!("config: {}: {e}", input["location"]))?;
            }
        }
        let get = |k: &str| -> Result<Value> {
            registered_document(config["registries"][k].as_str(), |path| v.get(path))
                .cloned()
                .map_err(String::from)
        };
        let map_path = config["registries"]["filemap"]
            .as_str()
            .ok_or("missing registry path")?;
        let projects_path = config["registries"]["projects"]
            .as_str()
            .ok_or("missing projects registry path")?;
        // A standalone host names the unit policy in canonical_check.profile.
        // The host configuration and the check policy retain their separate schemas.
        let standalone_path = config["canonical_check"]["profile"]
            .as_str()
            .filter(|path| {
                config.get("execution_units").is_none()
                    && v.get(*path)
                        .is_some_and(|doc| doc["schema"] == "chrono-ci-check/v3")
            });
        let reservation_declarations = v.get(map_path).and_then(|doc| doc.get("reserved_files"));
        let tree = reservation_declarations.map(|_| read_tree()).transpose()?;
        let view = from_documents(
            map_path,
            v,
            tree.as_ref(),
            Some(projects_path),
            Some(standalone_path.unwrap_or(&identity.effective_path)),
        )?;
        let merged_config = if standalone_path.is_some() {
            let mut host = config.clone();
            crate::input_coverage::apply_project_declarations(
                &mut host,
                &identity.effective_path,
                &view.test_input_closures,
            )?;
            host
        } else {
            view.config.ok_or("missing effective config")?
        };
        let mut workflow = get("workflow")?;
        if !view.fragment_retirements.is_empty() {
            let rows = workflow["retirements"]
                .as_array_mut()
                .ok_or("workflow retirements must be an array")?;
            for ((kind, id), (_, row)) in &view.fragment_retirements {
                if rows.iter().any(|r| r["kind"] == *kind && r["id"] == *id) {
                    return Err(format!(
                        "duplicate workflow and fragment retirement {kind}:{id}"
                    ));
                }
                rows.push(row.clone());
            }
        }
        let mut s = Self {
            fragment_definitions: view.definitions,
            fragment_retirements: view.fragment_retirements,
            entry: v[config_path].clone(),
            entry_path: identity.entry_path,
            effective_path: identity.effective_path,
            selection: identity.selection,
            judges: get("judges")?,
            projects: view.projects.ok_or("missing projects registry")?,
            filemap: view.filemap,
            file_origins: view.file_origins,
            reservation_declarations: reservation_declarations.cloned(),
            workflow,
            environment_definitions: Self::environment_definitions(&config["environment"]),
            config: merged_config,
            source_config_digest: crate::wire::digest(&config)?,
            historical: BTreeMap::new(),
            original_schemas: Self::schemas_selected(v, config_path, selection)?,
        };
        for (name, v, check) in [
            (
                "judges",
                &s.judges,
                schema::judges as fn(&Value) -> Result<()>,
            ),
            ("projects", &s.projects, schema::projects),
            ("filemap", &s.filemap, schema::filemap),
            ("workflow", &s.workflow, schema::workflow),
        ] {
            check(v).map_err(|e| {
                if name == "judges" && config["schema_version"] == 5 {
                    format!("{name}: {}: {e}", config["registries"][name])
                } else {
                    format!("{name}: {e}")
                }
            })?;
        }
        s.require_versions(true)?;
        schema::version_consumers(s.config(), s.projects())?;
        s.filemap = crate::select_filemap(&s.filemap, Some(&s.effective_path))?;
        crate::execution::scheduling(s.filemap(), s.projects(), &s.config()["artifacts"])?;
        Ok(s)
    }
    // verus-boundary b6fdf4e0a10485b6204958354ba5d501736937243b0afc27e1aeaf2f05334922 Read both JSON versions and format their locations around the verified rejection reason.
    pub(crate) fn require_versions(&self, historical: bool) -> Result<()> {
        let config = &self.config["schema_version"];
        let judges = &self.judges["schema_version"];
        schema::admit_registry_pair(config.as_u64(), judges.as_u64(), historical).map_err(
            |reason| {
                format!(
                    "{}#/schema_version={config}, {}#/schema_version={judges}: {reason}",
                    self.effective_path, self.config["registries"]["judges"]
                )
            },
        )
    }

    /// Keep original shards and root declarations for a document-only consumer.
    /// Materialize only the rows admitted from this endpoint's reserved paths.
    pub fn documents_for_routes(
        &self,
        mut originals: BTreeMap<String, Value>,
    ) -> Result<BTreeMap<String, Value>> {
        if let Some(reservations) = &self.reservation_declarations {
            let path = schema::string(&self.config()["registries"]["filemap"])?;
            let root = originals.get_mut(path).ok_or("missing original FILEMAP")?;
            let fields = root.as_object_mut().ok_or("invalid original FILEMAP")?;
            if fields.remove("reserved_files").as_ref() != Some(reservations) {
                return Err(
                    "original FILEMAP reservations differ from the admitted endpoint".into(),
                );
            }
            let files = fields
                .get_mut("files")
                .and_then(Value::as_array_mut)
                .ok_or("missing original FILEMAP files")?;
            for row in schema::array(&self.filemap()["files"])? {
                let name = schema::string(&row["path"])?;
                if self.file_origins.get(name).is_some_and(|origin| {
                    origin.path == path && origin.pointer.starts_with("/reserved_files/")
                }) {
                    files.push(row.clone());
                }
            }
        }
        Ok(originals)
    }

    pub(crate) fn validate_reservation_delta(
        &self,
        current: &Self,
        read_delta: impl FnOnce() -> Result<Vec<crate::wire::Delta>>,
    ) -> Result<()> {
        if self.reservation_declarations != current.reservation_declarations {
            for change in read_delta()? {
                if [self, current].iter().any(|registry| {
                    registry
                        .file_origins
                        .get(&change.path)
                        .is_some_and(|origin| origin.pointer.starts_with("/reserved_files/"))
                }) {
                    return Err(format!(
                        "changed reserved path {} requires unchanged base declarations",
                        change.path
                    ));
                }
            }
        }
        Ok(())
    }

    fn environment_definitions(environment: &Value) -> BTreeMap<String, Value> {
        let inherited: BTreeSet<_> = environment["inherit"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .collect();
        let fixed = environment["values"].as_object().unwrap();
        let credentials: BTreeSet<_> = environment["credential_environment"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect();
        inherited
            .iter()
            .copied()
            .chain(fixed.keys().map(String::as_str))
            .map(|key| {
                (
                    format!("environment:{key}"),
                    serde_json::json!({
                        "inherit": inherited.contains(key),
                        "value": fixed.get(key),
                        "credential": credentials.contains(key),
                    }),
                )
            })
            .collect()
    }
    /// Structurally validated values; semantic admissibility is still registration policy.
    // verus-boundary 4a85f4dccc18e3ed4d2f258d39e384b186048d04f250836506370f88026db427 Borrow the validated JSON configuration for downstream policy readers.
    pub fn config(&self) -> &Value {
        &self.config
    }
    /// Stable CLI/profile entry identity supplied by the caller.
    // verus-boundary 67b150081589aa395172823802246004ec7b61c7c182bfc790ebed6a83361185 Return the caller's stored entry path without resolving a platform.
    pub fn entry_path(&self) -> &str {
        &self.entry_path
    }
    // verus-boundary df6cb494e392ff397a33232fec9021359bc811250ebc6472d92a291b90b602b7 Expose the original entry JSON without substituting its selected document.
    pub fn entry(&self) -> &Value {
        &self.entry
    }
    /// Direct policy path selected for this endpoint.
    // verus-boundary a523483769286c719508e610a9fceffe5429f6daab70793cc082d2254edce99f Borrow the path already resolved by the configuration identity provider.
    pub fn effective_config_path(&self) -> &str {
        &self.effective_path
    }
    /// Selector binding metadata, when the entry was a platform map.
    // verus-boundary 6ffe9588b4f744ae63896d5b25b526e01b3aef6b5fdd5aa5c45e3b771b73a092 Borrow the optional platform metadata from the identity response.
    pub fn selection(&self) -> Option<&Value> {
        self.selection.as_ref()
    }
    pub(crate) fn schemas_selected(
        v: &BTreeMap<String, Value>,
        config_path: &str,
        selection: Option<&Value>,
    ) -> Result<BTreeMap<String, (String, u64)>> {
        let effective =
            facts::selected_registry_identity(v, config_path, selection)?.effective_path;
        let config = v.get(&effective).ok_or("missing effective config")?;
        let mut out = BTreeMap::new();
        for key in ["config", "projects", "filemap", "judges", "workflow"] {
            let (path, version) = original_schema(
                key,
                &effective,
                config["registries"][key].as_str(),
                |path| v.get(path).and_then(|doc| doc["schema_version"].as_u64()),
            )?;
            out.insert(key.into(), (path.into(), version));
        }
        Ok(out)
    }
    /// Fixed original schema identities, before an explicit historical decoder.
    // verus-boundary 8d2e0521876a5d68214bd0266d68eb81bbc7ecfb6e8f3b2b9f45af6e60b0bb74 Borrow the stored schema records for the historical impact response.
    pub fn original_schemas(&self) -> &BTreeMap<String, (String, u64)> {
        &self.original_schemas
    }
    /// Public FILEMAP projection. Historical definitions contribute node identities.
    pub fn filemap_view(&self) -> Value {
        serde_json::json!({
            "path": self.config()["registries"]["filemap"],
            "filemap": self.filemap(),
            "nodes": self.nodes(),
        })
    }
    /// Provide interpreted documents for changed registry paths. The classifier
    /// selects its semantic inputs and reads any additional named Git blobs.
    pub fn classification_view(&self, changed: &BTreeSet<&str>) -> Value {
        let paths = &self.config()["registries"];
        let mut surfaces = BTreeMap::new();
        for file in self.filemap()["files"].as_array().unwrap() {
            let path = file["path"].as_str().unwrap();
            if changed.contains(path) {
                surfaces.entry(path).or_insert(&file["surface"]);
            }
        }
        let documents: BTreeMap<_, _> = [
            (self.effective_config_path(), self.config()),
            (paths["judges"].as_str().unwrap(), self.judges()),
            (paths["projects"].as_str().unwrap(), self.projects()),
            (paths["filemap"].as_str().unwrap(), self.filemap()),
            (paths["workflow"].as_str().unwrap(), self.workflow()),
        ]
        .into_iter()
        .filter(|(path, _)| changed.contains(path))
        .collect();
        serde_json::json!({
            "endpoint": {"workflow":paths["workflow"], "surfaces":surfaces,
                         "semantic_fields":self.config()["semantic_fields"]},
            "documents":documents, "warning_code":self.workflow()["mixed_change"]["code"],
        })
    }
    // verus-boundary b286fc91b8aa887ff7112e2095b78e1ab33b35aab045ab99db6ca949e09c8a48 Borrow the validated JSON judge registry for protocol consumers.
    pub fn judges(&self) -> &Value {
        &self.judges
    }
    // verus-boundary c349cde4665e926427c64597c15eeeb0cc503fe00c3dd5bffdfa917423d327b7 Forward the composed JSON project registry to execution consumers.
    pub fn projects(&self) -> &Value {
        &self.projects
    }
    // verus-boundary be8ba16e4ef24e8c77b4d11dc94e9a3152259b2fc44763690257c447b2505ba7 Borrow the selected JSON filemap for downstream project and route views.
    pub fn filemap(&self) -> &Value {
        &self.filemap
    }
    // verus-boundary 92a991e6dd13fb4bf9c1df9a9f659b58634182eb53de499fc6829149d173f254 Forward the admitted workflow document to protocol consumers.
    pub fn workflow(&self) -> &Value {
        &self.workflow
    }
    pub fn nodes(&self) -> BTreeSet<String> {
        self.node_data().into_keys().collect()
    }
    pub fn test_bindings(&self) -> BTreeMap<String, Vec<crate::execution::TestBinding>> {
        let mut bindings =
            crate::execution::test_bindings(&self.projects).expect("validated test bindings");
        for (test, definitions) in self
            .historical
            .iter()
            .filter(|(id, _)| id.starts_with("test:"))
        {
            for (owner, row) in definitions {
                if let Some(operation) = row["actions"]["execute"]["operation"].as_str() {
                    bindings
                        .entry(test.clone())
                        .or_default()
                        .push(crate::execution::TestBinding {
                            owner: owner.clone(),
                            action: "execute".into(),
                            operation: operation.into(),
                        });
                }
            }
        }
        // An incomplete or ambiguous original definition must never turn a
        // remaining valid definition into a uniquely executable alias.
        let nodes = self.node_data();
        bindings.retain(|test, bindings| {
            bindings_complete(nodes[test].definitions.len(), bindings.len())
        });
        bindings
    }
    pub(crate) fn test_operations(&self) -> BTreeMap<String, Vec<String>> {
        self.test_bindings()
            .into_iter()
            .map(|(test, bindings)| {
                (
                    test,
                    bindings
                        .into_iter()
                        .map(|binding| binding.operation)
                        .collect(),
                )
            })
            .collect()
    }
    /// The authoritative node inventory. Every definition is retained, including alias collisions.
    /// Values borrow immutable validated data; only `NodeView::unique` resolves a single definition.
    pub fn node_data(&self) -> BTreeMap<String, NodeView<'_>> {
        let mut nodes: BTreeMap<String, NodeView<'_>> = BTreeMap::new();
        let bindings =
            crate::execution::test_bindings(&self.projects).expect("validated test bindings");
        for (prefix, kind, value, key, id) in [
            ("file", NodeKind::File, &self.filemap, "files", "path"),
            (
                "project",
                NodeKind::Project,
                &self.projects,
                "projects",
                "id",
            ),
            ("script", NodeKind::Script, &self.projects, "scripts", "id"),
            (
                "input",
                NodeKind::Input,
                &self.config["environment"],
                "inputs",
                "id",
            ),
            ("judge", NodeKind::Judge, &self.judges, "judges", "id"),
            ("tool", NodeKind::Tool, &self.config, "tools", "id"),
        ] {
            for row in value[key].as_array().unwrap() {
                let identity = format!("{prefix}:{}", row[id].as_str().unwrap());
                let definition = NodeDefinition {
                    identity: identity.clone(),
                    value: row,
                };
                nodes.insert(
                    identity.clone(),
                    NodeView {
                        kind,
                        definitions: vec![definition.clone()],
                    },
                );
                for (test, _) in bindings
                    .iter()
                    .filter(|(_, binding)| binding.iter().any(|binding| binding.owner == identity))
                {
                    nodes
                        .entry(test.clone())
                        .or_insert_with(|| NodeView {
                            kind: NodeKind::Test,
                            definitions: vec![],
                        })
                        .definitions
                        .push(definition.clone());
                }
            }
        }
        // Only hosts that address a check operation need its new graph role.
        // A reference selects a declaration; it cannot define the operation.
        let closure = &self.config["input_closure"];
        let project_edges = self.filemap["project_edges"].as_array().unwrap();
        let referenced: BTreeSet<_> =
            [closure.get("bindings"), closure["coverage"].get("required")]
                .into_iter()
                .flatten()
                .filter_map(Value::as_array)
                .flatten()
                .filter_map(|row| row["consumer"].as_str())
                .chain(
                    project_edges
                        .iter()
                        .flat_map(|edge| [edge["from"].as_str(), edge["to"].as_str()])
                        .flatten(),
                )
                .chain(
                    self.filemap["files"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .flat_map(|file| file["edges"].as_array().unwrap())
                        .filter_map(|edge| edge["to"].as_str()),
                )
                .filter_map(|node| node.strip_prefix("operation:"))
                .collect();
        let check = &self.config["canonical_check"];
        for declaration in [check, &check["inputs"]["local"], &check["inputs"]["ci"]] {
            if let Some(operation) = declaration["operation"]
                .as_str()
                .filter(|op| referenced.contains(op))
            {
                let identity = format!("operation:{operation}");
                nodes.insert(
                    identity.clone(),
                    NodeView {
                        kind: NodeKind::Operation,
                        definitions: vec![NodeDefinition {
                            identity,
                            value: declaration,
                        }],
                    },
                );
            }
        }
        for (identity, definition) in &self.environment_definitions {
            nodes.insert(
                identity.clone(),
                NodeView {
                    kind: NodeKind::Environment,
                    definitions: vec![NodeDefinition {
                        identity: identity.clone(),
                        value: definition,
                    }],
                },
            );
        }
        for (identity, definitions) in &self.historical {
            let kind = if identity.starts_with("test:") {
                NodeKind::Test
            } else {
                NodeKind::Script
            };
            let view = nodes.entry(identity.clone()).or_insert_with(|| NodeView {
                kind,
                definitions: vec![],
            });
            for (source, value) in definitions {
                view.definitions.push(NodeDefinition {
                    identity: source.clone(),
                    value,
                });
            }
        }
        nodes
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, serde::Serialize)]
pub struct NodeDefinition<'a> {
    /// Identity of the defining record, e.g. project:t or script:t for the alias test:t.
    pub identity: String,
    pub value: &'a Value,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, serde::Serialize)]
pub struct NodeView<'a> {
    pub kind: NodeKind,
    pub definitions: Vec<NodeDefinition<'a>>,
}
#[cfg(not(verus_keep_ghost))]
impl<'a> NodeView<'a> {
    // verus-boundary 1369950368be1f830561c2750c0791505ebe08ccd3b4a3121f56944d2013e453 Borrow all native JSON node definitions for unique_definition.
    pub fn unique(&self) -> Option<&NodeDefinition<'a>> {
        unique_definition(&self.definitions)
    }
}
