//! Interpreted registration data used when workflow verifies a sealed request.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn retired_owner(test_owner: bool, still_declared: bool) -> (removed: bool)
    ensures removed == (!test_owner && !still_declared),
{ !test_owner && !still_declared }

fn owner_node(id: &[u8], prefix: &[u8]) -> (keep: bool)
    ensures keep == super::verified_path_components::byte_prefix(id@, prefix@),
{
    super::verified_path_components::has_byte_prefix(id, prefix)
}

fn replacement_present<F: FnOnce(&str) -> bool>(replacement: Option<&str>, present: F)
    -> (out: Result<(), &'static str>)
    requires forall|name: &str| #[trigger] present.requires((name,)),
    ensures match replacement {
        None => out == Ok(()),
        Some(name) => (present.ensures((name,), true) && out == Ok(())) ||
            (present.ensures((name,), false) && (out matches Err(e)
                && e@ == "E_RETIREMENT: replacement identity missing"@)),
    },
{
    let Some(name) = replacement else { return Ok(()); };
    replacement_exists(true, present(name))
}

pub fn replacement_exists(declared: bool, found: bool) -> (out: Result<(), &'static str>)
    ensures if declared && !found {
        out matches Err(message) && message@ == "E_RETIREMENT: replacement identity missing"@
    } else { out == Ok::<(), &str>(()) },
{
    if declared && !found { Err("E_RETIREMENT: replacement identity missing") } else { Ok(()) }
}


pub(crate) enum TestChange { Other, Present, Removed }

/// Only baseline test nodes can be ambiguous or removed; candidate membership decides removal.
pub(crate) fn test_change<F>(node: &[u8], present: F) -> (change: TestChange)
    where F: FnOnce() -> bool,
    requires present.requires(()),
    ensures if super::verified_path_components::byte_prefix(node@, seq![b't', b'e', b's', b't', b':']) {
        exists|found: bool| #[trigger] present.ensures((), found)
            && change == (if found { TestChange::Present } else { TestChange::Removed })
    } else { change == TestChange::Other },
{
    let prefix = [b't', b'e', b's', b't', b':'];
    broadcast use vstd::array::group_array_axioms;
    assert(prefix@ =~= seq![b't', b'e', b's', b't', b':']);
    if !super::verified_path_components::has_byte_prefix(node, &prefix) { return TestChange::Other; }
    let found = present();
    assert(present.ensures((), found));
    if found { TestChange::Present } else { TestChange::Removed }
}

/// A removed test can also be ambiguous. Preserve both observations independently.
pub(crate) fn test_reports<A, R, F, G>(
    change: TestChange, definitions: usize, ambiguity: F, retirement: G,
) -> (reports: (Option<A>, Option<R>))
    where F: FnOnce() -> A, G: FnOnce() -> R,
    requires
        change != TestChange::Other && definitions > 1 ==> ambiguity.requires(()),
        change == TestChange::Removed ==> retirement.requires(()),
    ensures
        if change != TestChange::Other && definitions > 1 {
            reports.0 matches Some(a) && ambiguity.ensures((), a)
        } else { reports.0.is_none() },
        if change == TestChange::Removed {
            reports.1 matches Some(r) && retirement.ensures((), r)
        } else { reports.1.is_none() },
{
    if matches!(change, TestChange::Other) { return (None, None); }
    let conflict = if definitions > 1 { Some(ambiguity()) } else { None };
    let removed = if matches!(change, TestChange::Removed) { Some(retirement()) } else { None };
    (conflict, removed)
}

pub(crate) enum Owner { Project, Script, Judge }

/// Historical project and script definitions come from nodes. Judges use registry order.
pub(crate) fn owner_rows<T, F, G>(owner: Owner, nodes: F, judges: G) -> (rows: T)
    where F: FnOnce(&'static str, &'static str, &'static str) -> T, G: FnOnce() -> T,
    requires match owner {
        Owner::Project => nodes.requires(("project", "project:", "projects")),
        Owner::Script => nodes.requires(("script", "script:", "scripts")),
        Owner::Judge => judges.requires(()),
    },
    ensures match owner {
        Owner::Project => nodes.ensures(("project", "project:", "projects"), rows),
        Owner::Script => nodes.ensures(("script", "script:", "scripts"), rows),
        Owner::Judge => judges.ensures((), rows),
    },
{
    match owner {
        Owner::Project => nodes("project", "project:", "projects"),
        Owner::Script => nodes("script", "script:", "scripts"),
        Owner::Judge => judges(),
    }
}

pub(crate) fn workflow_changes<T, F>(unit: bool, omitted: T, analyze: F) -> (changes: T)
    where F: FnOnce() -> T,
    requires !unit ==> analyze.requires(()),
    ensures if unit { changes == omitted } else { analyze.ensures((), changes) },
{
    if unit { omitted } else { analyze() }
}

pub(crate) fn owner_report<T, F>(
    test_owner: bool, still_declared: bool, report: F,
) -> (out: Option<T>)
    where F: FnOnce() -> T,
    requires !test_owner && !still_declared ==> report.requires(()),
    ensures if test_owner || still_declared { out.is_none() }
        else { out matches Some(value) && report.ensures((), value) },
{
    if retired_owner(test_owner, still_declared) { Some(report()) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::wire::Request;
#[cfg(not(verus_keep_ghost))]
use crate::{Registrations, execution, inputs, transition};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 486291c92b24780f143000ba6efa515796909b4525588261c5e360386db7ded7 Forward the decoded workflow request and its two originals to the impact reader.
pub fn query(root: &std::path::Path, input: impl std::io::Read) -> Result<Value, String> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        request: Request,
        #[serde(default)]
        replay: bool,
        originals: [BTreeMap<String, String>; 2],
    }
    let query: Query = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    crate::impact_views::workflow(root, query.request, query.replay, query.originals)
}

#[cfg(not(verus_keep_ghost))]
/// Defer individual declaration errors until workflow reaches the corresponding obligation.
// verus-boundary a0a260b89f8d60d0f0f51323645622447c3ff9fe9d971db6e8c73e23a2413644 Supply owner keys and current registry rows to owner_node, first_match and replacement_present and serialize the workflow reports.
fn tested_changes(old: &Registrations, current: &Registrations) -> Value {
    let before = old.node_data();
    let after = current.node_data();
    let mut ambiguities = BTreeMap::new();
    let mut removed_tests = BTreeMap::new();
    for (node, group) in &before {
        let change = test_change(node.as_bytes(), || after.contains_key(node));
        let (conflict, removed) = test_reports(
            change,
            group.definitions.len(),
            || {
                let ids: Vec<_> = group
                    .definitions
                    .iter()
                    .map(|d| d.identity.clone())
                    .collect();
                json!({
                    "repaired":transition::ambiguity_repaired(current, node, &ids),"definitions":ids
                })
            },
            || transition::validate_test_retirement(old, current, node),
        );
        ambiguities.extend(conflict.map(|report| (node, report)));
        removed_tests.extend(removed.map(|report| (node, report)));
    }
    let mut removed_owners = vec![];
    for owner in [Owner::Project, Owner::Script, Owner::Judge] {
        let (kind, old_rows, rows) = owner_rows(
            owner,
            |kind, prefix, collection| {
                let definitions: Vec<_> = before
                    .iter()
                    .filter(|(id, _)| owner_node(id.as_bytes(), prefix.as_bytes()))
                    .flat_map(|(_, node)| node.definitions.iter().map(|d| d.value))
                    .collect();
                (kind, definitions, &current.projects()[collection])
            },
            || {
                let definitions = old.judges()["judges"].as_array().unwrap().iter().collect();
                ("judge", definitions, &current.judges()["judges"])
            },
        );
        let rows = rows.as_array().unwrap();
        for row in old_rows {
            let id = row["id"].as_str().unwrap();
            removed_owners.extend(owner_report(
                row.get("tests_for").is_some(),
                crate::inputs::first_match(rows, |r| r["id"] == id).is_some(),
                || {
                    let replacement = transition::retirement_declaration(current, kind, id)
                        .and_then(|decl| {
                            let replacement = decl["replacement"].as_str();
                            replacement_present(replacement, |name| {
                                crate::inputs::first_match(rows, |r| r["id"] == name).is_some()
                            })?;
                            Ok(replacement)
                        });
                    json!({"kind":kind,"id":id,"replacement":replacement})
                },
            ));
        }
    }
    json!({"requests":transition::retirement_requests(current),"ambiguities":ambiguities,
           "removed_tests":removed_tests,"removed_owners":removed_owners})
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 31e2624697828909d08538b56fe3dd802e45c439579a104926c95d11c7cf0167 Decode wire scope for workflow_changes and assemble its result with the original JSON registry views.
pub(crate) fn project(
    req: &Request,
    old: &Registrations,
    current: &Registrations,
    view: Value,
) -> Value {
    let unit = matches!(req.scope, Some(crate::wire::Scope::Unit { .. }));
    json!({
        "config":current.config(), "projects":current.projects(), "filemap":current.filemap(),
        "judges":current.judges(), "workflow":current.workflow(),
        "methods":execution::methods(current.projects()),"test_operations":current.test_operations(),
        "effective_inputs":inputs::validate(req, old, current),
        "changes":workflow_changes(unit, Value::Null, || tested_changes(old, current)),
        "conversion":view["conversion"]
    })
}
