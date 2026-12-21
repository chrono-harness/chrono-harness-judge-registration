//! Scoped CI consumes only candidate execution tools, the conversion and selected retirements.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum TransitionReader<T> { Observed(T), History, Configured }

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
enum Mode<E> { Schedule, FullSchedule, Execute { environment: E } }

fn schedule_mode<E>(mode: &Mode<E>) -> (out: (bool, Option<&E>))
    ensures match mode {
        Mode::Schedule => out == (false, None::<&E>),
        Mode::FullSchedule => out == (true, None::<&E>),
        Mode::Execute { environment } => out == (false, Some(environment)),
    },
{
    match mode {
        Mode::Execute { environment } => (false, Some(environment)),
        Mode::FullSchedule => (true, None),
        Mode::Schedule => (false, None),
    }
}

fn query_reader<T>(binding: Option<T>, full: bool, execute: bool) -> (chosen: TransitionReader<T>)
    ensures chosen == match binding {
        Some(source) => TransitionReader::Observed(source),
        None if full || execute => TransitionReader::Configured,
        None => TransitionReader::History,
    },
{
    transition_reader(binding, full || execute)
}

fn open_reader<B, T, O, H, C>(mode: &TransitionReader<B>, observed: O, history: H, configured: C)
    -> (out: T)
    where O: FnOnce(&B) -> T, H: FnOnce() -> T, C: FnOnce() -> T,
    requires match mode {
        TransitionReader::Observed(binding) => observed.requires((binding,)),
        TransitionReader::History => history.requires(()),
        TransitionReader::Configured => configured.requires(()),
    },
    ensures match mode {
        TransitionReader::Observed(binding) => observed.ensures((binding,), out),
        TransitionReader::History => history.ensures((), out),
        TransitionReader::Configured => configured.ensures((), out),
    },
{
    match mode {
        TransitionReader::Observed(binding) => observed(binding),
        TransitionReader::History => history(),
        TransitionReader::Configured => configured(),
    }
}

fn before_execution<B, T, E, F>(execute: bool, mode: &TransitionReader<B>, open: F)
    -> (out: Result<(), E>)
    where F: FnOnce() -> Result<T, E>,
    requires execute && (mode is Configured) ==> open.requires(()),
    ensures if execute && (mode is Configured) { match out {
        Ok(()) => exists|t:T| #[trigger] open.ensures((), Ok(t)),
        Err(e) => open.ensures((), Err(e)),
    } } else { out == Ok::<(),E>(()) },
{
    if execute && matches!(mode, TransitionReader::Configured) {
        open()?;
    }
    Ok(())
}

pub(crate) fn old_cost<T, R, M, A, L, F>(
    first: Option<T>, another: bool, reference: A, lookup: L, missing: F,
) -> (out: Result<(R,M),String>)
    where A: FnOnce(T) -> Option<R>, L: FnOnce(&R) -> Option<M>, F: FnOnce() -> String,
    requires
        another || first.is_none() ==> missing.requires(()),
        forall|t:T| first == Some(t) && !another ==> #[trigger] reference.requires((t,)),
        forall|r:R| #[trigger] lookup.requires((&r,)),
    ensures if another || first.is_none() { out matches Err(e) && missing.ensures((),e) }
        else { match out {
            Ok((r,m)) => reference.ensures((first.unwrap(),),Some(r)) && lookup.ensures((&r,),Some(m)),
            Err(e) =>
                (reference.ensures((first.unwrap(),),None) && e@ == "old cost reference missing"@)
                || (exists|r:R| #[trigger] reference.ensures((first.unwrap(),),Some(r))
                    && lookup.ensures((&r,),None) && e@ == "old cost model missing"@),
        } },
{
    let row = match first {
        Some(row) if !another => row,
        _ => return Err(missing()),
    };
    let key = match reference(row) {
        Some(key) => key,
        None => return Err("old cost reference missing".to_string()),
    };
    match lookup(&key) {
        Some(model) => Ok((key, model)),
        None => Err("old cost model missing".to_string()),
    }
}

fn plan_transition<T, P, S>(full: bool, retired: usize, planning: P, scoped: S)
    -> (out: Result<T, String>)
    where P: FnOnce() -> T, S: FnOnce() -> Result<T, String>,
    requires
        full && retired == 0 ==> planning.requires(()),
        !full ==> scoped.requires(()),
    ensures if !full { scoped.ensures((), out) }
        else if retired > 0 {
            out matches Err(e) && e@ == "full scheduling determines retirements after registration"@
        } else { out matches Ok(t) && planning.ensures((),t) },
{
    match full_planning(full, retired) {
        Err(message) => Err(message.to_string()),
        Ok(true) => Ok(planning()),
        Ok(false) => scoped(),
    }
}

pub fn transition_reader<T>(binding: Option<T>, execute: bool) -> (chosen: TransitionReader<T>)
    ensures chosen == match binding {
        Some(original) => TransitionReader::Observed(original),
        None if execute => TransitionReader::Configured,
        None => TransitionReader::History,
    },
{
    match binding {
        Some(original) => TransitionReader::Observed(original),
        None if execute => TransitionReader::Configured,
        None => TransitionReader::History,
    }
}

pub fn full_planning(full: bool, retired: usize) -> (out: Result<bool, &'static str>)
    ensures if full && retired > 0 {
        out matches Err(message) && message@ == "full scheduling determines retirements after registration"@
    } else { out == Ok::<bool, &str>(full) },
{
    if full && retired > 0 { Err("full scheduling determines retirements after registration") }
    else { Ok(full) }
}
/// CI exposes a completed Git observation only when the originating request supplied a binding.
pub(crate) fn complete_transition<T, O, E>(
    action: Result<T, E>, closed: Result<Option<O>, E>, requested: bool,
) -> (out: (Result<T, E>, Option<O>))
    ensures match closed {
        Ok(observation) => out.0 == action && out.1 == (if requested { observation } else { None }),
        Err(close_error) => out.1.is_none() && out.0 == match action {
            Err(action_error) => Err::<T, E>(action_error),
            Ok(_) => Err::<T, E>(close_error),
        },
    },
{
    super::historical_git::complete_read(action, closed, |observation: Option<O>| -> (retained: Option<O>)
        ensures retained == (if requested { observation } else { None }),
    {
        if requested { observation } else { None }
    })
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{Registrations, facts, historical_git::InstalledGit, transition};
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
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    config: String,
    base: String,
    candidate: String,
    documents: [BTreeMap<String, Value>; 2],
    retired: BTreeSet<String>,
    mode: Mode<BTreeMap<String, String>>,
    git: Option<Binding>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Binding {
    config: String,
    git_facts: Value,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0858f51e981f74e828274f71b7d6aff6d54c66efafbc5520055ae2d13ff490a2 Read old cost rows and strip the test prefix for matching_rows, then resolve the unique old_cost model and serialize definitions.
fn retirements(
    old: &Registrations,
    new: &Registrations,
    tests: &BTreeSet<String>,
) -> Result<Value, String> {
    let mut rows = BTreeMap::new();
    for test in tests {
        let replacement = transition::validate_test_retirement(old, new, test)?;
        let costs = old.filemap()["test_costs"]
            .as_array()
            .ok_or("E_RETIREMENT: old test costs missing")?;
        let name = test.strip_prefix("test:");
        let (first, another) = transition::matching_rows(costs, |row| row["test"].as_str() == name);
        let (reference, model) = old_cost(
            first,
            another,
            |row| row["cost"].as_str(),
            |reference| old.filemap()["cost_models"].get(*reference),
            || format!("E_RETIREMENT: old test cost missing/ambiguous: {test}"),
        )?;
        let definitions: Vec<_> = old.node_data()[test]
            .definitions
            .iter()
            .map(|d| json!({"identity":d.identity,"value":d.value}))
            .collect();
        rows.insert(
            test,
            json!({"replacement":replacement, "context":{
                "definitions":definitions,"cost":{"reference":reference,"value":model}
            }}),
        );
    }
    Ok(json!(rows))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1ecf46d8a32e626eb3671edeb818ab6571804b951c82ec9c369d542338d2f7f7 Bind Git and registry I/O to schedule_mode, query_reader, open_reader, before_execution, plan_transition and complete_transition.
pub fn query(root: &Path, input: impl Read) -> Result<Value, String> {
    let Query {
        config,
        base,
        candidate,
        documents: [old, new],
        retired,
        mode,
        git,
    } = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    facts::full_oid(&base)?;
    facts::full_oid(&candidate)?;
    let installed = std::cell::OnceCell::new();
    let (full, environment) = schedule_mode(&mode);
    let reader_mode = query_reader(git.as_ref(), full, environment.is_some());
    let get_reader = || {
        installed
            .get_or_init(|| {
                open_reader(
                    &reader_mode,
                    |binding| {
                        let facts = &binding.git_facts;
                        InstalledGit::observed(
                            root,
                            Some(&base),
                            &candidate,
                            &binding.config,
                            &json!({"git_facts":facts,"environment":facts["environment"]}),
                        )
                    },
                    || InstalledGit::history(root, &base, &candidate),
                    || {
                        let reader = InstalledGit::configured(root, &base, &candidate, &config)?;
                        reader.query::<()>(json!({"op":"verify-config","candidate":candidate}))?;
                        Ok(reader)
                    },
                )
            })
            .as_ref()
            .map_err(Clone::clone)
    };
    let result = (|| -> Result<Value, String> {
        // A legacy execution has no caller-bound reader to check its configuration.
        before_execution(environment.is_some(), &reader_mode, get_reader)?;
        let (old, new, view) = transition::interpret_ci_documents(
            get_reader,
            root,
            &base,
            &candidate,
            &config,
            old,
            new,
            environment,
        )?;
        plan_transition(
            full,
            retired.len(),
            || planning(&old, &new),
            || {
                Ok(json!({
                    "tools":new.config()["tools"],
                    "reused":transition::reused_tools(&view)?,
                    "conversion":view["conversion"],
                    "retirements":retirements(&old,&new,&retired)?,
                }))
            },
        )
    })();
    let receipt = installed
        .into_inner()
        .and_then(Result::ok)
        .map(InstalledGit::finish)
        .transpose();
    let (result, observed) = complete_transition(result, receipt, git.is_some());
    Ok(json!({"previous":base,"candidate":candidate,"git_facts":observed,"result":result}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 221cfa022106094eb116365a626ae77448b1b766643cceb9dcb1d5f96ebe6ad9 Serialize both endpoint views and the candidate test operations with Serde. The native full-transition test checks the two fixed endpoints.
pub(crate) fn planning(old: &Registrations, new: &Registrations) -> Value {
    json!({"previous":crate::route_views::endpoint(old),
        "candidate":crate::route_views::endpoint(new),"test_operations":new.test_operations()})
}
