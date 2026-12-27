//! Resolve caller-selected classification documents using one request-bound Git reader.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn semantic_document<'a>(pointers: usize, path: Option<&'a str>) -> (out: Option<&'a str>)
    ensures out == if pointers == 0 { None } else { path },
{ if pointers == 0 { None } else { path } }

fn endpoint_documents<T, B, C>(base: B, candidate: C) -> (out: std::result::Result<(T,T),String>)
    where B: FnOnce() -> std::result::Result<T,String>, C: FnOnce() -> std::result::Result<T,String>,
    requires base.requires(()), candidate.requires(()),
    ensures match out {
        Ok((before,after)) => base.ensures((), Ok(before)) && candidate.ensures((), Ok(after)),
        Err(e) => base.ensures((), Err(e)) || (candidate.ensures((), Err(e))
            && exists|before:T| #[trigger] base.ensures((), Ok(before))),
    },
{
    let before = base()?;
    assert(base.ensures((), Ok(before)));
    let after = candidate()?;
    Ok((before, after))
}

/// A selected path belongs to this endpoint exactly once. Keep its interpreted value if present.
pub(crate) fn selected_document<T>(present: bool, duplicate: bool, known: Option<&T>)
    -> (result: std::result::Result<Option<&T>, ()>)
    ensures result == if present && !duplicate { Ok(known) } else { Err(()) },
{
    if !present || duplicate { return Err(()); }
    Ok(known)
}

fn admit_selector(absolute: bool) -> (out: Result<(), &'static str>)
    ensures
        out.is_ok() == absolute,
        out matches Err(e) ==> e@ == "E_PROTOCOL: classification selector must be an absolute path"@,
{
    if !absolute { return Err("E_PROTOCOL: classification selector must be an absolute path"); }
    Ok(())
}

fn selector_plan<T, D, M>(
    failure: Option<String>, code: i32, diagnostic: &str, decode: D, message: M,
) -> (out: Result<T, String>)
    where D: FnOnce() -> Result<T, String>, M: FnOnce(i32) -> String,
    requires
        failure.is_none() && code == 0 ==> decode.requires(()),
        failure.is_none() && code != 0 && diagnostic@ == ""@ ==> message.requires((code,)),
    ensures match failure {
        Some(e) => out == Err::<T,String>(e),
        None => if code == 0 { decode.ensures((), out) }
            else if diagnostic@ != ""@ { out matches Err(e) && e@ == diagnostic@ }
            else { out matches Err(e) && message.ensures((code,), e) },
    },
{
    if let Some(error) = failure { return Err(error); }
    if code == 0 { return decode(); }
    if diagnostic == "" { return Err(message(code)); }
    Err(diagnostic.to_string())
}

fn selected_blob(named: bool, candidate: bool, old: bool, new: bool) -> (out: bool)
    ensures out == (named && ((candidate && new) || (!candidate && old))),
{
    named && if candidate { new } else { old }
}

fn admitted_document<T, E, V, M>(
    present: bool, duplicate: bool, known: Option<&T>, validate: V, denied: M,
) -> (out: Result<Option<&T>, E>)
    where V: FnOnce() -> Result<(), E>, M: FnOnce() -> E,
    requires
        present && !duplicate ==> validate.requires(()),
        !present || duplicate ==> denied.requires(()),
    ensures if !present || duplicate { out matches Err(e) && denied.ensures((), e) }
        else { match out {
            Ok(source) => source == known && validate.ensures((), Ok(())),
            Err(e) => validate.ensures((), Err(e)),
        } },
{
    let source = match selected_document(present, duplicate, known) {
        Ok(source) => source,
        Err(()) => return Err(denied()),
    };
    validate()?;
    Ok(source)
}

fn resolve_document<T, B, E, R, D>(known: Option<T>, read: R, decode: D)
    -> (out: Result<T, E>)
    where R: FnOnce() -> Result<B, E>, D: FnOnce(B) -> Result<T, E>,
    requires
        known.is_none() ==> read.requires(()),
        forall|b:B| known.is_none() && #[trigger] read.ensures((), Ok(b)) ==> decode.requires((b,)),
    ensures match known {
        Some(t) => out == Ok::<T,E>(t),
        None => (exists|b:B| #[trigger] read.ensures((), Ok(b)) && decode.ensures((b,),out))
            || (out matches Err(e) && read.ensures((), Err(e))),
    },
{
    if let Some(value) = known { return Ok(value); }
    let bytes = read()?;
    decode(bytes)
}

#[verifier::prophetic]
spec fn prefix<A, E, F>(paths: Seq<String>, step: F, start: A, states: Seq<A>) -> bool
    where F: Fn(A, &String) -> Result<A, E>,
{
    &&& 0 < states.len() <= paths.len() + 1
    &&& states[0] == start
    &&& forall|i:int| 0 <= i < states.len() - 1 ==>
        step.ensures((#[trigger] states[i], &paths[i]), Ok(states[i+1]))
}

fn visit_documents<A, E, F>(paths: &[String], start: A, step: F) -> (out: Result<A, E>)
    where F: Fn(A, &String) -> Result<A, E>,
    requires forall|a:A, p:String| #[trigger] step.requires((a, &p)),
    ensures match out {
        Ok(end) => exists|s:Seq<A>| #[trigger] prefix(paths@, step, start, s)
            && s.len() == paths.len() + 1 && s.last() == end,
        Err(e) => exists|s:Seq<A>| #[trigger] prefix(paths@, step, start, s)
            && s.len() <= paths.len() && step.ensures((s.last(), &paths@[s.len()-1]), Err(e)),
    },
{
    let ghost mut states = seq![start];
    let mut state = start;
    for i in 0..paths.len()
        invariant
            forall|a:A, p:String| #[trigger] step.requires((a, &p)),
            prefix(paths@, step, start, states),
            states.len() == i + 1,
            states.last() == state,
    {
        match step(state, &paths[i]) {
            Ok(next) => {
                proof {
                    let extended = states.push(next);
                    assert forall|j:int| 0 <= j < extended.len() - 1 implies
                        step.ensures((#[trigger] extended[j], &paths@[j]), Ok(extended[j+1])) by {
                        if j < i { assert(extended[j] == states[j]); }
                    }
                    states = extended;
                }
                state = next;
            },
            Err(e) => return Err(e),
        }
    }
    Ok(state)
}

fn git_output<T>(observation: Option<T>) -> (out: Option<(&'static str, T)>)
    ensures match observation {
        None => out.is_none(),
        Some(value) => out matches Some(pair) && pair.0@ == "git_facts"@ && pair.1 == value,
    },
{
    match observation {
        Some(value) => Some(("git_facts", value)),
        None => None,
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::runner_session;
#[cfg(not(verus_keep_ghost))]
use crate::wire::Request;
#[cfg(not(verus_keep_ghost))]
use crate::{historical_git::InstalledGit, transition::installed_views};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    base: Vec<String>,
    candidate: Vec<String>,
    context: Value,
}

#[cfg(not(verus_keep_ghost))]
/// Resolve known interpreted documents before consulting the selected endpoint's blob reader.
// verus-boundary e394c0f390eb753d696653a2b78d710e73ba04205ff03990f5c1aa275e17ceb8 Adapt BTreeMap, Serde and the Git reader to visit_documents, admitted_document and resolve_document. Native tests check lookups, insertion and decode errors.
pub fn documents(
    selected: &[String],
    present: &BTreeSet<&str>,
    known: &Value,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<BTreeMap<String, Value>, String> {
    let (docs, _) = visit_documents(
        selected,
        (BTreeMap::new(), read),
        |(mut docs, mut read), path| {
            let source = admitted_document(
                present.contains(path.as_str()),
                docs.contains_key(path),
                known.get(path),
                || crate::schema::relative_path(path),
                || format!("E_SEMANTIC_INPUT: invalid selected document {path}"),
            )?;
            let doc = resolve_document(
                source.cloned(),
                || read(path),
                |bytes| {
                    crate::wire::decode(&bytes)
                        .map_err(|error| format!("E_SEMANTIC_INPUT: {path}: {error}"))
                },
            )?;
            docs.insert(path.clone(), doc);
            Ok::<_, String>((docs, read))
        },
    )?;
    Ok(docs)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 040886fdbb2c89591601c725498d32d4151ab175da9d617d2b093343f3bf09a4 Open the selector exchange via optional_exchange. Bind the process and verified reply to selector_plan and resolve semantic documents against both Git endpoints.
fn prepare(
    req: &Request,
    reader: &InstalledGit,
    selector: &Path,
    negotiated: bool,
) -> Result<Value, String> {
    let (a, b, _) = installed_views(req, reader, None)?;
    let changed = req.delta.iter().map(|d| d.path.as_str()).collect();
    let base = a.classification_view(&changed);
    let candidate = b.classification_view(&changed);
    let protocol = &b.config()["protocol"];
    admit_selector(selector.is_absolute())?;
    let mut env: BTreeMap<String, String> =
        serde_json::from_value(req.observations["environment"]["effective"].clone())
            .map_err(|e| e.to_string())?;
    let (timeout, output_bytes) = crate::schema::protocol_limits(protocol)?;
    let limit = usize::try_from(output_bytes).map_err(|e| e.to_string())?;
    let prior = |field: &str| {
        super::visit_rows(&req.prior_results, Vec::new(), |values, _, row| {
            super::write_optional(values, row.outputs.get(field), |mut values, value| {
                values.push(value);
                values
            })
        })
    };
    let input = json!({
        "base": base["endpoint"], "candidate":candidate["endpoint"], "delta":req.delta,
        "impact":req.impact,
        "prior_impacts":prior("impact"),
        "prior_costs":prior("costs"),
        "binding":{"base":req.base.commit,"candidate":req.candidate.commit,"candidate_tree":req.candidate.tree,
                   "registry_digest":req.registries.digest,"context_digest":req.context.sha256}
    });
    let encoded = crate::wire::canonical(&input)?;
    const OPERATION: &str = "plan-classification-v1";
    let exchange = runner_session::optional_exchange(negotiated, || {
        chrono_bulk::Exchange::new(
            OPERATION,
            &encoded,
            limit as u64,
            limit as u64,
            crate::VIEW_BYTES,
            crate::VIEW_BYTES,
        )
    })?;
    let bytes = runner_session::configure_input(exchange.as_ref(), &mut env, &encoded);
    let result: crate::transition::Process = runner_session::record(
        &req.candidate.root,
        selector
            .to_str()
            .ok_or("classification selector is not UTF-8")?,
        &[OPERATION.into()],
        &env,
        timeout,
        limit,
        &crate::inputs::file_identity(selector)?.0,
        bytes,
    )?;
    let plan: Plan = selector_plan(
        result.failure,
        result.exit_code,
        result.stderr.trim_end(),
        || {
            let bytes = runner_session::finish_exchange(
                exchange,
                result.stdout_bytes,
                chrono_bulk::Exchange::finish,
            )?;
            crate::wire::decode(&bytes)
        },
        |code| format!("classification selector exited {code}"),
    )?;
    let named = super::visit_rows(&[&a, &b], BTreeSet::new(), |named, _, &endpoint| {
        super::index_rows(
            Some(endpoint.config()["semantic_fields"].as_array().unwrap()),
            named,
            |rule| {
                semantic_document(
                    rule["pointers"].as_array().unwrap().len(),
                    rule["path"].as_str(),
                )
            },
            |mut named, path, _| {
                named.insert(path);
                named
            },
        )
    });
    let present = |candidate: bool| {
        super::visit_rows(&req.delta, BTreeSet::new(), |paths, _, d| {
            let present = selected_blob(
                named.contains(d.path.as_str()),
                candidate,
                d.old_blob.is_some(),
                d.new_blob.is_some(),
            );
            super::apply_if(paths, present, |mut paths| {
                paths.insert(d.path.as_str());
                paths
            })
        })
    };
    let read = |commit: &str, path: &str| reader.blob(&req.candidate.root, commit, path);
    let (before, after) = endpoint_documents(
        || {
            documents(&plan.base, &present(false), &base["documents"], |p| {
                read(&req.base.commit, p)
            })
        },
        || {
            documents(
                &plan.candidate,
                &present(true),
                &candidate["documents"],
                |p| read(&req.candidate.commit, p),
            )
        },
    )?;
    Ok(
        json!({"base":base["endpoint"],"candidate":candidate["endpoint"],"warning_code":candidate["warning_code"],
       "delta":req.delta,"before":before,"after":after,"context":plan.context}),
    )
}

#[cfg(not(verus_keep_ghost))]
/// Judge pipeline input producer. Data errors preserve every completed Git read.
// verus-boundary cb7603d8234239addeda03583a85d60fb46882ff9ec69bc3266e4dce1760eac3 Forward direct library calls to the same request-bound Git session without offering a child transport.
pub fn query(req: &Request, selector: &Path) -> Value {
    query_transport(req, selector, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5e8b52c5c9f11069f8fccdcbacea94969a09bbf686fed0b062c9e0124d774db2 Use InstalledGit::with_request for the request-bound observation and serialize the verified git_output and selector result.
pub fn query_transport(req: &Request, selector: &Path, negotiated: bool) -> Value {
    let (result, observation) =
        InstalledGit::with_request(req, |reader| prepare(req, reader, selector, negotiated));
    let outputs: BTreeMap<_, _> = git_output(observation).into_iter().collect();
    json!({"request_id":req.request_id,"outputs":outputs,"result":result})
}
