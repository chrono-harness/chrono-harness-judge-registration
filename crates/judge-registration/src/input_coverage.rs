//! Explicit domain coverage; it validates declarations, never discovers reads.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn declared_absent(presence: Option<&str>) -> (ok: bool)
    ensures ok == (presence matches Some(s) && s@ == "absent"@),
{ presence == Some("absent") }

fn require_coverage<F: FnOnce() -> String>(valid: bool, error: F) -> (out: Result<(), String>)
    requires error.requires(()),
    ensures if valid { out == Ok(()) } else { out.is_err() && error.ensures((), out->Err_0) },
{
    if !valid { return Err(error()); }
    Ok(())
}

fn finish_coverage<E, R, B>(complete: bool, status: &str, scoped: bool, missing_rows: R, missing_binding: B)
    -> (out: Result<(), E>)
    where R: FnOnce() -> E, B: FnOnce() -> Option<E>,
    requires missing_rows.requires(()), missing_binding.requires(()),
    ensures if !complete { out.is_err() && missing_rows.ensures((), out->Err_0) }
        else if scoped || status@ == "declared-complete"@ { match out {
            Ok(()) => missing_binding.ensures((), None),
            Err(e) => missing_binding.ensures((), Some(e)),
        }} else { out == Ok(()) },
{
    if !complete { return Err(missing_rows()); }
    if requires_all_bindings(status, scoped) {
        if let Some(error) = missing_binding() { return Err(error); }
    }
    Ok(())
}

fn first_error<V, F: Fn(&V) -> bool>(findings: &[V], error: F) -> (out: Option<&V>)
    requires forall|i: int| 0 <= i < findings.len() ==> #[trigger] error.requires((&findings[i],)),
    ensures match out {
        None => forall|i: int| 0 <= i < findings.len() ==> #[trigger] error.ensures((&findings[i],), false),
        Some(row) => exists|i: int| 0 <= i < findings.len() && row == &findings[i]
            && #[trigger] error.ensures((&findings[i],), true)
            && (forall|j: int| 0 <= j < i ==> #[trigger] error.ensures((&findings[j],), false)),
    },
{
    for i in 0..findings.len()
        invariant
            forall|j: int| 0 <= j < findings.len() ==> #[trigger] error.requires((&findings[j],)),
            forall|j: int| 0 <= j < i ==> #[trigger] error.ensures((&findings[j],), false),
    {
        if error(&findings[i]) {
            assert(error.ensures((&findings[i as int],), true));
            return Some(&findings[i]);
        }
    }
    None
}

fn check_scope(ready: bool, enabled: bool, selected_tests: bool) -> (out: Result<bool, &'static str>)
    ensures out == if ready { Ok(false) } else if enabled && selected_tests { Ok(true) }
        else { Err("endpoint requires enabled selected-tests coverage or a complete closure") },
{
    if ready { return Ok(false); }
    if !enabled || !selected_tests {
        return Err("endpoint requires enabled selected-tests coverage or a complete closure");
    }
    Ok(true)
}

fn unresolved_domain<T, F: FnOnce() -> Result<T, String>>(
    state: Option<&str>, blocks: bool, read: F,
) -> (out: Result<Option<(T, bool)>, String>)
    requires read.requires(()),
    ensures if state matches Some(s) && s@ == "unresolved"@ { match out {
        Ok(Some((value, blocked))) => read.ensures((), Ok(value)) && blocked == blocks,
        Err(e) => read.ensures((), Err(e)),
        _ => false,
    }} else { out == Ok(None) },
{
    if state != Some("unresolved") { return Ok(None); }
    let value = read()?;
    Ok(Some((value, blocks)))
}

fn retired_row(same_consumer: bool, state: Option<&str>) -> (keep: bool)
    ensures keep == (same_consumer && (state matches Some(s) && s@ == "unresolved"@)),
{
    same_consumer && state == Some("unresolved")
}

fn retired_obligation<T, F: FnOnce() -> T>(replacement: bool, rows: F) -> (out: Option<T>)
    requires rows.requires(()),
    ensures if replacement { out.is_none() } else { out.is_some() && rows.ensures((), out->Some_0) },
{
    if replacement { None } else { Some(rows()) }
}

fn fragment_plan(consumer: &[u8], local: bool) -> (ok: bool)
    ensures ok == (local && super::verified_path_components::byte_prefix(consumer@, seq![b't',b'e',b's',b't',b':'])),
{
    let prefix = [b't', b'e', b's', b't', b':'];
    broadcast use vstd::array::group_array_axioms;
    assert(prefix@ =~= seq![b't',b'e',b's',b't',b':']);
    local && super::verified_path_components::has_byte_prefix(consumer, &prefix)
}

fn admit_fragments(count: usize, version: Option<u64>, scoped: bool) -> (out: Result<bool, ()>)
    ensures out == if count == 0 { Ok(false) }
        else if scoped && (version == Some(4u64) || version == Some(5u64)) { Ok(true) }
        else { Err(()) },
{
    if count == 0 { return Ok(false); }
    if !matches!(version, Some(4 | 5)) || !scoped { return Err(()); }
    Ok(true)
}

fn new_reason<F: FnOnce() -> bool>(state: Option<&str>, present: F) -> (add: bool)
    requires present.requires(()),
    ensures if state matches Some(s) && s@ == "unresolved"@ { present.ensures((), !add) } else { !add },
{
    state == Some("unresolved") && !present()
}

/// A required row is accepted only when its consumer/domain pair was newly inserted.
pub(crate) fn admit_row<F>(required: bool, insert: F) -> (admitted: bool)
    where F: FnOnce() -> bool,
    requires required ==> insert.requires(()),
    ensures if required { insert.ensures((), admitted) } else { !admitted },
{
    if required { insert() } else { false }
}

pub(crate) fn requires_all_bindings(status: &str, scoped: bool) -> (all: bool)
    ensures all == (status@ == "declared-complete"@ || scoped),
{
    scoped || status == "declared-complete"
}

pub(crate) fn consumer_valid(executable: Option<bool>) -> (ok: bool)
    ensures ok == (executable == Some(true)),
{
    matches!(executable, Some(true))
}

pub(crate) fn binding_inputs<E, F, I, D, M>(
    same_consumer: bool, insert: F, inputs: I, duplicate: D, empty: M,
) -> (out: Result<(), E>)
    where F: FnOnce() -> bool, I: FnOnce() -> Result<usize, E>,
        D: FnOnce() -> E, M: FnOnce() -> E,
    requires
        same_consumer ==> insert.requires(()),
        same_consumer && insert.ensures((),true) ==> inputs.requires(()),
        (!same_consumer || insert.ensures((),false)) ==> duplicate.requires(()),
        same_consumer && insert.ensures((),true) && inputs.ensures((),Ok(0usize)) ==> empty.requires(()),
    ensures match out {
        Ok(()) => same_consumer && insert.ensures((),true)
            && exists|n:usize| #[trigger] inputs.ensures((),Ok(n)) && n > 0,
        Err(e) => ((!same_consumer || insert.ensures((),false)) && duplicate.ensures((),e))
            || (same_consumer && insert.ensures((),true)
                && (inputs.ensures((),Err(e)) || (inputs.ensures((),Ok(0usize)) && empty.ensures((),e)))),
    },
{
    if !admit_row(same_consumer, insert) { return Err(duplicate()); }
    if inputs()? == 0 { return Err(empty()); }
    Ok(())
}
}

#[cfg(not(verus_keep_ghost))]
use crate::wire::Response;
#[cfg(not(verus_keep_ghost))]
use crate::{Registrations, issue, schema};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
// verus-boundary decfe1b6423c0af60da9839b8f1658f132ad13afa9ea8829dcf5c0ccd7ec7daa Decode coverage JSON and preserve ordered set insertions for require_coverage, admit_row, row_state_valid, binding_inputs and finish_coverage.
pub(crate) fn shape(coverage: &Value, closure: &Value) -> Result<(), String> {
    schema::object(coverage, &["schema", "required", "rows"], &[])?;
    require_coverage(coverage["schema"] == "chrono-input-coverage/v1", || {
        "unsupported input coverage schema".into()
    })?;
    let mut required = BTreeSet::new();
    let mut consumers = BTreeSet::new();
    for scope in schema::array(&coverage["required"])? {
        schema::object(scope, &["consumer", "domains"], &[])?;
        let consumer = schema::string(&scope["consumer"])?;
        require_coverage(consumers.insert(consumer), || {
            format!("duplicate coverage consumer {consumer}")
        })?;
        let domains = schema::array(&scope["domains"])?;
        require_coverage(!domains.is_empty(), || {
            format!("empty coverage domains for {consumer}")
        })?;
        for domain in domains {
            let domain = schema::string(domain)?;
            require_coverage(required.insert((consumer, domain)), || {
                format!("duplicate coverage domain {consumer}/{domain}")
            })?;
        }
    }
    require_coverage(!required.is_empty(), || {
        "input coverage requires an explicit nonempty domain scope".into()
    })?;
    let bindings: BTreeMap<_, _> = schema::array(&closure["bindings"])?
        .iter()
        .map(|binding| (binding["id"].as_str().unwrap(), binding))
        .collect();
    let closure_status = schema::string(&closure["status"])?;
    let mut seen = BTreeSet::new();
    let mut covered = BTreeSet::new();
    for row in schema::array(&coverage["rows"])? {
        schema::object(
            row,
            &["consumer", "domain", "state", "bindings", "reason"],
            &[],
        )?;
        let consumer = schema::string(&row["consumer"])?;
        let domain = schema::string(&row["domain"])?;
        let key = (consumer, domain);
        if !admit_row(required.contains(&key), || seen.insert(key)) {
            return Err(format!(
                "unknown or duplicate coverage row {consumer}/{domain}"
            ));
        }
        schema::string(&row["reason"])?;
        let state = schema::string(&row["state"])?;
        let ids = schema::array(&row["bindings"])?;
        if !crate::verified_input_coverage::row_state_valid(state, ids.len(), closure_status) {
            return Err(format!(
                "invalid coverage state {state}: {consumer}/{domain}"
            ));
        }
        let mut row_ids = BTreeSet::new();
        for id in ids {
            let id = schema::string(id)?;
            let binding = bindings
                .get(id)
                .ok_or_else(|| format!("unknown coverage binding {id}"))?;
            binding_inputs(
                binding["consumer"] == consumer,
                || row_ids.insert(id),
                || Ok(schema::array(&binding["inputs"])?.len()),
                || format!("wrong consumer or duplicate coverage binding {id}"),
                || format!("coverage binding {id} has no inputs"),
            )?;
            covered.insert(id);
        }
    }
    finish_coverage(
        required == seen,
        closure_status,
        closure.get("scope").is_some(),
        || {
            format!(
                "missing coverage rows: {:?}",
                required.difference(&seen).collect::<Vec<_>>()
            )
        },
        || {
            bindings.keys().find(|id| !covered.contains(*id)).map(|id| {
                format!(
                    "{} coverage omits binding {id}",
                    closure["scope"].as_str().unwrap_or("declared-complete")
                )
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 10855f0fe74d9ac310ec8f12c176184b77d7143e28af747cfc1427db1260dc5e Supply registry nodes and JSON presence to consumer_valid, is_absent and declared_absent, and emit the indexed findings.
pub(crate) fn validate(registrations: &Registrations, response: &mut Response) {
    let closure = &registrations.config()["input_closure"];
    let Some(coverage) = closure.get("coverage") else {
        return;
    };
    let nodes = registrations.node_data();
    for (index, scope) in coverage["required"].as_array().unwrap().iter().enumerate() {
        let consumer = scope["consumer"].as_str().unwrap();
        if !consumer_valid(nodes.get(consumer).map(|node| node.kind.input_consumer())) {
            issue(
                response,
                "E_REFERENCE",
                format!("unknown or non-executable coverage consumer {consumer}"),
                format!("/config/input_closure/coverage/required/{index}/consumer"),
                false,
            );
        }
    }
    let bindings: BTreeMap<_, _> = closure["bindings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|binding| (binding["id"].as_str().unwrap(), binding))
        .collect();
    let inputs: BTreeMap<_, _> = registrations.config()["environment"]["inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|input| (input["id"].as_str().unwrap(), input))
        .collect();
    for (index, row) in coverage["rows"].as_array().unwrap().iter().enumerate() {
        if !crate::verified_input_coverage::is_absent(row["state"].as_str().unwrap()) {
            continue;
        }
        for id in row["bindings"].as_array().unwrap() {
            for input in bindings[id.as_str().unwrap()]["inputs"].as_array().unwrap() {
                let absent = input
                    .as_str()
                    .and_then(|node| node.strip_prefix("input:"))
                    .and_then(|id| inputs.get(id))
                    .and_then(|value| value["presence"].as_str());
                if !declared_absent(absent) {
                    issue(
                        response,
                        "E_INPUT_UNDECLARED",
                        format!(
                            "absent coverage requires an explicitly absent file input: {input}"
                        ),
                        format!("/config/input_closure/coverage/rows/{index}/bindings"),
                        false,
                    );
                }
            }
        }
    }
}

/// Source the obligations from both installed, identity-checked selectors. Unknown
/// nested operations stay an obligation of their enclosing registered test.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e97769cd539c093d696192fb9dbfafddc93fbbe9f94fad3df168eb8ec9dd50cc Resolve the bound FILEMAP and routes processes and feed their ordered JSON findings to first_error.
pub(crate) fn selection(
    req: &crate::wire::Request,
    previous: &Registrations,
    candidate: &Registrations,
    view: &Value,
) -> Result<(BTreeSet<String>, BTreeSet<String>), String> {
    #[derive(serde::Deserialize)]
    struct Impact {
        tests: Vec<String>,
        retired_tests: BTreeSet<String>,
        findings: Vec<Value>,
    }
    let root = &req.candidate.root;
    let program = |id: &str| -> Result<String, String> {
        let binding = candidate.judges()["judges"]
            .as_array()
            .unwrap()
            .iter()
            .find(|binding| binding["id"] == id)
            .ok_or_else(|| format!("selected-tests requires a bound {id} judge"))?;
        let path = crate::wire::bound_judge_path(root, binding)?;
        path.into_os_string()
            .into_string()
            .map_err(|_| format!("non-UTF-8 {id} executable"))
    };
    let impact: Impact = crate::runner_session::query(
        &program("filemap")?,
        "endpoint-tests",
        Some(root),
        &serde_json::json!({"config":req.config_path,"base":req.base.commit,"candidate":req.candidate.commit}),
    )?;
    if let Some(finding) = first_error(&impact.findings, |finding| finding["level"] == "error") {
        return Err(format!("fixed endpoint selection: {finding}"));
    }
    let base_docs = previous.documents_for_routes(crate::transition::base_documents(view)?)?;
    let candidate_docs =
        serde_json::from_value(view["candidate"].clone()).map_err(|e| e.to_string())?;
    let candidate_docs = candidate.documents_for_routes(candidate_docs)?;
    let selected: BTreeSet<String> = crate::runner_session::query(
        &program("routes")?,
        "global-selection",
        Some(root),
        &serde_json::json!({"config":req.config_path,
            "base":base_docs, "candidate":candidate_docs,
            "tests":impact.tests,"retired_tests":impact.retired_tests}),
    )?;
    Ok((selected, impact.retired_tests))
}

/// Verify that every unresolved statement belongs to an explicitly named test
/// outside this endpoint's obligations. Non-test consumers always participate.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 736d726e5c2dbceb4aac486b4ce26fed4cdc620d3713903f0ad16e281bf48394 Read plan, judge and acquisition keys and reconcile the native reason sets through check_scope, unresolved_domain and require_coverage.
pub(crate) fn require_selected(
    registrations: &Registrations,
    selected: &BTreeSet<String>,
) -> Result<(), String> {
    let config = registrations.config();
    let closure = &config["input_closure"];
    let ready = crate::verified_readiness::input_ready(
        config["enforcement"].as_str(),
        closure["status"].as_str(),
        closure["unresolved"].as_array(),
    );
    if !check_scope(
        ready,
        config["enforcement"] == "enabled",
        closure["scope"] == "selected-tests",
    )? {
        return Ok(());
    }
    let plans = crate::execution::plans(registrations.filemap())?;
    let rows = closure["coverage"]["rows"]
        .as_array()
        .ok_or("missing selected-tests coverage rows")?;
    let mut consumers = BTreeSet::new();
    let mut unresolved = BTreeSet::new();
    for row in rows {
        let consumer = schema::string(&row["consumer"])?;
        consumers.insert(consumer.to_owned());
        if let Some(((domain, reason), blocked)) = unresolved_domain(
            row["state"].as_str(),
            crate::verified_input_coverage::scope_blocks_domain(
                true,
                plans.contains_key(consumer),
                selected.contains(consumer),
            ),
            || {
                Ok((
                    schema::string(&row["domain"])?,
                    schema::string(&row["reason"])?,
                ))
            },
        )? {
            unresolved.insert(reason);
            if blocked {
                return Err(format!(
                    "unresolved selected input {consumer}/{domain}: {reason}"
                ));
            }
        }
    }
    let statements: BTreeSet<_> = closure["unresolved"]
        .as_array()
        .ok_or("missing unresolved declarations")?
        .iter()
        .map(schema::string)
        .collect::<Result<_, _>>()?;
    require_coverage(unresolved == statements, || {
        "unresolved declarations must match the reasons of unresolved coverage rows".into()
    })?;
    let mut required: BTreeSet<String> = plans.into_keys().collect();
    for judge in registrations.judges()["judges"].as_array().unwrap() {
        required.insert(format!("judge:{}", schema::string(&judge["id"])?));
    }
    let entry = &config["canonical_check"];
    required.insert(format!(
        "operation:{}",
        schema::string(&entry["operation"])?
    ));
    for source in ["local", "ci"] {
        required.insert(format!(
            "operation:{}",
            schema::string(&entry["inputs"][source]["operation"])?
        ));
    }
    if let Some(missing) = required.difference(&consumers).next() {
        return Err(format!("missing selected-tests coverage for {missing}"));
    }
    Ok(())
}

/// Validate baseline obligations and return the original unresolved rows of tests
/// whose production owner and paired test have both left the candidate.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f03e45755f47dda3403eed0c9348850be2d696a0611c23914939f50c43bd366f Supply native retirement records to retired_obligation and retired_row and pass the resulting baseline plans to require_selected.
pub fn historical_obligations(
    old: &Registrations,
    current: &Registrations,
    selected: &BTreeSet<String>,
    retired: &BTreeSet<String>,
) -> Result<BTreeMap<String, Vec<Value>>, String> {
    crate::transition::validate_fragment_retirements(old, current)?;
    let mut required = selected.clone();
    let mut retired_domains = BTreeMap::new();
    for test in retired {
        let replacement = crate::validate_test_retirement(old, current, test)?;
        match retired_obligation(replacement.is_some(), || {
            old.config()["input_closure"]["coverage"]["rows"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|row| retired_row(row["consumer"] == *test, row["state"].as_str()))
                .cloned()
                .collect()
        }) {
            None => {
                required.insert(test.clone());
            }
            Some(rows) => {
                retired_domains.insert(test.clone(), rows);
            }
        }
    }
    require_selected(old, &required).map_err(|error| format!("base: {error}"))?;
    Ok(retired_domains)
}

/// The fragment owns complete coverage for its own test plans. It cannot alter
/// another fragment's test, a judge, an acquisition command, or host policy.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1b992ea924d491e8f47e64d556649809c3bf61260c5265bbea5a5d322c2e1f47 Decode fragment rows and pass each consumer and local plan lookup to fragment_plan.
pub(crate) fn project_declaration(declaration: &Value, plans: &Value) -> Result<(), String> {
    schema::object(declaration, &["bindings", "coverage"], &[])?;
    let closure = serde_json::json!({
        "status":"incomplete", "scope":"selected-tests", "unresolved":[],
        "bindings":declaration["bindings"], "coverage":declaration["coverage"],
    });
    schema::input_closure(&closure, Some(4))?;
    for scope in schema::array(&declaration["coverage"]["required"])? {
        let consumer = schema::string(&scope["consumer"])?;
        if !fragment_plan(consumer.as_bytes(), plans.get(consumer).is_some()) {
            return Err(format!(
                "missing execution plan {consumer} in the same fragment"
            ));
        }
    }
    Ok(())
}

/// Work only on the interpreted host configuration. The captured source digest
/// and fixed Git documents retain the exact original platform and fragment bytes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 62edf7a40379543d9a708b2c509f3f13204de5c4960b026a3edbd1a367f86b93 Track source locations, append native JSON rows and revalidate the merged closure using admit_fragments and new_reason.
pub(crate) fn apply_project_declarations(
    config: &mut Value,
    config_path: &str,
    declarations: &[(String, Value)],
) -> Result<(), String> {
    let version = config["schema_version"].as_u64();
    let apply = admit_fragments(
        declarations.len(),
        version,
        config["input_closure"]["scope"] == "selected-tests",
    )
    .map_err(|()| {
        format!(
            "{}#/test_input_closure requires selected-tests on the effective v4 config",
            declarations[0].0
        )
    })?;
    if !apply {
        return Ok(());
    }
    let closure = &mut config["input_closure"];
    let mut origins = BTreeMap::new();
    for (source, scope, doc) in std::iter::once((config_path, "/input_closure", &*closure)).chain(
        declarations
            .iter()
            .map(|(path, doc)| (path.as_str(), "/test_input_closure", doc)),
    ) {
        for (pointer, field) in [("/bindings", "id"), ("/coverage/required", "consumer")] {
            let rows = doc
                .pointer(pointer)
                .ok_or_else(|| format!("missing {source}#{scope}{pointer}"))?;
            for (index, row) in schema::array(rows)?.iter().enumerate() {
                let name = schema::string(&row[field])?;
                let location = format!("{source}#{scope}{pointer}/{index}");
                if let Some(first) = origins.insert((field, name.to_owned()), location.clone()) {
                    return Err(format!("duplicate {field} {name}: {first} and {location}"));
                }
            }
        }
    }
    for (source, project) in declarations {
        for pointer in ["/bindings", "/coverage/required", "/coverage/rows"] {
            let target = closure
                .pointer_mut(pointer)
                .and_then(Value::as_array_mut)
                .ok_or_else(|| format!("missing /input_closure{pointer}"))?;
            target.extend(
                schema::array(project.pointer(pointer).unwrap())?
                    .iter()
                    .cloned(),
            );
        }
        let unresolved = closure["unresolved"]
            .as_array_mut()
            .ok_or("missing input_closure.unresolved")?;
        for row in schema::array(&project["coverage"]["rows"])? {
            if new_reason(row["state"].as_str(), || {
                unresolved.contains(&row["reason"])
            }) {
                unresolved.push(row["reason"].clone());
            }
        }
        schema::input_closure(closure, version)
            .map_err(|e| format!("{source}#/test_input_closure: {e}"))?;
    }
    Ok(())
}
