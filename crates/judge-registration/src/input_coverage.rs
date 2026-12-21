//! Explicit domain coverage; it validates declarations, never discovers reads.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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
pub(crate) fn shape(coverage: &Value, closure: &Value) -> Result<(), String> {
    schema::object(coverage, &["schema", "required", "rows"], &[])?;
    if coverage["schema"] != "chrono-input-coverage/v1" {
        return Err("unsupported input coverage schema".into());
    }
    let mut required = BTreeSet::new();
    let mut consumers = BTreeSet::new();
    for scope in schema::array(&coverage["required"])? {
        schema::object(scope, &["consumer", "domains"], &[])?;
        let consumer = schema::string(&scope["consumer"])?;
        if !consumers.insert(consumer) {
            return Err(format!("duplicate coverage consumer {consumer}"));
        }
        let domains = schema::array(&scope["domains"])?;
        if domains.is_empty() {
            return Err(format!("empty coverage domains for {consumer}"));
        }
        for domain in domains {
            let domain = schema::string(domain)?;
            if !required.insert((consumer, domain)) {
                return Err(format!("duplicate coverage domain {consumer}/{domain}"));
            }
        }
    }
    if required.is_empty() {
        return Err("input coverage requires an explicit nonempty domain scope".into());
    }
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
    if required != seen {
        return Err(format!(
            "missing coverage rows: {:?}",
            required.difference(&seen).collect::<Vec<_>>()
        ));
    }
    if requires_all_bindings(closure_status, closure.get("scope").is_some()) {
        for id in bindings.keys() {
            if !covered.contains(id) {
                return Err(format!(
                    "{} coverage omits binding {id}",
                    closure["scope"].as_str().unwrap_or("declared-complete")
                ));
            }
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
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
                    .is_some_and(|value| value["presence"] == "absent");
                if !absent {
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
    if let Some(finding) = impact
        .findings
        .iter()
        .find(|finding| finding["level"] == "error")
    {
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
pub(crate) fn require_selected(
    registrations: &Registrations,
    selected: &BTreeSet<String>,
) -> Result<(), String> {
    let config = registrations.config();
    let closure = &config["input_closure"];
    if crate::verified_readiness::input_ready(
        config["enforcement"].as_str(),
        closure["status"].as_str(),
        closure["unresolved"].as_array(),
    ) {
        return Ok(());
    }
    if config["enforcement"] != "enabled" || closure["scope"] != "selected-tests" {
        return Err(
            "endpoint requires enabled selected-tests coverage or a complete closure".into(),
        );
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
        if row["state"] == "unresolved" {
            let domain = schema::string(&row["domain"])?;
            let reason = schema::string(&row["reason"])?;
            unresolved.insert(reason);
            if crate::verified_input_coverage::scope_blocks_domain(
                true,
                plans.contains_key(consumer),
                selected.contains(consumer),
            ) {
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
    if unresolved != statements {
        return Err(
            "unresolved declarations must match the reasons of unresolved coverage rows".into(),
        );
    }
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
        if crate::validate_test_retirement(old, current, test)?.is_some() {
            required.insert(test.clone());
        } else {
            let rows = old.config()["input_closure"]["coverage"]["rows"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|row| row["consumer"] == *test && row["state"] == "unresolved")
                .cloned()
                .collect();
            retired_domains.insert(test.clone(), rows);
        }
    }
    require_selected(old, &required).map_err(|error| format!("base: {error}"))?;
    Ok(retired_domains)
}

/// The fragment owns complete coverage for its own test plans. It cannot alter
/// another fragment's test, a judge, an acquisition command, or host policy.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn project_declaration(declaration: &Value, plans: &Value) -> Result<(), String> {
    schema::object(declaration, &["bindings", "coverage"], &[])?;
    let closure = serde_json::json!({
        "status":"incomplete", "scope":"selected-tests", "unresolved":[],
        "bindings":declaration["bindings"], "coverage":declaration["coverage"],
    });
    schema::input_closure(&closure, Some(4))?;
    for scope in schema::array(&declaration["coverage"]["required"])? {
        let consumer = schema::string(&scope["consumer"])?;
        if !consumer.starts_with("test:") || plans.get(consumer).is_none() {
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
pub(crate) fn apply_project_declarations(
    config: &mut Value,
    config_path: &str,
    declarations: &[(String, Value)],
) -> Result<(), String> {
    if declarations.is_empty() {
        return Ok(());
    }
    let version = config["schema_version"].as_u64();
    let closure = &mut config["input_closure"];
    if !matches!(version, Some(4 | 5)) || closure["scope"] != "selected-tests" {
        return Err(format!(
            "{}#/test_input_closure requires selected-tests on the effective v4 config",
            declarations[0].0
        ));
    }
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
            if row["state"] == "unresolved" && !unresolved.contains(&row["reason"]) {
                unresolved.push(row["reason"].clone());
            }
        }
        schema::input_closure(closure, version)
            .map_err(|e| format!("{source}#/test_input_closure: {e}"))?;
    }
    Ok(())
}
