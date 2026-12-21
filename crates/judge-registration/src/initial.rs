//! Initial inventory checks share reference policy without inventing prior history.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn check_origin<F: FnOnce() -> Result<bool, String>, P: FnOnce() -> Result<bool, String>>(
    root: bool, tree: F, parentless: P,
) -> (out: Result<(), String>)
    requires tree.requires(()), parentless.requires(()),
    ensures match out {
        Ok(()) => root && tree.ensures((), Ok(true)) && parentless.ensures((), Ok(true)),
        Err(e) => (root && (tree.ensures((), Err(e)) ||
            (tree.ensures((), Ok(true)) && parentless.ensures((), Err(e)))))
            || ((!root || tree.ensures((), Ok(false)) ||
                (tree.ensures((), Ok(true)) && parentless.ensures((), Ok(false)))) &&
                e@ == "initial requires the actual checkout root and a parentless candidate"@),
    },
{
    if !root || !tree()? || !parentless()? {
        return Err("initial requires the actual checkout root and a parentless candidate".to_string());
    }
    Ok(())
}

fn separate_profile(host_path: bool, profile: &str, config: &str) -> (out: Result<(), &'static str>)
    ensures out == if host_path && profile@ != config@ { Ok(()) }
        else { Err("initial profile must name a separate host config") },
{
    if !host_path || profile == config { return Err("initial profile must name a separate host config"); }
    Ok(())
}

fn profile_bytes<F: FnOnce() -> Result<bool, String>>(digest: &str, expected: &str, fixed: F)
    -> (out: Result<(), String>)
    requires fixed.requires(()),
    ensures match out {
        Ok(()) => digest@ == expected@ && fixed.ensures((), Ok(true)),
        Err(e) => (digest@ == expected@ && fixed.ensures((), Err(e)))
            || ((digest@ != expected@ || fixed.ensures((), Ok(false))) &&
                e@ == "initial profile differs from fixed candidate"@),
    },
{
    if digest != expected || !fixed()? { return Err("initial profile differs from fixed candidate".to_string()); }
    Ok(())
}

fn require_initial<E, F: FnOnce() -> E>(valid: bool, error: F) -> (out: Result<(), E>)
    requires error.requires(()),
    ensures if valid { out == Ok(()) } else { out.is_err() && error.ensures((), out->Err_0) },
{
    if !valid { return Err(error()); }
    Ok(())
}

fn initial_binding(selected: bool, entry: bool, effective: bool, selection: bool)
    -> (out: Result<(), &'static str>)
    ensures out == if !selected || (entry && effective && selection) { Ok(()) }
        else { Err("initial registry selection binding mismatch") },
{
    if selected && (!entry || !effective || !selection) {
        return Err("initial registry selection binding mismatch");
    }
    Ok(())
}

fn hidden_flags(flags: &[super::wire::IndexFlag]) -> (hidden: bool)
    ensures hidden == (exists|i: int| 0 <= i < flags.len() &&
        super::wire::hidden_index_tag(vstd::utf8::encode_utf8(#[trigger] flags@[i].tag@))),
{
    for i in 0..flags.len()
        invariant forall|j: int| 0 <= j < i ==>
            !super::wire::hidden_index_tag(vstd::utf8::encode_utf8(#[trigger] flags@[j].tag@)),
    {
        if flags[i].hides_changes() { return true; }
    }
    false
}

fn initial_checkout<U: FnOnce() -> bool, F: FnOnce() -> bool, H: FnOnce() -> bool>(
    head: &str, candidate: &str, reported: &str, observed_tracked: bool, reported_tracked: bool,
    untracked: U, same_flags: F, hidden: H,
) -> (out: Result<(), &'static str>)
    requires untracked.requires(()), same_flags.requires(()), hidden.requires(()),
    ensures ({
        let early = head@ != candidate@ || head@ != reported@ || observed_tracked || reported_tracked;
        let clean = !early && untracked.ensures((), false) && same_flags.ensures((), true);
        match out {
            Ok(()) => clean && hidden.ensures((), false),
            Err(e) => (e@ == "initial candidate checkout is dirty or changed"@ &&
                (early || untracked.ensures((), true) ||
                    (untracked.ensures((), false) && same_flags.ensures((), false))))
                || (clean && hidden.ensures((), true) && e@ == "initial inventory rejects unsupported index flags"@),
        }
    }),
{
    if head != candidate || head != reported || observed_tracked || reported_tracked || untracked() || !same_flags() {
        return Err("initial candidate checkout is dirty or changed");
    }
    if hidden() { return Err("initial inventory rejects unsupported index flags"); }
    Ok(())
}

fn inventory_entry(kind: &str, mode: &str) -> (ok: bool)
    ensures ok == (kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@ || mode@ == "120000"@)),
{
    kind == "blob" && (mode == "100644" || mode == "100755" || mode == "120000")
}

fn initial_inventory<F: FnOnce() -> bool>(delta: bool, invalid: F) -> (out: Result<(), &'static str>)
    requires invalid.requires(()),
    ensures if delta { out == Err("initial inventory returned a baseline") }
        else { match out {
            Ok(()) => invalid.ensures((), false),
            Err(e) => invalid.ensures((), true) && e@ == "initial inventory rejects unsupported tree entries"@,
        }},
{
    if delta { return Err("initial inventory returned a baseline"); }
    if invalid() { return Err("initial inventory rejects unsupported tree entries"); }
    Ok(())
}

fn inventory_output<T, F: FnOnce() -> T>(passed: bool, encode: F) -> (out: Option<T>)
    requires encode.requires(()),
    ensures if passed { out.is_some() && encode.ensures((), out->Some_0) } else { out.is_none() },
{
    if passed { Some(encode()) } else { None }
}

/// An inventory root declares every governed registry proposed and has never activated enforcement.
pub(crate) fn initial_state(statuses: [Option<&str>; 5], enforcement: Option<&str>)
    -> (accepted: bool)
    ensures accepted == (super::facts::same_text(enforcement, "not-implemented")
        && forall|i: int| 0 <= i < 5 ==> super::facts::same_text(#[trigger] statuses@[i], "proposed")),
{
    broadcast use vstd::array::group_array_axioms;
    for i in 0..5usize
        invariant forall|j: int| 0 <= j < i ==> super::facts::same_text(#[trigger] statuses@[j], "proposed"),
    {
        if !super::facts::matches_text(statuses[i], "proposed") { return false; }
    }
    super::facts::matches_text(enforcement, "not-implemented")
}
}

#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::inputs::checked_path;
#[cfg(not(verus_keep_ghost))]
use crate::wire::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::wire::{self, Response, Status};
#[cfg(not(verus_keep_ghost))]
use crate::{Registrations, historical_git::InstalledGit, issue};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::fs;

#[cfg(not(verus_keep_ghost))]
use crate::wire::InitialRequest as Request;
#[cfg(not(verus_keep_ghost))]
// verus-boundary b36179d4a00d6b5d18aec31cc326446dee7e350905232384e6dd9090d8595524 Open and record the observed Git reader and turn the recorded_result error into the initial request finding.
pub fn judge(req: &Request) -> Response {
    let mut response = req.response(Status::Pass);
    let result = req.validate().and_then(|()| {
        let reader = InstalledGit::observed(
            &req.candidate.root,
            None,
            &req.candidate.commit,
            &req.config_path,
            &req.observations,
        )?;
        let result = evaluate(req, &mut response, &reader);
        let recorded = reader.record(&mut response);
        super::recorded_result(result, recorded)
    });
    if let Err(e) = result {
        issue(&mut response, "E_INITIAL_INPUT", e, "/request", true);
    }
    response
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c58aabec75b21dd4596793f01f4d19a993e68d8bffb5fa5b3b6cf096b766af6d Supply native Git, checkout and profile observations to ordered_rows and first_match before inventory_output gates publication.
fn evaluate(req: &Request, response: &mut Response, reader: &InstalledGit) -> crate::Result<()> {
    req.validate()?;
    let root = &req.candidate.root;
    let actual: std::path::PathBuf = reader.query(json!({"op":"checkout-root"}))?;
    check_origin(
        actual == *root,
        || {
            Ok(
                reader.query::<String>(json!({"op":"verify-tree","endpoint":"candidate"}))?
                    == req.candidate.tree,
            )
        },
        || {
            Ok(reader
                .query::<Vec<String>>(json!({"op":"parents","commit":req.candidate.commit}))?
                .is_empty())
        },
    )?;
    separate_profile(
        req.profile_path.starts_with(".chrono-harness/"),
        &req.profile_path,
        &req.config_path,
    )?;
    let bytes = fs::read(checked_path(root, &req.profile_path)?).map_err(|e| e.to_string())?;
    profile_bytes(&sha256(&bytes), &req.profile_sha256, || {
        Ok(bytes == reader.blob(root, &req.candidate.commit, &req.profile_path)?)
    })?;
    let profile: Value =
        crate::wire::decode(&bytes).map_err(|e| format!("{}: {e}", req.profile_path))?;
    require_initial(profile["schema"] == "chrono-initial-check/v2", || {
        format!(
            "{}#/schema: migrate to chrono-initial-check/v2",
            req.profile_path
        )
    })?;
    let judges = profile["judges"]
        .as_array()
        .ok_or("initial judge bindings")?;
    let bindings = judges.iter().enumerate().collect::<Vec<_>>();
    super::transition::ordered_rows(&bindings, (), |&(index, binding), ()| {
        crate::schema::judge_fields(binding)
            .map_err(|e| format!("{}#/judges/{index}: {e}", req.profile_path))
    })?;
    wire::evidence::<()>(json!({"operation":"validate-initial-profile","profile":profile}))?;
    require_initial(
        profile["host_config"] == req.config_path,
        || "initial host config mismatch",
    )?;
    let index = crate::inputs::first_match(judges, |b| b["id"] == req.judge_id)
        .ok_or("initial judge unregistered")?;
    let binding = &judges[index];
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let image = wire::bound_judge_path(root, binding)?;
    require_initial(
        fs::canonicalize(image).map_err(|e| e.to_string())?
            == fs::canonicalize(&exe).map_err(|e| e.to_string())?,
        || "initial binding differs from actual registration executable",
    )?;
    let snapshot = reader.snapshot("candidate")?;
    let values = snapshot.values;
    require_initial(
        wire::digest(&values)? == req.registry_digest,
        || "initial registry digest mismatch",
    )?;
    let originals = snapshot.bytes.iter().collect::<Vec<_>>();
    super::transition::ordered_rows(&originals, (), |&(path, original), ()| {
        require_initial(
            super::registry_bytes_match(
                original,
                &fs::read(checked_path(root, path)?).map_err(|e| e.to_string())?,
            ),
            || format!("checkout registry differs from candidate: {path}"),
        )
    })?;
    let binding = &req.observations["registry_binding"];
    initial_binding(
        snapshot.selection.is_some(),
        binding["entry_path"] == snapshot.entry_path,
        binding["effective_path"] == snapshot.effective_path,
        &binding["selection"] == snapshot.selection.as_ref().unwrap_or(&Value::Null),
    )?;
    let r = Registrations::load(&values, &req.config_path)?;
    r.require_versions(false)?;
    crate::freeze::check(&Value::Null, r.filemap(), "", &req.candidate.commit, |op| {
        reader.query(op)
    })
    .map_err(|e| format!("E_CONTRACT_FREEZE: {e}"))?;
    // The selector entry is metadata, not one of the five status-bearing
    // registry documents.  Check the documents owned by the loaded view so a
    // selected initial profile is judged by the same proposed-state contract
    // as a direct profile.
    let statuses = [
        r.config(),
        r.judges(),
        r.projects(),
        r.filemap(),
        r.workflow(),
    ]
    .map(|document| document["status"].as_str());
    require_initial(
        initial_state(statuses, r.config()["enforcement"].as_str()),
        || "initial inventory retains proposed registries; activation requires a real DELTA",
    )?;
    let artifacts = facts::artifact_directories(r.config())?;
    let observed = reader.checkout_excluding(root, &req.candidate.commit, &artifacts)?;
    let nonartifact = |paths: &[String]| super::outside_artifacts(&artifacts, paths);
    initial_checkout(
        &observed.head,
        &req.candidate.commit,
        &req.checkout.head,
        !observed.tracked.is_empty(),
        !req.checkout.tracked.is_empty(),
        || {
            !nonartifact(&observed.untracked).is_empty()
                || !nonartifact(&req.checkout.untracked).is_empty()
        },
        || observed.index_flags == req.checkout.index_flags,
        || hidden_flags(&observed.index_flags),
    )?;
    let inventory = reader.inventory()?;
    let tree = inventory.entries;
    initial_inventory(inventory.delta.is_some(), || {
        crate::inputs::first_match(&tree.values().collect::<Vec<_>>(), |e| {
            !inventory_entry(&e.kind, &e.mode)
        })
        .is_some()
    })?;
    crate::references(
        reader,
        root,
        &req.candidate.commit,
        None,
        &r,
        &[],
        &tree,
        response,
    )?;
    let output = inventory_output(response.status == Status::Pass, || {
        json!({"scope":"schema-references-checkout",
            "candidate":req.candidate.commit,"tree":req.candidate.tree,"files":tree.len(),
            "registry_digest":req.registry_digest,"profile_sha256":req.profile_sha256,
            "governance":"not-evaluated","input_closure":r.config()["input_closure"],
            "remaining":["activation","judge execution for a real DELTA","complete input declarations and observations"]})
    });
    super::write_optional(&mut response.outputs, output, |outputs, value| {
        outputs.insert("inventory".into(), value);
        outputs
    });
    Ok(())
}
