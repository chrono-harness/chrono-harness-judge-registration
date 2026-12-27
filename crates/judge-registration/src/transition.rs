//! Finite candidate-owned decoders for explicitly named historical profiles.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn mapping_output(same: bool) -> (out: Result<(), &'static str>)
    ensures out == if same { Ok(()) } else { Err("E_MIGRATION: mapping mismatch") },
{
    if !same { return Err("E_MIGRATION: mapping mismatch"); }
    Ok(())
}

fn preserved_definition<F: FnOnce() -> Result<(), String>>(same: bool, nodes: F)
    -> (out: Result<(), String>)
    requires nodes.requires(()),
    ensures if same { nodes.ensures((), out) }
        else { out matches Err(e) && e@ == "E_MIGRATION: historical definition mismatch"@ },
{
    if !same { return Err("E_MIGRATION: historical definition mismatch".to_string()); }
    nodes()
}

fn historical_node(found: bool) -> (out: Result<(), String>)
    ensures if found { out.is_ok() } else { out matches Err(e) && e@ == "E_MIGRATION: lost historical definition"@ },
{
    if !found { return Err("E_MIGRATION: lost historical definition".to_string()); }
    Ok(())
}

// Every definition must survive before any replacement can satisfy a use.
fn history_passes<S, D, P, U, R>(definitions: D, replacements: P, uses: U, retirements: R)
    -> (out: Result<(), String>)
    where D: FnOnce() -> Result<(), String>, P: FnOnce() -> Result<S, String>,
          U: FnOnce(S) -> Result<(), String>, R: FnOnce() -> Result<(), String>,
    requires definitions.requires(()), replacements.requires(()),
        forall|s: S| #[trigger] uses.requires((s,)), retirements.requires(()),
    ensures (out.is_err() && definitions.ensures((), out))
        || (definitions.ensures((), Ok(())) && (
            (out matches Err(e) && replacements.ensures((), Err(e)))
            || exists|s: S| #[trigger] replacements.ensures((), Ok(s)) && (
                (out.is_err() && uses.ensures((s,), out))
                || (uses.ensures((s,), Ok(())) && retirements.ensures((), out))))),
{
    definitions()?;
    let bound = replacements()?;
    uses(bound)?;
    retirements()
}

fn history_record<N, O, M>(nodes: N, owner: O, methods: M) -> (out: Result<(), String>)
    where N: FnOnce() -> Result<(), String>, O: FnOnce() -> Result<(), String>,
          M: FnOnce() -> Result<(), String>,
    requires nodes.requires(()), owner.requires(()), methods.requires(()),
    ensures (out.is_err() && nodes.ensures((), out))
        || (nodes.ensures((), Ok(())) && (
            (out.is_err() && owner.ensures((), out))
            || (owner.ensures((), Ok(())) && methods.ensures((), out)))),
{
    nodes()?;
    owner()?;
    methods()
}

fn action_sources<T, F: FnOnce() -> Vec<T>>(count: usize, read: F) -> (out: Vec<T>)
    requires count > 0 ==> read.requires(()),
    ensures if count == 0 { out.len() == 0 } else { read.ensures((), out) },
{
    if count == 0 { Vec::new() } else { read() }
}

fn original_method<T, F: FnOnce(T) -> (bool, bool, bool)>(original: Option<T>, fields: F)
    -> (ok: bool)
    requires forall|t:T| original == Some(t) ==> #[trigger] fields.requires((t,)),
    ensures match original {
        None => !ok,
        Some(t) => exists|owner:bool, tool:bool, argv:bool|
            #[trigger] fields.ensures((t,), (owner,tool,argv)) && ok == (owner && tool && argv),
    },
{
    let Some(row) = original else { return false; };
    let (owner, tool, argv) = fields(row);
    owner && tool && argv
}

fn replacement_method(original: bool, from: &str, to: &str, mapped: bool, target: bool)
    -> (out: Result<(), &'static str>)
    ensures out == if original && (from@ == to@ || mapped) && target { Ok(()) }
        else { Err("E_MIGRATION: method replacement must bind original and unique candidate methods with an explicit owner mapping") },
{
    if !original || (from != to && !mapped) || !target {
        return Err("E_MIGRATION: method replacement must bind original and unique candidate methods with an explicit owner mapping");
    }
    Ok(())
}

fn mapped_node<T, F: FnOnce(T) -> bool>(mapping: Option<T>, unique: F)
    -> (out: Result<(), &'static str>)
    requires forall|t:T| mapping == Some(t) ==> #[trigger] unique.requires((t,)),
    ensures match out {
        Ok(()) => mapping matches Some(t) && unique.ensures((t,), true),
        Err(e) => e@ == "E_MIGRATION: missing/ambiguous mapping to unique candidate identity"@
            && (mapping.is_none() || (mapping matches Some(t) && unique.ensures((t,), false))),
    },
{
    if let Some(t) = mapping { if unique(t) { return Ok(()); } }
    Err("E_MIGRATION: missing/ambiguous mapping to unique candidate identity")
}

fn mapped_owner<F: FnOnce() -> bool>(present: bool, resolve: F) -> (out: Result<(), &'static str>)
    requires resolve.requires(()),
    ensures if present { out == Ok(()) } else {
        (out == Ok(()) && resolve.ensures((), true)) ||
        (out == Err("E_MIGRATION: missing retired owner mapping") && resolve.ensures((), false))
    },
{
    if !present && !resolve() { return Err("E_MIGRATION: missing retired owner mapping"); }
    Ok(())
}

fn historical_method<R: FnOnce() -> bool, F: FnOnce() -> Option<bool>>(deferred: bool, replaced: R, method: F)
    -> (out: Result<(), &'static str>)
    requires replaced.requires(()), method.requires(()),
    ensures if deferred { out == Ok(()) } else {
        (replaced.ensures((), true) && out == Ok(())) ||
        (replaced.ensures((), false) && (
            (method.ensures((), None) && out == Err("E_MIGRATION: historical method lost")) ||
            (method.ensures((), Some(false)) && out == Err("E_MIGRATION: historical method changed without supported mapping")) ||
            (method.ensures((), Some(true)) && out == Ok(()))))
    },
{
    if deferred || replaced() { return Ok(()); }
    match method() {
        None => Err("E_MIGRATION: historical method lost"),
        Some(false) => Err("E_MIGRATION: historical method changed without supported mapping"),
        Some(true) => Ok(()),
    }
}

fn legacy_match<T>(same: bool, record: T) -> (selected: Option<T>)
    ensures selected == if same { Some(record) } else { None },
{
    if same { Some(record) } else { None }
}

fn migration_run<C, T, R: FnOnce(C) -> Result<T, String>, L: FnOnce() -> Result<T, String>>(
    original: Option<C>, replay: R, live: L,
) -> (out: Result<T, String>)
    requires forall|c: C| original == Some(c) ==> #[trigger] replay.requires((c,)),
        live.requires(()),
    ensures match original {
        Some(c) => replay.ensures((c,), out),
        None => live.ensures((), out),
    },
{
    match original { Some(c) => replay(c), None => live() }
}

enum Conversion<T, L> { Original(T), Acquire(L) }

fn acquire_source<T, L, V, B, A>(source: Option<Conversion<T,L>>, borrow: B, acquire: A)
    -> (out: Result<Option<V>,String>)
    where B: FnOnce(T) -> V, A: FnOnce(L) -> Result<Option<V>,String>,
    requires
        forall|t:T| source == Some(Conversion::Original(t)) ==> #[trigger] borrow.requires((t,)),
        forall|l:L| source == Some(Conversion::Acquire(l)) ==> #[trigger] acquire.requires((l,)),
    ensures match source {
        None => out == Ok(None),
        Some(Conversion::Original(t)) => out matches Ok(Some(v)) && borrow.ensures((t,), v),
        Some(Conversion::Acquire(l)) => acquire.ensures((l,), out),
    },
{
    match source {
        None => Ok(None),
        Some(Conversion::Original(t)) => Ok(Some(borrow(t))),
        Some(Conversion::Acquire(l)) => acquire(l),
    }
}

fn checked_receipts<T, F: Fn(&T) -> Result<(), String>>(version: &T, process: &T, check: F)
    -> (out: Result<(), String>)
    requires check.requires((version,)), check.requires((process,)),
    ensures (out.is_err() && check.ensures((version,), out))
        || (check.ensures((version,), Ok(())) && check.ensures((process,), out)),
{
    check(version)?;
    check(process)
}

fn original_output<'a, T, C: FnOnce(&'a T) -> T, F: FnOnce() -> T>(
    retained: Option<&'a T>, copy: C, build: F,
) -> (out: T)
    requires forall|t:&'a T| retained == Some(t) ==> #[trigger] copy.requires((t,)),
        retained.is_none() ==> build.requires(()),
    ensures match retained {
        Some(t) => copy.ensures((t,), out),
        None => build.ensures((), out),
    },
{
    match retained { Some(t) => copy(t), None => build() }
}

fn profile_step<T, M, L>(action: ProfileAction, direct: M, legacy: L)
    -> (out: Result<(bool, Option<T>), String>)
    where M: FnOnce() -> T, L: FnOnce() -> Result<Option<T>, String>,
    requires action is Match ==> direct.requires(()), action is Read ==> legacy.requires(()),
    ensures match action {
        ProfileAction::Skip => out == Ok((false, None)),
        ProfileAction::Match => out matches Ok((false, Some(t))) && direct.ensures((), t),
        ProfileAction::Read => match out {
            Ok((required, row)) => required && legacy.ensures((), Ok(row)),
            Err(e) => legacy.ensures((), Err(e)),
        },
    },
{
    match action {
        ProfileAction::Skip => Ok((false, None)),
        ProfileAction::Match => Ok((false, Some(direct()))),
        ProfileAction::Read => Ok((true, legacy()?)),
    }
}

fn selected_profile<T>(mut matching: Vec<T>, legacy: bool, allowed: bool)
    -> (out: Result<Option<T>, &'static str>)
    ensures if matching.len() == 0 && !legacy { out == Ok(None) }
        else if matching.len() != 1 { out == Err("E_MIGRATION_PROFILE: missing/ambiguous historical profile") }
        else if !allowed { out == Err("E_SCHEDULING_CONVERSION: historical registries require a decoder; scheduling cannot acquire its interpreter or execute conversion") }
        else { out == Ok(Some(matching@[0])) },
{
    match profile_choice(matching.len(), legacy, allowed) {
        Err(e) => Err(e),
        Ok(false) => Ok(None),
        Ok(true) => Ok(matching.pop()),
    }
}

fn validator_search<'a, F: FnOnce(&'a str) -> bool>(validator: Option<&'a str>, search: F)
    -> (out: bool)
    requires forall|v:&'a str| validator == Some(v) ==> #[trigger] search.requires((v,)),
    ensures match validator { None => !out, Some(v) => search.ensures((v,), out) },
{
    match validator { Some(v) => search(v), None => false }
}

// A missing target gets a synthetic index. The same validator name must see it too.
fn validator_indices<'a, F, G>(id: &'a str, validator: &'a str, missing: usize, lookup: F, start: G)
    -> (out: (usize, Option<usize>))
    where F: FnOnce(&'a str) -> Option<usize>, G: FnOnce(&'a str) -> Option<usize>,
    requires lookup.requires((id,)), start.requires((validator,)),
    ensures (lookup.ensures((id,), Some(out.0)) || (lookup.ensures((id,), None) && out.0 == missing)),
        if id@ == validator@ { out.1 == Some(out.0) } else { start.ensures((validator,), out.1) },
{
    let target = match lookup(id) { Some(i) => i, None => missing };
    let origin = if id == validator { Some(target) } else { start(validator) };
    (target, origin)
}

fn insert_judge<'a, F: FnOnce(&'a str, usize)>(
    name: Option<&'a str>, index: usize, insert: F,
)
    requires forall|v:&'a str| name == Some(v) ==> #[trigger] insert.requires((v, index)),
    ensures forall|v:&'a str| name == Some(v) ==> #[trigger] insert.ensures((v, index), ()),
{
    if let Some(v) = name { insert(v, index); }
}

fn declared_tool(absolute: bool, path: bool, present: bool) -> (ok: bool)
    ensures ok == (absolute && path && present),
{
    absolute && path && present
}

fn candidate_tool<F: FnOnce() -> bool>(registered: bool, digest: F) -> (ok: bool)
    requires digest.requires(()),
    ensures if registered { digest.ensures((), ok) } else { !ok },
{
    registered && digest()
}

fn replay_input<F: FnOnce() -> Result<bool, String>>(
    input: bool, digest: F, output: bool, script: bool, script_hash: bool, tool: bool,
) -> (out: Result<(), String>)
    requires digest.requires(()),
    ensures match out {
        Ok(()) => input && digest.ensures((), Ok(true)) && output && script && script_hash && tool,
        Err(e) => (input && digest.ensures((), Err(e))) ||
            ((!input || digest.ensures((), Ok(false)) || !output || !script || !script_hash || !tool) &&
             e@ == "E_MIGRATION: retained conversion differs from declared original contract"@),
    },
{
    if !input || !digest()? || !output || !script || !script_hash || !tool {
        return Err("E_MIGRATION: retained conversion differs from declared original contract".to_string());
    }
    Ok(())
}

fn replay_tool(program: bool, basename: bool, executable: bool, sha: bool, argv: bool,
    cwd: bool, environment: bool, stdin: bool) -> (out: Result<(), &'static str>)
    ensures out == if program && basename && executable && sha && argv && cwd && environment && stdin {
        Ok(())
    } else { Err("E_MIGRATION: retained conversion differs from declared original contract") },
{
    if !program || !basename || !executable || !sha || !argv || !cwd || !environment || !stdin {
        return Err("E_MIGRATION: retained conversion differs from declared original contract");
    }
    Ok(())
}

fn replay_process<S: FnOnce() -> Result<bool, String>, O: FnOnce() -> Result<bool, String>>(
    exit: i32, failure: bool, executable: bool, sha: bool, argv: bool, environment: bool,
    stdin: S, output: O, declared: bool, candidate: bool,
) -> (out: Result<(), String>)
    requires stdin.requires(()), output.requires(()),
    ensures ({
        let valid = exit == 0 && !failure && executable && sha && argv && environment;
        match out {
            Ok(()) => valid && stdin.ensures((), Ok(true)) && output.ensures((), Ok(true)) &&
                (declared || candidate),
            Err(e) => (valid && (stdin.ensures((), Err(e)) ||
                       (stdin.ensures((), Ok(true)) && output.ensures((), Err(e))))) ||
                ((!valid || stdin.ensures((), Ok(false)) ||
                  (stdin.ensures((), Ok(true)) && output.ensures((), Ok(false))) ||
                  (!declared && !candidate)) &&
                  e@ == "E_MIGRATION: retained conversion differs from declared original contract"@),
        }
    }),
{
    if exit != 0 || failure || !executable || !sha || !argv || !environment ||
        !stdin()? || !output()? || (!declared && !candidate) {
        return Err("E_MIGRATION: retained conversion differs from declared original contract".to_string());
    }
    Ok(())
}

fn live_script(fixed: &[u8], actual: &[u8]) -> (out: Result<(), &'static str>)
    ensures out == if fixed@ == actual@ { Ok(()) }
        else { Err("E_MIGRATION: decoder differs from fixed candidate") },
{
    if !super::registry_bytes_match(fixed, actual) {
        return Err("E_MIGRATION: decoder differs from fixed candidate");
    }
    Ok(())
}

fn live_process<F: FnOnce() -> String, C: FnOnce() -> Result<bool, String>>(
    exit: i32, failure: bool, diagnostic: F, checkout: C,
) -> (out: Result<(), String>)
    requires diagnostic.requires(()), checkout.requires(()),
    ensures if exit != 0 || failure { out.is_err() && diagnostic.ensures((), out->Err_0) }
        else { match out {
            Ok(()) => checkout.ensures((), Ok(true)),
            Err(e) => checkout.ensures((), Err(e)) || (checkout.ensures((), Ok(false)) &&
                e@ == "E_SNAPSHOT_DIRTY: migration changed candidate inputs"@),
        } },
{
    if exit != 0 || failure { return Err(diagnostic()); }
    if !checkout()? { return Err("E_SNAPSHOT_DIRTY: migration changed candidate inputs".to_string()); }
    Ok(())
}

enum ProfileAction { Match, Read, Skip }

fn profile_action(versioned: bool, from: bool, to: bool, filemap: bool) -> (out: ProfileAction)
    ensures (out is Match) == (versioned && from && to),
        (out is Read) == (!versioned && filemap),
        (out is Skip) == (if versioned { !from || !to } else { !filemap }),
{
    if versioned {
        if from && to { ProfileAction::Match } else { ProfileAction::Skip }
    } else if filemap { ProfileAction::Read } else { ProfileAction::Skip }
}

fn profile_blob<T, F: FnOnce(&String) -> bool>(read: Result<T, String>, fatal: F)
    -> (out: Result<Option<T>, String>)
    requires forall|e: &String| read == Err::<T, String>(*e) ==> #[trigger] fatal.requires((e,)),
    ensures match read {
        Ok(bytes) => out == Ok(Some(bytes)),
        Err(e) => (fatal.ensures((&e,), true) && out == Err(e)) ||
            (fatal.ensures((&e,), false) && out == Ok(None)),
    },
{
    match read {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) => if fatal(&e) { Err(e) } else { Ok(None) },
    }
}

fn profile_choice(count: usize, legacy_required: bool, allowed: bool)
    -> (out: Result<bool, &'static str>)
    ensures out == if count == 0 && !legacy_required { Ok(false) }
        else if count != 1 { Err("E_MIGRATION_PROFILE: missing/ambiguous historical profile") }
        else if !allowed { Err("E_SCHEDULING_CONVERSION: historical registries require a decoder; scheduling cannot acquire its interpreter or execute conversion") }
        else { Ok(true) },
{
    if count == 0 && !legacy_required { return Ok(false); }
    if count != 1 { return Err("E_MIGRATION_PROFILE: missing/ambiguous historical profile"); }
    if !allowed {
        return Err("E_SCHEDULING_CONVERSION: historical registries require a decoder; scheduling cannot acquire its interpreter or execute conversion");
    }
    Ok(true)
}

fn conversion_source<T, F: FnOnce(&T) -> bool>(source: Option<T>, missing: F)
    -> (out: Result<Option<T>, &'static str>)
    requires forall|v: &T| source == Some(*v) ==> #[trigger] missing.requires((v,)),
    ensures match source {
        None => out == Ok(None),
        Some(v) => (missing.ensures((&v,), true) &&
                out == Err("E_MIGRATION: collection lacks original conversion evidence"))
            || (missing.ensures((&v,), false) && out == Ok(Some(v))),
    },
{
    if let Some(v) = source {
        if missing(&v) { return Err("E_MIGRATION: collection lacks original conversion evidence"); }
        return Ok(Some(v));
    }
    Ok(None)
}

fn migration_pair(script: bool, test: bool) -> (out: Result<(), &'static str>)
    ensures out == if script && test { Ok(()) } else { Err("E_TEST_PAIR: migration script") },
{
    if !script || !test { return Err("E_TEST_PAIR: migration script"); }
    Ok(())
}

fn decode_schema(versioned: bool, selected: bool) -> (out: (&'static str, bool, bool))
    ensures out.0 == (if selected { "chrono-historical-decode/v3" }
                      else if versioned { "chrono-historical-decode/v2" }
                      else { "chrono-historical-decode/v1" }),
        out.1 == (versioned || selected), out.2 == !versioned,
{
    let schema = if selected { "chrono-historical-decode/v3" }
        else if versioned { "chrono-historical-decode/v2" }
        else { "chrono-historical-decode/v1" };
    (schema, selected || versioned, !versioned)
}

fn version_admission<F: FnOnce() -> Result<(), String>>(
    exit: i32, failure: bool, required: bool, validate: F,
) -> (out: Result<(), String>)
    requires validate.requires(()),
    ensures if exit != 0 || failure { out matches Err(e) && e@ == "version probe failed"@ }
        else if required { validate.ensures((), out) } else { out == Ok(()) },
{
    if exit != 0 || failure { return Err("version probe failed".to_string()); }
    if required { validate() } else { Ok(()) }
}

fn collection_manifest(scope: &Option<super::wire::Scope>) -> (out: Option<&str>)
    ensures match scope {
        Some(super::wire::Scope::Collect { manifest }) => out matches Some(path) && path@ == manifest@,
        _ => out.is_none(),
    },
{
    match scope {
        Some(super::wire::Scope::Collect { manifest }) => Some(manifest.as_str()),
        _ => None,
    }
}

fn original_unit(scope: &Option<super::wire::Scope>, expected: &str) -> (out: bool)
    ensures out == match scope {
        Some(super::wire::Scope::Unit { unit }) => unit@ == expected@,
        _ => false,
    },
{
    match scope {
        Some(super::wire::Scope::Unit { unit }) => unit.as_str() == expected,
        _ => false,
    }
}

fn optional_check<T, F: FnOnce(T) -> Result<(), String>>(value: Option<T>, check: F)
    -> (out: Result<(), String>)
    requires forall|v:T| value == Some(v) ==> #[trigger] check.requires((v,)),
    ensures match value { Some(v) => check.ensures((v,), out), None => out == Ok(()) },
{
    match value { Some(v) => check(v), None => Ok(()) }
}

fn view_checks<B, F, R, T>(binding: Option<B>, freeze: F, reservations: R, retirements: T)
    -> (out: Result<(), String>)
    where F: FnOnce(B) -> Result<(), String>, R: FnOnce() -> Result<(), String>,
        T: FnOnce() -> Result<(), String>,
    requires forall|b:B| binding == Some(b) ==> #[trigger] freeze.requires((b,)),
        reservations.requires(()), retirements.requires(()),
    ensures
        (out.is_err() && (binding matches Some(b) && freeze.ensures((b,), out)))
        || ((match binding { None => true, Some(b) => freeze.ensures((b,), Ok(())) })
            && ((out.is_err() && reservations.ensures((), out))
                || (reservations.ensures((), Ok(())) && retirements.ensures((), out)))),
{
    optional_check(binding, freeze)?;
    reservations()?;
    retirements()
}

fn snapshot_route<V, S, T, F, C, L, N>(
    prior: Option<(V, bool)>, selected: bool, snapshots: S,
    fixed: F, check: C, load: L, fresh: N,
) -> (out: Result<T, String>)
    where F: FnOnce(V, S) -> Result<T, String>, C: FnOnce(&V, &S) -> Result<(), String>,
        L: FnOnce(V, S) -> Result<T, String>, N: FnOnce(S) -> Result<T, String>,
    requires
        forall|v:V| prior == Some((v, true)) ==> #[trigger] fixed.requires((v, snapshots)),
        forall|v:V| prior == Some((v, false)) && selected ==> #[trigger] check.requires((&v, &snapshots)),
        forall|v:V| prior == Some((v, false)) ==> #[trigger] load.requires((v, snapshots)),
        prior.is_none() ==> fresh.requires((snapshots,)),
    ensures match prior {
        None => fresh.ensures((snapshots,), out),
        Some((v, true)) => fixed.ensures((v, snapshots), out),
        Some((v, false)) => if selected {
            (out matches Err(e) && check.ensures((&v, &snapshots), Err(e)))
            || (check.ensures((&v, &snapshots), Ok(())) && load.ensures((v, snapshots), out))
        } else { load.ensures((v, snapshots), out) },
    },
{
    match prior {
        None => fresh(snapshots),
        Some((v, true)) => fixed(v, snapshots),
        Some((v, false)) => {
            if selected { check(&v, &snapshots)?; }
            load(v, snapshots)
        },
    }
}

// Each successful row supplies the state consumed by the next row.
pub(crate) fn ordered_rows<'a, A, S, F>(rows: &'a [A], initial: S, step: F)
    -> (out: Result<S, String>)
    where F: Fn(&'a A, S) -> Result<S, String>,
    requires forall|a:&'a A,s:S| #[trigger] step.requires((a,s)),
    ensures exists|states:Seq<S>| states.len() > 0 && states[0] == initial
        && states.len() <= rows.len() + 1
        && (forall|i:int| 0 <= i < states.len()-1 ==> #[trigger] step.ensures(
            (&rows@[i], states[i]), Ok(states[i+1])))
        && match out {
            Ok(value) => states.len() == rows.len()+1 && states.last() == value,
            Err(e) => states.len() <= rows.len()
                && step.ensures((&rows@[states.len()-1], states.last()), Err(e)),
        },
{
    let mut state = initial;
    let ghost mut states = seq![initial];
    for i in 0..rows.len()
        invariant
            forall|a:&'a A,s:S| #[trigger] step.requires((a,s)),
            states.len() == i+1, states[0] == initial, states.last() == state,
            forall|j:int| 0 <= j < i ==> #[trigger] step.ensures(
                (&rows@[j], states[j]), Ok(states[j+1])),
    {
        match step(&rows[i], state) {
            Err(e) => {
                assert(states.len() <= rows.len());
                return Err(e);
            },
            Ok(next) => {
                proof {
                    assert forall|j:int| 0 <= j <= i implies #[trigger] step.ensures(
                        (&rows@[j], states.push(next)[j]), Ok(states.push(next)[j+1])) by {
                        if j < i { assert(step.ensures((&rows@[j], states[j]), Ok(states[j+1]))); }
                    }
                    states = states.push(next);
                }
                state = next;
            }
        }
    }
    assert(states.len() == rows.len()+1);
    Ok(state)
}

fn first_named<'a, T, F: Fn(&'a T) -> bool>(rows: &'a [T], missing: &'static str, matches_id: F)
    -> (out: Result<&'a T, &'static str>)
    requires forall|t:&'a T| #[trigger] matches_id.requires((t,)),
    ensures match out {
        Ok(t) => exists|i:int| 0 <= i < rows.len() && *t == rows@[i]
            && #[trigger] matches_id.ensures((&rows@[i],), true)
            && forall|j:int| 0 <= j < i ==> matches_id.ensures((&#[trigger] rows@[j],), false),
        Err(e) => e@ == missing@
            && forall|i:int| 0 <= i < rows.len() ==> matches_id.ensures((&#[trigger] rows@[i],), false),
    },
{
    for i in 0..rows.len()
        invariant
            forall|t:&'a T| #[trigger] matches_id.requires((t,)),
            forall|j:int| 0 <= j < i ==> matches_id.ensures((&#[trigger] rows@[j],), false),
    {
        if matches_id(&rows[i]) { return Ok(&rows[i]); }
    }
    Err(missing)
}

fn conversion_record<T, F: FnOnce(Option<T>) -> Result<T, String>>(
    absent: bool, prior: Option<T>, replay: F,
) -> (out: Result<Option<T>, String>)
    requires !absent ==> replay.requires((prior,)),
    ensures if absent { out == Ok(prior) } else {
        match out {
            Ok(Some(v)) => replay.ensures((prior,), Ok(v)),
            Ok(None) => false,
            Err(e) => replay.ensures((prior,), Err(e)),
        }
    },
{
    if absent { return Ok(prior); }
    Ok(Some(replay(prior)?))
}

fn from_manifest<T, F: FnOnce() -> Result<T, String>>(loaded: Option<T>, read: F)
    -> (out: Result<T, String>)
    requires read.requires(()),
    ensures match loaded { Some(value) => out == Ok(value), None => read.ensures((), out) },
{
    match loaded { Some(value) => Ok(value), None => read() }
}

fn manifest_schema(schema: &str) -> (out: Result<(), &'static str>)
    ensures out == if schema@ == "chrono-full-collection/v1"@ || schema@ == "chrono-ci-collection/v1"@ {
        Ok(())
    } else { Err("E_COLLECTION_INPUT: manifest schema") },
{
    if schema != "chrono-full-collection/v1" && schema != "chrono-ci-collection/v1" {
        return Err("E_COLLECTION_INPUT: manifest schema");
    }
    Ok(())
}

fn unit_registration(first: bool, transported: &str, expected: &str) -> (out: Result<(), &'static str>)
    ensures out == if first && transported@ == expected@ { Ok(()) }
        else { Err("E_COLLECTION_INPUT: original unit registration") },
{
    if !first || transported != expected { return Err("E_COLLECTION_INPUT: original unit registration"); }
    Ok(())
}

fn report_digest(actual: &str, expected: &str) -> (out: Result<(), &'static str>)
    ensures out == if actual@ == expected@ { Ok(()) }
        else { Err("E_COLLECTION_INPUT: original report digest") },
{
    if actual != expected { return Err("E_COLLECTION_INPUT: original report digest"); }
    Ok(())
}

fn registration_request(id: Option<&str>) -> (out: Result<(), &'static str>)
    ensures out == if super::facts::same_text(id, "registration") { Ok(()) }
        else { Err("E_COLLECTION_INPUT: original registration request") },
{
    if !super::facts::matches_text(id, "registration") {
        return Err("E_COLLECTION_INPUT: original registration request");
    }
    Ok(())
}

fn conversion_binding(
    base: bool, base_tree: bool, candidate: bool, candidate_tree: bool, registry: bool,
    context: bool, runner: bool, unit: bool, bindings: bool, directory: bool,
) -> (out: Result<(), &'static str>)
    ensures out == if base && base_tree && candidate && candidate_tree && registry &&
        context && runner && unit && bindings && directory { Ok(()) }
        else { Err("E_COLLECTION_INPUT: original conversion bootstrap binding") },
{
    if !base || !base_tree || !candidate || !candidate_tree || !registry ||
        !context || !runner || !unit || !bindings || !directory {
        return Err("E_COLLECTION_INPUT: original conversion bootstrap binding");
    }
    Ok(())
}

fn retain_first<T, F: FnOnce() -> T>(retained: Option<T>, input: bool, output: bool, script: bool, copy: F)
    -> (out: Result<T, &'static str>)
    requires copy.requires(()),
    ensures match retained {
        None => out.is_ok() && copy.ensures((), out->Ok_0),
        Some(previous) => out == if input && output && script { Ok(previous) }
            else { Err("E_COLLECTION_INPUT: conflicting original conversion") },
    },
{
    let Some(previous) = retained else { return Ok(copy()); };
    if !input || !output || !script {
        return Err("E_COLLECTION_INPUT: conflicting original conversion");
    }
    Ok(previous)
}

fn collected_conversion<'a, T, F: FnOnce(&'a str) -> Result<Option<T>, String>>(
    manifest: Option<&'a str>, read: F,
) -> (out: Result<Option<T>, String>)
    requires forall|path: &'a str| manifest == Some(path) ==> #[trigger] read.requires((path,)),
    ensures match manifest { Some(path) => read.ensures((path,), out), None => out == Ok(None) },
{
    match manifest { Some(path) => read(path), None => Ok(None) }
}

fn ci_environment<'a, T>(provided: Option<&'a T>, empty: &'a T) -> (out: (&'a T, bool))
    ensures out == match provided { Some(env) => (env, true), None => (empty, false) },
{
    match provided { Some(env) => (env, true), None => (empty, false) }
}

fn reused_tool<'a, T, F: FnOnce() -> Result<T, String>>(id: Option<&'a str>, decode: F)
    -> (out: Result<Option<(&'a str, T)>, String>)
    requires decode.requires(()),
    ensures match id {
        None => out == Ok(None),
        Some(key) => match out {
            Ok(Some((name, value))) => name == key && decode.ensures((), Ok(value)),
            Ok(None) => false,
            Err(e) => decode.ensures((), Err(e)),
        },
    },
{
    let Some(key) = id else { return Ok(None); };
    Ok(Some((key, decode()?)))
}

fn fragment_kind(kind: &str) -> (out: Option<(&'static str, bool)>)
    ensures out == if kind@ == "test"@ { Some(("test binding", true)) }
        else if kind@ == "script"@ { Some(("scripts", false)) }
        else if kind@ == "project"@ { Some(("projects", false)) } else { None },
{
    if kind == "test" { Some(("test binding", true)) }
    else if kind == "script" { Some(("scripts", false)) }
    else if kind == "project" { Some(("projects", false)) } else { None }
}

enum FragmentConflict { Survives, WrongSource }

fn previous_owner(origin: Option<Option<&str>>, source: &str) -> (out: Option<bool>)
    ensures match origin {
        None => out.is_none(),
        Some(path) => out == Some(path matches Some(name) && name@ == source@),
    },
{
    match origin { None => None, Some(path) => Some(path == Some(source)) }
}

fn fragment_owner<F: FnOnce() -> bool>(survives: bool, previous: Option<bool>, retained: F)
    -> (out: Result<(), FragmentConflict>)
    requires retained.requires(()),
    ensures if survives { out matches Err(FragmentConflict::Survives) }
        else { match previous {
            Some(owns) => if owns { out.is_ok() } else { out matches Err(FragmentConflict::WrongSource) },
            None => (out.is_ok() && retained.ensures((), true)) ||
                ((out matches Err(FragmentConflict::WrongSource)) && retained.ensures((), false)),
        } },
{
    if survives { return Err(FragmentConflict::Survives); }
    let owns = match previous { Some(owned) => owned, None => retained() };
    if !owns { return Err(FragmentConflict::WrongSource); }
    Ok(())
}

fn validator_edge<F: FnOnce(&str) -> Option<usize>>(name: Option<&str>, unknown: usize, lookup: F)
    -> (out: Option<usize>)
    requires forall|id: &str| name == Some(id) ==> #[trigger] lookup.requires((id,)),
    ensures match name {
        None => out == None::<usize>,
        Some(id) => out matches Some(index) && (lookup.ensures((id,), Some(index)) ||
            (lookup.ensures((id,), None) && index == unknown)),
    },
{
    let Some(id) = name else { return None; };
    match lookup(id) { Some(index) => Some(index), None => Some(unknown) }
}

fn test_row<'a>(kind: Option<&str>, replacement: Option<&'a str>, include_null: bool)
    -> (out: Option<Option<&'a str>>)
    ensures out == if super::facts::same_text(kind, "test") && (include_null || replacement.is_some()) {
        Some(replacement)
    } else { None },
{
    if !super::facts::matches_text(kind, "test") || (!include_null && replacement.is_none()) {
        return None;
    }
    Some(replacement)
}

fn target_name(id: &str, qualified: bool) -> (name: String)
    ensures name@ == if qualified { id@ } else { "test:"@ + id@ },
{
    if qualified { return id.to_string(); }
    let mut name = "test:".to_string();
    name.push_str(id);
    name
}

fn distinct_request(duplicate: bool, requests: bool) -> (out: Result<(), &'static str>)
    ensures out == if !duplicate { Ok(()) }
        else if requests { Err("E_REQUIRED_TEST_REMOVED: ambiguous retirement request") }
        else { Err("E_REQUIRED_TEST_REMOVED: ambiguous replacement") },
{
    if !duplicate { return Ok(()); }
    if requests { Err("E_REQUIRED_TEST_REMOVED: ambiguous retirement request") }
    else { Err("E_REQUIRED_TEST_REMOVED: ambiguous replacement") }
}

// A second match is enough to reject a supposedly unique declaration.
pub(crate) fn matching_rows<T, F: Fn(&T) -> bool>(rows: &[T], matches_row: F)
    -> (out: (Option<&T>, bool))
    requires forall|row: &T| #[trigger] matches_row.requires((row,)),
    ensures match out.0 {
        None => !out.1 && forall|j: int| 0 <= j < rows.len() ==>
            matches_row.ensures((&#[trigger] rows@[j],), false),
        Some(row) => exists|k: int| 0 <= k < rows.len() && row == &rows@[k]
            && matches_row.ensures((&#[trigger] rows@[k],), true)
            && (forall|j: int| 0 <= j < k ==> matches_row.ensures((&#[trigger] rows@[j],), false))
            && (if out.1 {
                exists|j: int| k < j < rows.len() && matches_row.ensures((&#[trigger] rows@[j],), true)
            } else {
                forall|j: int| k < j < rows.len() ==> matches_row.ensures((&#[trigger] rows@[j],), false)
            }),
    },
{
    let mut first: Option<usize> = None;
    for i in 0..rows.len()
        invariant
            forall|row: &T| #[trigger] matches_row.requires((row,)),
            first matches Some(k) ==> k < i,
            forall|j: int| 0 <= j < i ==> matches_row.ensures((&#[trigger] rows@[j],), first == Some(j as usize)),
    {
        if matches_row(&rows[i]) {
            if let Some(k) = first {
                assert(matches_row.ensures((&rows@[k as int],), true));
                assert(exists|j: int| k < j < rows.len() && matches_row.ensures((&#[trigger] rows@[j],), true));
                return (Some(&rows[k]), true);
            }
            first = Some(i);
        }
    }
    match first {
        None => (None, false),
        Some(k) => {
            assert(matches_row.ensures((&rows@[k as int],), true));
            (Some(&rows[k]), false)
        },
    }
}

fn unique_match<T>(result: (Option<T>, bool)) -> (row: Option<T>)
    ensures row == if result.1 { None } else { result.0 },
{
    if result.1 { None } else { result.0 }
}

fn only_row<T>(rows: &[T]) -> (out: Option<&T>)
    ensures if rows.len() == 1 { out == Some(&rows@[0]) } else { out == None::<&T> },
{
    if rows.len() != 1 { return None; }
    Some(&rows[0])
}

fn repair_target<U: FnOnce(&str) -> bool, M: FnOnce(&str) -> bool>(
    same: bool, node: &str, target: Option<&str>, unique: U, mapped: M,
) -> (ok: bool)
    requires forall|name: &str| #[trigger] unique.requires((name,)),
        forall|name: &str| #[trigger] mapped.requires((name,)),
    ensures match target {
        None => !ok,
        Some(to) => exists|valid: bool| #[trigger] unique.ensures((to,), valid) &&
            (if !same || !valid { !ok } else if node@ == to@ { ok } else { mapped.ensures((to,), ok) }),
    },
{
    let Some(to) = target else { return false; };
    let valid = unique(to);
    assert(unique.ensures((to,), valid));
    same && valid && (node == to || mapped(to))
}

fn removed_test<T>(old: Option<T>, test: bool, survives: bool) -> (out: Option<T>)
    ensures out == if test && !survives { old } else { None },
{
    if !test || survives { return None; }
    old
}

fn require_retirement<F: FnOnce() -> String>(valid: bool, error: F) -> (out: Result<(), String>)
    requires error.requires(()),
    ensures if valid { out == Ok(()) } else { out.is_err() && error.ensures((), out->Err_0) },
{
    if valid { Ok(()) } else { Err(error()) }
}

fn defining_owner<'a>(project: Option<&'a str>, script: Option<&'a str>)
    -> (out: Option<(&'static str, &'static str, &'static str, &'a str)>)
    ensures out == match project {
        Some(id) => Some(("projects", "project", "test_project", id)),
        None => match script { Some(id) => Some(("scripts", "script", "test_script", id)), None => None },
    },
{
    if let Some(id) = project { return Some(("projects", "project", "test_project", id)); }
    if let Some(id) = script { return Some(("scripts", "script", "test_script", id)); }
    None
}

enum OwnerError { Missing, Mismatch }

fn owner_identity<'a>(owner: Option<&'a str>, id: Option<&str>, defining: &str)
    -> (out: Result<&'a str, OwnerError>)
    ensures match owner {
        None => out matches Err(OwnerError::Missing),
        Some(value) => if super::facts::same_text(id, defining) { out == Ok(value) }
            else { out matches Err(OwnerError::Mismatch) },
    },
{
    let Some(value) = owner else { return Err(OwnerError::Missing); };
    if !super::facts::matches_text(id, defining) { return Err(OwnerError::Mismatch); }
    Ok(value)
}

fn previous_pair(producer: bool, paired: bool) -> (found: bool)
    ensures found == (producer && paired),
{ producer && paired }

fn pair_survives(producer: bool, test: bool) -> (found: bool)
    ensures found == (producer || test),
{ producer || test }

fn joint_pair<S: FnOnce() -> bool, D: FnOnce() -> Result<bool, String>>(
    unique: bool, survives: S, declaration: D,
) -> (out: Result<bool, String>)
    requires survives.requires(()), declaration.requires(()),
    ensures if !unique { out == Ok(false) }
        else { (survives.ensures((), true) && out == Ok(false)) ||
            (survives.ensures((), false) && declaration.ensures((), out)) },
{
    if !unique || survives() { return Ok(false); }
    declaration()
}

#[verifier::prophetic]
spec fn definition_ok<F: Fn(usize) -> Result<(), String>>(check: F, i: usize) -> bool {
    exists|result: Result<(), String>| #[trigger] check.ensures((i,), result) && result.is_ok()
}

fn check_definitions<F: Fn(usize) -> Result<(), String>>(count: usize, check: F)
    -> (out: Result<(), String>)
    requires forall|i: usize| i < count ==> #[trigger] check.requires((i,)),
    ensures match out {
        Ok(()) => forall|i: usize| i < count ==> #[trigger] definition_ok(check, i),
        Err(e) => exists|i: usize| i < count && #[trigger] check.ensures((i,), Err(e)) &&
            forall|j: usize| j < i ==> #[trigger] definition_ok(check, j),
    },
{
    for i in 0..count
        invariant
            forall|j: usize| j < count ==> #[trigger] check.requires((j,)),
            forall|j: usize| j < i ==> #[trigger] definition_ok(check, j),
    {
        let result = check(i);
        assert(check.ensures((i,), result));
        if let Err(e) = result { return Err(e); }
        assert(definition_ok(check, i));
    }
    Ok(())
}

fn consistent_priors<F: Fn(usize) -> bool>(count: usize, agrees: F) -> (ok: bool)
    requires forall|i: usize| i < count ==> #[trigger] agrees.requires((i,)),
    ensures if ok { forall|i: usize| i < count ==> #[trigger] agrees.ensures((i,), true) }
        else { exists|i: usize| i < count && #[trigger] agrees.ensures((i,), false) },
{
    for i in 0..count
        invariant
            forall|j: usize| j < count ==> #[trigger] agrees.requires((j,)),
            forall|j: usize| j < i ==> #[trigger] agrees.ensures((j,), true),
    {
        if !agrees(i) { return false; }
    }
    true
}

fn prior_view<T>(prior: Option<(T, bool, bool, bool)>)
    -> (out: Result<Option<(T, bool)>, &'static str>)
    ensures match prior {
        None => out == Ok(None),
        Some((view, same, bound, fixed)) => if same && bound { out == Ok(Some((view, fixed))) }
            else { out == Err("registration view binding mismatch") },
    },
{
    let Some((view, same, bound, fixed)) = prior else { return Ok(None); };
    if !same || !bound { return Err("registration view binding mismatch"); }
    Ok(Some((view, fixed)))
}

fn selected_endpoints<C: FnOnce() -> bool, F: FnOnce() -> Result<bool, String>, G: FnOnce() -> bool>(
    v2: bool, identities: bool, candidate: C, converted: bool, original: F, bytes: G,
) -> (out: Result<(), String>)
    requires candidate.requires(()), original.requires(()), bytes.requires(()),
    ensures ({
        let matched = v2 && identities && candidate.ensures((), true);
        match out {
            Ok(()) => matched && original.ensures((), Ok(true)) && (!converted || bytes.ensures((), true)),
            Err(e) => ((!v2 || !identities || candidate.ensures((), false)) &&
                    e@ == "registration view selection binding mismatch"@)
                || (matched && (original.ensures((), Err(e)) ||
                    ((original.ensures((), Ok(false)) ||
                     (original.ensures((), Ok(true)) && converted && bytes.ensures((), false))) &&
                      e@ == "registration view original endpoint mismatch"@))),
        }
    }),
{
    if !v2 || !identities || !candidate() {
        return Err("registration view selection binding mismatch".to_string());
    }
    if !original()? || (converted && !bytes()) {
        return Err("registration view original endpoint mismatch".to_string());
    }
    Ok(())
}

fn original_endpoint<F: FnOnce() -> Result<bool, String>, G: FnOnce() -> bool>(
    converted: bool, restored: F, retained: G,
) -> (out: Result<bool, String>)
    requires restored.requires(()), retained.requires(()),
    ensures if converted { out.is_ok() && retained.ensures((), out->Ok_0) }
        else { restored.ensures((), out) },
{
    if converted { Ok(retained()) } else { restored() }
}

fn snapshot_digest(actual: &str, expected: &str) -> (out: Result<(), &'static str>)
    ensures out == if actual@ == expected@ { Ok(()) } else { Err("registry digest mismatch") },
{
    if actual != expected { return Err("registry digest mismatch"); }
    Ok(())
}

fn migration_reports<T, F: FnOnce() -> Result<T, String>>(count: usize, load: F) -> (out: Result<T, String>)
    requires load.requires(()),
    ensures if count == 0 {
        out matches Err(e) && e@ == "E_COLLECTION_INPUT: migration test has no registered unit"@
    } else { load.ensures((), out) },
{
    if count == 0 { return Err("E_COLLECTION_INPUT: migration test has no registered unit".to_string()); }
    load()
}

fn check_reader<F: FnOnce() -> Result<(), String>>(needed: bool, check: F) -> (out: Result<(), String>)
    requires check.requires(()),
    ensures if needed { check.ensures((), out) } else { out == Ok(()) },
{
    if needed { check() } else { Ok(()) }
}

fn projection_reply<T, F: FnOnce(String) -> T>(result: Result<T, String>, error: F) -> (out: T)
    requires forall|message: String| result == Err::<T, String>(message) ==> #[trigger] error.requires((message,)),
    ensures match result {
        Ok(value) => out == value,
        Err(message) => error.ensures((message,), out),
    },
{
    match result { Ok(value) => value, Err(message) => error(message) }
}

fn validated_projection<T, F: FnOnce() -> T>(valid: Result<(), String>, project: F)
    -> (out: Result<T, String>)
    requires project.requires(()),
    ensures match valid {
        Ok(()) => out.is_ok() && project.ensures((), out->Ok_0),
        Err(e) => out == Err(e),
    },
{
    valid?;
    Ok(project())
}

fn shareable(v2: bool, converted: bool) -> (yes: bool)
    ensures yes == (v2 && !converted),
{
    v2 && !converted
}

fn fixed_unit(v2: bool, converted: bool, empty_history: bool) -> (yes: bool)
    ensures yes == (v2 && !converted && empty_history),
{
    shareable(v2, converted) && empty_history
}

fn keep_document(path: &str, effective: &str, projects: &str, judges: &str) -> (yes: bool)
    ensures yes == (path@ == effective@ || path@ == projects@ || path@ == judges@),
{
    path == effective || path == projects || path == judges
}

fn fold_shared<T, K, F: FnOnce(T, Vec<K>) -> T>(view: T, paths: Vec<K>, fold: F) -> (out: T)
    requires fold.requires((view, paths)),
    ensures if paths.len() == 0 { out == view } else { fold.ensures((view, paths), out) },
{
    if paths.is_empty() { return view; }
    fold(view, paths)
}

fn shared_path<'a>(path: &'a str, identical: bool) -> (out: Option<&'a str>)
    ensures out == if identical { Some(path) } else { None },
{
    if identical { Some(path) } else { None }
}

fn shared_source<T>(shared: Option<T>, v2: bool, converted: bool)
    -> (out: Result<Option<T>, &'static str>)
    ensures out == if shared.is_none() || (v2 && !converted) { Ok(shared) }
        else { Err("unsupported shared registration documents") },
{
    if shared.is_some() && !shareable(v2, converted) {
        return Err("unsupported shared registration documents");
    }
    Ok(shared)
}

fn restore_shared<T, F: FnOnce(T) -> bool>(source: Option<T>, insert: F)
    -> (out: Result<(), &'static str>)
    requires forall|value: T| source == Some(value) ==> #[trigger] insert.requires((value,)),
    ensures match source {
        None => out == Err("missing shared registration document"),
        Some(value) => (insert.ensures((value,), true) && out == Err("conflicting shared registration document"))
            || (insert.ensures((value,), false) && out == Ok(())),
    },
{
    let Some(value) = source else { return Err("missing shared registration document"); };
    if insert(value) { return Err("conflicting shared registration document"); }
    Ok(())
}

fn fixed_binding(digest: bool, entry: bool, base: bool, candidate: bool,
    base_selection: bool, candidate_selection: bool) -> (out: Result<(), &'static str>)
    ensures out == if digest && entry && base && candidate && (base_selection || candidate_selection) {
        Ok(())
    } else { Err("fixed registration view endpoint binding mismatch") },
{
    if !digest || !entry || !base || !candidate || !super::selection_required(base_selection, candidate_selection) {
        return Err("fixed registration view endpoint binding mismatch");
    }
    Ok(())
}

fn accept_rebuilt<T>(fixed_checkout: bool, same: bool, endpoints: T)
    -> (out: Result<T, &'static str>)
    ensures out == if same { Ok(endpoints) }
        else if fixed_checkout { Err("fixed registration view differs from its original endpoints") }
        else { Err("E_COLLECTION_INPUT: original registration view differs") },
{
    if same { return Ok(endpoints); }
    if fixed_checkout { Err("fixed registration view differs from its original endpoints") }
    else { Err("E_COLLECTION_INPUT: original registration view differs") }
}

fn checkout_view<T, F: FnOnce() -> Result<T, String>, S: FnOnce() -> Result<T, String>>(
    fixed: bool, snapshots: F, selected: S,
) -> (out: Result<T, String>)
    requires snapshots.requires(()), selected.requires(()),
    ensures if fixed { snapshots.ensures((), out) } else { selected.ensures((), out) },
{
    if fixed { snapshots() } else { selected() }
}

fn shared_binding<F: FnOnce() -> Result<bool, String>>(shared: bool, selected: bool, digest: F)
    -> (out: Result<(), String>)
    requires digest.requires(()),
    ensures if !shared { out == Ok(()) }
        else if !selected { out matches Err(e) && e@ == "shared registration document binding mismatch"@ }
        else { match out {
            Ok(()) => digest.ensures((), Ok(true)),
            Err(e) => digest.ensures((), Err(e)) ||
                (digest.ensures((), Ok(false)) && e@ == "shared registration document binding mismatch"@),
        } },
{
    if shared && (!selected || !digest()?) {
        return Err("shared registration document binding mismatch".to_string());
    }
    Ok(())
}

fn selection_binding(selected: bool, v2: bool, binding: bool, converted: bool,
    decoder: bool, path: bool, decoder_binding: bool) -> (out: Result<(), &'static str>)
    ensures out == if !selected { Ok(()) }
        else if !v2 || !binding { Err("registration view selection binding mismatch") }
        else if converted && !(decoder && path && decoder_binding) {
            Err("historical decoder selection binding mismatch")
        } else { Ok(()) },
{
    if selected {
        if !v2 || !binding { return Err("registration view selection binding mismatch"); }
        if converted && (!decoder || !path || !decoder_binding) {
            return Err("historical decoder selection binding mismatch");
        }
    }
    Ok(())
}

fn historical_config(identity: bool, entry: bool, effective: bool) -> (out: Result<(), &'static str>)
    ensures out == if identity && entry && effective { Ok(()) }
        else { Err("E_MIGRATION_INPUT_SEMANTICS: historical config must remain original") },
{
    if !identity || !entry || !effective {
        return Err("E_MIGRATION_INPUT_SEMANTICS: historical config must remain original");
    }
    Ok(())
}

/// Cost reads the complete node inventory, but only these declarations from FILEMAP.
fn cost_fields(judge: &str) -> (keys: Option<([&'static str; 3], [&'static str; 3])>)
    ensures
        keys.is_some() == (judge@ == "cost"@),
        keys matches Some((document, file)) ==> {
            &&& document[0]@ == "files"@
            &&& document[1]@ == "test_costs"@
            &&& document[2]@ == "cost_models"@
            &&& file[0]@ == "path"@
            &&& file[1]@ == "owner"@
            &&& file[2]@ == "cost"@
        },
{
    if judge == "cost" {
        Some((["files", "test_costs", "cost_models"], ["path", "owner", "cost"]))
    } else {
        None
    }
}

fn prior_filemap<'a, T, F: FnOnce(&'a T) -> Result<&'a T, &'static str>>(
    raw: Option<&'a T>, original: F, base: &'a T,
) -> (out: Result<&'a T, &'static str>)
    requires forall|doc: &'a T| raw == Some(doc) ==> #[trigger] original.requires((doc,)),
    ensures match raw { Some(doc) => original.ensures((doc,), out), None => out == Ok(base) },
{
    match raw { Some(doc) => original(doc), None => Ok(base) }
}

fn retained_digest(actual: &str, expected: &str) -> (out: Result<(), &'static str>)
    ensures out == if actual@ == expected@ { Ok(()) }
        else { Err("E_COLLECTION_INPUT: original registration endpoint digest") },
{
    if actual != expected { return Err("E_COLLECTION_INPUT: original registration endpoint digest"); }
    Ok(())
}

fn retained_coordinates(converted: bool, same_root: bool) -> (out: Result<(), &'static str>)
    ensures out == if !converted || same_root { Ok(()) }
        else { Err("E_COLLECTION_INPUT: original conversion coordinates differ") },
{
    if converted && !same_root { return Err("E_COLLECTION_INPUT: original conversion coordinates differ"); }
    Ok(())
}

fn native_selections<T>(native: bool, base: Option<T>, candidate: Option<T>)
    -> (out: (Option<T>, Option<T>))
    ensures out == if native { (base, candidate) } else { (None, None) },
{
    if native { (base, candidate) } else { (None, None) }
}

fn rebuild_view<T, F: FnOnce(T) -> Result<T, String>, S: FnOnce(T) -> T>(
    expected: T, fixed: bool, shared: bool, unit: F, compact: S,
) -> (out: Result<T, String>)
    requires unit.requires((expected,)), compact.requires((expected,)),
    ensures if fixed { unit.ensures((expected,), out) }
        else if shared { out.is_ok() && compact.ensures((expected,), out->Ok_0) }
        else { out == Ok(expected) },
{
    if fixed { unit(expected) } else if shared { Ok(compact(expected)) } else { Ok(expected) }
}

/// An explicit replacement is checked at the candidate; null requires joint retirement.
pub(crate) fn decide_retirement<'a, T, E, V, J>(
    request: Option<&'a T>, replacement: V, joint: J,
) -> (out: Result<Option<&'a T>, E>)
    where V: FnOnce(&'a T) -> Result<(), E>, J: FnOnce() -> Result<(), E>,
    requires
        forall|to: &'a T| request == Some(to) ==> #[trigger] replacement.requires((to,)),
        request.is_none() ==> joint.requires(()),
    ensures match request {
        Some(to) => exists|selected: Result<(), E>| #[trigger] replacement.ensures((to,), selected)
            && out == match selected { Ok(()) => Ok(Some(to)), Err(error) => Err(error) },
        None => exists|selected: Result<(), E>| #[trigger] joint.ensures((), selected)
            && out == match selected { Ok(()) => Ok(None), Err(error) => Err(error) },
    },
{
    let selected = match request {
        Some(to) => {
            let result = replacement(to);
            assert(replacement.ensures((to,), result));
            result
        },
        None => {
            let result = joint();
            assert(joint.ensures((), result));
            result
        },
    };
    match selected { Ok(()) => Ok(request), Err(error) => Err(error) }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::runner_session;
#[cfg(not(verus_keep_ghost))]
use crate::wire::json;
#[cfg(not(verus_keep_ghost))]
use crate::wire::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::wire::{self, Request};
#[cfg(not(verus_keep_ghost))]
use crate::{Registrations, execution, historical_git::InstalledGit};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
#[cfg(not(verus_keep_ghost))]
type Values = BTreeMap<String, Value>;
#[cfg(not(verus_keep_ghost))]
/// Fields registration checks against the fixed migration declaration. The runner
/// retains ownership of the rest of the record, including original launch evidence.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Process {
    pub(crate) exit_code: i32,
    pub(crate) failure: Option<String>,
    executable: std::path::PathBuf,
    sha256: String,
    cwd: std::path::PathBuf,
    argv: Vec<String>,
    environment: BTreeMap<String, String>,
    stdin_sha256: String,
    pub(crate) stdout_bytes: Vec<u8>,
    stdout_sha256: String,
    stdout: String,
    pub(crate) stderr: String,
    #[serde(flatten)]
    original: BTreeMap<String, Value>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Tool {
    program: String,
    path: std::path::PathBuf,
    basename: String,
    sha256: String,
    version: Process,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d4e81850a3ff4b21a00ef75a03271ef555607d132a9a56f8d290fb9a316029a4 Supply the native probe status and declared version query to version_admission and attach the original tool observation on error.
fn migration_version(declaration: &Value, operation: &str, tool: &Tool) -> Result<(), String> {
    let probe = &tool.version;
    let reject = |reason: &str| {
        format!(
            "E_TOOL_BINDING: migration {reason}; observation={}",
            value!({"tool_id":declaration["id"],"tool":tool})
        )
    };
    version_admission(
        probe.exit_code,
        probe.failure.is_some(),
        declaration.get("version_requirements").is_some(),
        || {
            crate::schema::validate_tool_version(
                &declaration["version_requirements"],
                &[operation],
                &probe.stdout,
            )
        },
    )
    .map_err(|reason| reject(&reason))
}

#[cfg(not(verus_keep_ghost))]
type NativeConversion<'a> =
    Conversion<&'a Value, &'a dyn Fn(&Registrations, &Value) -> Result<Option<Value>, String>>;
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2328a757822a371689c7203cd00ede5891edf3062aebcf068c37e71abb2d66f6 Supply the native default endpoint selections to config_binding_selected.
fn config_binding(base: &Values, candidate: &Values, entry: &str) -> Result<Value, String> {
    config_binding_selected(base, candidate, entry, EndpointSelections::default())
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Default)]
struct EndpointSelections<'a> {
    base: Option<&'a Value>,
    candidate: Option<&'a Value>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0cb03a8e2726f7e074dd408200352afe912418da261a0b3f97424f2ef340221b Obtain both endpoint identities from the selected registry maps and serialize their original fields in order.
fn config_binding_selected(
    base: &Values,
    candidate: &Values,
    entry: &str,
    selections: EndpointSelections<'_>,
) -> Result<Value, String> {
    Ok(
        value!({"base":facts::selected_registry_identity(base, entry,selections.base)?,
        "candidate":facts::selected_registry_identity(candidate, entry,selections.candidate)?}),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1da0efe52edb317455feeeefdd30ce8ecedd81ff7e4015c8c2e1e8d96ba927f8 Supply equal JSON document paths to shared_path and fold_shared and update the base map and shared field together.
pub(crate) fn shared_base_documents(view: Value) -> Value {
    if !shareable(
        view["schema"] == "chrono-registration-view/v2",
        !view["conversion"].is_null(),
    ) {
        return view;
    }
    let shared: Vec<String> = view["base"]
        .as_object()
        .into_iter()
        .flatten()
        .filter_map(|(path, document)| {
            shared_path(path, view["candidate"].get(path) == Some(document))
        })
        .map(str::to_owned)
        .collect();
    fold_shared(view, shared, |mut view, shared| {
        let base = view["base"]
            .as_object_mut()
            .expect("registered base documents");
        for path in &shared {
            base.remove(path);
        }
        view["base_from_candidate"] = value!(shared);
        view
    })
}

#[cfg(not(verus_keep_ghost))]
const FIXED_VIEW: &str = "chrono-registration-view/v3";

/// Routes reads the bound judge DAG and Projects reads the effective config,
/// projects and judges directly. Other documents are recovered from the same
/// two immutable registry snapshots already bound by the producing request.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 954dacadc414fc07e1e2b713a1cd9e3e3b8700877a354f0c47b67a62c50b9ff4 Read the effective registry paths from JSON and retain the candidate fields selected by fixed_unit and keep_document.
pub(crate) fn unit_view(mut view: Value) -> Result<Value, String> {
    if !fixed_unit(
        view["schema"] == "chrono-registration-view/v2",
        !view["conversion"].is_null(),
        view["historical"] == value!({}),
    ) {
        return Ok(shared_base_documents(view));
    }
    let effective = crate::schema::string(&view["config_bindings"]["candidate"]["effective_path"])?;
    let registries = &view["candidate"][effective]["registries"];
    let [effective, projects, judges] = [
        effective,
        crate::schema::string(&registries["projects"])?,
        crate::schema::string(&registries["judges"])?,
    ]
    .map(str::to_owned);
    let fields = view.as_object_mut().ok_or("missing registration view")?;
    fields.remove("base");
    fields.insert("schema".into(), value!(FIXED_VIEW));
    fields["candidate"]
        .as_object_mut()
        .ok_or("missing candidate registry documents")?
        .retain(|path, _| keep_document(path, &effective, &projects, &judges));
    Ok(view)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f283c954d76d241d6b2c236b692642b4c047392b2d8ee956109352517cce414e Bind snapshot identities to fixed_binding and pass the reprojected native view equality to accept_rebuilt.
fn fixed_view<'a>(
    reader: impl Fn() -> Result<&'a InstalledGit<'a>, String>,
    root: &Path,
    view: &Value,
    config: &str,
    base: facts::RegistrySnapshot,
    candidate: facts::RegistrySnapshot,
) -> Result<(Registrations, Registrations), String> {
    let bindings = config_binding_selected(
        &base.values,
        &candidate.values,
        config,
        EndpointSelections {
            base: base.selection.as_ref(),
            candidate: candidate.selection.as_ref(),
        },
    )?;
    let digest = facts::registry_digest(&base.values, &candidate.values)?;
    let binding = &view["binding"];
    fixed_binding(
        binding["registry"] == digest,
        binding["entry_path"] == config,
        binding["base_config"] == bindings["base"],
        binding["candidate_config"] == bindings["candidate"],
        base.selection.is_some(),
        candidate.selection.is_some(),
    )?;
    let (old, current, mut full) = interpret_mode(
        reader,
        root,
        crate::schema::string(&binding["base"])?,
        crate::schema::string(&binding["candidate"])?,
        config,
        base.values,
        candidate.values,
        &BTreeMap::new(),
        None,
        None,
        false,
        EndpointSelections {
            base: base.selection.as_ref(),
            candidate: candidate.selection.as_ref(),
        },
    )?;
    full["binding"] = binding.clone();
    Ok(accept_rebuilt(
        true,
        unit_view(full)? == *view,
        (old, current),
    )?)
}

/// These document queries accept a checkout and already-bound endpoint IDs.
/// Unit collection uses its own source platform snapshots in validate_retained_snapshots.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 909082477daf955a33cbd96d22ba5d82fc097d5239757a0e2a03bf45112d1d2c Open lazy or fixed Git readers through checkout_view and preserve the read result with complete_read.
pub(crate) fn load_checkout_view(
    root: &Path,
    view: &Value,
    config: &str,
) -> Result<(Registrations, Registrations), String> {
    let selected = || {
        let installed = std::cell::OnceCell::new();
        let get_reader = || {
            installed
                .get_or_init(|| {
                    let binding = &view["binding"];
                    let base = crate::schema::string(&binding["base"])?;
                    let candidate = crate::schema::string(&binding["candidate"])?;
                    facts::full_oid(base)?;
                    facts::full_oid(candidate)?;
                    InstalledGit::configured(root, base, candidate, config)
                })
                .as_ref()
                .map_err(Clone::clone)
        };
        let result = load_selected_view(view, config, EndpointSelections::default(), get_reader);
        let closed = installed
            .into_inner()
            .transpose()?
            .map(InstalledGit::finish)
            .transpose();
        crate::historical_git::complete_read(result, closed, |_| None::<()>).0
    };
    let fixed = || {
        let binding = &view["binding"];
        let base = crate::schema::string(&binding["base"])?;
        let candidate = crate::schema::string(&binding["candidate"])?;
        facts::full_oid(base)?;
        facts::full_oid(candidate)?;
        crate::schema::literal_path(config)?;
        let reader = InstalledGit::configured(root, base, candidate, config)?;
        let result = (|| {
            fixed_view(
                || Ok(&reader),
                root,
                view,
                config,
                reader.snapshot("base")?,
                reader.snapshot("candidate")?,
            )
        })();
        crate::historical_git::complete_read(result, reader.finish(), |_| None::<()>).0
    };
    checkout_view(view["schema"] == FIXED_VIEW, fixed, selected)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 148363cb9bb032fd939e593a4da49f09297297588f6ad82584ee0663704a7685 Decode base and candidate maps and pass each source lookup and insertion collision to shared_source and restore_shared.
pub(crate) fn base_documents(view: &Value) -> Result<Values, String> {
    let mut base: Values =
        serde_json::from_value(view["base"].clone()).map_err(|e| e.to_string())?;
    if let Some(shared) = shared_source(
        view.get("base_from_candidate"),
        view["schema"] == "chrono-registration-view/v2",
        !view["conversion"].is_null(),
    )? {
        let paths: Vec<String> =
            serde_json::from_value(shared.clone()).map_err(|e| e.to_string())?;
        for path in paths {
            restore_shared(view["candidate"].get(&path), |original| {
                base.insert(path, original.clone()).is_some()
            })?;
        }
    }
    Ok(base)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f17f221a53b25e36357f817520ec98e33bc83c3b33bb17aedfb8556400ec8497 Supply native registry values to optional_check and view_checks for historical identity, freeze, reservation and retirement checks.
fn load_selected_view<'a>(
    view: &Value,
    config: &str,
    selections: EndpointSelections<'_>,
    get_reader: impl Fn() -> Result<&'a InstalledGit<'a>, String>,
) -> Result<(Registrations, Registrations), String> {
    let a = base_documents(view)?;
    let b: Values = serde_json::from_value(view["candidate"].clone()).map_err(|e| e.to_string())?;
    let identities = config_binding_selected(&a, &b, config, selections)?;
    let selected = super::selection_required(
        identities["base"]["selection"].is_object(),
        identities["candidate"]["selection"].is_object(),
    );
    shared_binding(view.get("base_from_candidate").is_some(), selected, || {
        Ok(view["binding"]["registry"] == facts::registry_digest(&a, &b)?)
    })?;
    let input = &view["conversion"]["input"];
    selection_binding(
        selected,
        view["schema"] == "chrono-registration-view/v2",
        view["config_bindings"] == identities,
        !view["conversion"].is_null(),
        input["schema"] == "chrono-historical-decode/v3",
        input["config_path"] == config,
        input["config_bindings"] == identities,
    )?;
    let mut old = Registrations::load_selected(&a, config, selections.base, || {
        get_reader()?.tree_modes("base")
    })?;
    old.historical =
        serde_json::from_value(view["historical"].clone()).map_err(|e| e.to_string())?;
    optional_check(input.get("original"), |raw| {
        let raw: Values = serde_json::from_value(raw.clone()).map_err(|e| e.to_string())?;
        old.original_schemas = Registrations::schemas_selected(&raw, config, selections.base)?;
        // Supported config versions already have readers. Historical snapshots
        // bind their original config, never a decoder's replacement semantics.
        let original = facts::selected_registry_identity(&raw, config, selections.base)?;
        historical_config(
            facts::selected_registry_identity(&a, config, selections.base)? == original,
            a.get(config) == raw.get(config),
            a.get(&original.effective_path) == raw.get(&original.effective_path),
        )
        .map_err(String::from)
    })?;
    let current = Registrations::load_selected(&b, config, selections.candidate, || {
        get_reader()?.tree_modes("candidate")
    })?;
    // A decoder's in-progress view has no binding. interpret_mode already
    // checked its original documents before starting that conversion.
    view_checks(
        view.get("binding"),
        |binding| {
            let raw = input.get("original");
            let previous = prior_filemap(
                raw,
                |raw| {
                    let path = old.config()["registries"]["filemap"]
                        .as_str()
                        .ok_or("historical filemap path")?;
                    Ok(&raw[path])
                },
                old.filemap(),
            )?;
            crate::freeze::check(
                previous,
                current.filemap(),
                crate::schema::string(&binding["base"])?,
                crate::schema::string(&binding["candidate"])?,
                |op| get_reader()?.query(op),
            )
            .map_err(|e| format!("E_CONTRACT_FREEZE: {e}"))
        },
        || old.validate_reservation_delta(&current, || get_reader()?.query(value!({"op":"delta"}))),
        || validate_fragment_retirements(&old, &current),
    )?;
    Ok((old, current))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b56de9a23b108f9b065225b6133d691f96bdc6eca978f96aad2cff44e836fed9 Run installed_views on the request-bound Git reader and return the action result.
pub fn views(req: &Request) -> Result<(Registrations, Registrations, Value), String> {
    InstalledGit::with_request(req, |reader| installed_views(req, reader, None)).0
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e62646ee0ecfc6fecfe8710a1f33325b54c38c24bf35671f933ae51226253ebe Serialize immutable commits and context and include both native endpoint identities when selection_required holds.
fn view_binding(
    req: &Request,
    base: &facts::RegistrySnapshot,
    candidate: &facts::RegistrySnapshot,
) -> Value {
    let mut binding = value!({"base":req.base.commit,"candidate":req.candidate.commit,"registry":req.registries.digest,"context":req.context.sha256});
    if super::selection_required(base.selection.is_some(), candidate.selection.is_some()) {
        binding["entry_path"] = value!(req.config_path);
        binding["base_config"] = value!({"entry_path":base.entry_path,"effective_path":base.effective_path,"selection":base.selection});
        binding["candidate_config"] = value!({"entry_path":candidate.entry_path,"effective_path":candidate.effective_path,"selection":candidate.selection});
    }
    binding
}
#[cfg(not(verus_keep_ghost))]
/// Rebuild the original registration view from current immutable endpoint
/// data and retained conversion observations. This never invokes the decoder.
// verus-boundary 24361be87ff0e235b342ab23704580c80b5fdeb2613689ce8f18b3f007b8437e Read retained conversion inputs, pass coordinates and platform facts to retained_coordinates and native_selections and compare rebuild_view through accept_rebuilt.
pub(crate) fn validate_retained_snapshots(
    req: &Request,
    reader: &InstalledGit<'_>,
    declaration_root: &Path,
    supplied: &Value,
    base: facts::RegistrySnapshot,
    candidate: facts::RegistrySnapshot,
    native_selection: bool,
) -> Result<(Registrations, Registrations), String> {
    retained_digest(
        &facts::registry_digest(&base.values, &candidate.values)?,
        &req.registries.digest,
    )?;
    let binding = view_binding(req, &base, &candidate);
    let conversion = &supplied["conversion"];
    retained_coordinates(
        !conversion.is_null(),
        conversion["process"]["cwd"] == value!(req.candidate.root),
    )?;
    let env = serde_json::from_value(req.observations["environment"]["effective"].clone())
        .map_err(|e| e.to_string())?;
    let (old_selection, new_selection) = native_selections(
        native_selection,
        base.selection.as_ref(),
        candidate.selection.as_ref(),
    );
    let selections = EndpointSelections {
        base: old_selection,
        candidate: new_selection,
    };
    let (old, current, mut expected) = interpret_mode(
        || Ok(reader),
        declaration_root,
        &req.base.commit,
        &req.candidate.commit,
        &req.config_path,
        base.values,
        candidate.values,
        &env,
        Some("registration"),
        Some(Conversion::Original(conversion)),
        true,
        selections,
    )?;
    expected["binding"] = binding;
    let expected = rebuild_view(
        expected,
        supplied["schema"] == FIXED_VIEW,
        supplied.get("base_from_candidate").is_some(),
        unit_view,
        shared_base_documents,
    )?;
    Ok(accept_rebuilt(
        false,
        *supplied == expected,
        (old, current),
    )?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1d73aea5b6f0907292b3fdce4f6336d48131abe02b57744d76917c2baf189cb0 Obtain ordered base and candidate snapshots from Git and supply the bound reader to views_from_snapshots.
pub(crate) fn installed_views(
    request: &Request,
    reader: &InstalledGit<'_>,
    reports: Option<&dyn Fn(&[String]) -> Result<crate::collection::FullManifest, String>>,
) -> Result<(Registrations, Registrations, Value), String> {
    views_from_snapshots(
        request,
        reader.snapshot("base")?,
        reader.snapshot("candidate")?,
        reports,
        || Ok(reader),
        true,
    )
}
#[cfg(not(verus_keep_ghost))]
/// Resolve the same sealed request as an in-process registration consumer.
// verus-boundary 6a913d3a39ab0ac45aa7c32a1cce32f37cfbc8d1222b8089cf6fbb23c892c96d Serialize the validated FILEMAP fields selected by cost_fields for both endpoints, retaining nodes and Git facts.
pub fn filemap_views(req: &Request) -> Value {
    let fields = cost_fields(&req.judge_id);
    endpoint_reply(req, |endpoint| {
        let mut view = endpoint.filemap_view();
        if let Some((document, file)) = fields {
            // Both endpoints have passed schema validation. Keep row order and
            // all node IDs, including owners and retired test groups.
            let map = view["filemap"].as_object_mut().expect("validated FILEMAP");
            map.retain(|name, _| document.contains(&name.as_str()));
            for row in map
                .get_mut(document[0])
                .and_then(Value::as_array_mut)
                .expect("validated files")
            {
                row.as_object_mut()
                    .expect("validated file")
                    .retain(|name, _| file.contains(&name.as_str()));
            }
        }
        view
    })
}

#[cfg(not(verus_keep_ghost))]
/// Interpreted endpoint inputs for the mixed judge's native protocol.
// verus-boundary 8d0cc13e8c17951d8f859748f4968a0f203b868cae359f58594f3519a11366a8 Collect changed paths for the native classification query only through validated_projection and serialize errors through projection_reply.
pub fn classification_views(req: &Request) -> Value {
    let result = validated_projection(req.validate(), || {
        let changed = req
            .delta
            .iter()
            .map(|change| change.path.as_str())
            .collect();
        endpoint_reply(req, |endpoint| endpoint.classification_view(&changed))
    });
    projection_reply(
        result,
        |error| value!({"request_id":req.request_id,"error":error}),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 29cbbae92dd72b0668cca34836c5d58a8f0f8db96b1c3378092be2fc757b7856 Serialize endpoint projections and attach the native reader observation to the result of projection_reply.
fn endpoint_reply(req: &Request, project: impl Fn(&Registrations) -> Value) -> Value {
    let (result, observation) = InstalledGit::with_request(req, |reader| {
        let (old, current, _) = installed_views(req, reader, None)?;
        Ok(
            value!({ "request_id":req.request_id, "base":project(&old), "candidate":project(&current) }),
        )
    });
    let mut reply = projection_reply(
        result,
        |error| value!({"request_id":req.request_id,"error":error}),
    );
    if let Some(observation) = observation {
        reply["git_facts"] = observation;
    }
    reply
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 51e10d972458d3f64d67a089820c3fc9352274f10ea5d5df8fc52cecc5e051e4 Bind Git snapshots, selected_endpoints, the fixed reader and conversion loader to snapshot_route.
pub(crate) fn views_from_snapshots<'a>(
    req: &Request,
    base_snapshot: facts::RegistrySnapshot,
    candidate_snapshot: facts::RegistrySnapshot,
    reports: Option<&dyn Fn(&[String]) -> Result<crate::collection::FullManifest, String>>,
    reader: impl Fn() -> Result<&'a InstalledGit<'a>, String>,
    check_binding: bool,
) -> Result<(Registrations, Registrations, Value), String> {
    let selector_required = super::selection_required(
        base_snapshot.selection.is_some(),
        candidate_snapshot.selection.is_some(),
    );
    let binding = view_binding(req, &base_snapshot, &candidate_snapshot);
    let prior: Vec<_> = req
        .prior_results
        .iter()
        .filter_map(|r| r.outputs.get("registration_view"))
        .collect();
    let existing = prior.first().map(|&view| {
        (
            view,
            consistent_priors(prior.len(), |i| prior[i] == view),
            view["binding"] == binding,
            view["schema"] == FIXED_VIEW,
        )
    });
    snapshot_route(
        prior_view(existing)?,
        selector_required,
        (base_snapshot, candidate_snapshot, reader),
        |v, (base_snapshot, candidate_snapshot, reader)| {
            let (old, current) = fixed_view(
                reader,
                &req.candidate.root,
                v,
                &req.config_path,
                base_snapshot,
                candidate_snapshot,
            )?;
            Ok((old, current, (*v).clone()))
        },
        |&v, (base_snapshot, candidate_snapshot, _)| {
            let expected = config_binding(
                &base_snapshot.values,
                &candidate_snapshot.values,
                &req.config_path,
            )?;
            let converted = !v["conversion"].is_null();
            selected_endpoints(
                v["schema"] == "chrono-registration-view/v2",
                v["config_bindings"] == expected,
                || v["candidate"] == value!(candidate_snapshot.values),
                converted,
                || {
                    original_endpoint(
                        converted,
                        || Ok(base_documents(v)? == base_snapshot.values),
                        || v["conversion"]["input"]["original"] == value!(base_snapshot.values),
                    )
                },
                || v["conversion"]["input"]["original_bytes"] == value!(base_snapshot.bytes),
            )
        },
        |v, (_, _, reader)| {
            let (a, b) =
                load_selected_view(v, &req.config_path, EndpointSelections::default(), reader)?;
            Ok((a, b, (*v).clone()))
        },
        |(base_snapshot, candidate_snapshot, reader)| {
            let a = base_snapshot.values;
            let b = candidate_snapshot.values;
            snapshot_digest(&facts::registry_digest(&a, &b)?, &req.registries.digest)?;
            let env = serde_json::from_value(req.observations["environment"]["effective"].clone())
                .unwrap_or_default();
            let acquire = |r: &Registrations, profile: &Value| {
                let originals = reports
                    .map(|load| {
                        let block = crate::collection::execution_units(r.config())?
                            .ok_or("full collection units missing")?;
                        let test =
                            format!("test:{}", profile["test"].as_str().ok_or("migration test")?);
                        let required = crate::collection::required(
                            &block["units"],
                            &[test].into_iter().collect(),
                        )?;
                        migration_reports(required.len(), || load(&required))
                    })
                    .transpose()?;
                retained_conversion(req, r, originals.as_ref())
            };
            // A full CI collection prepared the sealed request with its own bound reader.
            // Other consumers verify their reader here, even for document-only transitions.
            check_reader(check_binding, || reader().map(|_| ()))?;
            let (a, b, mut view) = interpret_mode(
                reader,
                &req.candidate.root,
                &req.base.commit,
                &req.candidate.commit,
                &req.config_path,
                a,
                b,
                &env,
                Some(&req.judge_id),
                Some(Conversion::Acquire(&acquire)),
                true,
                EndpointSelections::default(),
            )?;
            view["binding"] = binding;
            Ok((a, b, view))
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 69db16b75f3cb70f0b26ac4e60a96aaeaf2e446fd1e2d91404e1e3745d3fbed9 Verify the candidate configuration through the native reader and preserve the interpretation and close errors through complete_read.
pub fn interpret(
    root: &Path,
    base: &str,
    candidate_oid: &str,
    config: &str,
    raw: Values,
    candidate: Values,
    env: &BTreeMap<String, String>,
) -> Result<(Registrations, Registrations, Value), String> {
    let reader = InstalledGit::configured(root, base, candidate_oid, config)?;
    reader.query::<()>(value!({"op":"verify-config","candidate":candidate_oid}))?;
    let result = interpret_ci_documents(
        || Ok(&reader),
        root,
        base,
        candidate_oid,
        config,
        raw,
        candidate,
        Some(env),
    );
    crate::historical_git::complete_read(result, reader.finish(), |_| None::<()>).0
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e954607f231a8ebc381eeeaae5aa5d288ef2c5df504a6e8eb06fe0a60789d1a4 Supply the retained stream only for the collection_manifest selected by collected_conversion.
fn retained_conversion(
    req: &Request,
    r: &Registrations,
    reports: Option<&crate::collection::FullManifest>,
) -> Result<Option<Value>, String> {
    collected_conversion(collection_manifest(&req.scope), |manifest| {
        crate::runner_session::Stream::with(
            "retained-artifacts-v1",
            Some(&req.candidate.root),
            |originals| read_retained_conversion(req, r, reports, manifest, originals),
        )
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0824545a4a871572b376e2a72ebf0e2175435473e8f1cab9b2c622b96c54b4e3 Send the original schedule and candidate bindings to the runner and take the request after registration_request checks its judge.
pub fn replay_conversion_request(
    report: &Value,
    candidate: &Registrations,
    replay: impl FnOnce(Value) -> Result<Value, String>,
) -> Result<Value, String> {
    // Runner expands compact records and binds each optional version probe to its process.
    let mut evidence = replay(value!({
        "operation":"retained-judges",
        "request":report["request"],
        "bindings":candidate.judges()["judges"],
        "records":report["judges"],
        "judge":"registration"
    }))?;
    registration_request(evidence["request"]["judge_id"].as_str())?;
    Ok(evidence["request"].take())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ed62e705fb8f18db0f8a693d23fed5b469ddcdc9189620f369ebcb866bdccd32 Bind stream reads, unit set, digest and JSON fields to ordered_rows, first_named, conversion_record, original_unit and retain_first.
fn read_retained_conversion(
    req: &Request,
    r: &Registrations,
    reports: Option<&crate::collection::FullManifest>,
    manifest_path: &str,
    originals: &mut crate::runner_session::Stream,
) -> Result<Option<Value>, String> {
    let limits = &r.config()["execution_units"]["collection_limits"];
    let manifest = from_manifest(reports.cloned(), || {
        let text: String = originals.exchange(&value!({
            "operation":"read-bounded-text", "path":manifest_path,
            "limit":limits["manifest_bytes"].as_u64().ok_or("manifest bound")?
        }))?;
        crate::wire::decode(text.as_bytes())
    })?;
    manifest_schema(&manifest.schema)?;
    let (_, _, retained) = ordered_rows(
        &manifest.reports,
        (originals, BTreeSet::new(), None),
        |input, (originals, mut seen, retained)| {
            let source = r.config()["execution_units"]["units"][&input.unit]["report_path"]
                .as_str()
                .ok_or("E_COLLECTION_INPUT: unregistered original unit")?;
            let transported: String = originals.exchange(&value!({
                "operation":"resolve-original", "original":{"path":source, "sha256":input.sha256},
                "transport":input.artifacts,
            }))?;
            unit_registration(seen.insert(input.unit.clone()), &transported, &input.path)?;
            let text: String = originals.exchange(&value!({
                "operation":"read-bounded-text", "path":input.path,
                "limit":limits["report_bytes"].as_u64().ok_or("report bound")?
            }))?;
            report_digest(&sha256(text.as_bytes()), &input.sha256)?;
            let report = json(text.as_bytes())?;
            let rows = report["judges"].as_array().ok_or("original judges")?;
            let record = first_named(rows, "original registration", |j| j["id"] == "registration")?;
            let c = &record["response"]["outputs"]["registration_view"]["conversion"];
            let retained = conversion_record(c.is_null(), retained, |retained| {
                let original: Request =
                    serde_json::from_value(replay_conversion_request(&report, r, wire::evidence)?)
                        .map_err(|e| e.to_string())?;
                conversion_binding(
                    original.base.commit == req.base.commit,
                    original.base.tree == req.base.tree,
                    original.candidate.commit == req.candidate.commit,
                    original.candidate.tree == req.candidate.tree,
                    original.registries.digest == req.registries.digest,
                    original.context.sha256 == req.context.sha256,
                    wire::is_digest(&original.runner.sha256),
                    original_unit(&original.scope, &input.unit),
                    original.observations["registry_bindings"]
                        == req.observations["registry_bindings"],
                    c["process"]["cwd"] == serde_json::to_value(&original.candidate.root).unwrap(),
                )?;
                // Coordinates can differ across roots. Keep the first conversion when its declared data agree.
                let same = |field: &str| {
                    retained
                        .as_ref()
                        .is_none_or(|previous: &Value| previous[field] == c[field])
                };
                let (input, output, script) =
                    (same("input"), same("output"), same("script_sha256"));
                retain_first(retained, input, output, script, || c.clone()).map_err(String::from)
            })?;
            Ok((originals, seen, retained))
        },
    )?;
    Ok(Some(retained.unwrap_or(Value::Null)))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary aac0528cff4b5b3713b6e313130006c72277eda0dfad74d21c07c6b2be2e2b4c Pass the actual CI environment and matching conversion permission selected by ci_environment to the interpreter.
pub(crate) fn interpret_ci_documents<'a>(
    reader: impl Fn() -> Result<&'a InstalledGit<'a>, String>,
    root: &Path,
    base: &str,
    candidate_oid: &str,
    config: &str,
    raw: Values,
    candidate: Values,
    environment: Option<&BTreeMap<String, String>>,
) -> Result<(Registrations, Registrations, Value), String> {
    let empty = BTreeMap::new();
    let (environment, allow_conversion) = ci_environment(environment, &empty);
    interpret_mode(
        reader,
        root,
        base,
        candidate_oid,
        config,
        raw,
        candidate,
        environment,
        None,
        None,
        allow_conversion,
        EndpointSelections::default(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9f85cd0d6a5c623d70f41fd597aa6cea30c3a98d6c4ba34886d6560719f76c66 Supply JSON, Git and runner values to profile selection, checked_receipts and history_passes. Bind ordered_rows, matching_rows and history_record to the original definitions, method table and candidate graph.
fn interpret_mode<'a>(
    get_reader: impl Fn() -> Result<&'a InstalledGit<'a>, String>,
    root: &Path,
    base: &str,
    candidate_oid: &str,
    config: &str,
    raw: Values,
    candidate: Values,
    env: &BTreeMap<String, String>,
    consumer: Option<&str>,
    retained: Option<NativeConversion<'_>>,
    allow_conversion: bool,
    selections: EndpointSelections<'_>,
) -> Result<(Registrations, Registrations, Value), String> {
    let new = Registrations::load_selected(&candidate, config, selections.candidate, || {
        get_reader()?.tree_modes("candidate")
    })
    .map_err(|e| format!("candidate: {e}"))?;
    let deferred = consumer.is_some_and(|id| downstream_validator(&new, id));
    let raw_config =
        facts::selected_registry_identity(&raw, config, selections.base)?.effective_path;
    let filemap = raw[&raw_config]["registries"]["filemap"]
        .as_str()
        .ok_or("historical filemap path")?;
    crate::freeze::check(&raw[filemap], new.filemap(), base, candidate_oid, |op| {
        get_reader()?.query(op)
    })
    .map_err(|e| format!("E_CONTRACT_FREEZE: {e}"))?;
    let mut view = value!({"base":raw,"candidate":candidate,"historical":{},"conversion":null});
    let bindings = config_binding_selected(&raw, &candidate, config, selections)?;
    let selected = super::selection_required(
        bindings["base"]["selection"].is_object(),
        bindings["candidate"]["selection"].is_object(),
    );
    if selected {
        view["schema"] = value!("chrono-registration-view/v2");
        view["config_bindings"] = bindings.clone();
    }
    let versions = |values: &Values, selection: Option<&Value>| -> Result<Value, String> {
        Ok(value!(
            Registrations::schemas_selected(values, config, selection)?
                .into_iter()
                .map(|(key, (_, version))| (key, version))
                .collect::<BTreeMap<_, _>>()
        ))
    };
    let from = versions(&raw, selections.base)?;
    let to = versions(&candidate, selections.candidate)?;
    let profiles = new.workflow()["historical_profiles"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let (matching, legacy_required) = ordered_rows(
        profiles,
        (Vec::new(), false),
        |profile, (mut matching, legacy)| {
            let action = profile_action(
                profile.get("from_versions").is_some(),
                profile["from_versions"] == from,
                profile["to_versions"] == to,
                profile["filemap_version"] == raw[filemap]["schema_version"],
            );
            let (required, matched) = profile_step(
                action,
                || (profile, Value::Null, Value::Null, Value::Null),
                || {
                    let path = profile["profile_path"].as_str().unwrap();
                    let original = get_reader()?.blob(root, base, path);
                    let bytes = profile_blob(original, |e| e.starts_with("E_GIT_FACTS:"))?;
                    bytes
                        .map(|bytes| {
                            let value = json(&bytes)?;
                            Ok(legacy_match(value["schema"] == profile["id"], value)
                                .map(|value| (profile, value!(path), value!(bytes), value)))
                        })
                        .transpose()
                        .map(Option::flatten)
                },
            )?;
            matching.extend(matched);
            Ok((matching, legacy || required))
        },
    )?;
    let Some((profile, path, profile_bytes, profile_value)) =
        selected_profile(matching, legacy_required, allow_conversion)?
    else {
        let old = Registrations::load_selected(&raw, config, selections.base, || {
            get_reader()?.tree_modes("base")
        })
        .map_err(|e| format!("base: {e}"))?;
        old.validate_reservation_delta(&new, || get_reader()?.query(value!({"op":"delta"})))?;
        validate_fragment_retirements(&old, &new)?;
        return Ok((old, new, view));
    };
    let acquired = acquire_source(retained, std::borrow::Cow::Borrowed, |load| {
        load(&new, profile).map(|v| v.map(std::borrow::Cow::Owned))
    })?;
    let retained = conversion_source(acquired.as_deref(), |value| value.is_null())?;
    let scripts = new.projects()["scripts"].as_array().unwrap();
    let script = first_named(scripts, "missing registered migration script", |s| {
        s["id"] == profile["script"]
    })?;
    let test = first_named(scripts, "missing dedicated migration test", |s| {
        s["id"] == profile["test"]
    })?;
    migration_pair(
        script["test_script"] == test["id"],
        test["tests_for"] == script["id"],
    )?;
    let op = script["actions"]["execute"]["operation"]
        .as_str()
        .ok_or("migration execute action")?;
    let all = execution::methods(new.projects())?;
    let methods = all.get(op).ok_or("migration method missing")?;
    let method = only_row(methods).ok_or("E_ROUTE_AMBIGUOUS: migration")?;
    let t = first_named(
        new.config()["tools"].as_array().unwrap(),
        "migration tool missing",
        |t| t["id"] == method.tool,
    )?;
    new.require_versions(false)?;
    let argv: Vec<String> =
        serde_json::from_value(t["version_argv"].clone()).map_err(|e| e.to_string())?;
    let reader = get_reader()?;
    let raw_bytes: BTreeMap<_, _> = raw
        .keys()
        .map(|path| Ok((path.clone(), reader.blob(root, base, path)?)))
        .collect::<Result<_, String>>()?;
    let (schema, include_candidate, include_legacy) =
        decode_schema(profile.get("from_versions").is_some(), selected);
    let mut input = value!({"schema":schema,"config_path":config,"original":raw,"original_bytes":raw_bytes,"profile":profile});
    if include_legacy {
        input["profile_bytes"] = profile_bytes;
        input["profile_value"] = profile_value;
    }
    if include_candidate {
        input["candidate"] = value!(candidate);
    }
    if selected {
        input["config_bindings"] = bindings;
    }
    let script_path = script["path"].as_str().unwrap();
    let script_bytes = reader.blob(root, candidate_oid, script_path)?;
    let (tool, receipt) = migration_run(
        retained,
        |c| {
            let tool: Tool =
                serde_json::from_value(c["tool"].clone()).map_err(|e| e.to_string())?;
            let receipt: Process =
                serde_json::from_value(c["process"].clone()).map_err(|e| e.to_string())?;
            checked_receipts(&tool.version, &receipt, |process| {
                wire::evidence::<()>(value!({"operation":"check-process","process":process}))
            })?;
            let mut version_argv =
                vec![tool.path.to_str().ok_or("migration tool path")?.to_owned()];
            version_argv.extend(argv.clone());
            let mut invocation = vec![tool.path.to_str().ok_or("migration tool path")?.to_owned()];
            invocation.extend(method.argv.clone());
            let declared_input = new.config()["environment"]["inputs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|i| {
                    declared_tool(
                        Path::new(i["location"].as_str().unwrap()).is_absolute(),
                        i["location"].as_str() == tool.path.to_str(),
                        i["presence"] == "present",
                    )
                });
            let candidate_file = tool
                .path
                .strip_prefix(&receipt.cwd)
                .ok()
                .and_then(|p| p.to_str())
                .is_some_and(|p| {
                    candidate_tool(
                        new.filemap()["files"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .any(|f| f["path"] == p),
                        || {
                            reader
                                .blob(root, candidate_oid, p)
                                .is_ok_and(|b| sha256(&b) == tool.sha256)
                        },
                    )
                });
            replay_input(
                c["input"] == input,
                || Ok(c["input_digest"] == wire::digest(&input)?),
                c["output_digest"] == receipt.stdout_sha256,
                c["script"] == script_path,
                c["script_sha256"] == sha256(&script_bytes),
                c["tool_id"] == method.tool,
            )?;
            replay_tool(
                tool.program == t["program"].as_str().ok_or("migration program")?,
                tool.path.file_name().and_then(|s| s.to_str()) == Some(&tool.basename),
                tool.version.executable == tool.path,
                tool.version.sha256 == tool.sha256,
                tool.version.argv == version_argv,
                tool.version.cwd == receipt.cwd,
                tool.version.environment == *env,
                tool.version.stdin_sha256 == sha256(&[]),
            )?;
            replay_process(
                receipt.exit_code,
                receipt.failure.is_some(),
                receipt.executable == tool.path,
                receipt.sha256 == tool.sha256,
                receipt.argv == invocation,
                receipt.environment == *env,
                || Ok(receipt.stdin_sha256 == wire::digest(&input)?),
                || Ok(c["output"] == json(&receipt.stdout_bytes)?),
                declared_input,
                candidate_file,
            )?;
            migration_version(t, op, &tool)?;
            Ok((tool, receipt))
        },
        || {
            let artifacts = facts::artifact_directories(new.config())?;
            let before = reader.checkout_excluding(root, candidate_oid, &artifacts)?;
            let tool: Tool = runner_session::query(
                "chrono-harness",
                "observed-tool-v1",
                Some(root),
                &value!({"root":root,"program":t["program"],"version_argv":argv,"environment":env,
                "timeout_seconds":30,"output_limit_bytes":1048576}),
            )?;
            migration_version(t, op, &tool)?;
            live_script(
                &script_bytes,
                &fs::read(root.join(script_path)).map_err(|e| e.to_string())?,
            )?;
            let receipt: Process = runner_session::record(
                root,
                tool.path.to_str().ok_or("migration tool path")?,
                &method.argv,
                env,
                30,
                16 * 1024 * 1024,
                &tool.sha256,
                &wire::canonical(&input)?,
            )?;
            live_process(
                receipt.exit_code,
                receipt.failure.is_some(),
                || {
                    format!(
                        "E_MIGRATION: exit {}: {}",
                        receipt.exit_code, receipt.stderr
                    )
                },
                || Ok(before == reader.checkout_excluding(root, candidate_oid, &artifacts)?),
            )?;
            Ok((tool, receipt))
        },
    )?;
    let output = json(&receipt.stdout_bytes)?;
    mapping_output(output["mappings"] == profile["mappings"])?;
    view["base"] = output["values"].clone();
    view["historical"] = output["historical"].clone();
    view["conversion"] = original_output(
        retained,
        Value::clone,
        || value!({"input":input,"input_digest":receipt.stdin_sha256,"output":output,"output_digest":receipt.stdout_sha256,"profile_path":path,"script":script_path,"script_sha256":sha256(&script_bytes),"tool_id":method.tool,"tool":tool,"process":receipt,"certification":"unresolved: workflow producer required"}),
    );
    let (old, _) = load_selected_view(&view, config, selections, get_reader)?;
    let records = profile["legacy_records"].as_array().unwrap();
    let mappings = profile["mappings"].as_array().unwrap();
    history_passes(
        || {
            ordered_rows(records, (), |record, ()| {
                let raw_config = facts::selected_registry_identity(&raw, config, selections.base)?
                    .effective_path;
                let rows = raw[raw[&raw_config]["registries"]["projects"].as_str().unwrap()]
                    [record["collection"].as_str().unwrap()]
                .as_array()
                .unwrap();
                let original =
                    first_named(rows, "E_MIGRATION: historical definition mismatch", |row| {
                        row["id"] == record["id"]
                    })?;
                preserved_definition(original == &record["definition"], || {
                    let identifiers = record["nodes"].as_array().unwrap();
                    ordered_rows(identifiers, (), |id, ()| {
                        let definitions = old
                            .historical
                            .get(id.as_str().unwrap())
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        historical_node(
                            matching_rows(definitions, |(_, value)| value == original)
                                .0
                                .is_some(),
                        )
                    })
                })
            })
        },
        || {
            let nodes = new.node_data();
            let table = profile["method_replacements"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let actions = action_sources(table.len(), || {
                records
                    .iter()
                    .flat_map(|record| {
                        record["definition"]["actions"]
                            .as_object()
                            .into_iter()
                            .flat_map(|entries| entries.values())
                            .map(move |action| (record, action))
                    })
                    .collect()
            });
            let replacements =
                ordered_rows(table, BTreeSet::new(), |replacement, mut accepted| {
                    let from: execution::Method =
                        serde_json::from_value(replacement["from"].clone())
                            .map_err(|e| format!("E_MIGRATION: {e}"))?;
                    let to: execution::Method = serde_json::from_value(replacement["to"].clone())
                        .map_err(|e| format!("E_MIGRATION: {e}"))?;
                    let original = unique_match(matching_rows(&actions, |(_, action)| {
                        action["operation"] == from.operation
                    }));
                    let original_matches = original_method(original, |(record, action)| {
                        (
                            from.owner == format!("script:{}", record["id"].as_str().unwrap()),
                            action["tool"] == from.tool,
                            action["argv"] == value!(from.argv),
                        )
                    });
                    let target = all.get(&to.operation).and_then(|methods| only_row(methods));
                    let mapped =
                        matching_rows(mappings, |m| m["from"] == from.owner && m["to"] == to.owner)
                            .0
                            .is_some();
                    replacement_method(
                        original_matches,
                        &from.owner,
                        &to.owner,
                        mapped,
                        target == Some(&to),
                    )?;
                    accepted.insert(from.operation);
                    Ok(accepted)
                })?;
            Ok((nodes, replacements))
        },
        |(nodes, replacements)| {
            ordered_rows(records, (), |record, ()| {
                history_record(
                    || {
                        let identifiers = record["nodes"].as_array().unwrap();
                        ordered_rows(identifiers, (), |node, ()| {
                            let mapping =
                                unique_match(matching_rows(mappings, |m| m["from"] == *node));
                            mapped_node(mapping, |mapping| {
                                nodes
                                    .get(mapping["to"].as_str().unwrap())
                                    .is_some_and(|n| n.unique().is_some())
                            })
                            .map_err(String::from)
                        })
                    },
                    || {
                        let owner = format!("owner:{}", record["id"].as_str().unwrap());
                        let owners = new.projects()["owners"].as_array().unwrap();
                        mapped_owner(owners.contains(&record["id"]), || {
                            unique_match(matching_rows(mappings, |m| m["from"] == owner))
                                .and_then(|m| m["to"].as_str())
                                .and_then(|s| s.strip_prefix("owner:"))
                                .is_some_and(|id| owners.contains(&value!(id)))
                        })
                        .map_err(String::from)
                    },
                    || {
                        let actions: Vec<_> = record["definition"]["actions"]
                            .as_object()
                            .unwrap()
                            .values()
                            .collect();
                        ordered_rows(&actions, (), |action, ()| {
                            let operation = || action["operation"].as_str().unwrap();
                            historical_method(
                                deferred,
                                || replacements.contains(operation()),
                                || {
                                    all.get(operation()).map(|methods| {
                                        only_row(methods).is_some_and(|current| {
                                            current.tool == action["tool"]
                                                && value!(current.argv) == action["argv"]
                                        })
                                    })
                                },
                            )
                            .map_err(String::from)
                        })
                    },
                )
            })
        },
        || validate_fragment_retirements(&old, &new),
    )?;
    Ok((old, new, view))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ec35300cecb715a75adf32ac48c78b061bd646e1295915f80c0ddc2c3369d21d Decode a native Tool record only for the ID selected by reused_tool and index the result by that original ID.
pub fn reused_tools(view: &Value) -> Result<BTreeMap<String, Tool>, String> {
    let mut out = BTreeMap::new();
    let c = &view["conversion"];
    if let Some((id, tool)) = reused_tool(c["tool_id"].as_str(), || {
        serde_json::from_value(c["tool"].clone()).map_err(|e| e.to_string())
    })? {
        out.insert(id.into(), tool);
    }
    Ok(out)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 96762fbf61b8419addc3abca842293f2d17f38ee269a9e2b3bba98246b48560a Map test_row replacements through target_name and supply ordered map insertion conflicts to distinct_request.
pub fn replacements(r: &Registrations) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    for row in r.workflow()["retirements"].as_array().unwrap() {
        if let Some(Some(to)) = test_row(row["kind"].as_str(), row["replacement"].as_str(), false) {
            let from = format!("test:{}", row["id"].as_str().unwrap());
            let to = target_name(to, to.starts_with("test:"));
            distinct_request(out.insert(from, to).is_some(), false)?;
        }
    }
    Ok(out)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0c08d0091e70759e753d6cab49abd639a9b7f7e2ea36d36b8bbe362c840256db Flatten historical profile records for matching_rows, compare native definition sets and supply node and mapping lookups to repair_target.
pub fn ambiguity_repaired(r: &Registrations, node: &str, definitions: &[String]) -> bool {
    let repairs: Vec<_> = r.workflow()["historical_profiles"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|p| p["ambiguities"].as_array().into_iter().flatten())
        .collect();
    let Some(&repair) = unique_match(matching_rows(&repairs, |p| p["node"] == node)) else {
        return false;
    };
    let declared: BTreeSet<_> = repair["definitions"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    let actual: BTreeSet<_> = definitions.iter().map(String::as_str).collect();
    repair_target(
        declared == actual,
        node,
        repair["replacement"].as_str(),
        |to| r.node_data().get(to).is_some_and(|n| n.unique().is_some()),
        |to| {
            replacements(r)
                .ok()
                .is_some_and(|m| m.get(node).is_some_and(|v| v == to))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
/// Explicit requests only: null is a requested retirement, never its approval.
// verus-boundary d82f7e07319496920870e21d8ced6d7cc635b4b600a4df005bea4dddc55307a1 Project explicit and null test_row declarations through target_name and report duplicate insertions through distinct_request.
pub fn retirement_requests(r: &Registrations) -> Result<BTreeMap<String, Option<String>>, String> {
    let mut out = BTreeMap::new();
    for row in r.workflow()["retirements"].as_array().unwrap() {
        let Some(target) = test_row(row["kind"].as_str(), row["replacement"].as_str(), true) else {
            continue;
        };
        let from = format!("test:{}", row["id"].as_str().unwrap());
        let to = target.map(|s| target_name(s, s.starts_with("test:")));
        distinct_request(out.insert(from, to).is_some(), true)?;
    }
    Ok(out)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4bed999cd137d3657fd64a3e0dfec84e9f4eff4bb8db9ccba24ec0810d6455d8 Read retirement kinds and identifiers for retirement_match and return the unique matching_rows result or the located error.
pub fn retirement_declaration<'a>(
    r: &'a Registrations,
    kind: &str,
    id: &str,
) -> Result<&'a Value, String> {
    let rows = r.workflow()["retirements"].as_array().unwrap();
    unique_match(matching_rows(rows, |row| {
        crate::registrations::retirement_match(row["kind"].as_str(), row["id"].as_str(), kind, id)
    }))
    .ok_or_else(|| format!("E_RETIREMENT: missing/ambiguous {kind}:{id}"))
}

#[cfg(not(verus_keep_ghost))]
/// Validate the registration structure of a removed test, never its execution.
/// Callers must retain its old costs and require a replacement's actual success.
// verus-boundary 8ac037bee0361e23e0134164582d63ff3a817eb710f3b58c5ef4932ac90c887c Read retained owner fields and pass candidate and baseline rows to previous_pair, pair_survives, matching_rows and joint_pair.
pub fn validate_test_retirement(
    a: &Registrations,
    b: &Registrations,
    node: &str,
) -> Result<Option<String>, String> {
    validate_fragment_retirements(a, b)?;
    let old = a.node_data();
    let new = b.node_data();
    let defs = removed_test(
        old.get(node),
        node.starts_with("test:"),
        new.contains_key(node),
    )
    .ok_or_else(|| format!("E_RETIREMENT: test is not a removed baseline identity: {node}"))?;
    let requests = retirement_requests(b)?;
    let request = requests
        .get(node)
        .ok_or_else(|| format!("E_REQUIRED_TEST_REMOVED: {node}"))?;
    decide_retirement(
        request.as_ref(),
        |to| require_retirement(new.get(to).is_some_and(|n| n.unique().is_some()), || {
            format!("E_REQUIRED_TEST_REMOVED: replacement missing/ambiguous: {node} -> {to}")
        }),
        || check_definitions(defs.definitions.len(), |index| {
                let definition = &defs.definitions[index];
                let d = &definition.value;
                // Group aliases are opaque; the retained definition identifies the owner.
                let (collection, kind, pair, defining_id) = defining_owner(
                    definition.identity.strip_prefix("project:"), definition.identity.strip_prefix("script:"))
                    .ok_or_else(|| format!("E_RETIREMENT: retired test has invalid defining owner: {node}"))?;
                let owner = owner_identity(d["tests_for"].as_str(), d["id"].as_str(), defining_id)
                    .map_err(|error| match error {
                        OwnerError::Missing => "E_RETIREMENT: retired test has no producer".to_string(),
                        OwnerError::Mismatch => format!("E_RETIREMENT: defining owner identity/value mismatch: {node}"),
                    })?;
                let originals = matching_rows(a.projects()[collection].as_array().unwrap(), |p| {
                    previous_pair(p["id"] == owner, p[pair] == defining_id)
                });
                let joint = joint_pair(unique_match(originals).is_some(),
                    || crate::inputs::first_match(b.projects()[collection].as_array().unwrap(),
                        |p| pair_survives(p["id"] == owner, p["id"] == defining_id)).is_some(),
                    || Ok(retirement_declaration(b, kind, owner).map_err(|_| {
                        format!("E_REQUIRED_TEST_REMOVED: missing/ambiguous {kind}:{owner} for {node}")
                    })?["replacement"].is_null()))?;
                require_retirement(joint, || format!("E_REQUIRED_TEST_REMOVED: joint producer/test removal required: {node}"))
        }),
    )
    .map(|decision| decision.cloned())
}
#[cfg(not(verus_keep_ghost))]
/// A declared later validator must consume this judge before a pending obligation
/// can leave planning/execution. The validator, not this graph query, approves it.
// verus-boundary b2acdf0da81b9a4fed9d6a747bbd123127fd3b76c6e67f337be1195a99ec6d55 Supply native judge names and graph rows to validator_search, insert_judge, validator_indices, validator_edge and validator_reaches.
pub fn downstream_validator(r: &Registrations, id: &str) -> bool {
    let judges = r.judges()["judges"].as_array().unwrap();
    validator_search(r.judges()["migration_validator"].as_str(), |validator| {
        let mut indices = BTreeMap::new();
        for (index, judge) in judges.iter().enumerate() {
            insert_judge(judge["id"].as_str(), index, |name, position| {
                indices.entry(name).or_insert(position);
            });
        }
        let (target, start) = validator_indices(
            id,
            validator,
            judges.len(),
            |name| indices.get(name).copied(),
            |name| indices.get(name).copied(),
        );
        indices.entry(id).or_insert(target);
        let unknown = judges.len() + 1;
        let graph: Vec<Vec<_>> = judges
            .iter()
            .map(|judge| {
                judge["after"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|parent| {
                        validator_edge(parent.as_str(), unknown, |name| indices.get(name).copied())
                    })
                    .collect()
            })
            .collect();
        // Every registered row is expanded at most once. Only the initial entry
        // and the dependencies in those rows can ever be popped.
        let steps = 1 + graph.iter().map(Vec::len).sum::<usize>();
        crate::verified_readiness::validator_reaches(&graph, start, Some(target), steps)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96279d10a00cad45461a32a32badd9fc2e384233b6ef3b4f175622fe1bd067fa Split registered origin pointers for previous_owner and supply candidate presence and retained declaration equality to fragment_owner.
pub(crate) fn validate_fragment_retirements(
    old: &Registrations,
    current: &Registrations,
) -> Result<(), String> {
    for ((kind, id), declaration) in &current.fragment_retirements {
        let (source, _) = declaration;
        let (section, test) = fragment_kind(kind)
            .ok_or_else(|| format!("invalid fragment retirement {kind}:{id}"))?;
        let key = (section.to_owned(), target_name(id, !test));
        let previous = previous_owner(
            old.fragment_definitions
                .get(&key)
                .map(|origin| origin.rsplit_once("#/").map(|(path, _)| path)),
            source,
        );
        fragment_owner(
            current.fragment_definitions.contains_key(&key),
            previous,
            || old.fragment_retirements.get(&(kind.clone(), id.clone())) == Some(declaration),
        )
        .map_err(|error| match error {
            FragmentConflict::Survives => {
                format!("E_RETIREMENT: {kind}:{id} survives in candidate")
            }
            FragmentConflict::WrongSource => {
                format!("E_RETIREMENT: {source} did not own {kind}:{id} in the fixed base")
            }
        })?;
    }
    Ok(())
}
