//! Admission of production source contracts to the host's scheduled strict Verus roots.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn proof_admission(action: bool, operations: &[String], op: &str, args: &[String], path: &str)
    -> (out: (Result<(), RootError>, Option<usize>))
    ensures
        out.0 == if !action { Err(RootError::MissingAction) }
            else if !(exists|i: int| 0 <= i < operations.len() && #[trigger] operations@[i]@ == op@) {
                Err(RootError::Unscheduled)
            } else if !(exists|i: int| 0 <= i < args.len() && #[trigger] args@[i]@ == "--no-cheating"@)
                || !(exists|i: int| 0 <= i < args.len() && #[trigger] args@[i]@ == "--no-external-by-default"@) {
                Err(RootError::WeakFlags)
            } else if out.1.is_some() { Err(RootError::Partial) }
            else if rust_path(path@)
                && (exists|i: int| 0 <= i < args.len() && #[trigger] args@[i]@ == path@)
                && (forall|i: int| 0 <= i < args.len() && rust_path(#[trigger] args@[i]@) ==>
                    args@[i]@ == path@ && forall|j: int| 0 <= j < i ==> !rust_path(#[trigger] args@[j]@)) {
                Ok(())
            } else { Err(RootError::WrongRoot) },
        match out.1 {
            Some(i) => i < args.len() && partial_option(args[i as int]@)
                && forall|j: int| 0 <= j < i ==> !partial_option(#[trigger] args@[j]@),
            None => forall|j: int| 0 <= j < args.len() ==> !partial_option(#[trigger] args@[j]@),
        },
{
    let scheduled = contains_argument(operations, op);
    let strict = strict_flags(args);
    let partial = first_partial(args);
    let same = single_root(args, path);
    (admit_root(action, scheduled, strict, partial.is_some(), same), partial)
}

fn unique_action<T>(methods: &[T]) -> (out: Option<&T>)
    ensures out == if methods.len() == 1 { Some(&methods@[0]) } else { None },
{
    if methods.len() == 1 { Some(&methods[0]) } else { None }
}

fn proof_role(tool: &str, action: &str, owner: &str, dedicated: Option<&str>) -> (out: Option<bool>)
    ensures out == if tool@ != "verus"@ { None }
        else if action@ == owner@ { Some(true) }
        else if dedicated matches Some(test) && test@ == action@ { Some(false) }
        else { None },
{
    match root_ownership(tool, action, owner, dedicated) {
        Some(RootOwner::Production) => Some(true),
        Some(RootOwner::DedicatedTest) => Some(false),
        None => None,
    }
}

fn proof_operation(owner: &str, tool: &str, action_owner: &str) -> (yes: bool)
    ensures yes == (action_owner@ == owner@ && tool@ == "verus"@),
{
    action_owner == owner && tool == "verus"
}

fn bind_root<'a, T, R: FnOnce(&T) -> Option<bool>>(methods: &'a [T], role: R)
    -> (out: (Option<&'a T>, bool))
    requires methods.len() == 1 ==> role.requires((&methods[0],)),
    ensures if methods.len() != 1 { out == (None, false) }
        else { (role.ensures((&methods[0],), None) && out == (None, false)) ||
            (exists|production:bool| #[trigger] role.ensures((&methods[0],), Some(production))
                && out == (Some(&methods[0]), production)) },
{
    let Some(method) = unique_action(methods) else { return (None, false); };
    match role(method) {
        Some(production) => (Some(method), production),
        None => (None, false),
    }
}

fn program_roots<'a,T,F: FnOnce() -> Result<&'a [T], String>>(program: bool, read: F)
    -> (out: Result<&'a [T], String>)
    requires read.requires(()),
    ensures if program { read.ensures((), out) } else { out matches Ok(rows) && rows.len() == 0 },
{
    if program { read() } else { Ok(&[]) }
}

enum EdgeError { Target, Policy }

fn edge_errors(target: bool, policy: bool) -> (errors: [Option<EdgeError>; 2])
    ensures errors@ == seq![
        if target { None } else { Some(EdgeError::Target) },
        if policy { None } else { Some(EdgeError::Policy) },
    ],
{
    [if target { None } else { Some(EdgeError::Target) },
     if policy { None } else { Some(EdgeError::Policy) }]
}

fn source_check<F: FnOnce(bool) -> Result<(), String>>(program: bool, production: bool, check: F)
    -> (out: (bool, Result<(), String>))
    requires check.requires((production,)),
    ensures out.0 == (program && !production) && check.ensures((production,), out.1),
{
    (program && !production, check(production))
}

fn production_unit(project: bool, production: bool, paired: bool) -> (use_unit: bool)
    ensures use_unit == ((project && production) || (!project && !paired)),
{
    if project { production } else { !paired }
}

fn dedicated_test(id: &str, test: &str, reverse: bool, nested: bool,
    script: bool, test_kind: bool) -> (allowed: bool)
    ensures allowed == (id@ != test@ && reverse && !nested && (script || test_kind)),
{
    test != id && reverse && !nested && (script || test_kind)
}

fn unit_scope(selected: Option<&str>, id: &str) -> (keep: bool)
    ensures keep == match selected { None => true, Some(name) => name@ == id@ },
{
    match selected { None => true, Some(name) => name == id }
}

enum UnitCheck<'a> { Skip, Missing, Plan(&'a str) }

fn unit_check<'a>(rust: bool, count: usize, test: Option<&'a str>) -> (out: UnitCheck<'a>)
    ensures out == if !rust && count == 0 { UnitCheck::Skip }
        else { match test { Some(name) => UnitCheck::Plan(name), None => UnitCheck::Missing } },
{
    if !rust && count == 0 { return UnitCheck::Skip; }
    match test { Some(name) => UnitCheck::Plan(name), None => UnitCheck::Missing }
}

fn single_pair<T, F: Fn(&T) -> bool>(units: &[T], named: F) -> (out: Option<&T>)
    requires forall|u:&T| #[trigger] named.requires((u,)),
    ensures match out {
        Some(unit) => exists|i:int| 0 <= i < units.len() && unit == &units[i]
            && #[trigger] named.ensures((&units[i],), true)
            && forall|j:int| 0 <= j < units.len() && j != i ==> #[trigger] named.ensures((&units[j],), false),
        None => (forall|j:int| 0 <= j < units.len() ==> #[trigger] named.ensures((&units[j],), false))
            || exists|i:int,j:int| 0 <= i < j < units.len() && #[trigger] named.ensures((&units[i],), true)
                && #[trigger] named.ensures((&units[j],), true),
    },
{
    let mut found = None;
    for i in 0..units.len()
        invariant
            forall|u:&T| #[trigger] named.requires((u,)),
            match found {
                Some(k) => k < i && named.ensures((&units[k as int],), true),
                None => true,
            },
            forall|j:int| 0 <= j < i && found != Some(j as usize) ==> #[trigger] named.ensures((&units[j],), false),
    {
        let hit = named(&units[i]);
        assert(named.ensures((&units[i as int],), hit));
        if hit {
            if found.is_some() { return None; }
            found = Some(i);
        }
    }
    match found { Some(k) => Some(&units[k]), None => None }
}

fn coverage_scope<T>(selected: Option<T>, found: usize) -> (out: Result<bool, T>)
    ensures out == match selected {
        None => Ok(true),
        Some(unit) => if found == 1 { Ok(false) } else { Err(unit) },
    },
{
    match selected {
        None => Ok(true),
        Some(unit) => if found == 1 { Ok(false) } else { Err(unit) },
    }
}

enum Profiles { Direct, Paths, Configurations }

fn profiles(schema: Option<&str>) -> (out: Result<Profiles, &str>)
    ensures out == match schema {
        None => Ok(Profiles::Direct),
        Some(text) => if text@ == "chrono-git-configs/v1"@ { Ok(Profiles::Paths) }
            else if text@ == "chrono-git-configs/v2"@ { Ok(Profiles::Configurations) }
            else { Err(text) },
    },
{
    match schema {
        None => Ok(Profiles::Direct),
        Some(text) => if text == "chrono-git-configs/v1" { Ok(Profiles::Paths) }
            else if text == "chrono-git-configs/v2" { Ok(Profiles::Configurations) }
            else { Err(text) },
    }
}

fn platform_source<T, F: FnOnce() -> Result<T, String>>(kind: Profiles, read: F)
    -> (out: Result<Option<(T, bool)>, String>)
    requires read.requires(()),
    ensures if kind == Profiles::Direct { out == Ok(None) }
        else { match out {
            Ok(Some((platforms, paths))) => paths == (kind == Profiles::Paths)
                && read.ensures((), Ok(platforms)),
            Ok(None) => false,
            Err(e) => read.ensures((), Err(e)),
        } },
{
    if matches!(kind, Profiles::Direct) { return Ok(None); }
    Ok(Some((read()?, matches!(kind, Profiles::Paths))))
}

fn platform_paths<'a,T,F: FnOnce() -> Result<&'a [T], String>>(paths: bool, read: F)
    -> (out: Result<Option<&'a [T]>, String>)
    requires read.requires(()),
    ensures if paths { out == Ok(None) } else {
        match out {
            Ok(Some(rows)) => rows.len() > 0 && read.ensures((), Ok(rows)),
            Ok(None) => false,
            Err(e) => read.ensures((), Err(e)) || (e@ == "platform has no configurations"@ &&
                exists|rows:&[T]| rows.len() == 0 && #[trigger] read.ensures((), Ok(rows))),
        }
    },
{
    if paths { return Ok(None); }
    let configs = read()?;
    assert(read.ensures((), Ok(configs)));
    if configs.is_empty() {
        return Err("platform has no configurations".to_string());
    }
    Ok(Some(configs))
}

fn nonempty(count: usize, error: &'static str) -> (out: Result<(), &'static str>)
    ensures out == if count > 0 { Ok(()) } else { Err(error) },
{
    if count == 0 { Err(error) } else { Ok(()) }
}

fn fixed_checkout<T, F: FnOnce() -> Result<T, String>>(
    head: &str, oid: &str, has_changes: bool, hidden: bool, read: F,
) -> (out: Result<T, String>)
    requires read.requires(()),
    ensures if head@ == oid@ && !has_changes && !hidden { read.ensures((), out) }
        else { out matches Err(e) && e@ == "rust-contracts: checkout differs from fixed candidate"@ },
{
    if head != oid || has_changes || hidden {
        return Err("rust-contracts: checkout differs from fixed candidate".to_string());
    }
    read()
}

fn contract_tree<'a, T, F: FnOnce(&'a str) -> Result<T, String>>(
    oid: Option<&'a str>, read: F,
) -> (out: Result<Option<T>, String>)
    requires forall|id: &'a str| oid == Some(id) ==> #[trigger] read.requires((id,)),
    ensures match oid {
        None => out == Ok(None),
        Some(id) => match out {
            Ok(Some(tree)) => read.ensures((id,), Ok(tree)),
            Err(e) => read.ensures((id,), Err(e)),
            _ => false,
        },
    },
{
    match oid { Some(id) => Ok(Some(read(id)?)), None => Ok(None) }
}

spec fn option_name(arg: Seq<u8>, name: Seq<u8>) -> bool {
    super::verified_path_components::byte_prefix(arg, name)
        && (arg.len() == name.len() || arg[name.len() as int] == 61)
}

fn named_option(arg: &[u8], name: &str) -> (yes: bool)
    ensures yes == option_name(arg@, vstd::utf8::encode_utf8(name@)),
{
    let prefix = name.as_bytes();
    super::verified_path_components::has_byte_prefix(arg, prefix)
        && (arg.len() == prefix.len() || arg[prefix.len()] == b'=')
}

spec fn partial_option(arg: Seq<char>) -> bool {
    let bytes = vstd::utf8::encode_utf8(arg);
    ||| option_name(bytes, vstd::utf8::encode_utf8("--verify-root"@))
    ||| option_name(bytes, vstd::utf8::encode_utf8("--verify-module"@))
    ||| option_name(bytes, vstd::utf8::encode_utf8("--verify-only-module"@))
    ||| option_name(bytes, vstd::utf8::encode_utf8("--verify-function"@))
    ||| option_name(bytes, vstd::utf8::encode_utf8("--no-verify"@))
    ||| option_name(bytes, vstd::utf8::encode_utf8("--no-lifetime"@))
    ||| option_name(bytes, vstd::utf8::encode_utf8("--no-erasure-check"@))
}

fn is_partial(arg: &str) -> (partial: bool)
    ensures partial == partial_option(arg@),
{
    let bytes = arg.as_bytes();
    named_option(bytes, "--verify-root")
        || named_option(bytes, "--verify-module")
        || named_option(bytes, "--verify-only-module")
        || named_option(bytes, "--verify-function")
        || named_option(bytes, "--no-verify")
        || named_option(bytes, "--no-lifetime")
        || named_option(bytes, "--no-erasure-check")
}

fn contains_argument(args: &[String], name: &str) -> (found: bool)
    ensures found == (exists|i: int| 0 <= i < args.len() && #[trigger] args@[i]@ == name@),
{
    for i in 0..args.len()
        invariant forall|j: int| 0 <= j < i ==> #[trigger] args@[j]@ != name@,
    {
        if args[i].as_str() == name {
            return true;
        }
    }
    false
}

fn strict_flags(args: &[String]) -> (ok: bool)
    ensures ok == (
        (exists|i: int| 0 <= i < args.len() && #[trigger] args@[i]@ == "--no-cheating"@)
        && (exists|i: int| 0 <= i < args.len()
            && #[trigger] args@[i]@ == "--no-external-by-default"@)
    ),
{
    contains_argument(args, "--no-cheating") && contains_argument(args, "--no-external-by-default")
}

fn first_partial(args: &[String]) -> (pos: Option<usize>)
    ensures match pos {
        Some(i) => i < args.len() && partial_option(args[i as int]@)
            && forall|j: int| 0 <= j < i ==> !partial_option(#[trigger] args@[j]@),
        None => forall|j: int| 0 <= j < args.len() ==> !partial_option(#[trigger] args@[j]@),
    },
{
    for i in 0..args.len()
        invariant forall|j: int| 0 <= j < i ==> !partial_option(#[trigger] args@[j]@),
    {
        if is_partial(args[i].as_str()) {
            return Some(i);
        }
    }
    None
}

spec fn rust_path(path: Seq<char>) -> bool {
    let s = vstd::utf8::encode_utf8(path);
    s.len() >= 3 && s[s.len() - 3] == 46 && s[s.len() - 2] == 114 && s[s.len() - 1] == 115
}

fn is_rust_path(path: &str) -> (yes: bool)
    ensures yes == rust_path(path@),
{
    let s = path.as_bytes();
    let n = s.len();
    n >= 3 && s[n - 3] == b'.' && s[n - 2] == b'r' && s[n - 1] == b's'
}

/// The declared root must be the sole Rust source, including repeated arguments.
fn single_root(args: &[String], path: &str) -> (yes: bool)
    ensures yes == (
        rust_path(path@)
        && (exists|i: int| 0 <= i < args.len() && #[trigger] args@[i]@ == path@)
        && (forall|i: int| 0 <= i < args.len() && rust_path(#[trigger] args@[i]@) ==>
            args@[i]@ == path@
            && forall|j: int| 0 <= j < i ==> !rust_path(#[trigger] args@[j]@))
    ),
{
    let mut seen = false;
    for i in 0..args.len()
        invariant
            seen ==> rust_path(path@),
            seen == (exists|j: int| 0 <= j < i && rust_path(#[trigger] args@[j]@)),
            forall|j: int| 0 <= j < i && rust_path(#[trigger] args@[j]@) ==>
                args@[j]@ == path@
                && forall|k: int| 0 <= k < j ==> !rust_path(#[trigger] args@[k]@),
    {
        let arg = args[i].as_str();
        if is_rust_path(arg) {
            if seen || arg != path {
                return false;
            }
            seen = true;
        }
    }
    seen
}

/// Accept exactly the global or unit invocation, optionally bound to the candidate.
fn selects_contracts(tool: &str, args: &[String], config: &str, unit: &str) -> (yes: bool)
    ensures yes == (
        tool@ == "chrono-judge-registration"@ && args.len() >= 2
        && args[0]@ == "rust-contracts"@ && args[1]@ == config@
        && (args.len() == 2
            || (args.len() == 3 && args[2]@ == unit@)
            || (args.len() == 4 && args[2]@ == "--candidate"@ && args[3]@ == "{candidate}"@)
            || (args.len() == 5 && args[2]@ == unit@
                && args[3]@ == "--candidate"@ && args[4]@ == "{candidate}"@))
    ),
{
    if tool != "chrono-judge-registration" || args.len() < 2
        || args[0].as_str() != "rust-contracts" || args[1].as_str() != config {
        return false;
    }
    let len = args.len();
    let end = if len >= 4 && args[len - 2].as_str() == "--candidate"
        && args[len - 1].as_str() == "{candidate}" {
        len - 2
    } else {
        len
    };
    end == 2 || (end == 3 && args[2].as_str() == unit)
}

fn product_source(surface: Option<&str>, path: &str) -> (yes: bool)
    ensures yes == ((surface matches Some(s) && s@ == "product"@) && rust_path(path@)),
{
    surface == Some("product") && is_rust_path(path)
}

fn rust_unit<F: FnOnce() -> bool>(language: Option<&str>, has_verus: F) -> (yes: bool)
    requires has_verus.requires(()),
    ensures if language matches Some(s) && s@ == "rust"@ { yes }
        else { has_verus.ensures((), yes) },
{
    language == Some("rust") || has_verus()
}

fn runtime_consumer(kind: Option<&str>, target: Option<&str>, owner: &str) -> (yes: bool)
    ensures yes == ((kind matches Some(k) && k@ == "runtime-input"@)
        && (target matches Some(t) && t@ == owner@)),
{
    kind == Some("runtime-input") && target == Some(owner)
}

fn test_target<T, F: FnOnce() -> Result<T, String>>(kind: Option<&str>, read: F)
    -> (out: Option<Result<T, String>>)
    requires read.requires(()),
    ensures if kind matches Some(k) && k@ == "test-execution"@ {
        out matches Some(v) && read.ensures((), v)
    } else { out == None },
{
    if kind == Some("test-execution") { Some(read()) } else { None }
}

fn source_membership(runtime: bool, rust: bool, named: bool, same_path: bool) -> (yes: bool)
    ensures yes == (runtime || (rust && (named || same_path))),
{
    consumes_source(runtime, rust, named || same_path)
}

fn report_unbound<T,F: FnOnce() -> T>(mut errors: Vec<T>, bound: bool, message: F)
    -> (out: Vec<T>)
    requires message.requires(()),
    ensures if bound { out@ == errors@ }
        else { exists|e:T| #[trigger] message.ensures((), e) && out@ == errors@.push(e) },
{
    if !bound { errors.push(message()); }
    errors
}

/// A source belongs to each declared runtime consumer and to its named Rust owner.
pub fn consumes_source(runtime_edge: bool, rust_unit: bool, owns_source: bool)
    -> (yes: bool)
    ensures yes == (runtime_edge || (rust_unit && owns_source)),
{
    runtime_edge || (rust_unit && owns_source)
}

#[derive(Debug, PartialEq, Eq)]
pub enum RootOwner { Production, DedicatedTest }

/// A dedicated test may compile a production source again, but cannot replace its production proof.
pub fn root_ownership(
    tool: &str, action: &str, production: &str, dedicated: Option<&str>,
) -> (out: Option<RootOwner>)
    ensures
        out.is_none() == (tool@ != "verus"@ || (action@ != production@
            && !(dedicated matches Some(test) && action@ == test@))),
        out == Some(RootOwner::Production) <==> tool@ == "verus"@ && action@ == production@,
        out == Some(RootOwner::DedicatedTest) <==> tool@ == "verus"@ && action@ != production@
            && (dedicated matches Some(test) && action@ == test@),
{
    if tool != "verus" {
        None
    } else if action == production {
        Some(RootOwner::Production)
    } else if matches!(dedicated, Some(test) if action == test) {
        Some(RootOwner::DedicatedTest)
    } else {
        None
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum RootError { MissingAction, Unscheduled, WeakFlags, Partial, WrongRoot }

/// Admit a declared proof only when this unit performs full verification of the same root.
pub fn admit_root(own_action: bool, scheduled: bool, strict: bool, partial: bool, same: bool)
    -> (answer: Result<(), RootError>)
    ensures answer == if !own_action { Err(RootError::MissingAction) }
        else if !scheduled { Err(RootError::Unscheduled) }
        else if !strict { Err(RootError::WeakFlags) }
        else if partial { Err(RootError::Partial) }
        else if !same { Err(RootError::WrongRoot) } else { Ok(()) },
{
    if !own_action { Err(RootError::MissingAction) }
    else if !scheduled { Err(RootError::Unscheduled) }
    else if !strict { Err(RootError::WeakFlags) }
    else if partial { Err(RootError::Partial) }
    else if !same { Err(RootError::WrongRoot) } else { Ok(()) }
}
}

#[cfg(not(verus_keep_ghost))]
pub use host::{check, check_candidate};

#[cfg(not(verus_keep_ghost))]
mod host {
    use super::{RootError, selects_contracts};
    use crate::execution::{self, Method, Plan};
    use crate::inputs::checked_path;
    use crate::{registrations::read_contract_registries, schema, wire};
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::Path;

    // verus-boundary c45aec98097a855f9605a26fc3ab3cf48fa4389362458c52e9ed0d5dd344051a Read the checked filesystem path and attach the registry location to IO errors.
    fn bytes(root: &Path, path: &str) -> Result<Vec<u8>, String> {
        std::fs::read(checked_path(root, path)?).map_err(|e| format!("{path}: {e}"))
    }

    /// Each distinct registration pair is examined once across the selected profiles.
    // verus-boundary c49536c138ab2a8e45542b2ee8eab807d2136dcae171325ada35003f384cb7fe Read JSON and native files selected by platform_source and platform_paths and collect distinct registry pairs.
    fn registries(root: &Path, config: &str) -> Result<BTreeSet<(String, String)>, String> {
        let entry = wire::json(&bytes(root, config)?)?;
        let mut pairs = BTreeSet::new();
        let mut add = |profile: &Value| -> Result<(), String> {
            let registries = &profile["registries"];
            pairs.insert((
                schema::string(&registries["filemap"])?.to_owned(),
                schema::string(&registries["projects"])?.to_owned(),
            ));
            Ok(())
        };
        let kind = super::profiles(entry["schema"].as_str())
            .map_err(|other| format!("{config}: unsupported configuration {other}"))?;
        let selected = super::platform_source(kind, || {
            entry["platforms"]
                .as_object()
                .ok_or_else(|| "missing platform profiles".into())
        })?;
        if let Some((platforms, paths)) = selected {
            for platform in platforms.values() {
                let profiles = super::platform_paths(paths, || {
                    schema::array(&platform["configurations"]).map(Vec::as_slice)
                })?;
                if let Some(configs) = profiles {
                    // Registration audits all configurations, including inactive profiles.
                    for profile in configs {
                        let path = schema::string(&profile["path"])?;
                        add(&wire::json(&bytes(root, path)?)?)?;
                    }
                } else {
                    add(&wire::json(&bytes(root, schema::string(platform)?)?)?)?;
                }
            }
        } else {
            add(&entry)?;
        }
        super::nonempty(pairs.len(), "no registered platform profiles")
            .map_err(|e| format!("{config}: {e}"))?;
        Ok(pairs)
    }

    // verus-boundary b23469a29490f646a6ea5b305e1b154ecd313759b3151efcd53ba86728a91e01 Supply registered method arguments and plan operations to proof_admission and format the selected diagnostic.
    fn root_diagnostic(
        action: Option<&Method>,
        plan: Option<&Plan>,
        op: &str,
        path: &str,
        test: &str,
    ) -> Option<String> {
        let argv = action.map_or(&[][..], |m| m.argv.as_slice());
        let operations = plan.map_or(&[][..], |p| p.operations.as_slice());
        let (admission, partial) =
            super::proof_admission(action.is_some(), operations, op, argv, path);
        admission.err().map(|reason| match reason {
            RootError::MissingAction => {
                format!("{op} requires an unambiguous Verus action on this unit")
            }
            RootError::Unscheduled => format!("schedule {op} in {test}"),
            RootError::WeakFlags => format!("{op} must use both strict Verus flags"),
            RootError::Partial => format!(
                "{op}: {} restricts production verification",
                argv[partial.unwrap()]
            ),
            RootError::WrongRoot => format!("{op} must compile its declared root {path}"),
        })
    }

    struct Registry<'a> {
        root: &'a Path,
        config: &'a str,
        plans: BTreeMap<String, Plan>,
        methods: BTreeMap<String, Vec<Method>>,
    }

    impl Registry<'_> {
        // verus-boundary 89569011919a8213d790391d3faf37c9128af20a49159fef43a51fe232f7d667 Read JSON, methods and files for test_target, edge_errors, bind_root, source_check and report_unbound.
        fn check_unit(
            &self,
            owner: &str,
            id: &str,
            files: &[&Value],
            test: &str,
            dedicated: Option<&str>,
        ) -> Result<Vec<String>, String> {
            let proofs = self
                .methods
                .values()
                .flatten()
                .filter(|m| super::proof_operation(owner, &m.tool, &m.owner));
            let operations: BTreeSet<_> = proofs.map(|m| m.operation.as_str()).collect();
            let policy_tests: BTreeSet<_> = self
                .plans
                .iter()
                .filter(|(_, plan)| {
                    crate::inputs::first_match(&plan.operations, |op| {
                        self.methods
                            .get(op)
                            .and_then(|methods| super::unique_action(methods))
                            .is_some_and(|m| selects_contracts(&m.tool, &m.argv, self.config, id))
                    })
                    .is_some()
                })
                .map(|(name, _)| name.as_str())
                .collect();
            let mut bound = BTreeSet::new();
            let mut errors = Vec::new();
            let target = format!("test:{test}");
            for &file in files {
                let path = schema::string(&file["path"])?;
                let location = format!("{id} ({path})");
                let tests: BTreeSet<_> = schema::array(&file["edges"])?
                    .iter()
                    .filter_map(|e| {
                        super::test_target(e["kind"].as_str(), || schema::string(&e["to"]))
                    })
                    .collect::<Result<_, _>>()?;
                let missing = super::edge_errors(
                    tests.contains(target.as_str()),
                    !tests.is_disjoint(&policy_tests),
                );
                errors.extend(missing.into_iter().flatten().map(|error| match error {
                    super::EdgeError::Target => {
                        format!("{location}: missing test-execution edge to {target}")
                    }
                    super::EdgeError::Policy => {
                        format!("{location}: select a test plan that runs rust-contracts for {id}")
                    }
                }));
                let verification = &file["verification"];
                let program = verification["role"] == "program";
                let roots = super::program_roots(program, || {
                    schema::array(&verification["roots"]).map(Vec::as_slice)
                })?;
                let mut production = false;
                for root in roots {
                    let op = schema::string(&root["operation"])?;
                    let root_path = schema::string(&root["path"])?;
                    let methods = self.methods.get(op).map(Vec::as_slice).unwrap_or_default();
                    let (action, is_production) = super::bind_root(methods, |method| {
                        super::proof_role(&method.tool, &method.owner, owner, dedicated)
                    });
                    if is_production {
                        production = true;
                        bound.insert(op);
                    }
                    if let Some(message) =
                        root_diagnostic(action, self.plans.get(&target), op, root_path, &target)
                    {
                        errors.push(format!("{location}: {message}"));
                    }
                }
                let source = bytes(self.root, path)?;
                let (missing_root, result) =
                    super::source_check(program, production, |scheduled| {
                        crate::rust_contract_source::check_source(path, &source, scheduled)
                    });
                if missing_root {
                    errors.push(format!("{location}: register a production Verus root"));
                }
                if let Err(error) = result {
                    errors.push(error);
                }
            }
            errors = super::report_unbound(errors, !bound.is_empty(), || {
                format!("{id}: register a production Verus root")
            });
            for op in operations.difference(&bound) {
                errors.push(format!("{id}: bind {op} to a production source in FILEMAP"));
            }
            Ok(errors)
        }
    }

    // verus-boundary b6f127f38abb2dc19039606a938f0586f61a393d71ab336c85de6b0d2b15cf32 Supply JSON and set membership to ordered_rows, product_source, rust_unit, runtime_consumer, source_membership, coverage_scope and report_unbound.
    fn check_view(
        root: &Path,
        config: &str,
        selected: Option<&str>,
        filemap: &Value,
        projects: &Value,
    ) -> Result<Vec<String>, String> {
        let registry = Registry {
            root,
            config,
            plans: execution::plans(filemap)?,
            methods: execution::methods(projects)?,
        };
        let sources = crate::transition::ordered_rows(
            schema::array(&filemap["files"])?,
            Vec::new(),
            |file, mut sources| {
                let path = schema::string(&file["path"])?;
                if super::product_source(file["surface"].as_str(), path) {
                    sources.push((file, path));
                }
                Ok(sources)
            },
        )?;
        let mut errors = Vec::new();
        let mut covered = BTreeSet::new();
        let mut found = 0;
        for (collection, prefix, pair) in [
            ("projects", "project", "test_project"),
            ("scripts", "script", "test_script"),
        ] {
            let units = schema::array(&projects[collection])?;
            for unit in units {
                if !super::production_unit(
                    prefix == "project",
                    unit["kind"] == "production",
                    unit.get("tests_for").is_some(),
                ) {
                    continue;
                }
                let id = schema::string(&unit["id"])?;
                if !super::unit_scope(selected, id) {
                    continue;
                }
                let owner = format!("{prefix}:{id}");
                let rust_unit =
                    super::rust_unit(unit["language"].as_str(), || {
                        registry.methods.values().flatten().any(|method| {
                            super::proof_operation(&owner, &method.tool, &method.owner)
                        })
                    });
                let (files, seen) = crate::transition::ordered_rows(
                    &sources,
                    (Vec::new(), covered),
                    |&(file, path), (mut files, mut seen)| {
                        let edges = schema::array(&file["edges"])?;
                        let runtime = crate::inputs::first_match(edges, |e| {
                            super::runtime_consumer(e["kind"].as_str(), e["to"].as_str(), &owner)
                        })
                        .is_some();
                        if super::source_membership(
                            runtime,
                            rust_unit,
                            file["owner"] == id,
                            unit["path"] == path,
                        ) {
                            seen.insert(path);
                            files.push(file);
                        }
                        Ok((files, seen))
                    },
                )?;
                covered = seen;
                let check = super::unit_check(rust_unit, files.len(), unit[pair].as_str());
                if matches!(check, super::UnitCheck::Skip) {
                    continue;
                }
                found += 1;
                if let super::UnitCheck::Plan(test) = check {
                    let dedicated = super::single_pair(units, |row| row["id"] == test)
                        .filter(|row| {
                            super::dedicated_test(
                                id,
                                test,
                                row["tests_for"] == id,
                                row.get(pair).is_some(),
                                prefix == "script",
                                row["kind"] == "test",
                            )
                        })
                        .map(|_| format!("{prefix}:{test}"));
                    errors.extend(registry.check_unit(
                        &owner,
                        id,
                        &files,
                        test,
                        dedicated.as_deref(),
                    )?);
                } else {
                    errors.push(format!(
                        "{id}: register the test plan that runs its Verus actions"
                    ));
                }
            }
        }
        if super::coverage_scope(selected, found).map_err(|unit| {
            format!(
                "{unit}: expected one registered production unit with Rust sources or Verus actions"
            )
        })? {
            errors = crate::transition::ordered_rows(&sources, errors, |&(_, path), errors| {
                Ok(super::report_unbound(
                    errors,
                    covered.contains(path),
                    || {
                        format!(
                            "{path}: register the production owner or runtime-input edge to its unit"
                        )
                    },
                ))
            })?;
        }
        Ok(errors)
    }

    /// Hosts with only literal paths do not require a Git session.
    // verus-boundary 32de959b566f38ccade8c322cbcdd12561c0e2639958fbdb79221bf0662039b0 Invoke check_candidate for a literal checkout with no Git endpoint.
    pub fn check(root: &Path, config: &str, unit: Option<&str>) -> Result<Vec<String>, String> {
        check_candidate(root, config, unit, None)
    }

    // verus-boundary 1b2a859c4ad84fbbbe941ac582bab4b8ae84600b1cda56ee92ccfd4f3b6bc819 Read the Git checkout for fixed_checkout, supply candidate tree modes and finish the reader.
    fn candidate_tree(
        root: &Path,
        config: &str,
        oid: &str,
    ) -> Result<BTreeMap<String, crate::registrations::TreeMode>, String> {
        crate::facts::full_oid(oid)?;
        // A contract check has a single endpoint, shared by every profile.
        let reader = crate::historical_git::InstalledGit::configured(root, oid, oid, config)?;
        let result = reader
            .checkout_excluding(root, oid, &[])
            .and_then(|checkout| {
                super::fixed_checkout(
                    &checkout.head,
                    oid,
                    !checkout.tracked.is_empty(),
                    checkout.index_flags.iter().any(|flag| flag.hides_changes()),
                    || reader.tree_modes("candidate"),
                )
            });
        crate::historical_git::complete_read(result, reader.finish(), |_| None::<()>).0
    }

    // verus-boundary c8c18a16cd8a67cc77cfaf4549a9447873d6b95b408610a2ca7079887bb5ae97 Pass the requested commit to contract_tree and collect ordered diagnostics from every distinct registry pair.
    pub fn check_candidate(
        root: &Path,
        config: &str,
        unit: Option<&str>,
        candidate: Option<&str>,
    ) -> Result<Vec<String>, String> {
        let tree = super::contract_tree(candidate, |oid| candidate_tree(root, config, oid))?;
        let mut errors = BTreeSet::new();
        for (filemap, projects) in registries(root, config)? {
            let (map, units) = read_contract_registries(root, &filemap, &projects, tree.as_ref())?;
            errors.extend(check_view(root, config, unit, &map, &units)?);
        }
        Ok(errors.into_iter().collect())
    }
}
