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

fn dedicated_test(id: &str, test: &str, unique: bool, reverse: bool, nested: bool,
    script: bool, test_kind: bool) -> (allowed: bool)
    ensures allowed == (unique && id@ != test@ && reverse && !nested && (script || test_kind)),
{
    unique && test != id && reverse && !nested && (script || test_kind)
}

fn unit_scope(selected: Option<&str>, id: &str) -> (keep: bool)
    ensures keep == match selected { None => true, Some(name) => name@ == id@ },
{
    match selected { None => true, Some(name) => name == id }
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
    use super::{RootError, consumes_source, is_rust_path, selects_contracts};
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
    // verus-boundary c2fbc1e3a94792f4aa87016d254439f316760a83283ab1d996d20ddaa2076f51 Decode JSON profiles selected by profiles, enforce nonempty lists and collect distinct registry path pairs.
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
        match super::profiles(entry["schema"].as_str())
            .map_err(|other| format!("{config}: unsupported configuration {other}"))?
        {
            super::Profiles::Direct => add(&entry)?,
            kind => {
                let platforms = entry["platforms"]
                    .as_object()
                    .ok_or("missing platform profiles")?;
                for platform in platforms.values() {
                    if matches!(kind, super::Profiles::Paths) {
                        add(&wire::json(&bytes(root, schema::string(platform)?)?)?)?;
                    } else {
                        let configs = schema::array(&platform["configurations"])?;
                        super::nonempty(configs.len(), "platform has no configurations")?;
                        for profile in configs {
                            let path = schema::string(&profile["path"])?;
                            // v2 selects by Git executable digest. The runner binds
                            // the active profile; registration audits all declared pairs.
                            add(&wire::json(&bytes(root, path)?)?)?;
                        }
                    }
                }
            }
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
        // verus-boundary 94f3aae2fcb9aa67d97a708269eadbf5a9ea80a4ad5b473a7b27d2eeee342cbc Iterate JSON edges and action maps through unique_action and proof_role and pass registered source bytes into source_check.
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
                .filter(|m| m.owner == owner && m.tool == "verus");
            let operations: BTreeSet<_> = proofs.map(|m| m.operation.as_str()).collect();
            let policy_tests: BTreeSet<_> = self
                .plans
                .iter()
                .filter(|(_, plan)| {
                    plan.operations.iter().any(|op| {
                        self.methods
                            .get(op)
                            .and_then(|methods| super::unique_action(methods))
                            .is_some_and(|m| selects_contracts(&m.tool, &m.argv, self.config, id))
                    })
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
                    .filter(|e| e["kind"] == "test-execution")
                    .map(|e| schema::string(&e["to"]))
                    .collect::<Result<_, _>>()?;
                if !tests.contains(target.as_str()) {
                    errors.push(format!(
                        "{location}: missing test-execution edge to {target}"
                    ));
                }
                if tests.is_disjoint(&policy_tests) {
                    errors.push(format!(
                        "{location}: select a test plan that runs rust-contracts for {id}"
                    ));
                }
                let verification = &file["verification"];
                let program = verification["role"] == "program";
                let roots = if program {
                    schema::array(&verification["roots"])?.as_slice()
                } else {
                    &[]
                };
                let mut production = false;
                for root in roots {
                    let op = schema::string(&root["operation"])?;
                    let root_path = schema::string(&root["path"])?;
                    let action = self.methods.get(op).and_then(|methods| {
                        let method = super::unique_action(methods)?;
                        if super::proof_role(&method.tool, &method.owner, owner, dedicated)? {
                            production = true;
                            bound.insert(op);
                        }
                        Some(method)
                    });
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
            if bound.is_empty() {
                errors.push(format!("{id}: register a production Verus root"));
            }
            for op in operations.difference(&bound) {
                errors.push(format!("{id}: bind {op} to a production source in FILEMAP"));
            }
            Ok(errors)
        }
    }

    // verus-boundary 804531a332b441c9d36a15ba12d119ea42c34bce3346b4900936321a2ccac58d Project FILEMAP and project fields into production_unit, unit_scope, consumes_source, dedicated_test and coverage_scope.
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
        let mut sources = Vec::new();
        for file in schema::array(&filemap["files"])? {
            let path = schema::string(&file["path"])?;
            if file["surface"] == "product" && is_rust_path(path) {
                sources.push(file);
            }
        }
        let mut errors = Vec::new();
        let mut covered = BTreeSet::new();
        let mut found = 0;
        for (collection, prefix, pair) in [
            ("projects", "project", "test_project"),
            ("scripts", "script", "test_script"),
        ] {
            for unit in schema::array(&projects[collection])? {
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
                let rust_unit = unit["language"] == "rust"
                    || registry
                        .methods
                        .values()
                        .flatten()
                        .any(|method| method.owner == owner && method.tool == "verus");
                let mut files = Vec::new();
                for &file in &sources {
                    let edges = schema::array(&file["edges"])?;
                    let runtime = edges
                        .iter()
                        .any(|e| e["kind"] == "runtime-input" && e["to"] == owner);
                    let owned = file["owner"] == id || unit["path"] == file["path"];
                    if consumes_source(runtime, rust_unit, owned) {
                        covered.insert(schema::string(&file["path"])?);
                        files.push(file);
                    }
                }
                if !rust_unit && files.is_empty() {
                    continue;
                }
                found += 1;
                if let Some(test) = unit[pair].as_str() {
                    let mut matches = schema::array(&projects[collection])?
                        .iter()
                        .filter(|row| row["id"] == test);
                    let dedicated = matches
                        .next()
                        .filter(|row| {
                            super::dedicated_test(
                                id,
                                test,
                                matches.next().is_none(),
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
            for file in sources {
                let path = schema::string(&file["path"])?;
                if !covered.contains(path) {
                    errors.push(format!(
                        "{path}: register the production owner or runtime-input edge to its unit"
                    ));
                }
            }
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
