//! Completeness declarations and retained endpoint bytes; a digest is not a closure proof.
use super::schema;
#[cfg(not(verus_keep_ghost))]
use crate::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::schema::relative_path;
#[cfg(not(verus_keep_ghost))]
use crate::wire::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::wire::{self, Request};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
// verus-boundary bf34c2448ab63df7e9c4178047b4ff773f1e8c1aeb6a4ba20626bcf37be60842 Read the raw JSON version for select_snapshot_schema without a registry selection.
pub fn snapshot_schema(config: &Value) -> &'static str {
    select_snapshot_schema(config["schema_version"].as_u64(), false)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 70272d50cd8bfdf438d1414453d0b992ad39f38e37518089770f9037c9a785cf Pass the registered JSON version and selector presence to select_snapshot_schema.
pub fn snapshot_schema_for(r: &Registrations) -> &'static str {
    select_snapshot_schema(
        r.config()["schema_version"].as_u64(),
        r.selection().is_some(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 407171e69d1d097150c61e51bb499398dd3f52da3b97c6bebee356080a8ed5af Supply path and open-handle metadata, byte count and SHA-256 stream to read_regular.
pub(crate) fn file_identity(path: &Path) -> Result<(String, u64), String> {
    use sha2::{Digest, Sha256};
    let io_error = |e: std::io::Error| format!("{}: {e}", path.display());
    read_regular(
        path.metadata().map_err(io_error)?.is_file(),
        || {
            let input = std::fs::File::open(path).map_err(io_error)?;
            let regular = input.metadata().map_err(io_error)?.is_file();
            Ok((input, regular))
        },
        |mut input| {
            let mut hash = digest_io::IoWrapper(Sha256::new());
            let size = std::io::copy(&mut input, &mut hash).map_err(io_error)?;
            Ok((hex::encode(hash.0.finalize()), size))
        },
        || format!("not a regular input file: {}", path.display()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4d2a3d48f5e7e141ae749ecbf6272b23ba243d22fdd759db5a8707550c2cdf26 Push native path components in order after relative_path and pass each prefix to input_link.
pub(crate) fn checked_path(root: &Path, path: &str) -> Result<std::path::PathBuf, String> {
    relative_path(path)?;
    let mut prefix = root.to_path_buf();
    for part in Path::new(path).components() {
        prefix.push(part);
        input_link(&prefix, None)?;
    }
    Ok(prefix)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9d4ae97c86369b1b952eb1195e8fb1dd6d2db52dba59d84d801ef273e4af2b10 Map symlink_metadata and NotFound into link_state and render the declared or physical path.
fn input_link(path: &Path, installed: Option<&str>) -> Result<bool, String> {
    let node = std::fs::symlink_metadata(path)
        .map(|m| m.is_symlink())
        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e));
    link_state(
        node,
        installed.is_some(),
        |e| match installed {
            Some(location) => format!("E_INPUT_PATH: {location}: {e}"),
            None => format!("E_INPUT_PATH: {}: {e}", path.display()),
        },
        || format!("E_INPUT_PATH: symlink input: {}", path.display()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f54f2d769b46e7b50a01bbde78f6ea80565841840725fe2603720cd785495c0b Iterate OS path components, supplying lexical and node observations to input_component and read_present.
pub fn observe_file(path: &Path) -> Result<Option<(String, u64)>, String> {
    use std::path::Component;
    let mut prefix = std::path::PathBuf::new();
    for part in path.components() {
        input_component(
            matches!(part, Component::CurDir),
            matches!(part, Component::ParentDir),
            || {
                prefix.push(part);
                input_link(&prefix, None)
            },
            || format!("E_INPUT_PATH: non-normal input path: {}", path.display()),
        )?;
    }
    read_present(input_link(path, None)?, || file_identity(path))
}

/// An installed program can be kept outside the checkout while its declared input
/// remains relative. Only a registered tool's final file may be a link.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8f947d9fedabbe02318868a997d59a444361904854540685415b9519ed828fbf Decode JSON and canonicalize native paths for installed_source, input_link, location checks and check_legacy_pin.
fn installed_input(
    root: &Path,
    config: &Value,
    input: &Value,
) -> Result<Option<(std::path::PathBuf, (String, u64))>, String> {
    let location = input["location"].as_str().ok_or("input location missing")?;
    let path = Path::new(location);
    let current = config["schema_version"] == 5;
    let mismatch = |error: &str| format!("{error}: {location}");
    installed_source(
        input.get("relative_to_tool"),
        input["presence"] == "present",
        path.parent() == Some(Path::new(".chrono-harness/bin")),
        config["tools"]
            .as_array()
            .is_some_and(|tools| tools.iter().any(|tool| tool["program"] == location)),
        |tool| {
            let program = schema::installed_member_program(config, schema::string(tool)?)?;
            let bin = checked_path(root, ".chrono-harness/bin")?;
            let name = Path::new(program)
                .file_name()
                .ok_or("missing installed tool name")?;
            let executable = std::fs::canonicalize(bin.join(name))
                .map_err(|error| format!("E_INPUT_PATH: {program}: {error}"))?;
            require_regular(executable.is_file(), || {
                format!("E_INPUT_PATH: installed tool must be a file: {program}")
            })?;
            let checkout = std::fs::canonicalize(root).map_err(|error| error.to_string())?;
            admit_installed_input_location(executable.starts_with(checkout))
                .map_err(|error| format!("{error}: {program}"))?;
            let installation = executable
                .parent()
                .ok_or("missing tool installation directory")?;
            let member = checked_path(installation, location)?;
            let identity = observe_file(&member)?
                .ok_or_else(|| format!("missing installed tool member: {location}"))?;
            check_legacy_pin(
                current,
                &identity.0,
                || schema::string(&input["sha256"]),
                mismatch,
            )?;
            Ok((member, identity))
        },
        || {
            relative_path(location)?;
            let directory = checked_path(root, ".chrono-harness/bin")?;
            let link = directory.join(path.file_name().ok_or("missing installed input name")?);
            read_present(input_link(&link, Some(location))?, || {
                let target = std::fs::canonicalize(&link)
                    .map_err(|error| format!("E_INPUT_PATH: {location}: {error}"))?;
                let checkout = std::fs::canonicalize(root).map_err(|error| error.to_string())?;
                admit_installed_input_location(target.starts_with(checkout))
                    .map_err(|error| format!("{error}: {location}"))?;
                let identity = observe_file(&target)?
                    .ok_or_else(|| format!("missing installed tool input: {location}"))?;
                check_legacy_pin(
                    current,
                    &identity.0,
                    || {
                        installed_input_pin(input["sha256"].as_str(), true, true, true)
                            .ok_or_else(|| "legacy installed tool digest missing".to_string())
                    },
                    mismatch,
                )?;
                Ok((target, identity))
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy)]
enum SysrootOrigin<'a> {
    Compiler(&'a BTreeMap<String, String>),
    Release(&'a Path),
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
struct Sysroots<'a>(BTreeMap<(&'a str, &'a str, &'a str), PathBuf>);

#[cfg(not(verus_keep_ghost))]
impl<'a> Sysroots<'a> {
    fn member(
        &mut self,
        root: &Path,
        registry: &'a Registrations,
        input: &'a Value,
        origin: SysrootOrigin<'_>,
    ) -> Result<(PathBuf, (String, u64)), String> {
        let location = schema::string(&input["location"])?;
        let selector = &input["relative_to_sysroot"];
        let tool = schema::string(&selector["tool"])?;
        let toolchain = selector["toolchain"].as_str().unwrap_or_default();
        let target = schema::string(&selector["target"])?;
        let result = (|| {
            let sysroot = match self.0.entry((tool, toolchain, target)) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => entry.insert(
                    compiler_sysroot(root, registry, tool, toolchain, target, origin)?,
                ),
            };
            let member = checked_path(sysroot, location)?;
            let identity = observe_file(&member)?
                .ok_or_else(|| format!("missing sysroot member: {}", member.display()))?;
            if registry.config()["schema_version"] != 5
                && (input["sha256"].as_str() != Some(&identity.0)
                    || input["length"].as_u64() != Some(identity.1))
            {
                return Err(format!(
                    "sysroot member digest or length differs: {}",
                    member.display()
                ));
            }
            Ok((member, identity))
        })();
        result.map_err(|error: String| format!("E_INPUT_SYSROOT: {location}: {error}"))
    }
}

#[cfg(not(verus_keep_ghost))]
fn compiler_sysroot(
    root: &Path,
    registry: &Registrations,
    tool: &str,
    toolchain: &str,
    target: &str,
    origin: SysrootOrigin<'_>,
) -> Result<PathBuf, String> {
    let (platform, native_target) = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => ("macos-aarch64", "aarch64-apple-darwin"),
        ("linux", "x86_64") => ("linux-x86_64", "x86_64-unknown-linux-gnu"),
        _ => return Err("unsupported native Rust platform".into()),
    };
    if target != native_target
        || registry
            .selection()
            .and_then(|s| s.get("platform"))
            .is_some_and(|p| p != platform)
    {
        return Err(format!(
            "target {target} differs from native platform {platform} ({native_target})"
        ));
    }
    let current = registry.config()["schema_version"] == 5;
    if !current
        && !toolchain
            .strip_suffix(target)
            .is_some_and(|prefix| prefix.ends_with('-'))
    {
        return Err(format!(
            "toolchain {toolchain} does not identify target {target}"
        ));
    }
    let cfg = registry.config();
    let declaration = cfg["tools"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["id"] == tool)
        .ok_or("missing registered compiler")?;
    let expected_version = declaration["expected_version"].as_str();
    let program = schema::installed_member_program(cfg, tool)?;
    let native = program == ".chrono-harness/bin/rustc";
    let compiler = if native { "rustc" } else { "Verus" };
    if !current && declaration["version_argv"] != json!(["--version"]) {
        return Err(format!("{compiler} requires a registered --version probe"));
    }
    let check_toolchain = |version: &str, source: &str| -> Result<(), String> {
        if native {
            let release = toolchain.strip_suffix(&format!("-{target}")).unwrap_or("");
            let mut fields = version.split_ascii_whitespace();
            if fields.next() != Some("rustc") || fields.next() != Some(release) {
                return Err(format!("{source} rustc version differs from {toolchain}"));
            }
        } else {
            let platform_line = format!("  Platform: {}", platform.replace('-', "_"));
            let toolchain_line = format!("  Toolchain: {toolchain}");
            if !version.lines().any(|line| line == platform_line)
                || !version.lines().any(|line| {
                    line.strip_suffix(" (overridden by environment variable RUSTUP_TOOLCHAIN)")
                        .unwrap_or(line)
                        == toolchain_line
                })
            {
                return Err(format!(
                    "{source} Verus platform or toolchain differs: {platform}, {toolchain}"
                ));
            }
        }
        Ok(())
    };
    if let Some(expected) = expected_version {
        check_toolchain(expected, "registered")?;
    }
    let pinned = |name: &str| {
        cfg["environment"]["inputs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["relative_to_tool"] == tool && row["location"] == name)
            .ok_or_else(|| format!("missing pinned {compiler} tool member: {name}"))
    };
    let executable = if native { "rustc" } else { "verus" };
    let (launcher, (digest, _)) = installed_input(root, cfg, pinned(executable)?)?
        .ok_or_else(|| format!("missing installed {compiler} launcher"))?;
    let check_backend = || -> Result<Option<String>, String> {
        if native {
            return Ok(None);
        }
        let backend = launcher.with_file_name("rust_verify");
        let member = pinned("rust_verify")?;
        let (actual, _) = observe_file(&backend)?
            .ok_or_else(|| format!("missing Verus backend: {}", backend.display()))?;
        if !current {
            admit_installed_input_digest(schema::string(&member["sha256"])?, &actual)
                .map_err(|error| format!("{error}: {}", backend.display()))?;
        }
        Ok(Some(actual))
    };
    let backend_before = check_backend()?;
    let environment = match origin {
        SysrootOrigin::Compiler(environment) => environment,
        SysrootOrigin::Release(directory) => {
            if current {
                return Ok(directory.to_owned());
            }
            return checked_path(directory, toolchain);
        }
    };
    let rustup_home = environment
        .get("RUSTUP_HOME")
        .map(PathBuf::from)
        .or_else(|| {
            environment
                .get("HOME")
                .map(|home| Path::new(home).join(".rustup"))
        })
        .ok_or("Rust sysroot requires the declared RUSTUP_HOME or HOME")?;
    if !rustup_home.is_absolute() || !environment.contains_key("PATH") {
        return Err("Rust sysroot requires an absolute Rustup home and declared PATH".into());
    }
    let home_relative = rustup_home
        .to_str()
        .and_then(|home| home.strip_prefix('/'))
        .ok_or("Rustup home must be UTF-8 and absolute")?;
    let toolchains = checked_path(Path::new("/"), &format!("{home_relative}/toolchains"))?;
    let (timeout, limit) = schema::protocol_limits(&cfg["protocol"])?;
    let probe = |args: &[&str]| -> Result<String, String> {
        let args = args
            .iter()
            .map(|arg| (*arg).into())
            .collect::<Vec<String>>();
        let record: crate::transition::Process = crate::runner_session::record(
            root,
            launcher.to_str().ok_or("compiler path is not UTF-8")?,
            &args,
            environment,
            timeout.min(30),
            limit.min(16384) as usize,
            &digest,
            &[],
        )?;
        if record.exit_code != 0 || record.failure.is_some() {
            return Err(format!(
                "{compiler} {args:?} exited {} ({:?}): {}",
                record.exit_code, record.failure, record.stderr
            ));
        }
        String::from_utf8(record.stdout_bytes).map_err(|e| e.to_string())
    };
    if !current {
        let version = probe(&["--version"])?;
        if let Some(expected) = expected_version {
            if version.trim_end() != expected {
                return Err(format!(
                    "{compiler} version differs: {}",
                    version.trim_end()
                ));
            }
        } else {
            check_toolchain(version.trim_end(), "observed")?;
        }
    }
    let observation = probe(&["--print", "sysroot", "--print", "target-libdir"])?;
    let lines: Vec<_> = observation.lines().collect();
    let selected = if current {
        let path = Path::new(lines.first().ok_or("missing sysroot")?);
        if path.parent() != Some(toolchains.as_path()) {
            return Err("sysroot outside toolchains directory".into());
        }
        path.file_name()
            .and_then(|s| s.to_str())
            .ok_or("invalid sysroot member")?
    } else {
        toolchain
    };
    let sysroot = checked_path(&toolchains, selected)?;
    if native && launcher != checked_path(&sysroot, "bin/rustc")? {
        return Err(format!(
            "rustc launcher differs from the selected toolchain {selected}"
        ));
    }
    let target_libdir = checked_path(&sysroot, &format!("lib/rustlib/{target}/lib"))?;
    let matches = |sys: &str, lib: &str| {
        Path::new(sys).as_os_str() == sysroot.as_os_str()
            && Path::new(lib).as_os_str() == target_libdir.as_os_str()
    };
    // The published Verus driver prints this pair once per compiler phase.
    if !match lines.as_slice() {
        [sys, lib] => matches(sys, lib),
        [sys, lib, sys_again, lib_again] if !native => {
            matches(sys, lib) && matches(sys_again, lib_again)
        }
        _ => false,
    } {
        return Err(format!(
            "{compiler} reported a different sysroot or target-libdir: {observation:?}"
        ));
    }
    if check_backend()? != backend_before {
        return Err("Verus backend changed during observation".into());
    }
    Ok(sysroot)
}

/// Report the registration policy needed to collect inputs at a fixed endpoint.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 462905cc384328cef168aeeab97b80cb3c7ed4cb738539ff8a1a4791ff7313b3 Decode the query and supply runner and execution-unit responses to credential_keys and inspect_units.
pub fn input_profile(input: impl std::io::Read) -> Result<Value, String> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        #[serde(deserialize_with = "crate::wire::strict_value")]
        config: Value,
        inspect_execution_units: bool,
    }
    let query: Query = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let credentials = credential_keys(
        query.config["schema_version"].as_u64(),
        || {
            wire::evidence::<std::collections::BTreeSet<String>>(
                json!({"operation":"credential-environment","config":query.config}),
            )
        },
        Default::default,
    )?;
    let units = inspect_units(query.inspect_execution_units, || {
        Ok(crate::collection::execution_units(&query.config)?.is_some())
    })?;
    Ok(serde_json::json!({"credential_environment":credentials,"has_execution_units":units}))
}

/// Project the registration-owned part of a capture from the caller's fixed documents.
#[cfg(not(verus_keep_ghost))]
pub fn capture_plan(input: impl std::io::Read) -> Result<Value, String> {
    let root = std::env::current_dir().map_err(|error| error.to_string())?;
    capture_plan_at(input, &root)
}

#[cfg(not(verus_keep_ghost))]
pub fn capture_plan_at(input: impl std::io::Read, root: &Path) -> Result<Value, String> {
    resolve_capture(
        serde_json::from_reader(input).map_err(|e| e.to_string())?,
        root,
        None,
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CaptureQuery {
    #[serde(default)]
    baseline: bool,
    endpoint: Option<CaptureEndpoint>,
    config: String,
    #[serde(deserialize_with = "crate::wire::strict_value")]
    documents: BTreeMap<String, Value>,
    unit: Option<String>,
    required: Option<std::collections::BTreeSet<String>>,
    #[serde(default, deserialize_with = "crate::wire::strict_value")]
    inherited_environment: Value,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CaptureEndpoint {
    base: String,
    candidate: String,
    commit: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cffe959ac44a29135b667270962a65c001c0d7094423421f13c23469afd5366d Read installed program paths and JSON tool membership for omit_baseline_installation and remove the resulting input IDs.
fn baseline_files(r: &Registrations, required: &mut std::collections::BTreeSet<String>) {
    let cfg = r.config();
    for input in cfg["environment"]["inputs"].as_array().unwrap() {
        let location = input["location"].as_str().unwrap();
        if omit_baseline_installation(
            input["presence"] == "present",
            Path::new(location).parent() == Some(Path::new(".chrono-harness/bin")),
            cfg["tools"]
                .as_array()
                .is_some_and(|tools| tools.iter().any(|tool| tool["program"] == location)),
            input.get("relative_to_tool").is_some(),
        ) {
            required.remove(input["id"].as_str().unwrap());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d439b956505839366ae3457564c94fe26ac28352c1823a46789023d65dae5540 Decode the release capture and supply directory metadata and canonicalization to release_directory.
pub fn baseline_capture_plan_at(input: impl std::io::Read, root: &Path) -> Result<Value, String> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct ReleaseCapture {
        capture: CaptureQuery,
        release_toolchains: PathBuf,
    }
    let request: ReleaseCapture = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let directory = request.release_toolchains;
    release_directory(
        directory.is_absolute(),
        || directory.is_dir(),
        || Ok(std::fs::canonicalize(&directory).map_err(|e| e.to_string())? == directory),
    )?;
    resolve_capture(request.capture, root, Some(&directory))
}

#[cfg(not(verus_keep_ghost))]
fn resolve_capture(
    query: CaptureQuery,
    root: &Path,
    release_toolchains: Option<&Path>,
) -> Result<Value, String> {
    let endpoint = Registrations::load(&query.documents, &query.config)?;
    let scope = query.unit.map(|unit| crate::wire::Scope::Unit { unit });
    let mut required = match query.required {
        Some(requested) => {
            if scope.is_some() {
                return Err("E_CAPTURE_PLAN: unit and required are mutually exclusive".into());
            }
            let declared = required_files(&endpoint, None)?;
            if let Some(unknown) = requested.difference(&declared).next() {
                return Err(format!("E_CAPTURE_PLAN: unknown endpoint input {unknown}"));
            }
            requested
        }
        None => required_files(&endpoint, scope.as_ref())?,
    };
    let ids = query.endpoint.as_ref().map(|id| {
        (
            id.base.as_str(),
            id.candidate.as_str(),
            id.commit.as_str(),
            facts::valid_oid(&id.base, false) && facts::valid_oid(&id.candidate, false),
        )
    });
    if crate::verified_readiness::capture_projection(query.baseline, ids)? {
        baseline_files(&endpoint, &mut required);
    }
    let mut installed_paths = BTreeMap::new();
    let mut sysroots = Sysroots::default();
    let mut sdk = crate::sdk_alias::SdkLookup::default();
    let mut sdk_aliases = BTreeMap::new();
    let mut system_aliases = BTreeMap::new();
    let mut effective = None;
    for declaration in endpoint.config()["environment"]["inputs"]
        .as_array()
        .ok_or("missing inputs")?
    {
        let id = declaration["id"].as_str().ok_or("missing input ID")?;
        if required.contains(id) {
            let sysroot = declaration.get("relative_to_sysroot").is_some();
            let sdk_alias = declaration.get("sdk_alias").is_some();
            let xcrun_tool = declaration.get("xcrun_tool").is_some();
            if ((sysroot && release_toolchains.is_none()) || sdk_alias || xcrun_tool)
                && effective.is_none()
            {
                if !query.inherited_environment.is_object() {
                    let code = if sysroot {
                        "E_INPUT_SYSROOT"
                    } else {
                        "E_INPUT_SDK"
                    };
                    return Err(format!(
                        "{code}: {}: capture requires inherited_environment",
                        declaration["location"]
                    ));
                }
                effective = Some(environment(
                    endpoint.config(),
                    &query.inherited_environment,
                )?);
            }
            if sysroot {
                let origin = match release_toolchains {
                    Some(directory) => SysrootOrigin::Release(directory),
                    None => SysrootOrigin::Compiler(effective.as_ref().unwrap()),
                };
                let (path, _) = sysroots.member(root, &endpoint, declaration, origin)?;
                installed_paths.insert(id, path);
            } else if xcrun_tool {
                let (path, _) = crate::sdk_alias::selected_tool(
                    root,
                    endpoint.config(),
                    declaration,
                    effective.as_ref().unwrap(),
                )?;
                installed_paths.insert(id, path);
            } else if let Some(alias) = declaration.get("system_alias") {
                let (digest, length) = crate::system_alias::observe(declaration)?;
                system_aliases.insert(id, json!({"alias":alias,"sha256":digest,"length":length}));
            } else if sdk_alias {
                let (alias, (digest, length)) = sdk.observe(
                    root,
                    endpoint.config(),
                    declaration,
                    effective.as_ref().unwrap(),
                )?;
                sdk_aliases.insert(id, json!({"alias":alias,"sha256":digest,"length":length}));
            } else if let Some((path, _)) = installed_input(root, endpoint.config(), declaration)? {
                installed_paths.insert(id, path);
            }
        }
    }
    let mut plan = serde_json::json!({
        "effective_config": endpoint.effective_config_path(),
        "selection": endpoint.selection(),
        "schema": snapshot_schema_for(&endpoint),
        "required": required,
    });
    if !installed_paths.is_empty() {
        plan["installed_paths"] =
            serde_json::to_value(installed_paths).map_err(|error| error.to_string())?;
    }
    if !system_aliases.is_empty() {
        plan["system_aliases"] = json!(system_aliases);
    }
    if !sdk_aliases.is_empty() {
        plan["sdk_aliases"] = json!(sdk_aliases);
    }
    Ok(plan)
}

#[path = "verified_snapshot_header.rs"]
mod header;
#[cfg(verus_keep_ghost)]
pub use header::snapshot_format_version;
pub use header::{
    Retained, SNAPSHOT_SCHEMA, SNAPSHOT_SCHEMA_V2, SNAPSHOT_SCHEMA_V3,
    admit_endpoint_snapshot_version, admit_snapshot_header, admit_snapshot_retained,
    admit_snapshot_selector_binding, select_snapshot_schema, snapshot_uses_selector,
};

#[path = "verified_snapshot_records.rs"]
mod records;
pub use records::*;

#[cfg(not(verus_keep_ghost))]
pub fn retained_shape(value: &Value) -> Result<Retained<'_>, String> {
    // The extension belongs only to a blob. Keep the core representation parser
    // responsible for all other fields and for rejecting it on absent/inline records.
    let blob = value.get("blob").is_some()
        && value.get("absent").is_none()
        && value.get("bytes").is_none();
    let observed = RetainedObservation {
        object: value.is_object(),
        keys: value
            .as_object()
            .into_iter()
            .flat_map(|map| map.keys().map(String::as_str))
            .filter(|key| !(blob && matches!(*key, "sdk_alias" | "system_alias")))
            .collect(),
        absent: value.get("absent").map(Value::as_bool),
        bytes: value.get("bytes"),
        blob: value.get("blob").map(Value::as_str),
        digest: value["sha256"].as_str(),
        length: value["length"].as_u64(),
    };
    let (_, parsed) = parse_retained((), observed, |(), bytes: &Value| {
        (
            (),
            serde_json::from_value::<Vec<u8>>(bytes.clone()).map_err(|_| ()),
        )
    });
    parsed.map_err(|error| error.parts().concat())
}

/// Snapshot format shared by the producer and consumer; endpoint policy is separate.
#[cfg(not(verus_keep_ghost))]
pub fn snapshot_shape(value: &Value) -> Result<(), String> {
    crate::schema::object(
        value,
        &[
            "schema",
            "commit",
            "config_path",
            "config_digest",
            "environment",
            "files",
        ],
        &["effective_config_path", "selection"],
    )
    .map_err(|e| format!("E_INPUT_SNAPSHOT: {e}"))?;
    admit_snapshot_header(
        value["schema"].as_str(),
        value.get("effective_config_path").is_some(),
        value.get("selection").is_some(),
    )
    .map_err(str::to_string)?;
    if snapshot_uses_selector(value["schema"].as_str()) {
        let effective = value["effective_config_path"]
            .as_str()
            .ok_or("E_INPUT_SNAPSHOT: missing effective config path")?;
        relative_path(effective)?;
        let selection = crate::schema::object(
            &value["selection"],
            &["schema", "path", "platform", "config_path"],
            &["registry_path"],
        )
        .map_err(|e| format!("E_INPUT_SNAPSHOT: invalid selector binding: {e}"))?;
        admit_snapshot_selector_binding(
            selection["schema"].as_str(),
            selection["platform"]
                .as_str()
                .map(|text| (text, text.trim())),
            selection["path"] == value["config_path"],
            selection["config_path"] == value["effective_config_path"],
            selection["path"] == selection["config_path"],
        )
        .map_err(str::to_string)?;
        for key in ["path", "config_path"] {
            let path = selection[key]
                .as_str()
                .ok_or("E_INPUT_SNAPSHOT: selector path must be a string")?;
            relative_path(path)?;
        }
        if let Some(path) = selection.get("registry_path") {
            relative_path(
                path.as_str()
                    .ok_or("E_INPUT_SNAPSHOT: selector registry path must be a string")?,
            )?;
        }
    }
    facts::full_oid(
        value["commit"]
            .as_str()
            .ok_or("E_INPUT_SNAPSHOT: invalid commit")?,
    )?;
    relative_path(
        value["config_path"]
            .as_str()
            .ok_or("E_INPUT_SNAPSHOT: invalid config path")?,
    )?;
    if !value["config_digest"].as_str().is_some_and(wire::is_digest) {
        return Err("E_INPUT_SNAPSHOT: invalid config digest".into());
    }
    let environment = value["environment"]
        .as_object()
        .ok_or("E_INPUT_SNAPSHOT: invalid environment")?;
    if environment
        .iter()
        .any(|(name, v)| name.is_empty() || !(v.is_null() || v.is_string()))
    {
        return Err("E_INPUT_SNAPSHOT: environment values must be strings or null".into());
    }
    for (id, file) in value["files"]
        .as_object()
        .ok_or("E_INPUT_SNAPSHOT: invalid files")?
    {
        if id.is_empty() {
            return Err("E_INPUT_SNAPSHOT: empty file ID".into());
        }
        admit_snapshot_retained(value["schema"].as_str(), &retained_shape(file)?)
            .map_err(str::to_string)?;
        if let Some(alias) = file.get("system_alias") {
            if !snapshot_uses_selector(value["schema"].as_str()) || file.get("sdk_alias").is_some()
            {
                return Err(
                    "E_INPUT_SNAPSHOT: system alias evidence requires a single v3 origin".into(),
                );
            }
            crate::system_alias::SystemAlias::parse(alias, value["selection"]["platform"].as_str())
                .map_err(|e| format!("E_INPUT_SNAPSHOT: retained input {id}: {e}"))?;
        }
        if let Some(alias) = file.get("sdk_alias") {
            if !snapshot_uses_selector(value["schema"].as_str()) {
                return Err("E_INPUT_SNAPSHOT: SDK alias evidence requires v3".into());
            }
            crate::sdk_alias::SdkAlias::observation(alias)
                .and_then(|alias| alias.bind_platform(value["selection"]["platform"].as_str()))
                .map_err(|e| format!("E_INPUT_SNAPSHOT: retained input {id}: {e}"))?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
struct RetainedInputs<'a> {
    root: &'a Path,
    session: Option<crate::runner_session::Stream>,
}

#[cfg(not(verus_keep_ghost))]
impl RetainedInputs<'_> {
    fn session(&mut self) -> Result<&mut crate::runner_session::Stream, String> {
        if self.session.is_none() {
            self.session = Some(crate::runner_session::Stream::start(
                "retained-artifacts-v1",
                Some(self.root),
            )?);
        }
        Ok(self.session.as_mut().unwrap())
    }

    fn file(&mut self, path: &str) -> Result<(String, u64), String> {
        let session = self.session()?;
        session.exchange::<()>(&json!({"operation":"retain-read","path":path}))?;
        let file: std::path::PathBuf =
            session.exchange(&json!({"operation":"checked-path","path":path}))?;
        file_identity(&file)
    }

    fn identity(
        &mut self,
        value: &Value,
        originals: Option<(&Value, Option<&crate::collection::ArtifactTransport>)>,
    ) -> Result<Option<(String, u64)>, String> {
        match retained_shape(value)? {
            Retained::Absent => Ok(None),
            Retained::Bytes(bytes) => Ok(Some((sha256(&bytes), bytes.len() as u64))),
            Retained::Blob {
                path,
                digest,
                length,
            } => {
                let observed = if let Some((artifacts, transport)) = originals {
                    #[derive(serde::Deserialize)]
                    struct Identity {
                        sha256: String,
                        length: u64,
                    }
                    let entry = artifacts
                        .get(path)
                        .ok_or_else(|| format!("missing original artifact {path}"))?;
                    let identity: Identity = self.session()?.exchange(&json!({
                        "operation":"artifact-identity", "path":path, "artifacts":{(path):entry}, "transport":transport,
                    }))?;
                    (identity.sha256, identity.length)
                } else {
                    self.file(path).map_err(|e| format!("E_INPUT_BLOB: {e}"))?
                };
                if observed.0 != digest || observed.1 != length {
                    return Err(if originals.is_some() {
                        "E_INPUT_BLOB: original input differs"
                    } else {
                        "E_INPUT_BLOB: retained content identity mismatch"
                    }
                    .into());
                }
                Ok(Some(observed))
            }
        }
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 520df34161c0791ce691cb79b7881e7a2fed4437b96046bb70b3b734d1a05da4 Iterate the registered JSON keys in order, use credential_keys, environment_key and retained_variable and overlay the declared strings.
pub fn environment(config: &Value, snapshot: &Value) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    let credentials = credential_keys(
        config["schema_version"].as_u64(),
        || {
            wire::evidence::<std::collections::BTreeSet<String>>(
                json!({"operation":"credential-environment","config":config}),
            )
        },
        Default::default,
    )?;
    if let Some(values) = snapshot.as_object() {
        for key in values.keys() {
            if !environment_key(
                config["environment"]["inherit"]
                    .as_array()
                    .ok_or("inherit missing")?
                    .contains(&json!(key)),
                config["environment"]["values"].get(key).is_some(),
            ) {
                return Err(format!("unregistered retained environment variable {key}"));
            }
        }
    }
    for key in config["environment"]["inherit"]
        .as_array()
        .ok_or("inherit missing")?
    {
        let key = key.as_str().ok_or("inherit key")?;
        let observed = match snapshot.get(key) {
            None => Inherited::Missing,
            Some(Value::Null) => Inherited::Null,
            Some(Value::String(value)) => Inherited::Text(value),
            Some(_) => Inherited::Invalid,
        };
        if let Some(value) = retained_variable(credentials.contains(key), observed, || {
            format!("missing retained environment variable {key}")
        })? {
            out.insert(key.into(), value.to_owned());
        }
    }
    for (key, value) in config["environment"]["values"]
        .as_object()
        .ok_or("environment values")?
    {
        out.insert(
            key.clone(),
            value.as_str().ok_or("environment value")?.into(),
        );
    }
    Ok(out)
}
/// Validate the running entry against its declared inherited values. An original
/// unit report also binds its entry to its captured candidate environment.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 01095c8fd2abca9de1737f5df1f0e33391d463a9ce4c5872312145d17e3e94ca Compare the reconstructed map to the entry JSON and retained map for entry_environment.
pub fn validate_candidate_environment(
    config: &Value,
    retained: &BTreeMap<String, String>,
    entry: &Value,
    collection: bool,
) -> Result<(), String> {
    let effective = environment(config, &entry["inherited"])?;
    Ok(entry_environment(
        serde_json::to_value(&effective).unwrap() == entry["effective"],
        collection,
        &effective == retained,
    )?)
}
/// Required declared files for one unit, including explicit operation owners,
/// their FILEMAP prerequisites, shared operations and governance consumers.
/// Collection starts with governance inputs; routes supplies its DELTA obligations
/// after FILEMAP impact. No IO discovery or report-derived selection.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e2906c68b8853184bcddbd0e9366cd944cebdf1949d2fbd877d4328ab2594c83 Supply native scope and assignment responses to scoped_plans and required_plan_files.
pub fn required_files(
    r: &Registrations,
    scope: Option<&crate::wire::Scope>,
) -> Result<std::collections::BTreeSet<String>, String> {
    let unit = match scope {
        Some(crate::wire::Scope::Unit { unit }) => Some(unit.as_str()),
        _ => None,
    };
    let selected = scoped_plans(
        unit,
        matches!(scope, Some(crate::wire::Scope::Collect { .. })),
        |id| assigned_plans(r, id),
        Default::default,
    )?;
    required_plan_files(r, selected.as_ref())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 355cc3148575f926708f55796d46ed1aa692e8c11507b9d8fbaa6f83a53b4004 Supply the declared execution plan keys and unit binding to the unit-tests evidence protocol.
fn assigned_plans(
    r: &Registrations,
    unit: &str,
) -> Result<std::collections::BTreeSet<String>, String> {
    let plans = crate::execution::plans(r.filemap())?;
    crate::wire::evidence(json!({
        "operation":"unit-tests", "unit":unit, "units":r.config()["execution_units"]["units"],
        "selected":plans.keys().collect::<Vec<_>>(),
    }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6fd8c28c8152115f20fb1897d74350203c55a8d935a198dc399caead01b60dea Iterate registered nodes and edges for plan_selection, sole_method, declared_edge and the verified input_closure.
pub fn required_plan_files(
    r: &Registrations,
    selected: Option<&std::collections::BTreeSet<String>>,
) -> Result<std::collections::BTreeSet<String>, String> {
    use crate::NodeKind;
    use std::collections::BTreeSet;
    let mut all = BTreeSet::new();
    for input in r.config()["environment"]["inputs"]
        .as_array()
        .ok_or("inputs missing")?
    {
        all.insert(input["id"].as_str().ok_or("input id missing")?.to_owned());
    }
    plan_selection(selected, all, |selected, all| {
        if let Some(finding) = crate::input_closure_findings(r).first() {
            return Err(format!("{}: {}", finding.code, finding.message));
        }
        let plans = crate::execution::plans(r.filemap())?;
        let methods = crate::execution::methods(r.projects())?;
        let nodes = r.node_data();
        let mut needed = vstd::hash_set::StringHashSet::new();
        for test in selected {
            needed.insert(test.clone());
            let definition = nodes
                .get(test)
                .and_then(|n| n.unique())
                .ok_or_else(|| format!("E_REFERENCE: missing/ambiguous input consumer {test}"))?;
            needed.insert(definition.identity.clone());
            for operation in &plans[test].operations {
                let method =
                    sole_method(methods.get(operation).map(Vec::as_slice)).ok_or_else(|| {
                        format!("E_REFERENCE: missing/ambiguous operation {operation}")
                    })?;
                needed.insert(method.owner.clone());
                needed.insert(format!("tool:{}", method.tool));
            }
        }
        for (id, node) in &nodes {
            if node.kind == NodeKind::Judge {
                needed.insert(id.clone());
            }
        }
        if let Some(id) = r.config()["facts_git"]["input"].as_str() {
            needed.insert(format!("input:{id}"));
        }
        // The whitelist carries dependencies only in their declared direction.
        // Reverse it to obtain the prerequisites of the chosen consumers.
        let mut edges = Vec::new();
        let mut declared = |source: &str, edge: &Value| -> Result<(), String> {
            let consumer = edge["to"].as_str().unwrap();
            if declared_edge(
                source,
                consumer,
                nodes.contains_key(source),
                nodes.contains_key(consumer),
                edge["kind"]
                    .as_str()
                    .is_some_and(crate::verified_input_coverage::carries_input),
            )
            .map_err(|node| format!("E_REFERENCE: unknown input dependency {node}"))?
            {
                edges.push((source.to_owned(), consumer.to_owned()));
            }
            Ok(())
        };
        for file in r.filemap()["files"].as_array().unwrap() {
            let source = format!("file:{}", file["path"].as_str().unwrap());
            for edge in file["edges"].as_array().unwrap() {
                declared(&source, edge)?;
            }
        }
        for edge in r.filemap()["project_edges"].as_array().unwrap() {
            declared(edge["from"].as_str().unwrap(), edge)?;
        }
        for binding in r.config()["input_closure"]["bindings"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let consumer = binding["consumer"].as_str().unwrap();
            for input in binding["inputs"].as_array().unwrap() {
                edges.push((input.as_str().unwrap().to_owned(), consumer.to_owned()));
            }
        }
        let needed = crate::verified_input_coverage::input_closure(&edges, needed);
        Ok(all
            .into_iter()
            .filter(|id| needed.contains(format!("input:{id}").as_str()))
            .collect())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary de554c1f73f16017615c030737583829545e3993c58f82a32945f5dd3278a7da Pass candidate plans and the registered base unit lookup to collection::assignments.
fn unit_assignments(
    endpoint: &str,
    old: &Registrations,
    new: &Registrations,
    unit: &str,
) -> Result<
    (
        std::collections::BTreeSet<String>,
        Option<std::collections::BTreeSet<String>>,
    ),
    String,
> {
    crate::collection::assignments(
        assigned_plans(new, unit),
        endpoint == "base",
        old.config()["execution_units"]["units"].get(unit).is_some(),
        || assigned_plans(old, unit),
    )
}

/// Project routes' selected obligations through the existing explicit unit map.
/// Retain the old assignments as well as candidate plans that existed at base.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9defba726516f654ca9184e88d83c5780d47770b87ed42116deafad0880397ba Supply candidate unit membership and native plan sets to explicit_assignment, assignments and adjust_projection.
pub fn collection_required_files(
    endpoint: &str,
    old: &Registrations,
    new: &Registrations,
    selected: &std::collections::BTreeSet<String>,
    explicit_unit: Option<&str>,
) -> Result<std::collections::BTreeSet<String>, String> {
    let units = crate::collection::execution_units(new.config())?
        .ok_or("collection execution units missing")?;
    let mut required = crate::collection::required(&units["units"], selected)?;
    if let Some(unit) = explicit_unit {
        if explicit_assignment(
            units["units"].get(unit).is_some(),
            required.iter().any(|id| id == unit),
        )
        .map_err(|()| format!("unknown candidate execution unit {unit}"))?
        {
            required.push(unit.to_owned());
        }
    }
    let mut plans = std::collections::BTreeSet::new();
    for unit in required {
        let (candidate, base) = unit_assignments(endpoint, old, new, &unit)?;
        plans.extend(candidate);
        if let Some(base) = base {
            plans.extend(base);
        }
    }
    let base = endpoint == "base";
    let files = if base {
        let existing = crate::execution::plans(old.filemap())?;
        plans.retain(|p| existing.contains_key(p));
        required_plan_files(old, Some(&plans))?
    } else {
        required_plan_files(new, Some(&plans))?
    };
    Ok(adjust_projection(
        files,
        base,
        new.config()["schema_version"] == 5,
        true,
        |mut files| {
            baseline_files(old, &mut files);
            files
        },
        |mut files| {
            let retired = retired_machine_inputs(old, new);
            files.retain(|id| !retired.contains(id.as_str()));
            files
        },
    ))
}

/// Fixed candidate declarations decide whether a local machine fingerprint is
/// still needed. Repository and release inputs have their own retained source.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 16e2128d843fa69815406b96cc1936fe98f40f200fff967ef01badaa4b26659c Read OS path form and JSON identifiers for machine_location, still_registered and retired_machine_input.
fn retired_machine_inputs<'a>(
    old: &'a Registrations,
    new: &Registrations,
) -> std::collections::BTreeSet<&'a str> {
    let candidate = new.config()["environment"]["inputs"].as_array().unwrap();
    old.config()["environment"]["inputs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|input| {
            let location = input["location"].as_str().unwrap();
            let machine = machine_location(
                Path::new(location).is_absolute(),
                input.get("sdk_alias").is_some(),
                input.get("xcrun_tool").is_some(),
            );
            let still_declared = candidate.iter().any(|current| {
                still_registered(
                    current["id"] == input["id"],
                    current["location"] == input["location"],
                )
            });
            crate::verified_readiness::retired_machine_input(machine, still_declared)
        })
        .map(|input| input["id"].as_str().unwrap())
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f1a73459c0c0205bc06ca08d9acb6500e2c8cd66fd6b6e222600af2022d1927f Supply native endpoint plan sets and assignment readers to endpoint_projection and adjust_projection.
pub fn endpoint_required_files(
    endpoint: &str,
    old: &Registrations,
    new: &Registrations,
    scope: Option<&crate::wire::Scope>,
) -> Result<std::collections::BTreeSet<String>, String> {
    let unit = match scope {
        Some(crate::wire::Scope::Unit { unit }) => Some(unit.as_str()),
        _ => None,
    };
    let files = endpoint_projection(
        endpoint,
        unit,
        || required_files(new, scope),
        || required_files(old, scope),
        |unit| {
            // Candidate IDs need not exist historically. Project their declared plans
            // onto the base, retaining also any plans assigned to this ID at the base.
            // Both projections use the same input closure; no global-input fallback.
            let plans = crate::execution::plans(old.filemap())?;
            let (mut selected, base) = unit_assignments(endpoint, old, new, unit)?;
            selected.retain(|test| plans.contains_key(test));
            if let Some(base) = base {
                selected.extend(base);
            }
            required_plan_files(old, Some(&selected))
        },
    )?;
    Ok(adjust_projection(
        files,
        endpoint == "base",
        new.config()["schema_version"] == 5,
        false,
        |mut files| {
            baseline_files(old, &mut files);
            files
        },
        |files| files,
    ))
}

/// Produce an endpoint document for transport through a binary64 JCS judge.
/// Only the typed file length needs a decimal string outside the safe range.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6de0a06cd252f507d46bac20d6135465165c601e88e7cf45ef5cb27ab50a6598 Project native endpoint JSON lengths with text_length and serialize the resulting exact evidence.
pub fn effective_evidence(schema: &str, mut endpoints: Value) -> Result<Value, String> {
    for name in ["base", "candidate"] {
        let files = endpoints[name]["files"]
            .as_object_mut()
            .ok_or("effective input files missing")?;
        for file in files.values_mut() {
            if let Some(length) = file.get_mut("length") {
                let n = length
                    .as_u64()
                    .ok_or("invalid effective input file length")?;
                if text_length(n) {
                    *length = Value::String(n.to_string());
                }
            }
        }
    }
    let identity = effective_identity(schema, &endpoints, true)?;
    Ok(
        json!({"schema":schema, "identity_schema":EFFECTIVE_IDENTITY, "identity":identity,
              "endpoints":endpoints, "completeness_proven":false}),
    )
}

verus! {
fn release_directory<F: FnOnce() -> Result<bool, String>>(absolute: bool, directory: impl FnOnce() -> bool, physical: F)
    -> (out: Result<(), String>)
    requires directory.requires(()), physical.requires(()),
    ensures match out {
        Ok(()) => absolute && directory.ensures((), true) && physical.ensures((), Ok(true)),
        Err(e) => (absolute && directory.ensures((), true) && physical.ensures((), Err(e)))
            || ((!absolute || directory.ensures((), false) || physical.ensures((), Ok(false)))
                && e@ == "E_INPUT_SYSROOT: expected a physical absolute release toolchains directory"@),
    },
{
    if !absolute || !directory() || !physical()? {
        return Err("E_INPUT_SYSROOT: expected a physical absolute release toolchains directory".to_string());
    }
    Ok(())
}

fn scoped_plans<'a, T, F, D>(unit: Option<&'a str>, collect: bool, assigned: F, empty: D)
    -> (out: Result<Option<T>, String>)
    where F: FnOnce(&'a str) -> Result<T, String>, D: FnOnce() -> T,
    requires forall|s: &str| assigned.requires((s,)), empty.requires(()),
    ensures match unit {
        Some(s) => match out {
            Ok(Some(plans)) => assigned.ensures((s,), Ok(plans)),
            Err(e) => assigned.ensures((s,), Err(e)),
            _ => false,
        },
        None if collect => out matches Ok(Some(t)) && empty.ensures((), t),
        None => out == Ok(None),
    },
{
    if let Some(id) = unit { return Ok(Some(assigned(id)?)); }
    if collect { return Ok(Some(empty())); }
    Ok(None)
}

fn plan_selection<S, T, F>(selected: Option<S>, all: T, resolve: F) -> (out: Result<T, String>)
    where F: FnOnce(S, T) -> Result<T, String>,
    requires forall|s: S| resolve.requires((s, all)),
    ensures match selected {
        Some(s) => resolve.ensures((s, all), out),
        None => out == Ok(all),
    },
{
    match selected { Some(s) => resolve(s, all), None => Ok(all) }
}

fn sole_method<T>(methods: Option<&[T]>) -> (out: Option<&T>)
    ensures match methods {
        Some(rows) if rows.len() == 1 => out == Some(&rows[0]),
        _ => out.is_none(),
    },
{
    if let Some(rows) = methods {
        if rows.len() == 1 { return Some(&rows[0]); }
    }
    None
}

fn declared_edge<'a>(
    source: &'a str, target: &'a str, from_known: bool, to_known: bool, carries: bool,
) -> (out: Result<bool, &'a str>)
    ensures out == if !from_known { Err(source) } else if !to_known { Err(target) } else { Ok(carries) },
{
    if !from_known { return Err(source); }
    if !to_known { return Err(target); }
    Ok(carries)
}

fn explicit_assignment(known: bool, included: bool) -> (out: Result<bool, ()>)
    ensures out == if known { Ok(!included) } else { Err(()) },
{
    if !known { return Err(()); }
    Ok(!included)
}

fn machine_location(absolute: bool, sdk: bool, xcode: bool) -> (machine: bool)
    ensures machine == (absolute || sdk || xcode),
{ absolute || sdk || xcode }

fn still_registered(id: bool, location: bool) -> (keep: bool)
    ensures keep == (id || location),
{ id || location }

fn endpoint_projection<T, U, C, B, A>(endpoint: &str, unit: Option<U>, candidate: C, baseline: B, assigned: A)
    -> (out: Result<T, String>)
    where C: FnOnce() -> Result<T, String>, B: FnOnce() -> Result<T, String>, A: FnOnce(U) -> Result<T, String>,
    requires candidate.requires(()), baseline.requires(()), forall|u: U| assigned.requires((u,)),
    ensures if endpoint@ != "base"@ { candidate.ensures((), out) } else {
        match unit { Some(id) => assigned.ensures((id,), out), None => baseline.ensures((), out) }
    },
{
    if endpoint != "base" { return candidate(); }
    match unit { Some(id) => assigned(id), None => baseline() }
}

fn adjust_projection<T, B, R>(files: T, base: bool, current: bool, collection: bool, baseline: B, retire: R)
    -> (out: T)
    where B: FnOnce(T) -> T, R: FnOnce(T) -> T,
    requires baseline.requires((files,)), forall|v: T| retire.requires((v,)),
    ensures if !base { out == files }
        else if current && collection { exists|prior: T| #[trigger] baseline.ensures((files,), prior)
            && retire.ensures((prior,), out) }
        else if current { baseline.ensures((files,), out) }
        else if collection { retire.ensures((files,), out) }
        else { out == files },
{
    if !base { return files; }
    let prior = if current { baseline(files) } else { files };
    if collection { retire(prior) } else { prior }
}

fn credential_keys<T, F, D>(version: Option<u64>, load: F, empty: D) -> (out: Result<T, String>)
    where F: FnOnce() -> Result<T, String>, D: FnOnce() -> T,
    requires load.requires(()), empty.requires(()),
    ensures if version == Some(4u64) || version == Some(5u64) { load.ensures((), out) }
        else { out.is_ok() && empty.ensures((), out->Ok_0) },
{
    if matches!(version, Some(4 | 5)) { load() } else { Ok(empty()) }
}

fn inspect_units<F: FnOnce() -> Result<bool, String>>(inspect: bool, load: F)
    -> (out: Result<Option<bool>, String>)
    requires load.requires(()),
    ensures if !inspect { out == Ok(None) } else { match out {
        Ok(Some(present)) => load.ensures((), Ok(present)),
        Err(e) => load.ensures((), Err(e)),
        _ => false,
    }},
{
    if inspect { Ok(Some(load()?)) } else { Ok(None) }
}

enum Inherited<'a> { Missing, Null, Text(&'a str), Invalid }

fn retained_variable<'a, F: FnOnce() -> String>(credential: bool, observed: Inherited<'a>, missing: F)
    -> (out: Result<Option<&'a str>, String>)
    requires missing.requires(()),
    ensures if credential && !(observed is Null) {
        out matches Err(e) && e@ == "acquisition credentials cannot be retained as business environment inputs"@
    } else { match observed {
        Inherited::Missing => out.is_err() && missing.ensures((), out->Err_0),
        Inherited::Null => out == Ok(None),
        Inherited::Text(value) => out == Ok(Some(value)),
        Inherited::Invalid => out matches Err(e) &&
            e@ == "environment must distinguish absent/null and string (including empty)"@,
    }},
{
    if credential && !matches!(observed, Inherited::Null) {
        return Err("acquisition credentials cannot be retained as business environment inputs".to_string());
    }
    match observed {
        Inherited::Missing => Err(missing()),
        Inherited::Null => Ok(None),
        Inherited::Text(value) => Ok(Some(value)),
        Inherited::Invalid => Err("environment must distinguish absent/null and string (including empty)".to_string()),
    }
}

fn environment_key(inherited: bool, fixed: bool) -> (allowed: bool)
    ensures allowed == (inherited || fixed),
{ inherited || fixed }

fn entry_environment(observed: bool, collection: bool, retained: bool) -> (out: Result<(), &'static str>)
    ensures out == if !observed {
        Err("entry effective environment differs from its inherited observation")
    } else if !collection && !retained {
        Err("candidate environment differs from entry observation")
    } else { Ok(()) },
{
    if !observed { return Err("entry effective environment differs from its inherited observation"); }
    if !collection && !retained { return Err("candidate environment differs from entry observation"); }
    Ok(())
}

fn environment_pair<T, I, B, C>(
    absent: bool, filemap_v1: bool, old_v1: bool, new_v1: bool, identity: I, base: B, candidate: C,
) -> (out: Result<Option<[T; 2]>, String>)
    where I: FnOnce() -> Result<bool, String>, B: FnOnce() -> Result<T, String>, C: FnOnce() -> Result<T, String>,
    requires identity.requires(()), base.requires(()), candidate.requires(()),
    ensures if absent && filemap_v1 && old_v1 && new_v1 { out == Ok(None) }
        else { match out {
            Ok(Some(pair)) => identity.ensures((), Ok(true))
                && base.ensures((), Ok(pair[0])) && candidate.ensures((), Ok(pair[1])),
            Err(error) => identity.ensures((), Err(error))
                || (identity.ensures((), Ok(false)) && error@ == "effective input identity missing/mismatched"@)
                || (identity.ensures((), Ok(true)) && (base.ensures((), Err(error))
                    || ((exists|value: T| #[trigger] base.ensures((), Ok(value)))
                        && candidate.ensures((), Err(error))))),
            _ => false,
        }},
{
    if absent && filemap_v1 && old_v1 && new_v1 { return Ok(None); }
    if !identity()? { return Err("effective input identity missing/mismatched".to_string()); }
    let first = base()?;
    assert(base.ensures((), Ok(first)));
    let second = candidate()?;
    Ok(Some([first, second]))
}

fn endpoint_environment<T, F: FnOnce() -> String>(value: T, matches: bool, error: F)
    -> (out: Result<T, String>)
    requires error.requires(()),
    ensures if matches { out == Ok(value) } else { out.is_err() && error.ensures((), out->Err_0) },
{
    if matches { Ok(value) } else { Err(error()) }
}

fn require_regular<F: FnOnce() -> String>(regular: bool, invalid: F) -> (out: Result<(), String>)
    requires invalid.requires(()),
    ensures if regular { out == Ok(()) } else { out.is_err() && invalid.ensures((), out->Err_0) },
{
    if regular { Ok(()) } else { Err(invalid()) }
}

/// The path and the open handle must both denote a regular file.
fn read_regular<H, O, R, D>(
    regular: bool, open: O, read: R, invalid: D,
) -> (out: Result<(String, u64), String>)
    where O: FnOnce() -> Result<(H, bool), String>,
          R: FnOnce(H) -> Result<(String, u64), String>, D: FnOnce() -> String,
    requires open.requires(()), forall|h: H| read.requires((h,)), invalid.requires(()),
    ensures if !regular { out.is_err() && invalid.ensures((), out->Err_0) } else {
        (out.is_err() && open.ensures((), Err::<(H, bool), String>(out->Err_0))) ||
        exists|row: (H, bool)| #[trigger] open.ensures((), Ok::<(H, bool), String>(row)) &&
            (if row.1 { read.ensures((row.0,), out) }
             else { out.is_err() && invalid.ensures((), out->Err_0) })
    },
{
    if !regular { return Err(invalid()); }
    let row = open()?;
    assert(open.ensures((), Ok::<(H, bool), String>(row)));
    require_regular(row.1, invalid)?;
    read(row.0)
}

/// Only NotFound denotes an absent node. An ordinary input may never follow a link.
fn link_state<E, F: FnOnce(E) -> String, D: FnOnce() -> String>(
    node: Result<bool, (bool, E)>, installed: bool, io: F, forbidden: D,
) -> (out: Result<bool, String>)
    requires forall|e: E| io.requires((e,)), forbidden.requires(()),
    ensures match node {
        Err((true, _)) => out == Ok(false),
        Err((false, e)) => out.is_err() && io.ensures((e,), out->Err_0),
        Ok(true) if !installed => out.is_err() && forbidden.ensures((), out->Err_0),
        Ok(link) => out == Ok(!installed || link),
    },
{
    match node {
        Err((true, _)) => Ok(false),
        Err((false, e)) => Err(io(e)),
        Ok(true) if !installed => Err(forbidden()),
        Ok(link) => Ok(!installed || link),
    }
}

fn input_component<F: FnOnce() -> Result<bool, String>, D: FnOnce() -> String>(
    current: bool, parent: bool, visit: F, invalid: D,
) -> (out: Result<(), String>)
    requires visit.requires(()), invalid.requires(()),
    ensures if current || parent { out.is_err() && invalid.ensures((), out->Err_0) }
        else { match out {
            Ok(()) => visit.ensures((), Ok(true)) || visit.ensures((), Ok(false)),
            Err(e) => visit.ensures((), Err(e)),
        }},
{
    if current || parent { return Err(invalid()); }
    let _exists = visit()?;
    Ok(())
}

fn read_present<T, F: FnOnce() -> Result<T, String>>(
    exists: bool, read: F,
) -> (out: Result<Option<T>, String>)
    requires read.requires(()),
    ensures if !exists { out == Ok(None) } else { match out {
        Ok(Some(t)) => read.ensures((), Ok(t)),
        Err(e) => read.ensures((), Err(e)),
        _ => false,
    }},
{
    if !exists { return Ok(None); }
    Ok(Some(read()?))
}

fn installed_source<T, U, M, P>(
    tool: Option<U>, present: bool, bin: bool, registered: bool, member: M, program: P,
) -> (out: Result<Option<T>, String>)
    where M: FnOnce(U) -> Result<T, String>, P: FnOnce() -> Result<Option<T>, String>,
    requires forall|t: U| member.requires((t,)), program.requires(()),
    ensures match tool {
        Some(t) => match out {
            Ok(Some(value)) => member.ensures((t,), Ok(value)),
            Err(e) => member.ensures((t,), Err(e)),
            _ => false,
        },
        None if present && bin && registered => program.ensures((), out),
        None => out == Ok(None),
    },
{
    if let Some(t) = tool { return Ok(Some(member(t)?)); }
    if !installed_program_link(present, bin, registered) { return Ok(None); }
    program()
}

fn check_legacy_pin<'a, F: FnOnce() -> Result<&'a str, String>, D: FnOnce(&'static str) -> String>(
    current: bool, digest: &str, pin: F, mismatch: D,
) -> (out: Result<(), String>)
    requires pin.requires(()), forall|s: &'static str| mismatch.requires((s,)),
    ensures if current { out == Ok(()) } else {
        (out.is_err() && pin.ensures((), Err::<&str, String>(out->Err_0))) ||
        exists|p: &str| #[trigger] pin.ensures((), Ok::<&str, String>(p)) &&
            (if p@ == digest@ { out == Ok(()) }
             else { out.is_err() && mismatch.ensures(("E_INPUT_IDENTITY: installed tool input digest differs",), out->Err_0) })
    },
{
    if current { return Ok(()); }
    let expected = pin()?;
    assert(pin.ensures((), Ok::<&str, String>(expected)));
    match admit_installed_input_digest(expected, digest) {
        Ok(()) => Ok(()),
        Err(e) => Err(mismatch(e)),
    }
}

/// A larger integer must be written as canonical decimal text.
pub(crate) fn text_length(n: u64) -> (text: bool)
    ensures text == (n > 9007199254740991),
{
    assert((1u64 << 53) == 9007199254740992u64) by(bit_vector);
    n > (1u64 << 53) - 1
}

pub(crate) fn valid_length(exact: bool, number: Option<u64>, decimal: Option<(u64, bool)>)
    -> (answer: Result<(), &'static str>)
    ensures if (number matches Some(n) && n <= 9007199254740991)
        || (exact && (decimal matches Some((n, true)) && n > 9007199254740991)) {
        answer == Ok::<(), &str>(())
    } else if exact {
        answer matches Err(e) && e@ == "invalid exact effective input file length"@
    } else {
        answer matches Err(e) && e@ == "ambiguous legacy effective input length; regenerate from retained originals"@
    },
{
    if let Some(n) = number { if !text_length(n) { return Ok(()); } }
    if !exact {
        return Err("ambiguous legacy effective input length; regenerate from retained originals");
    }
    if let Some((n, true)) = decimal { if text_length(n) { return Ok(()); } }
    Err("invalid exact effective input file length")
}

pub(crate) fn identity_for<T, F, G>(exact: bool, scoped: F, legacy: G) -> (out: T)
    where F: FnOnce() -> T, G: FnOnce() -> T,
    requires exact ==> scoped.requires(()), !exact ==> legacy.requires(()),
    ensures if exact { scoped.ensures((), out) } else { legacy.ensures((), out) },
{
    if exact { scoped() } else { legacy() }
}

pub(crate) fn project_file(required: bool, base: bool, retired: bool) -> (keep: bool)
    ensures keep == (required && (!base || !retired)),
{ required && !(base && retired) }

/// Always close an opened retained reader. Preserve a validation failure if both fail.
pub(crate) fn finish_validation<T, E, S, F>(
    result: Result<T, E>, session: Option<S>, finish: F,
) -> (out: Result<T, E>)
    where F: FnOnce(S) -> Result<(), E>,
    requires forall|s: S| session == Some(s) ==> #[trigger] finish.requires((s,)),
    ensures match session {
        None => out == result,
        Some(s) => exists|closed: Result<(), E>| #[trigger] finish.ensures((s,), closed)
            && out == match result {
                Err(e) => Err::<T, E>(e),
                Ok(_) => match closed { Ok(()) => result, Err(e) => Err::<T, E>(e) },
            },
    },
{
    let Some(s) = session else { return result; };
    let closed = finish(s);
    assert(finish.ensures((s,), closed));
    match result {
        Err(e) => Err(e),
        Ok(value) => match closed { Ok(()) => Ok(value), Err(e) => Err(e) },
    }
}

pub(crate) fn schema_pair(old: Option<u64>, new: Option<u64>) -> (out: &'static str)
    ensures if (old matches Some(n) && 2 <= n <= 5) || (new matches Some(n) && 2 <= n <= 5) {
        out@ == "chrono-effective-inputs/v2"@
    } else { out@ == "chrono-effective-inputs/v1"@ },
{
    if let Some(n) = old {
        if 2 <= n && n <= 5 { return "chrono-effective-inputs/v2"; }
    }
    if let Some(n) = new {
        if 2 <= n && n <= 5 { return "chrono-effective-inputs/v2"; }
    }
    "chrono-effective-inputs/v1"
}

/// An absent identity schema selects the legacy format. An explicit null does not.
pub(crate) fn identity_header<'a>(
    schema: Option<&'a str>, identity: Option<Option<&str>>,
) -> (out: Result<(&'a str, bool), &'static str>)
    ensures match schema {
        None => out matches Err(e) && e@ == "missing effective input schema"@,
        Some(name) => if name@ != "chrono-effective-inputs/v1"@ && name@ != "chrono-effective-inputs/v2"@ {
            out matches Err(e) && e@ == "unknown effective input schema"@
        } else if identity.is_none() {
            out == Ok::<_, &str>((name, false))
        } else if identity matches Some(Some(tag)) && tag@ == "chrono-effective-input-identity/v2"@ {
            out == Ok::<_, &str>((name, true))
        } else { out matches Err(e) && e@ == "unknown effective input identity schema"@ },
    },
{
    let Some(name) = schema else { return Err("missing effective input schema"); };
    if name != "chrono-effective-inputs/v1" && name != "chrono-effective-inputs/v2" {
        return Err("unknown effective input schema");
    }
    match identity {
        None => Ok((name, false)),
        Some(Some(tag)) if tag == "chrono-effective-input-identity/v2" => Ok((name, true)),
        _ => Err("unknown effective input identity schema"),
    }
}

pub(crate) fn endpoint_files<T>(exact: bool, files: Option<Option<T>>)
    -> (out: Result<Option<T>, &'static str>)
    ensures match files {
        Some(Some(map)) => out == Ok::<_, &str>(Some(map)),
        Some(None) => out matches Err(e) && e@ == "invalid effective input files"@,
        None => if exact { out matches Err(e) && e@ == "effective input files missing"@ }
            else { out == Ok::<_, &str>(None) },
    },
{
    match files {
        Some(Some(map)) => Ok(Some(map)),
        Some(None) => Err("invalid effective input files"),
        None if exact => Err("effective input files missing"),
        None => Ok(None),
    }
}

pub(crate) fn check_identity_text(actual: Option<&str>, calculated: &str)
    -> (out: Result<(), &'static str>)
    ensures if actual matches Some(text) && text@ == calculated@ {
        out == Ok::<(), &str>(())
    } else { out matches Err(e) && e@ == "effective input identity mismatch"@ },
{
    match actual {
        Some(text) if text == calculated => Ok(()),
        _ => Err("effective input identity mismatch"),
    }
}

pub(crate) fn start_projection<T, E, F>(available: bool, validate: F) -> (out: Result<Option<T>, E>)
    where F: FnOnce() -> Result<T, E>,
    requires available ==> validate.requires(()),
    ensures if available {
        exists|checked: Result<T, E>| #[trigger] validate.ensures((), checked)
            && out == match checked { Ok(value) => Ok(Some(value)), Err(e) => Err(e) }
    } else { out == Ok(None) },
{
    if !available { return Ok(None); }
    let checked = validate();
    assert(validate.ensures((), checked));
    match checked { Ok(value) => Ok(Some(value)), Err(e) => Err(e) }
}

pub(crate) fn missing_required_file(present: bool, base: bool, retired: bool) -> (missing: bool)
    ensures missing == (!present && (!base || !retired)),
{
    !present && project_file(true, base, retired)
}
}
#[cfg(not(verus_keep_ghost))]
const EFFECTIVE_IDENTITY: &str = "chrono-effective-input-identity/v2";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 63501cc7173915bd622ce5988d9b9befc01bc6fec9c54798826e897ffd5a489e Project raw JSON fields and decimal parsing into identity_header, endpoint_files, valid_length and check_identity_text.
fn check_effective_identity(evidence: &Value) -> Result<(), String> {
    let (schema, exact) = identity_header(
        evidence["schema"].as_str(),
        evidence.get("identity_schema").map(Value::as_str),
    )?;
    let endpoints = &evidence["endpoints"];
    for name in ["base", "candidate"] {
        let Some(files) =
            endpoint_files(exact, endpoints[name].get("files").map(Value::as_object))?
        else {
            continue;
        };
        for file in files.values() {
            if let Some(value) = file.get("length") {
                let decimal = value
                    .as_str()
                    .filter(|_| exact)
                    .and_then(|text| text.parse::<u64>().ok().map(|n| (n, text == n.to_string())));
                valid_length(exact, value.as_u64(), decimal)?;
            }
        }
    }
    let calculated = effective_identity(schema, endpoints, exact)?;
    check_identity_text(evidence["identity"].as_str(), &calculated).map_err(str::to_owned)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 70f4081e547790bdf70c410c002c9f9a088f6124bf3db7b0ac735a3c97ce4131 Serialize the identity_for choice with the registered digest protocol.
fn effective_identity(schema: &str, endpoints: &Value, exact: bool) -> Result<String, String> {
    identity_for(
        exact,
        || wire::digest(&(EFFECTIVE_IDENTITY, schema, endpoints)),
        || wire::digest(endpoints),
    )
}

/// Compare original per-unit evidence with the same projection of the current
/// collection obligations, retaining exact environment and endpoint bindings.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c8c86a75d73af41b810e285ebc29105086fad6770a3c6d63140d6f6530868232 Load native endpoint obligations, project the JSON maps using the validated selection, and serialize the recomputed identity.
pub fn project_effective(
    evidence: &Value,
    old: &Registrations,
    new: &Registrations,
    scope: Option<&crate::wire::Scope>,
) -> Result<Value, String> {
    let Some(mut projected) = start_projection(!evidence.is_null(), || {
        check_effective_identity(evidence).map(|()| evidence.clone())
    })?
    else {
        return Ok(Value::Null);
    };
    let retired = retired_machine_inputs(old, new);
    for endpoint in ["base", "candidate"] {
        let required = endpoint_required_files(endpoint, old, new, scope)?;
        let files = projected["endpoints"][endpoint]["files"]
            .as_object_mut()
            .ok_or("effective input files missing")?;
        for id in &required {
            if missing_required_file(
                files.contains_key(id),
                endpoint == "base",
                retired.contains(id.as_str()),
            ) {
                return Err(format!("missing effective input {endpoint}: {id}"));
            }
        }
        files.retain(|id, _| {
            project_file(
                required.contains(id),
                endpoint == "base",
                retired.contains(id.as_str()),
            )
        });
    }
    projected["identity"] = json!(effective_identity(
        projected["schema"]
            .as_str()
            .ok_or("missing effective input schema")?,
        &projected["endpoints"],
        projected.get("identity_schema").is_some(),
    )?);
    Ok(projected)
}

#[cfg(not(verus_keep_ghost))]
pub fn validate(req: &Request, old: &Registrations, new: &Registrations) -> Result<Value, String> {
    validate_inner(
        req,
        old,
        new,
        None,
        !matches!(req.scope, Some(crate::wire::Scope::Collect { .. })),
    )
}
/// Routes is the selection owner. It checks collection coverage before preparing
/// the zero-business collection plan, without a registration/filemap cycle.
#[cfg(not(verus_keep_ghost))]
pub fn validate_collection(
    req: &Request,
    old: &Registrations,
    new: &Registrations,
    selected: &std::collections::BTreeSet<String>,
) -> Result<Value, String> {
    for endpoint in ["base", "candidate"] {
        for id in collection_required_files(endpoint, old, new, selected, None)? {
            if req.observations["retained"][endpoint]["files"]
                .get(&id)
                .is_none()
            {
                return Err(format!("{endpoint}: missing retained input {id}"));
            }
        }
    }
    validate(req, old, new)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3d90dbe5b53318ba2f206dfc556dbf55c1234a78e780526c754596fc2349de26 Pass imported artifacts and transport to validate_inner in retained mode.
pub fn validate_retained_at(
    req: &Request,
    old: &Registrations,
    new: &Registrations,
    artifacts: &Value,
    root: &Path,
    transport: Option<&crate::collection::ArtifactTransport>,
) -> Result<Value, String> {
    validate_inner(req, old, new, Some((artifacts, root, transport)), false)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary dedef7d015c271643125ae6cdbb1d36a604504989e1f01b449d193ced83173b2 Bind the native artifact store and reader to endpoint validation and finish_validation.
fn validate_inner(
    req: &Request,
    old: &Registrations,
    new: &Registrations,
    artifacts: Option<(&Value, &Path, Option<&crate::collection::ArtifactTransport>)>,
    live: bool,
) -> Result<Value, String> {
    let mut store = RetainedInputs {
        root: artifacts.map_or(req.candidate.root.as_path(), |(_, root, _)| root),
        session: None,
    };
    let originals = artifacts.map(|(map, _, transport)| (map, transport));
    let result = validate_endpoints(req, old, new, originals, live, &mut store);
    finish_validation(result, store.session, |mut session| session.finish())
}

#[cfg(not(verus_keep_ghost))]
fn validate_endpoints(
    req: &Request,
    old: &Registrations,
    new: &Registrations,
    originals: Option<(&Value, Option<&crate::collection::ArtifactTransport>)>,
    live: bool,
    store: &mut RetainedInputs<'_>,
) -> Result<Value, String> {
    if new.filemap()["schema_version"] == 1
        && old.config()["schema_version"] == 1
        && new.config()["schema_version"] == 1
        && old.config()["environment"]["inputs"]
            .as_array()
            .unwrap()
            .is_empty()
        && new.config()["environment"]["inputs"]
            .as_array()
            .unwrap()
            .is_empty()
        && req.observations["retained"].is_null()
    {
        // Historical registration-only profiles have no retained-input success claim.
        return Ok(Value::Null);
    }
    let mut endpoints = serde_json::Map::new();
    let retired = retired_machine_inputs(old, new);
    for (name, endpoint, r) in [("base", &req.base, old), ("candidate", &req.candidate, new)] {
        let cfg = r.config();
        let required = endpoint_required_files(name, old, new, req.scope.as_ref())?;
        let retained = &req.observations["retained"][name];
        admit_endpoint_snapshot_version(
            cfg["schema_version"].as_u64(),
            r.selection().is_some(),
            retained["schema"].as_str(),
        )
        .map_err(|message| format!("{name}: {message}"))?;
        if retained.get("schema").is_some() {
            snapshot_shape(retained)?;
            if retained["schema"] != snapshot_schema_for(r)
                || retained["config_path"] != req.config_path
                || retained["config_digest"] != r.source_config_digest
            {
                return Err(format!("{name}: snapshot configuration binding mismatch"));
            }
            if snapshot_uses_selector(retained["schema"].as_str())
                && (retained["effective_config_path"] != r.effective_config_path()
                    || retained["selection"] != r.selection().cloned().unwrap_or(Value::Null))
            {
                return Err(format!("{name}: snapshot selection binding mismatch"));
            }
        }
        let files = cfg["environment"]["inputs"]
            .as_array()
            .ok_or("inputs missing")?;
        let strict_environment = new.filemap()["schema_version"] == 2;
        if !crate::verified_readiness::endpoint_snapshot_matches(
            retained.get("schema").is_some(),
            files.len(),
            strict_environment,
            cfg["environment"]["inherit"].as_array().unwrap().len(),
            retained["commit"].as_str(),
            &endpoint.commit,
        ) {
            return Err(format!(
                "{name}: retained input snapshot absent or wrong endpoint"
            ));
        }
        let inherited = if retained.is_object() {
            &retained["environment"]
        } else if name == "candidate" {
            &req.observations["environment"]["inherited"]
        } else {
            &Value::Null
        };
        let effective = environment(cfg, inherited);
        if strict_environment && effective.is_err() {
            return Err(format!("{name}: {}", effective.unwrap_err()));
        }
        if name == "candidate" && strict_environment {
            validate_candidate_environment(
                cfg,
                effective.as_ref().unwrap(),
                &req.observations["environment"],
                matches!(req.scope, Some(crate::wire::Scope::Collect { .. })),
            )?;
        }
        let mut evidence = BTreeMap::new();
        let mut sysroots = Sysroots::default();
        let mut sdk = crate::sdk_alias::SdkLookup::default();
        if let Some(retained_files) = retained["files"].as_object() {
            for id in retained_files.keys() {
                if !files.iter().any(|i| i["id"] == *id) {
                    return Err(format!("{name}: unregistered retained input {id}"));
                }
            }
        }
        for input in files {
            let id = input["id"].as_str().unwrap();
            let sysroot = input.get("relative_to_sysroot").is_some();
            let sdk_alias = input.get("sdk_alias");
            let label = if sysroot || sdk_alias.is_some() {
                format!("{id} ({})", input["location"].as_str().unwrap())
            } else {
                id.to_owned()
            };
            let retired_machine = name == "base" && retired.contains(id);
            if (!required.contains(id) || retired_machine) && retained["files"].get(id).is_none() {
                continue;
            }
            let value = retained["files"]
                .get(id)
                .ok_or_else(|| format!("{name}: missing retained input {label}"))?;
            if value.get("system_alias") != input.get("system_alias") {
                return Err(format!(
                    "{name}: retained Linux system alias differs from declaration: {label}"
                ));
            }
            let sdk_matches = match (sdk_alias, value.get("sdk_alias")) {
                (Some(declared), Some(observed)) => {
                    crate::sdk_alias::SdkAlias::matches_observation(
                        declared,
                        schema::string(&input["location"])?,
                        observed,
                    )?
                }
                (None, None) => true,
                _ => false,
            };
            if !sdk_matches {
                return Err(format!(
                    "{name}: retained SDK alias differs from declaration: {label}"
                ));
            }
            let identity = store
                .identity(value, originals)
                .map_err(|e| format!("{name}: retained input {label}: {e}"))?;
            // Verify the retained original above. A retired machine file is no
            // longer an effective input even if this host has the same bytes.
            if retired_machine {
                continue;
            }
            match &identity {
                None if matches!(cfg["schema_version"].as_u64(), Some(2..=5))
                    && input["presence"] == "absent" => {}
                Some(_) if cfg["schema_version"] == 5 && input["presence"] == "present" => {}
                Some((digest, length))
                    if input["presence"] != "absent"
                        && input["sha256"].as_str() == Some(digest)
                        && (!(sysroot || input.get("system_alias").is_some())
                            || input["length"].as_u64() == Some(*length)) => {}
                _ => {
                    return Err(format!(
                        "{name}: retained input digest/presence mismatch: {label}{}",
                        if sysroot {
                            " (requires matching length)"
                        } else {
                            ""
                        }
                    ));
                }
            }
            if name == "candidate" && live && required.contains(id) {
                let path = Path::new(input["location"].as_str().unwrap());
                let path = if path.is_absolute() {
                    path.to_path_buf()
                } else {
                    req.candidate.root.join(path)
                };
                let actual = if input.get("system_alias").is_some() {
                    crate::system_alias::observe(input).map(Some)
                } else if sdk_alias.is_some() {
                    let environment = effective
                        .as_ref()
                        .map_err(|e| format!("candidate input {label}: {e}"))?;
                    sdk.observe(&req.candidate.root, cfg, input, environment)
                        .map(|(_, identity)| Some(identity))
                } else if input.get("xcrun_tool").is_some() {
                    let environment = effective
                        .as_ref()
                        .map_err(|e| format!("candidate input {label}: {e}"))?;
                    crate::sdk_alias::selected_tool(&req.candidate.root, cfg, input, environment)
                        .map(|(_, identity)| Some(identity))
                } else if sysroot {
                    let environment = effective
                        .as_ref()
                        .map_err(|e| format!("candidate input {label}: {e}"))?;
                    sysroots
                        .member(
                            &req.candidate.root,
                            r,
                            input,
                            SysrootOrigin::Compiler(environment),
                        )
                        .map(|(_, image)| Some(image))
                } else if let Some((_, image)) = installed_input(&req.candidate.root, cfg, input)? {
                    Ok(Some(image))
                } else if matches!(cfg["schema_version"].as_u64(), Some(2..=5)) {
                    observe_file(&path)
                } else {
                    file_identity(&path).map(Some)
                };
                if actual.map_err(|e| format!("candidate input {label}: {e}"))? != identity {
                    return Err(format!("candidate input changed: {label}"));
                }
            }
            let mut fact = match identity {
                None => json!({"presence":"absent","location":input["location"]}),
                Some((digest, length)) => {
                    json!({"sha256":digest,"length":length,"location":input["location"]})
                }
            };
            if matches!(cfg["schema_version"].as_u64(), Some(2..=5))
                && fact.get("presence").is_none()
            {
                fact["presence"] = json!("present");
            }
            if required.contains(id)
                || matches!(req.scope, Some(crate::wire::Scope::Collect { .. }))
            {
                evidence.insert(id.to_string(), fact);
            }
        }
        endpoints.insert(name.into(),json!({"commit":endpoint.commit,"environment":effective.ok(),"inherited":inherited,"files":evidence}));
    }
    effective_evidence(effective_schema(old, new), Value::Object(endpoints))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f8308f54ffa6e39dd5c9d9d8c12472a016586ed2b8e5b74cac163d26fd690c54 Extract both JSON schema versions for schema_pair.
fn effective_schema(old: &Registrations, new: &Registrations) -> &'static str {
    schema_pair(
        old.config()["schema_version"].as_u64(),
        new.config()["schema_version"].as_u64(),
    )
}

/// Consume retained facts through the same environment semantics as validation.
/// Null is supported only by the historical registration-only v1 contract.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3b0e303b73d38b19059498f6be98bc15f91445230ebea2f66eaa5ee7f2103468 Decode both endpoint records and compare the native maps for environment_pair and endpoint_environment.
pub fn effective_environments(
    evidence: &Value,
    old: &Registrations,
    new: &Registrations,
) -> Result<Option<[BTreeMap<String, String>; 2]>, String> {
    let read = |name: &str, r: &Registrations| {
        let endpoint = &evidence["endpoints"][name];
        let effective = environment(r.config(), &endpoint["inherited"])?;
        let same = serde_json::to_value(&effective).unwrap() == endpoint["environment"];
        endpoint_environment(effective, same, || {
            format!("{name}: effective environment differs from declared retained inputs")
        })
    };
    environment_pair(
        evidence.is_null(),
        new.filemap()["schema_version"] == 1,
        old.config()["schema_version"] == 1,
        new.config()["schema_version"] == 1,
        || {
            check_effective_identity(evidence)?;
            Ok(evidence["schema"] == effective_schema(old, new))
        },
        || read("base", old),
        || read("candidate", new),
    )
}
