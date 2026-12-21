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
// verus-boundary 559d7620499ae43f3d9f2268887fca94233b117797e4fc020149167b07d3d57f Read program paths through first_match and supply native path metadata, tool members and links to installed_source.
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
        first_match(
            config["tools"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default(),
            |tool| tool["program"] == location,
        )
        .is_some(),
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

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy))]
enum Origin<C,D> { Compiler(C), Release(D) }

fn resolve_origin<C,D,T,F,G>(source:Origin<C,D>, compiler:F, release:G) -> (out:T)
    where F:FnOnce(C)->T, G:FnOnce(D)->T,
    requires forall|c:C| compiler.requires((c,)), forall|d:D| release.requires((d,)),
    ensures match source {
        Origin::Compiler(c) => compiler.ensures((c,),out),
        Origin::Release(d) => release.ensures((d,),out),
    },
{
    match source {
        Origin::Compiler(c) => compiler(c),
        Origin::Release(d) => release(d),
    }
}
}

#[cfg(not(verus_keep_ghost))]
type SysrootOrigin<'a> = Origin<&'a BTreeMap<String, String>, &'a Path>;

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
struct Sysroots<'a>(BTreeMap<(&'a str, &'a str, &'a str), PathBuf>);

#[cfg(not(verus_keep_ghost))]
impl<'a> Sysroots<'a> {
    // verus-boundary f39629d233c418a04804f4ae64a7749b3bc6a7fa7de5a49b66256b4ddb650966 Cache native compiler paths and pass observed file identities and registered pins to sysroot_member.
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
            if !sysroot_member(
                registry.config()["schema_version"] == 5,
                input["sha256"].as_str(),
                input["length"].as_u64(),
                &identity,
            ) {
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
// verus-boundary d01ab6e7328c31888d0e10e9d747e142e6d25104550ec69016b524041fe17d04 Supply native path, launcher and command observations to compiler_mode, resolve_origin and probe_compiler before checking target paths and backend stability.
fn compiler_sysroot(
    root: &Path,
    registry: &Registrations,
    tool: &str,
    toolchain: &str,
    target: &str,
    origin: SysrootOrigin<'_>,
) -> Result<PathBuf, String> {
    let (platform, native_target) = native_platform(std::env::consts::OS, std::env::consts::ARCH)?;
    let current = registry.config()["schema_version"] == 5;
    compiler_target(
        target,
        native_target,
        registry
            .selection()
            .and_then(|s| s.get("platform"))
            .map(|p| p == platform),
        current,
        toolchain
            .strip_suffix(target)
            .is_some_and(|prefix| prefix.ends_with('-')),
    )
    .map_err(|error| match error {
        TargetError::Platform => {
            format!("target {target} differs from native platform {platform} ({native_target})")
        }
        TargetError::Toolchain => {
            format!("toolchain {toolchain} does not identify target {target}")
        }
    })?;
    let cfg = registry.config();
    let tools = cfg["tools"].as_array().unwrap();
    let declaration =
        &tools[first_match(tools, |row| row["id"] == tool).ok_or("missing registered compiler")?];
    let expected_version = declaration["expected_version"].as_str();
    let program = schema::installed_member_program(cfg, tool)?;
    let compiler_name = |native| compiler_mode(native, || "rustc", || "Verus");
    let (native, probe_version) = compiler_policy(
        program,
        current,
        declaration["version_argv"] == json!(["--version"]),
    )
    .map_err(|rustc| {
        format!(
            "{} requires a registered --version probe",
            compiler_name(rustc)
        )
    })?;
    let compiler = compiler_name(native);
    let check_toolchain = |version: &str, source: &str| -> Result<(), String> {
        compiler_mode(
            native,
            || {
                let release = toolchain.strip_suffix(&format!("-{target}")).unwrap_or("");
                let mut fields = version.split_ascii_whitespace();
                admit_observation(rustc_release(fields.next(), fields.next(), release), || {
                    format!("{source} rustc version differs from {toolchain}")
                })
            },
            || {
                let platform_line = format!("  Platform: {}", platform.replace('-', "_"));
                let toolchain_line = format!("  Toolchain: {toolchain}");
                let fields: Vec<_> = version
                    .lines()
                    .map(|line| {
                        (
                            line,
                            line.strip_suffix(
                                " (overridden by environment variable RUSTUP_TOOLCHAIN)",
                            )
                            .unwrap_or(line),
                        )
                    })
                    .collect();
                admit_observation(
                    verus_release(&fields, &platform_line, &toolchain_line),
                    || {
                        format!(
                            "{source} Verus platform or toolchain differs: {platform}, {toolchain}"
                        )
                    },
                )
            },
        )
    };
    check_record((), expected_version, |(), expected| {
        check_toolchain(expected, "registered")
    })?;
    let pinned = |name: &str| {
        let members = cfg["environment"]["inputs"].as_array().unwrap();
        first_match(members, |row| {
            row["relative_to_tool"] == tool && row["location"] == name
        })
        .map(|i| &members[i])
        .ok_or_else(|| format!("missing pinned {compiler} tool member: {name}"))
    };
    let executable = compiler_mode(native, || "rustc", || "verus");
    let (launcher, (digest, _)) = installed_input(root, cfg, pinned(executable)?)?
        .ok_or_else(|| format!("missing installed {compiler} launcher"))?;
    let check_backend = || -> Result<Option<String>, String> {
        compiler_mode(
            native,
            || Ok(None),
            || {
                let backend = launcher.with_file_name("rust_verify");
                let member = pinned("rust_verify")?;
                let (actual, _) = observe_file(&backend)?
                    .ok_or_else(|| format!("missing Verus backend: {}", backend.display()))?;
                input_stage((), !current, |()| {
                    admit_installed_input_digest(schema::string(&member["sha256"])?, &actual)
                        .map_err(|error| format!("{error}: {}", backend.display()))
                })?;
                Ok(Some(actual))
            },
        )
    };
    let backend_before = check_backend()?;
    resolve_origin(
        origin,
        |environment| {
            let rustup_home =
                rustup_directory(environment.get("RUSTUP_HOME").map(PathBuf::from), || {
                    environment
                        .get("HOME")
                        .map(|home| Path::new(home).join(".rustup"))
                })?;
            probe_environment(rustup_home.is_absolute(), environment.contains_key("PATH"))?;
            let home_relative = rustup_home
                .to_str()
                .and_then(|home| home.strip_prefix('/'))
                .ok_or("Rustup home must be UTF-8 and absolute")?;
            let toolchains = checked_path(Path::new("/"), &format!("{home_relative}/toolchains"))?;
            let (timeout, limit) = schema::protocol_limits(&cfg["protocol"])?;
            let (timeout, limit) = probe_limits(timeout, limit);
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
                    timeout,
                    limit,
                    &digest,
                    &[],
                )?;
                probe_status(record.exit_code, record.failure.is_some(), || {
                    format!(
                        "{compiler} {args:?} exited {} ({:?}): {}",
                        record.exit_code, record.failure, record.stderr
                    )
                })?;
                String::from_utf8(record.stdout_bytes).map_err(|e| e.to_string())
            };
            let observation = probe_compiler(
                probe_version,
                || {
                    let version = probe(&["--version"])?;
                    let version = version.trim_end();
                    observed_release(
                        version,
                        expected_version,
                        || check_toolchain(version, "observed"),
                        || format!("{compiler} version differs: {version}"),
                    )
                },
                || probe(&["--print", "sysroot", "--print", "target-libdir"]),
            )?;
            let lines: Vec<_> = observation.lines().collect();
            let selected = selected_toolchain(
                current,
                toolchain,
                lines.first().map(|line| {
                    let path = Path::new(line);
                    (
                        path.parent() == Some(toolchains.as_path()),
                        path.file_name().and_then(|s| s.to_str()),
                    )
                }),
            )?;
            let sysroot = checked_path(&toolchains, selected)?;
            check_launcher(
                native,
                || Ok(launcher == checked_path(&sysroot, "bin/rustc")?),
                || format!("rustc launcher differs from the selected toolchain {selected}"),
            )?;
            let target_libdir = checked_path(&sysroot, &format!("lib/rustlib/{target}/lib"))?;
            let matches = |sys: &str, lib: &str| {
                Path::new(sys).as_os_str() == sysroot.as_os_str()
                    && Path::new(lib).as_os_str() == target_libdir.as_os_str()
            };
            // The published Verus driver prints this pair once per compiler phase.
            admit_observation(
                compiler_paths(
                    native,
                    lines.len(),
                    lines
                        .first()
                        .zip(lines.get(1))
                        .is_some_and(|(sys, lib)| matches(sys, lib)),
                    lines
                        .get(2)
                        .zip(lines.get(3))
                        .is_some_and(|(sys, lib)| matches(sys, lib)),
                ),
                || {
                    format!(
                        "{compiler} reported a different sysroot or target-libdir: {observation:?}"
                    )
                },
            )?;
            backend_unchanged(&backend_before, &check_backend()?)?;
            Ok(sysroot)
        },
        |directory| {
            release_sysroot(
                current,
                || directory.to_owned(),
                || checked_path(directory, toolchain),
            )
        },
    )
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
// verus-boundary f0b7f17131cda588b4eb1319d8d7cffe5ac6780b6ac669331db6e94a6b436108 Read the process working directory for the capture_plan_at decoder.
pub fn capture_plan(input: impl std::io::Read) -> Result<Value, String> {
    let root = std::env::current_dir().map_err(|error| error.to_string())?;
    capture_plan_at(input, &root)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bb95502a1b5b7de06936dfade94c8eaaf699405f96906efbeb64d4b3807bef4b Decode the strict JSON request and call resolve_capture without a release directory.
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
// verus-boundary 51ac58762d8063764292f108de6b2a4ace45cbf918a0ae3f5e04f66705ad502b Supply validated path forms and registered tool membership to machine_location and omit_baseline_input before resolving any host paths.
fn baseline_files(r: &Registrations, required: &mut std::collections::BTreeSet<String>) {
    let cfg = r.config();
    let tools = cfg["tools"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    for input in cfg["environment"]["inputs"].as_array().unwrap() {
        let location = input["location"].as_str().unwrap();
        let path = Path::new(location);
        let host_bin = path.parent() == Some(Path::new(".chrono-harness/bin"));
        let machine = machine_location(
            path.is_absolute(),
            input.get("sdk_alias").is_some(),
            input.get("xcrun_tool").is_some(),
        );
        if omit_baseline_input(
            machine,
            input.get("relative_to_tool").is_some(),
            input.get("relative_to_sysroot").is_some(),
            input["presence"] == "present",
            host_bin,
            host_bin && first_match(tools, |tool| tool["program"] == location).is_some(),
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
// verus-boundary 90d987eac03836314e5eeb04506130704978c0a46457d41bb914c141f3e017ee Pass requested sets and JSON to capture_set and input_stage. Resolve physical files and aliases via resolve_source using the ordered environment and compiler caches.
fn resolve_capture(
    query: CaptureQuery,
    root: &Path,
    release_toolchains: Option<&Path>,
) -> Result<Value, String> {
    let endpoint = Registrations::load(&query.documents, &query.config)?;
    let scope = query.unit.map(|unit| crate::wire::Scope::Unit { unit });
    let mut required = capture_set(
        query.required,
        scope.is_some(),
        || required_files(&endpoint, scope.as_ref()),
        |requested| {
            let declared = required_files(&endpoint, None)?;
            let unknown = requested.difference(&declared).next();
            admit_observation(unknown.is_none(), || {
                format!(
                    "E_CAPTURE_PLAN: unknown endpoint input {}",
                    unknown.unwrap()
                )
            })
        },
    )?;
    let ids = query.endpoint.as_ref().map(|id| {
        (
            id.base.as_str(),
            id.candidate.as_str(),
            id.commit.as_str(),
            facts::valid_oid(&id.base, false) && facts::valid_oid(&id.candidate, false),
        )
    });
    let baseline = crate::verified_readiness::capture_projection(query.baseline, ids)?;
    super::apply_if(&mut required, baseline, |required| {
        baseline_files(&endpoint, required);
        required
    });
    let declarations = endpoint.config()["environment"]["inputs"]
        .as_array()
        .ok_or("missing inputs")?;
    let (installed_paths, system_aliases, sdk_aliases, _, _, _) = super::transition::ordered_rows(
        declarations,
        (
            BTreeMap::new(),
            BTreeMap::new(),
            BTreeMap::new(),
            Sysroots::default(),
            crate::sdk_alias::SdkLookup::default(),
            None,
        ),
        |declaration, state| {
            let id = declaration["id"].as_str().ok_or("missing input ID")?;
            input_stage(
                state,
                required.contains(id),
                |(paths, systems, sdks, mut sysroots, mut sdk, effective)| {
                    let sysroot = declaration.get("relative_to_sysroot").is_some();
                    let sdk_alias = declaration.get("sdk_alias").is_some();
                    let xcrun_tool = declaration.get("xcrun_tool").is_some();
                    let (source, load) = capture_source(
                        sysroot,
                        sdk_alias,
                        xcrun_tool,
                        declaration.get("system_alias"),
                        release_toolchains.is_some(),
                        effective.is_some(),
                        query.inherited_environment.is_object(),
                    )
                    .map_err(|code| {
                        format!(
                            "{code}: {}: capture requires inherited_environment",
                            declaration["location"]
                        )
                    })?;
                    let effective = input_stage(effective, load, |_| {
                        environment(endpoint.config(), &query.inherited_environment).map(Some)
                    })?;
                    let (paths, systems, sdks) = resolve_source(
                        source,
                        (paths, systems, sdks),
                        |(mut paths, systems, sdks)| {
                            let origin = release_toolchains
                                .map(SysrootOrigin::Release)
                                .unwrap_or_else(|| {
                                    SysrootOrigin::Compiler(effective.as_ref().unwrap())
                                });
                            let (path, _) =
                                sysroots.member(root, &endpoint, declaration, origin)?;
                            paths.insert(id, path);
                            Ok((paths, systems, sdks))
                        },
                        |(mut paths, systems, sdks)| {
                            let (path, _) = crate::sdk_alias::selected_tool(
                                root,
                                endpoint.config(),
                                declaration,
                                effective.as_ref().unwrap(),
                            )?;
                            paths.insert(id, path);
                            Ok((paths, systems, sdks))
                        },
                        |(paths, mut systems, sdks), alias| {
                            let (digest, length) = crate::system_alias::observe(declaration)?;
                            systems
                                .insert(id, json!({"alias":alias,"sha256":digest,"length":length}));
                            Ok((paths, systems, sdks))
                        },
                        |(paths, systems, mut sdks)| {
                            let (alias, (digest, length)) = sdk.observe(
                                root,
                                endpoint.config(),
                                declaration,
                                effective.as_ref().unwrap(),
                            )?;
                            sdks.insert(id, json!({"alias":alias,"sha256":digest,"length":length}));
                            Ok((paths, systems, sdks))
                        },
                        |(paths, systems, sdks)| {
                            let found = installed_input(root, endpoint.config(), declaration)?;
                            let paths =
                                super::write_optional(paths, found, |mut paths, (path, _)| {
                                    paths.insert(id, path);
                                    paths
                                });
                            Ok((paths, systems, sdks))
                        },
                    )?;
                    Ok((paths, systems, sdks, sysroots, sdk, effective))
                },
            )
        },
    )?;
    let plan = serde_json::json!({
        "effective_config": endpoint.effective_config_path(),
        "selection": endpoint.selection(),
        "schema": snapshot_schema_for(&endpoint),
        "required": required,
    });
    let plan = input_stage(plan, !installed_paths.is_empty(), |mut plan| {
        plan["installed_paths"] =
            serde_json::to_value(installed_paths).map_err(|error| error.to_string())?;
        Ok(plan)
    })?;
    let plan = super::apply_if(plan, !system_aliases.is_empty(), |mut plan| {
        plan["system_aliases"] = json!(system_aliases);
        plan
    });
    Ok(super::apply_if(
        plan,
        !sdk_aliases.is_empty(),
        |mut plan| {
            plan["sdk_aliases"] = json!(sdk_aliases);
            plan
        },
    ))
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
// verus-boundary d11726c42a74243173bd99b75551b5f1af8438d51cb3192d58c93dca28f20fc0 Supply record keys accepted by retained_key and JSON values to parse_retained with the native byte decoder.
pub fn retained_shape(value: &Value) -> Result<Retained<'_>, String> {
    // The extension belongs only to a blob. Keep the core representation parser
    // responsible for all other fields and for rejecting it on absent/inline records.
    let blob = value.get("blob").is_some();
    let absent = value.get("absent").is_some();
    let inline = value.get("bytes").is_some();
    let observed = RetainedObservation {
        object: value.is_object(),
        keys: value
            .as_object()
            .into_iter()
            .flat_map(|map| map.keys().map(String::as_str))
            .filter(|key| retained_key(key, blob, absent, inline))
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
// verus-boundary 551b36afd43274b551a3743fb76520af469fd2bf2fdeecf049e7e261c7d5a700 Supply snapshot JSON, path and platform observations to ordered_rows, input_stage, snapshot_origin and check_alias_record.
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
    input_stage((), snapshot_uses_selector(value["schema"].as_str()), |()| {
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
        super::transition::ordered_rows(&["path", "config_path"], (), |&key, ()| {
            let path = selection[key]
                .as_str()
                .ok_or("E_INPUT_SNAPSHOT: selector path must be a string")?;
            relative_path(path)
        })?;
        let registry = selection.get("registry_path");
        input_stage((), registry.is_some(), |()| {
            let path = registry.unwrap();
            relative_path(
                path.as_str()
                    .ok_or("E_INPUT_SNAPSHOT: selector registry path must be a string")?,
            )
        })
    })?;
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
    admit_observation(
        value["config_digest"].as_str().is_some_and(wire::is_digest),
        || "E_INPUT_SNAPSHOT: invalid config digest".into(),
    )?;
    let environment = value["environment"]
        .as_object()
        .ok_or("E_INPUT_SNAPSHOT: invalid environment")?
        .iter()
        .collect::<Vec<_>>();
    super::transition::ordered_rows(&environment, (), |&(name, v), ()| {
        admit_observation(snapshot_variable(name, v.is_null(), v.is_string()), || {
            "E_INPUT_SNAPSHOT: environment values must be strings or null".into()
        })
    })?;
    let files = value["files"]
        .as_object()
        .ok_or("E_INPUT_SNAPSHOT: invalid files")?
        .iter()
        .collect::<Vec<_>>();
    super::transition::ordered_rows(&files, (), |&(id, file), ()| {
        admit_observation(!id.is_empty(), || "E_INPUT_SNAPSHOT: empty file ID".into())?;
        admit_snapshot_retained(value["schema"].as_str(), &retained_shape(file)?)
            .map_err(str::to_string)?;
        let platform = value["selection"]["platform"].as_str();
        let origin = snapshot_origin(
            value["schema"].as_str(),
            file.get("system_alias"),
            file.get("sdk_alias"),
        )?;
        check_alias_record(
            origin,
            |alias| crate::system_alias::SystemAlias::parse(alias, platform).map(|_| ()),
            |alias| {
                crate::sdk_alias::SdkAlias::observation(alias)
                    .and_then(|alias| alias.bind_platform(platform))
                    .map(|_| ())
            },
        )
        .map_err(|e| format!("E_INPUT_SNAPSHOT: retained input {id}: {e}"))
    })
}

#[cfg(not(verus_keep_ghost))]
struct RetainedInputs<'a> {
    root: &'a Path,
    session: Option<crate::runner_session::Stream>,
}

#[cfg(not(verus_keep_ghost))]
impl RetainedInputs<'_> {
    // verus-boundary 66867bc16f745f8444ada8d2f737a114760166a37d3ba366928c208c0023afbb Pass Stream startup to ensure_reader and borrow the resulting stored session.
    fn session(&mut self) -> Result<&mut crate::runner_session::Stream, String> {
        ensure_reader(&mut self.session, || {
            crate::runner_session::Stream::start("retained-artifacts-v1", Some(self.root))
        })?;
        Ok(self.session.as_mut().unwrap())
    }

    // verus-boundary eb4bc3f44e5a0d2ca143e5da0ecd3497c685000c84e223cbe59f4af6f04652e2 Bind the retain-read and checked-path exchanges and filesystem hash to read_retained.
    fn file(&mut self, path: &str) -> Result<(String, u64), String> {
        let session = self.session()?;
        read_retained(
            session.exchange::<()>(&json!({"operation":"retain-read","path":path})),
            || session.exchange::<PathBuf>(&json!({"operation":"checked-path","path":path})),
            |file| file_identity(&file),
        )
    }

    // verus-boundary 83db76108ed967963e9f6e7967f05e4e60b6686a92c5aca24dad11df7bd61f65 Bind retained_identity and read_blob to byte hashing, local files and imported artifact RPC results.
    fn identity(
        &mut self,
        value: &Value,
        originals: Option<(&Value, Option<&crate::collection::ArtifactTransport>)>,
    ) -> Result<Option<(String, u64)>, String> {
        retained_identity(
            retained_shape(value)?,
            originals.is_some(),
            |bytes| sha256(&bytes),
            |path| {
                read_blob(
                    self,
                    originals,
                    |store, (artifacts, transport)| {
                        #[derive(serde::Deserialize)]
                        struct Identity {
                            sha256: String,
                            length: u64,
                        }
                        let entry = artifacts
                            .get(path)
                            .ok_or_else(|| format!("missing original artifact {path}"))?;
                        let identity: Identity = store.session()?.exchange(&json!({
                        "operation":"artifact-identity", "path":path, "artifacts":{(path):entry}, "transport":transport,
                    }))?;
                        Ok((identity.sha256, identity.length))
                    },
                    |store| store.file(path).map_err(|e| format!("E_INPUT_BLOB: {e}")),
                )
            },
        )
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ffd21313374668615ab44d32e03577cba7ace275d697b7fe72d1b203173d809e Read credential and JSON observations for merge_environment. Materialize ordered retained_variable and fixed entries in a native map.
pub fn environment(config: &Value, snapshot: &Value) -> Result<BTreeMap<String, String>, String> {
    let credentials = credential_keys(
        config["schema_version"].as_u64(),
        || {
            wire::evidence::<std::collections::BTreeSet<String>>(
                json!({"operation":"credential-environment","config":config}),
            )
        },
        Default::default,
    )?;
    let inherited = || {
        config["environment"]["inherit"]
            .as_array()
            .ok_or("inherit missing")
    };
    merge_environment(
        || {
            let keys = snapshot
                .as_object()
                .into_iter()
                .flat_map(|v| v.keys())
                .collect::<Vec<_>>();
            super::transition::ordered_rows(&keys, (), |&key, ()| {
                admit_observation(
                    environment_key(
                        inherited()?.contains(&json!(key)),
                        config["environment"]["values"].get(key).is_some(),
                    ),
                    || format!("unregistered retained environment variable {key}"),
                )
            })
        },
        || {
            super::transition::ordered_rows(inherited()?, BTreeMap::new(), |key, out| {
                let key = key.as_str().ok_or("inherit key")?;
                let observed = match snapshot.get(key) {
                    None => Inherited::Missing,
                    Some(Value::Null) => Inherited::Null,
                    Some(Value::String(value)) => Inherited::Text(value),
                    Some(_) => Inherited::Invalid,
                };
                let retained = retained_variable(credentials.contains(key), observed, || {
                    format!("missing retained environment variable {key}")
                })?;
                Ok(super::write_optional(out, retained, |mut out, value| {
                    out.insert(key.to_owned(), value.to_owned());
                    out
                }))
            })
        },
        |out| {
            let fixed = config["environment"]["values"]
                .as_object()
                .ok_or("environment values")?
                .iter()
                .collect::<Vec<_>>();
            super::transition::ordered_rows(&fixed, out, |&(key, value), mut out| {
                out.insert(
                    key.clone(),
                    value.as_str().ok_or("environment value")?.into(),
                );
                Ok(out)
            })
        },
    )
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
// verus-boundary 965a5cc21518e47627d7d920defc0dcf99ac1656967055c364fb1b10ef7e2db6 Read declared nodes, actions and edges for ordered_rows, sole_method and declared_edge. Materialize only the inputs selected by input_closure.
pub fn required_plan_files(
    r: &Registrations,
    selected: Option<&std::collections::BTreeSet<String>>,
) -> Result<std::collections::BTreeSet<String>, String> {
    use super::transition::ordered_rows;
    use crate::NodeKind;
    use std::collections::BTreeSet;
    let inputs = r.config()["environment"]["inputs"]
        .as_array()
        .ok_or("inputs missing")?;
    let all = ordered_rows(inputs, BTreeSet::new(), |input, mut all| {
        all.insert(input["id"].as_str().ok_or("input id missing")?.to_owned());
        Ok(all)
    })?;
    plan_selection(selected, all, |selected, all| {
        let findings = crate::input_closure_findings(r);
        admit_observation(findings.is_empty(), || {
            let finding = &findings[0];
            format!("{}: {}", finding.code, finding.message)
        })?;
        let plans = crate::execution::plans(r.filemap())?;
        let methods = crate::execution::methods(r.projects())?;
        let nodes = r.node_data();
        let tests = selected.iter().collect::<Vec<_>>();
        let needed = ordered_rows(
            &tests,
            vstd::hash_set::StringHashSet::new(),
            |&test, mut needed| {
                needed.insert(test.clone());
                let definition = nodes.get(test).and_then(|n| n.unique()).ok_or_else(|| {
                    format!("E_REFERENCE: missing/ambiguous input consumer {test}")
                })?;
                needed.insert(definition.identity.clone());
                ordered_rows(&plans[test].operations, needed, |operation, mut needed| {
                    let method = sole_method(methods.get(operation).map(Vec::as_slice))
                        .ok_or_else(|| {
                            format!("E_REFERENCE: missing/ambiguous operation {operation}")
                        })?;
                    needed.insert(method.owner.clone());
                    needed.insert(format!("tool:{}", method.tool));
                    Ok(needed)
                })
            },
        )?;
        let needed = super::visit_rows(
            &nodes.iter().collect::<Vec<_>>(),
            needed,
            |needed, _, &(id, node)| {
                super::apply_if(needed, node.kind == NodeKind::Judge, |mut needed| {
                    needed.insert(id.clone());
                    needed
                })
            },
        );
        let needed = super::write_optional(
            needed,
            r.config()["facts_git"]["input"].as_str(),
            |mut needed, id| {
                needed.insert(format!("input:{id}"));
                needed
            },
        );
        // Reverse only declared input-carrying edges to recover prerequisites.
        let declared = |source: &str, edge: &Value, edges: Vec<(String, String)>| {
            let consumer = edge["to"].as_str().unwrap();
            let carries = declared_edge(
                source,
                consumer,
                nodes.contains_key(source),
                nodes.contains_key(consumer),
                edge["kind"]
                    .as_str()
                    .is_some_and(crate::verified_input_coverage::carries_input),
            )
            .map_err(|node| format!("E_REFERENCE: unknown input dependency {node}"))?;
            Ok(super::apply_if(edges, carries, |mut edges| {
                edges.push((source.to_owned(), consumer.to_owned()));
                edges
            }))
        };
        let edges = ordered_rows(
            r.filemap()["files"].as_array().unwrap(),
            Vec::new(),
            |file, edges| {
                let source = format!("file:{}", file["path"].as_str().unwrap());
                ordered_rows(file["edges"].as_array().unwrap(), edges, |edge, edges| {
                    declared(&source, edge, edges)
                })
            },
        )?;
        let edges = ordered_rows(
            r.filemap()["project_edges"].as_array().unwrap(),
            edges,
            |edge, edges| declared(edge["from"].as_str().unwrap(), edge, edges),
        )?;
        let bindings = r.config()["input_closure"]["bindings"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        let edges = super::visit_rows(bindings, edges, |edges, _, binding| {
            let consumer = binding["consumer"].as_str().unwrap();
            super::visit_rows(
                binding["inputs"].as_array().unwrap(),
                edges,
                |mut edges, _, input| {
                    edges.push((input.as_str().unwrap().to_owned(), consumer.to_owned()));
                    edges
                },
            )
        });
        let needed = crate::verified_input_coverage::input_closure(&edges, needed);
        Ok(super::visit_rows(
            &all.into_iter().collect::<Vec<_>>(),
            BTreeSet::new(),
            |out, _, id| {
                super::apply_if(
                    out,
                    needed.contains(format!("input:{id}").as_str()),
                    |mut out| {
                        out.insert(id.clone());
                        out
                    },
                )
            },
        ))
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
// verus-boundary fc0a3d5cd3c311898c4d474a7c8acfd053a9f160c9cadb42baccb8d1e3f1b07b Supply unit lookups, native plan intersection and retired set removal to explicit_assignment, collection_plans and adjust_projection.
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
            first_match(&required, |id| id == unit).is_some(),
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
        plans.extend(base.into_iter().flatten());
    }
    let base = endpoint == "base";
    let (registry, plans) = collection_plans(base, old, new, plans, |mut selected| {
        let existing = crate::execution::plans(old.filemap())?;
        selected.retain(|p| existing.contains_key(p));
        Ok(selected)
    })?;
    let files = required_plan_files(registry, Some(&plans))?;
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
// verus-boundary e55a52b051c153adc21493050d4670f620ee4242a46861a58733b72c4fe0a7fb Read path forms and candidate JSON through first_match and still_registered and collect retired_machine_input results.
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
            let still_declared = first_match(candidate, |current| {
                still_registered(
                    current["id"] == input["id"],
                    current["location"] == input["location"],
                )
            })
            .is_some();
            crate::verified_readiness::retired_machine_input(machine, still_declared)
        })
        .map(|input| input["id"].as_str().unwrap())
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 112602e39fada02b736f195a5351fd3eac3a9d6c573c4c1f677f15fc0b83b773 Supply endpoint registries and native set intersection and union to endpoint_projection, base_unit_plans and adjust_projection.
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
            let (current, previous) = unit_assignments(endpoint, old, new, unit)?;
            let selected = base_unit_plans(
                current,
                previous,
                |mut selected| {
                    selected.retain(|test| plans.contains_key(test));
                    selected
                },
                |mut selected, prior| {
                    selected.extend(prior);
                    selected
                },
            );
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
// verus-boundary f6a36a4dba84438961755ff5ce7f30eadfd53c4cb8372ea05c5ecd0f5a0038fa Project native endpoint JSON lengths with text_length and serialize the resulting exact evidence.
pub fn effective_evidence(schema: &str, endpoints: Value) -> Result<Value, String> {
    let endpoints = super::transition::ordered_rows(
        &["base", "candidate"],
        endpoints,
        |&name, mut endpoints| {
            let files = endpoints[name]["files"]
                .as_object_mut()
                .ok_or("effective input files missing")?;
            let keys = files.keys().cloned().collect::<Vec<_>>();
            super::transition::ordered_rows(&keys, files, |key, files| {
                check_record(
                    (),
                    files.get_mut(key).unwrap().get_mut("length"),
                    |(), length| {
                        let n = length
                            .as_u64()
                            .ok_or("invalid effective input file length")?;
                        super::apply_if(length, text_length(n), |length| {
                            *length = Value::String(n.to_string());
                            length
                        });
                        Ok(())
                    },
                )?;
                Ok(files)
            })?;
            Ok(endpoints)
        },
    )?;
    let identity = effective_identity(schema, &endpoints, true)?;
    Ok(
        json!({"schema":schema, "identity_schema":EFFECTIVE_IDENTITY, "identity":identity,
              "endpoints":endpoints, "completeness_proven":false}),
    )
}

verus! {
pub(crate) fn input_stage<S, F: FnOnce(S) -> Result<S, String>>(state: S, needed: bool, run: F)
    -> (out: Result<S, String>)
    requires needed ==> run.requires((state,)),
    ensures if needed { run.ensures((state,), out) } else { out == Ok(state) },
{
    if needed { run(state) } else { Ok(state) }
}

pub(crate) fn admit_observation<F: FnOnce() -> String>(valid: bool, error: F) -> (out: Result<(),String>)
    requires !valid ==> error.requires(()),
    ensures if valid { out == Ok(()) } else { out matches Err(e) && error.ensures((),e) },
{
    if valid { Ok(()) } else { Err(error()) }
}

fn merge_environment<S, C, I, F>(validate: C, inherited: I, fixed: F)
    -> (out: Result<S, String>)
    where C: FnOnce() -> Result<(), String>, I: FnOnce() -> Result<S, String>,
        F: FnOnce(S) -> Result<S, String>,
    requires validate.requires(()), inherited.requires(()),
        forall|s:S| #[trigger] fixed.requires((s,)),
    ensures (out matches Err(e) && validate.ensures((), Err(e))) ||
        (validate.ensures((), Ok(())) && (
            (out matches Err(e) && inherited.ensures((), Err(e))) ||
            (exists|s:S| inherited.ensures((), Ok(s)) && fixed.ensures((s,), out)))),
{
    validate()?;
    let state = inherited()?;
    fixed(state)
}

fn check_alias_record<S,D,A,B>(origin: Alias<S,D>, system: A, sdk: B)
    -> (out: Result<(),String>)
    where A: FnOnce(S) -> Result<(),String>, B: FnOnce(D) -> Result<(),String>,
    requires forall|s:S| #[trigger] system.requires((s,)),
        forall|d:D| #[trigger] sdk.requires((d,)),
    ensures match origin {
        Alias::System(s) => system.ensures((s,),out),
        Alias::Sdk(d) => sdk.ensures((d,),out),
        Alias::None => out == Ok(()),
    },
{
    match origin {
        Alias::System(s) => system(s),
        Alias::Sdk(d) => sdk(d),
        Alias::None => Ok(()),
    }
}

fn project_endpoints<S, E, F, I>(validated: Option<S>, empty: E, endpoint: F, identity: I)
    -> (out: Result<S, String>)
    where F: Fn(S, &'static str, bool) -> Result<S, String>, I: FnOnce(S) -> Result<S,String>,
        E: FnOnce() -> S,
    requires empty.requires(()), forall|s:S| #[trigger] endpoint.requires((s,"base",true)),
        forall|s:S| #[trigger] endpoint.requires((s,"candidate",false)),
        forall|s:S| #[trigger] identity.requires((s,)),
    ensures match validated {
        None => out matches Ok(s) && empty.ensures((),s),
        Some(input) => (out matches Err(e) && endpoint.ensures((input,"base",true),Err(e))) ||
            (exists|a:S| endpoint.ensures((input,"base",true),Ok(a)) && (
                (out matches Err(e) && endpoint.ensures((a,"candidate",false),Err(e))) ||
                (exists|b:S| endpoint.ensures((a,"candidate",false),Ok(b)) && identity.ensures((b,),out)))),
    },
{
    let Some(s) = validated else { return Ok(empty()); };
    let base = endpoint(s,"base",true)?;
    let current = endpoint(base,"candidate",false)?;
    identity(current)
}

fn resolve_source<T,S,R,X,Y,D,I>(source: CaptureSource<T>, state:S,
    sysroot:R, xcrun:X, system:Y, sdk:D, installed:I) -> (out:Result<S,String>)
    where R:FnOnce(S)->Result<S,String>, X:FnOnce(S)->Result<S,String>,
        Y:FnOnce(S,T)->Result<S,String>, D:FnOnce(S)->Result<S,String>, I:FnOnce(S)->Result<S,String>,
    requires sysroot.requires((state,)), xcrun.requires((state,)), sdk.requires((state,)),
        installed.requires((state,)), forall|t:T| #[trigger] system.requires((state,t)),
    ensures match source {
        CaptureSource::Sysroot => sysroot.ensures((state,),out),
        CaptureSource::Xcrun => xcrun.ensures((state,),out),
        CaptureSource::System(t) => system.ensures((state,t),out),
        CaptureSource::Sdk => sdk.ensures((state,),out),
        CaptureSource::Installed => installed.ensures((state,),out),
    },
{
    match source {
        CaptureSource::Sysroot => sysroot(state),
        CaptureSource::Xcrun => xcrun(state),
        CaptureSource::System(alias) => system(state,alias),
        CaptureSource::Sdk => sdk(state),
        CaptureSource::Installed => installed(state),
    }
}

fn read_blob<S, M, A, B>(store: S, originals: Option<M>, imported: A, local: B)
    -> (out: Result<(String, u64), String>)
    where A: FnOnce(S, M) -> Result<(String, u64), String>, B: FnOnce(S) -> Result<(String, u64), String>,
    requires forall|m: M| originals == Some(m) ==> #[trigger] imported.requires((store, m)),
        originals.is_none() ==> local.requires((store,)),
    ensures match originals {
        Some(m) => imported.ensures((store, m), out),
        None => local.ensures((store,), out),
    },
{
    match originals { Some(m) => imported(store, m), None => local(store) }
}

fn compiler_policy(program: &str, current: bool, version_argv: bool)
    -> (out: Result<(bool, bool), bool>)
    ensures ({
        let rustc = program@ == ".chrono-harness/bin/rustc"@;
        out == if current || version_argv { Ok((rustc, !current)) } else { Err(rustc) }
    }),
{
    let native = program == ".chrono-harness/bin/rustc";
    if !current && !version_argv { return Err(native); }
    Ok((native, !current))
}

fn release_sysroot<T, D, N>(current: bool, directory: D, nested: N) -> (out: Result<T, String>)
    where D: FnOnce() -> T, N: FnOnce() -> Result<T, String>,
    requires directory.requires(()), nested.requires(()),
    ensures if current { out matches Ok(dir) && directory.ensures((), dir) }
        else { nested.ensures((), out) },
{
    if current { Ok(directory()) } else { nested() }
}

pub(crate) fn first_match<T, F: Fn(&T) -> bool>(rows: &[T], matches_row: F) -> (found: Option<usize>)
    requires forall|row: &T| #[trigger] matches_row.requires((row,)),
    ensures match found {
        Some(i) => i < rows.len() && matches_row.ensures((&rows@[i as int],), true)
            && forall|j: int| 0 <= j < i ==> matches_row.ensures((&#[trigger] rows@[j],), false),
        None => forall|j: int| 0 <= j < rows.len() ==> matches_row.ensures((&#[trigger] rows@[j],), false),
    },
{
    for i in 0..rows.len()
        invariant
            forall|row: &T| #[trigger] matches_row.requires((row,)),
            forall|j: int| 0 <= j < i ==> matches_row.ensures((&#[trigger] rows@[j],), false),
    {
        if matches_row(&rows[i]) { return Some(i); }
    }
    None
}

fn rustup_directory<T, F: FnOnce() -> Option<T>>(explicit: Option<T>, home: F)
    -> (out: Result<T, &'static str>)
    requires explicit.is_none() ==> home.requires(()),
    ensures match explicit {
        Some(root) => out == Ok::<T, &str>(root),
        None => match out {
            Ok(root) => home.ensures((), Some(root)),
            Err(e) => home.ensures((), None) && e@ == "Rust sysroot requires the declared RUSTUP_HOME or HOME"@,
        },
    },
{
    if let Some(root) = explicit { return Ok(root); }
    home().ok_or("Rust sysroot requires the declared RUSTUP_HOME or HOME")
}

fn probe_environment(absolute: bool, path: bool) -> (out: Result<(), &'static str>)
    ensures out == if absolute && path { Ok(()) }
        else { Err("Rust sysroot requires an absolute Rustup home and declared PATH") },
{
    if !absolute || !path {
        return Err("Rust sysroot requires an absolute Rustup home and declared PATH");
    }
    Ok(())
}

fn observed_release<F: FnOnce() -> Result<(), String>, E: FnOnce() -> String>(
    version: &str, expected: Option<&str>, check: F, error: E,
) -> (out: Result<(), String>)
    requires check.requires(()), error.requires(()),
    ensures match expected {
        None => check.ensures((), out),
        Some(text) => if text@ == version@ { out == Ok(()) }
            else { out matches Err(e) && error.ensures((), e) },
    },
{
    match expected {
        None => check(),
        Some(text) => if text == version { Ok(()) } else { Err(error()) },
    }
}

fn selected_toolchain<'a>(current: bool, pinned: &'a str, observed: Option<(bool, Option<&'a str>)>)
    -> (out: Result<&'a str, &'static str>)
    ensures out == if !current { Ok(pinned) } else { match observed {
        None => Err("missing sysroot"),
        Some((false, _)) => Err("sysroot outside toolchains directory"),
        Some((true, None)) => Err("invalid sysroot member"),
        Some((true, Some(name))) => Ok(name),
    } },
{
    if !current { return Ok(pinned); }
    let (inside, name) = observed.ok_or("missing sysroot")?;
    if !inside { return Err("sysroot outside toolchains directory"); }
    name.ok_or("invalid sysroot member")
}

fn check_launcher<F: FnOnce() -> Result<bool, String>, E: FnOnce() -> String>(
    native: bool, same: F, error: E,
) -> (out: Result<(), String>)
    requires same.requires(()), error.requires(()),
    ensures if native {
        (same.ensures((), Ok(true)) && out == Ok(())) ||
        (out matches Err(e) && (same.ensures((), Err(e)) ||
            (same.ensures((), Ok(false)) && error.ensures((), e))))
    } else { out == Ok(()) },
{
    if native && !same()? { return Err(error()); }
    Ok(())
}

fn sysroot_member(current: bool, digest: Option<&str>, length: Option<u64>, image: &(String, u64))
    -> (ok: bool)
    ensures ok == (current || ((digest matches Some(hash) && hash@ == image.0@) && length == Some(image.1))),
{
    current || (digest == Some(image.0.as_str()) && length == Some(image.1))
}

fn native_platform(os: &str, arch: &str) -> (out: Result<(&'static str, &'static str), &'static str>)
    ensures out == if os@ == "macos"@ && arch@ == "aarch64"@ {
        Ok(("macos-aarch64", "aarch64-apple-darwin"))
    } else if os@ == "linux"@ && arch@ == "x86_64"@ {
        Ok(("linux-x86_64", "x86_64-unknown-linux-gnu"))
    } else { Err("unsupported native Rust platform") },
{
    if os == "macos" && arch == "aarch64" { Ok(("macos-aarch64", "aarch64-apple-darwin")) }
    else if os == "linux" && arch == "x86_64" { Ok(("linux-x86_64", "x86_64-unknown-linux-gnu")) }
    else { Err("unsupported native Rust platform") }
}

enum TargetError { Platform, Toolchain }

fn compiler_target(target: &str, native: &str, platform: Option<bool>, current: bool, suffix: bool)
    -> (out: Result<(), TargetError>)
    ensures out == if target@ != native@ || platform == Some(false) { Err(TargetError::Platform) }
        else if !current && !suffix { Err(TargetError::Toolchain) } else { Ok(()) },
{
    if target != native || platform == Some(false) { return Err(TargetError::Platform); }
    if !current && !suffix { return Err(TargetError::Toolchain); }
    Ok(())
}

fn rustc_release(command: Option<&str>, release: Option<&str>, expected: &str) -> (ok: bool)
    ensures ok == ((command matches Some(name) && name@ == "rustc"@) &&
        (release matches Some(text) && text@ == expected@)),
{
    command == Some("rustc") && release == Some(expected)
}

fn verus_release(lines: &[(&str, &str)], platform: &str, toolchain: &str) -> (ok: bool)
    ensures ok == ((exists|i: int| 0 <= i < lines.len() && #[trigger] lines@[i].0@ == platform@)
        && (exists|j: int| 0 <= j < lines.len() && #[trigger] lines@[j].1@ == toolchain@)),
{
    let mut has_platform = false;
    let mut has_toolchain = false;
    for i in 0..lines.len()
        invariant
            has_platform == (exists|j: int| 0 <= j < i && #[trigger] lines@[j].0@ == platform@),
            has_toolchain == (exists|j: int| 0 <= j < i && #[trigger] lines@[j].1@ == toolchain@),
    {
        if lines[i].0 == platform { has_platform = true; }
        if lines[i].1 == toolchain { has_toolchain = true; }
    }
    has_platform && has_toolchain
}

fn probe_limits(timeout: u64, bytes: u64) -> (limits: (u64, usize))
    ensures limits.0 == if timeout < 30 { timeout } else { 30u64 },
        limits.1 == if bytes < 16384 { bytes as usize } else { 16384usize },
{
    (if timeout < 30 { timeout } else { 30 }, if bytes < 16384 { bytes as usize } else { 16384 })
}

fn probe_status<F: FnOnce() -> String>(exit: i32, failed: bool, error: F) -> (out: Result<(), String>)
    requires error.requires(()),
    ensures if exit == 0 && !failed { out == Ok(()) }
        else { out matches Err(e) && error.ensures((), e) },
{
    if exit != 0 || failed { Err(error()) } else { Ok(()) }
}

fn compiler_paths(native: bool, count: usize, first: bool, second: bool) -> (ok: bool)
    ensures ok == (first && (count == 2 || (!native && count == 4 && second))),
{
    match count {
        2 => first,
        4 if !native => first && second,
        _ => false,
    }
}

fn backend_unchanged(before: &Option<String>, after: &Option<String>) -> (out: Result<(), &'static str>)
    ensures out == if match (*before, *after) {
        (None, None) => true,
        (Some(a), Some(b)) => a@ == b@,
        _ => false,
    } { Ok(()) } else { Err("Verus backend changed during observation") },
{
    match (before, after) {
        (None, None) => Ok(()),
        (Some(a), Some(b)) if a.as_str() == b.as_str() => Ok(()),
        _ => Err("Verus backend changed during observation"),
    }
}

fn capture_set<T, R, D>(requested: Option<T>, scoped: bool, resolve: R, difference: D)
    -> (out: Result<T, String>)
    where R: FnOnce() -> Result<T, String>, D: FnOnce(&T) -> Result<(), String>,
    requires resolve.requires(()),
        forall|set: &T| requested == Some(*set) ==> #[trigger] difference.requires((set,)),
    ensures match requested {
        None => resolve.ensures((), out),
        Some(set) => if scoped { out matches Err(e) && e@ ==
            "E_CAPTURE_PLAN: unit and required are mutually exclusive"@ }
        else { match out {
            Ok(selected) => selected == set && difference.ensures((&set,), Ok(())),
            Err(e) => difference.ensures((&set,), Err(e)),
        } },
    },
{
    let Some(set) = requested else { return resolve(); };
    if scoped { return Err("E_CAPTURE_PLAN: unit and required are mutually exclusive".to_string()); }
    difference(&set)?;
    Ok(set)
}

enum CaptureSource<T> { Sysroot, Xcrun, System(T), Sdk, Installed }

fn capture_source<T>(sysroot: bool, sdk: bool, xcrun: bool, system: Option<T>,
    release: bool, loaded: bool, inherited: bool)
    -> (out: Result<(CaptureSource<T>, bool), &'static str>)
    ensures ({
        let load = !loaded && ((sysroot && !release) || sdk || xcrun);
        out == if load && !inherited {
            if sysroot { Err("E_INPUT_SYSROOT") } else { Err("E_INPUT_SDK") }
        } else {
            Ok((if sysroot { CaptureSource::Sysroot } else if xcrun { CaptureSource::Xcrun }
                else { match system {
                    Some(alias) => CaptureSource::System(alias),
                    None => if sdk { CaptureSource::Sdk } else { CaptureSource::Installed },
                } }, load))
        }
    }),
{
    let load = !loaded && ((sysroot && !release) || sdk || xcrun);
    if load && !inherited { return Err(if sysroot { "E_INPUT_SYSROOT" } else { "E_INPUT_SDK" }); }
    let source = if sysroot { CaptureSource::Sysroot }
        else if xcrun { CaptureSource::Xcrun }
        else if let Some(alias) = system { CaptureSource::System(alias) }
        else if sdk { CaptureSource::Sdk }
        else { CaptureSource::Installed };
    Ok((source, load))
}

enum EvidenceStep { Retired, Reject, Keep { live: bool, include: bool, presence: bool } }

spec fn admitted_identity(version: Option<u64>, absent: bool, present: bool, digest: Option<&str>,
    length: Option<u64>, sized: bool, observed: &Option<(String, u64)>) -> bool {
    match *observed {
        None => (version matches Some(n) && 2 <= n <= 5) && absent,
        Some((hash, size)) => (version == Some(5u64) && present)
            || (!absent && (digest matches Some(text) && text@ == hash@) && (!sized || length == Some(size))),
    }
}

fn evidence_step(version: Option<u64>, absent: bool, present: bool, digest: Option<&str>,
    length: Option<u64>, sized: bool, observed: &Option<(String, u64)>, retired: bool,
    candidate: bool, live: bool, required: bool, collection: bool) -> (step: EvidenceStep)
    ensures step == if retired { EvidenceStep::Retired }
        else if !admitted_identity(version, absent, present, digest, length, sized, observed) {
            EvidenceStep::Reject
        } else {
            EvidenceStep::Keep {
                live: candidate && live && required, include: required || collection,
                presence: observed.is_some() && (version matches Some(n) && 2 <= n <= 5),
            }
        },
{
    if retired { return EvidenceStep::Retired; }
    let explicit = matches!(version, Some(2..=5));
    match observed {
        None if explicit && absent => (),
        Some(_) if version == Some(5) && present => (),
        Some((hash, size)) if !absent && digest == Some(hash.as_str()) && (!sized || length == Some(*size)) => (),
        _ => return EvidenceStep::Reject,
    }
    EvidenceStep::Keep {
        live: candidate && live && required, include: required || collection,
        presence: observed.is_some() && explicit,
    }
}

fn read_source<T,S,D,X,R,F>(source:LiveSource, system:S, sdk:D, xcrun:X, sysroot:R, file:F)
    -> (out:T)
    where S:FnOnce()->T, D:FnOnce()->T, X:FnOnce()->T, R:FnOnce()->T, F:FnOnce()->T,
    requires system.requires(()), sdk.requires(()), xcrun.requires(()),
        sysroot.requires(()), file.requires(()),
    ensures match source {
        LiveSource::System => system.ensures((),out),
        LiveSource::Sdk => sdk.ensures((),out),
        LiveSource::Xcrun => xcrun.ensures((),out),
        LiveSource::Sysroot => sysroot.ensures((),out),
        LiveSource::File => file.ensures((),out),
    },
{
    match source {
        LiveSource::System => system(),
        LiveSource::Sdk => sdk(),
        LiveSource::Xcrun => xcrun(),
        LiveSource::Sysroot => sysroot(),
        LiveSource::File => file(),
    }
}

fn publish_record<S, R, W, E>(step:EvidenceStep, state:S, observe:R, write:W, reject:E)
    -> (out:Result<S,String>)
    where R:FnOnce()->Result<(),String>, W:FnOnce(S,bool)->S, E:FnOnce()->String,
    requires observe.requires(()), reject.requires(()),
        forall|p:bool| #[trigger] write.requires((state,p)),
    ensures match step {
        EvidenceStep::Retired => out == Ok(state),
        EvidenceStep::Reject => out matches Err(e) && reject.ensures((),e),
        EvidenceStep::Keep{live,include,presence} =>
            (live && (out matches Err(e) && observe.ensures((),Err(e)))) ||
            ((!live || observe.ensures((),Ok(()))) &&
                if include { out matches Ok(s) && write.ensures((state,presence),s) }
                else { out == Ok(state) }),
    },
{
    match step {
        EvidenceStep::Retired => Ok(state),
        EvidenceStep::Reject => Err(reject()),
        EvidenceStep::Keep{live,include,presence} => {
            if live { observe()?; }
            if include { Ok(write(state,presence)) } else { Ok(state) }
        }
    }
}

fn check_record<S,T,F:FnOnce(S,T)->Result<S,String>>(state:S, record:Option<T>, check:F)
    -> (out:Result<S,String>)
    requires forall|v:T| record == Some(v) ==> #[trigger] check.requires((state,v)),
    ensures match record {
        None => out == Ok(state), Some(v) => check.ensures((state,v),out),
    },
{
    match record { None => Ok(state), Some(v) => check(state,v) }
}

fn location_label<T,F:FnOnce()->T,G:FnOnce()->T>(sysroot:bool, sdk:bool, located:F, plain:G)
    -> (out:T)
    requires located.requires(()), plain.requires(()),
    ensures if sysroot || sdk { located.ensures((),out) } else { plain.ensures((),out) },
{
    if sysroot || sdk { located() } else { plain() }
}

fn retire_at_base(base:bool, retired:bool) -> (skip:bool)
    ensures skip == (base && retired),
{ base && retired }

fn compiler_mode<T,F:FnOnce()->T,G:FnOnce()->T>(native:bool, rustc:F, driver:G)
    -> (out:T)
    requires rustc.requires(()), driver.requires(()),
    ensures if native { rustc.ensures((),out) } else { driver.ensures((),out) },
{
    if native { rustc() } else { driver() }
}

fn probe_compiler<T,V,P>(version:bool, check:V, paths:P) -> (out:Result<T,String>)
    where V:FnOnce()->Result<(),String>, P:FnOnce()->Result<T,String>,
    requires check.requires(()), paths.requires(()),
    ensures (version && (out matches Err(e) && check.ensures((),Err(e)))) ||
        ((!version || check.ensures((),Ok(()))) && paths.ensures((),out)),
{
    if version { check()?; }
    paths()
}

enum LiveSource { System, Sdk, Xcrun, Sysroot, File }

fn live_source(system: bool, sdk: bool, xcrun: bool, sysroot: bool) -> (out: LiveSource)
    ensures out == if system { LiveSource::System } else if sdk { LiveSource::Sdk }
        else if xcrun { LiveSource::Xcrun } else if sysroot { LiveSource::Sysroot }
        else { LiveSource::File },
{
    if system { LiveSource::System } else if sdk { LiveSource::Sdk }
    else if xcrun { LiveSource::Xcrun } else if sysroot { LiveSource::Sysroot }
    else { LiveSource::File }
}

fn live_file<T, O, R>(version: Option<u64>, installed: Option<T>, observe: O, read: R)
    -> (out: Result<Option<T>, String>)
    where O: FnOnce() -> Result<Option<T>, String>, R: FnOnce() -> Result<T, String>,
    requires observe.requires(()), read.requires(()),
    ensures if installed.is_some() { out == Ok(installed) }
        else if version matches Some(n) && 2 <= n <= 5 { observe.ensures((), out) }
        else { match out {
            Ok(Some(value)) => read.ensures((), Ok(value)),
            Err(e) => read.ensures((), Err(e)),
            _ => false,
        } },
{
    if installed.is_some() { return Ok(installed); }
    if matches!(version, Some(2..=5)) { return observe(); }
    Ok(Some(read()?))
}

fn same_image(observed: &Option<(String, u64)>, retained: &Option<(String, u64)>) -> (same: bool)
    ensures same == match (*observed, *retained) {
        (None, None) => true,
        (Some(a), Some(b)) => a.0@ == b.0@ && a.1 == b.1,
        _ => false,
    },
{
    match (observed, retained) {
        (None, None) => true,
        (Some(a), Some(b)) => a.0.as_str() == b.0.as_str() && a.1 == b.1,
        _ => false,
    }
}

fn strict_environment_check<T, E, F>(strict: bool, candidate: bool, effective: Result<&T, &String>,
    error: E, check: F) -> (out: Result<(), String>)
    where E: FnOnce(&String) -> String, F: FnOnce(&T) -> Result<(), String>,
    requires forall|e: &String| effective == Err(e) ==> #[trigger] error.requires((e,)),
        forall|v: &T| effective == Ok(v) ==> #[trigger] check.requires((v,)),
    ensures if !strict { out == Ok(()) } else { match effective {
        Err(e) => out matches Err(msg) && error.ensures((e,), msg),
        Ok(v) => if candidate { check.ensures((v,), out) } else { out == Ok(()) },
    } },
{
    if !strict { return Ok(()); }
    match effective {
        Err(e) => Err(error(e)),
        Ok(v) => if candidate { check(v) } else { Ok(()) },
    }
}

fn validation_mode<T, F: FnOnce(bool) -> T>(collection: bool, validate: F) -> (out: T)
    requires validate.requires((!collection,)),
    ensures validate.ensures((!collection,), out),
{
    validate(!collection)
}

fn validate_pair<T, B, C, V>(base: B, candidate: C, validate: V)
    -> (out: Result<T, String>)
    where B: FnOnce() -> Result<(), String>, C: FnOnce() -> Result<(), String>,
        V: FnOnce() -> Result<T, String>,
    requires base.requires(()), candidate.requires(()), validate.requires(()),
    ensures
        (out matches Err(e) && base.ensures((), Err(e))) ||
        (base.ensures((), Ok(())) && ((out matches Err(e) && candidate.ensures((), Err(e)))
            || (candidate.ensures((), Ok(())) && validate.ensures((), out)))),
{
    base()?;
    candidate()?;
    validate()
}

fn registration_only(filemap: bool, base: bool, candidate: bool,
    old_empty: bool, new_empty: bool, missing: bool) -> (skip: bool)
    ensures skip == (filemap && base && candidate && old_empty && new_empty && missing),
{
    filemap && base && candidate && old_empty && new_empty && missing
}

fn check_binding(schema: bool, path: bool, digest: bool, selector: bool, effective: bool, selection: bool)
    -> (out: Result<(), &'static str>)
    ensures out == if !schema || !path || !digest { Err("snapshot configuration binding mismatch") }
        else if selector && (!effective || !selection) { Err("snapshot selection binding mismatch") }
        else { Ok(()) },
{
    if !schema || !path || !digest { return Err("snapshot configuration binding mismatch"); }
    if selector && (!effective || !selection) { return Err("snapshot selection binding mismatch"); }
    Ok(())
}

fn inherited_source<T>(retained: Option<T>, candidate: bool, inherited: T, empty: T) -> (out: T)
    ensures out == match retained { Some(value) => value, None => if candidate { inherited } else { empty } },
{
    match retained { Some(value) => value, None if candidate => inherited, None => empty }
}

fn required_record<T, E: FnOnce() -> String>(required: bool, retired: bool, record: Option<T>, missing: E)
    -> (out: Result<Option<T>, String>)
    requires missing.requires(()),
    ensures if required && !retired && record.is_none() {
        out matches Err(e) && missing.ensures((), e)
    } else { out == Ok(record) },
{
    if required && !retired && record.is_none() { return Err(missing()); }
    Ok(record)
}

fn alias_matches<A, B, F: FnOnce(A, B) -> Result<bool, String>>(
    declared: Option<A>, observed: Option<B>, compare: F,
) -> (out: Result<bool, String>)
    requires forall|a: A, b: B| declared == Some(a) && observed == Some(b)
        ==> #[trigger] compare.requires((a, b)),
    ensures match (declared, observed) {
        (Some(a), Some(b)) => compare.ensures((a, b), out),
        (None, None) => out == Ok(true),
        _ => out == Ok(false),
    },
{
    match (declared, observed) {
        (Some(a), Some(b)) => compare(a, b),
        (None, None) => Ok(true),
        _ => Ok(false),
    }
}

fn retained_key(key: &str, blob: bool, absent: bool, bytes: bool) -> (keep: bool)
    ensures keep == !(blob && !absent && !bytes &&
        (key@ == "sdk_alias"@ || key@ == "system_alias"@)),
{
    !(blob && !absent && !bytes && (key == "sdk_alias" || key == "system_alias"))
}

fn snapshot_variable(name: &str, null: bool, text: bool) -> (ok: bool)
    ensures ok == (name@.len() > 0 && (null || text)),
{
    !name.is_empty() && (null || text)
}

enum Alias<S, D> { System(S), Sdk(D), None }

fn snapshot_origin<S, D>(schema: Option<&str>, system: Option<S>, sdk: Option<D>)
    -> (out: Result<Alias<S, D>, &'static str>)
    ensures match (system, sdk) {
        (None, None) => out == Ok(Alias::None),
        (Some(s), _) => if snapshot_format_version(schema) == 3 && sdk.is_none() {
            out == Ok(Alias::System(s))
        } else { out == Err("E_INPUT_SNAPSHOT: system alias evidence requires a single v3 origin") },
        (None, Some(d)) => if snapshot_format_version(schema) == 3 {
            out == Ok(Alias::Sdk(d))
        } else { out == Err("E_INPUT_SNAPSHOT: SDK alias evidence requires v3") },
    },
{
    if let Some(s) = system {
        if !snapshot_uses_selector(schema) || sdk.is_some() {
            return Err("E_INPUT_SNAPSHOT: system alias evidence requires a single v3 origin");
        }
        return Ok(Alias::System(s));
    }
    if let Some(d) = sdk {
        if !snapshot_uses_selector(schema) {
            return Err("E_INPUT_SNAPSHOT: SDK alias evidence requires v3");
        }
        return Ok(Alias::Sdk(d));
    }
    Ok(Alias::None)
}

fn ensure_reader<S, F: FnOnce() -> Result<S, String>>(session: &mut Option<S>, start: F)
    -> (out: Result<(), String>)
    requires old(session).is_none() ==> start.requires(()),
    ensures
        old(session).is_some() ==> out.is_ok() && *final(session) == *old(session),
        old(session).is_none() ==> match out {
            Ok(()) => *final(session) matches Some(s) && start.ensures((), Ok(s)),
            Err(e) => final(session).is_none() && start.ensures((), Err(e)),
        },
        out.is_ok() ==> final(session).is_some(),
{
    if session.is_none() {
        *session = Some(start()?);
    }
    Ok(())
}

fn read_retained<P, T, C: FnOnce() -> Result<P, String>, R: FnOnce(P) -> Result<T, String>>(
    retained: Result<(), String>, checked: C, read: R,
) -> (out: Result<T, String>)
    requires retained.is_ok() ==> checked.requires(()),
        forall|p: P| #[trigger] checked.ensures((), Ok(p)) ==> read.requires((p,)),
    ensures match retained {
        Err(e) => out == Err::<T, String>(e),
        Ok(()) => exists|path: Result<P, String>| #[trigger] checked.ensures((), path) &&
            match path { Err(e) => out == Err::<T, String>(e), Ok(p) => read.ensures((p,), out) },
    },
{
    retained?;
    let path = checked();
    assert(checked.ensures((), path));
    read(path?)
}

fn check_blob(
    original: bool, observed: (String, u64), digest: &str, length: u64,
) -> (out: Result<Option<(String, u64)>, &'static str>)
    ensures out == if observed.0@ == digest@ && observed.1 == length { Ok(Some(observed)) }
        else if original { Err("E_INPUT_BLOB: original input differs") }
        else { Err("E_INPUT_BLOB: retained content identity mismatch") },
{
    if observed.0.as_str() != digest || observed.1 != length {
        return Err(if original { "E_INPUT_BLOB: original input differs" }
            else { "E_INPUT_BLOB: retained content identity mismatch" });
    }
    Ok(Some(observed))
}

fn retained_identity<'a, H, B>(
    retained: Retained<'a>, original: bool, hash: H, observe: B,
) -> (out: Result<Option<(String, u64)>, String>)
    where H: FnOnce(Vec<u8>) -> String, B: FnOnce(&'a str) -> Result<(String, u64), String>,
    requires forall|v: Vec<u8>| retained == Retained::Bytes(v) ==> #[trigger] hash.requires((v,)),
        forall|path: &'a str| (retained matches Retained::Blob { path: p, .. } && p == path)
            ==> #[trigger] observe.requires((path,)),
    ensures match retained {
        Retained::Absent => out == Ok(None),
        Retained::Bytes(v) => out matches Ok(Some((d, l))) && l == v.len() && hash.ensures((v,), d),
        Retained::Blob { path, digest, length } =>
            exists|seen: Result<(String, u64), String>| #[trigger] observe.ensures((path,), seen)
                && match seen {
                    Err(e) => out == Err(e),
                    Ok(pair) => if pair.0@ == digest@ && pair.1 == length { out == Ok(Some(pair)) }
                        else { out matches Err(e) && e@ == if original { "E_INPUT_BLOB: original input differs"@ }
                            else { "E_INPUT_BLOB: retained content identity mismatch"@ } },
                },
    },
{
    match retained {
        Retained::Absent => Ok(None),
        Retained::Bytes(bytes) => {
            let len = bytes.len() as u64;
            Ok(Some((hash(bytes), len)))
        }
        Retained::Blob { path, digest, length } => {
            let seen = observe(path);
            assert(observe.ensures((path,), seen));
            match check_blob(original, seen?, digest, length) {
                Ok(value) => Ok(value),
                Err(message) => Err(message.to_string()),
            }
        }
    }
}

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

// Collection assignments are already combined before intersection. A single
// unit also inherits its original base assignments after intersection.
fn collection_plans<'a, R, T, I>(base: bool, old: &'a R, new: &'a R, plans: T, intersect: I)
    -> (out: Result<(&'a R, T), String>)
    where I: FnOnce(T) -> Result<T, String>,
    requires base ==> intersect.requires((plans,)),
    ensures if base {
        match out {
            Err(e) => intersect.ensures((plans,), Err(e)),
            Ok((registry, result)) => registry == old && intersect.ensures((plans,), Ok(result)),
        }
    } else { out == Ok::<_, String>((new, plans)) },
{
    if base { Ok((old, intersect(plans)?)) } else { Ok((new, plans)) }
}

fn base_unit_plans<T, I, U>(current: T, prior: Option<T>, intersect: I, union: U)
    -> (out: T)
    where I: FnOnce(T) -> T, U: FnOnce(T, T) -> T,
    requires intersect.requires((current,)),
        forall|left: T, right: T| #[trigger] union.requires((left, right)),
    ensures match prior {
        None => intersect.ensures((current,), out),
        Some(old) => exists|filtered: T| #[trigger] intersect.ensures((current,), filtered)
            && union.ensures((filtered, old), out),
    },
{
    let selected = intersect(current);
    assert(intersect.ensures((current,), selected));
    match prior { Some(old) => union(selected, old), None => selected }
}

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
// verus-boundary eccc8b636e9f21ce13fead7307a73b0604635e7e939c95beede55014b5e14be5 Project raw JSON fields and decimal parsing into identity_header, endpoint_files, valid_length and check_identity_text.
fn check_effective_identity(evidence: &Value) -> Result<(), String> {
    let (schema, exact) = identity_header(
        evidence["schema"].as_str(),
        evidence.get("identity_schema").map(Value::as_str),
    )?;
    let endpoints = &evidence["endpoints"];
    super::transition::ordered_rows(&["base", "candidate"], (), |&name, ()| {
        let files = endpoint_files(exact, endpoints[name].get("files").map(Value::as_object))?;
        check_record((), files, |(), files| {
            super::transition::ordered_rows(&files.values().collect::<Vec<_>>(), (), |&file, ()| {
                check_record((), file.get("length"), |(), value| {
                    let decimal = value.as_str().filter(|_| exact).and_then(|text| {
                        text.parse::<u64>().ok().map(|n| (n, text == n.to_string()))
                    });
                    valid_length(exact, value.as_u64(), decimal)?;
                    Ok(())
                })
            })
        })
    })?;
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
// verus-boundary 7c495357d4daa8c2448ee92927b441ccb3a90d8e9218d1b406e8097ea3253365 Apply project_endpoints to native evidence, checking required keys in order, retaining project_file decisions and serializing the refreshed identity.
pub fn project_effective(
    evidence: &Value,
    old: &Registrations,
    new: &Registrations,
    scope: Option<&crate::wire::Scope>,
) -> Result<Value, String> {
    let input = start_projection(!evidence.is_null(), || {
        check_effective_identity(evidence).map(|()| evidence.clone())
    })?;
    let retired = std::cell::LazyCell::new(|| retired_machine_inputs(old, new));
    project_endpoints(
        input,
        || Value::Null,
        |mut projected, endpoint, base| {
            let required = endpoint_required_files(endpoint, old, new, scope)?;
            let files = projected["endpoints"][endpoint]["files"]
                .as_object_mut()
                .ok_or("effective input files missing")?;
            let keys = required.iter().collect::<Vec<_>>();
            super::transition::ordered_rows(&keys, (), |&id, ()| {
                admit_observation(
                    !missing_required_file(
                        files.contains_key(id),
                        base,
                        retired.contains(id.as_str()),
                    ),
                    || format!("missing effective input {endpoint}: {id}"),
                )
            })?;
            files.retain(|id, _| {
                project_file(required.contains(id), base, retired.contains(id.as_str()))
            });
            Ok(projected)
        },
        |mut projected| {
            projected["identity"] = json!(effective_identity(
                projected["schema"]
                    .as_str()
                    .ok_or("missing effective input schema")?,
                &projected["endpoints"],
                projected.get("identity_schema").is_some(),
            )?);
            Ok(projected)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 804f756aa8d5f39fae4e7c89f826b4ca981bf6534854dc54f845756cc4b42f9e Project collection scope into validation_mode before invoking endpoint validation.
pub fn validate(req: &Request, old: &Registrations, new: &Registrations) -> Result<Value, String> {
    validation_mode(
        matches!(req.scope, Some(crate::wire::Scope::Collect { .. })),
        |live| validate_inner(req, old, new, None, live),
    )
}
/// Routes is the selection owner. It checks collection coverage before preparing
/// the zero-business collection plan, without a registration/filemap cycle.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 17b92c96f3def4537335293de9dbf88aa398790593e1e1ce2576a2b973f9fb27 Supply ordered required IDs and retained JSON lookups to required_record and validate_pair.
pub fn validate_collection(
    req: &Request,
    old: &Registrations,
    new: &Registrations,
    selected: &std::collections::BTreeSet<String>,
) -> Result<Value, String> {
    let check = |endpoint: &str| {
        let required = collection_required_files(endpoint, old, new, selected, None)?;
        super::transition::ordered_rows(&required.iter().collect::<Vec<_>>(), (), |&id, ()| {
            required_record(
                true,
                false,
                req.observations["retained"][endpoint]["files"].get(id),
                || format!("{endpoint}: missing retained input {id}"),
            )?;
            Ok(())
        })
    };
    validate_pair(
        || check("base"),
        || check("candidate"),
        || validate(req, old, new),
    )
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
// verus-boundary 08a0854bf8e8c8b424ac2daa2d6be92ed5863d1a9f157a5d4084f694d996ea23 Supply JSON declarations, original bytes, alias and file observations to ordered_rows, check_record, evidence_step, read_source and publish_record. Carry the reader and caches between calls.
fn validate_endpoints(
    req: &Request,
    old: &Registrations,
    new: &Registrations,
    originals: Option<(&Value, Option<&crate::collection::ArtifactTransport>)>,
    live: bool,
    store: &mut RetainedInputs<'_>,
) -> Result<Value, String> {
    let skip = registration_only(
        new.filemap()["schema_version"] == 1,
        old.config()["schema_version"] == 1,
        new.config()["schema_version"] == 1,
        old.config()["environment"]["inputs"]
            .as_array()
            .is_some_and(Vec::is_empty),
        new.config()["environment"]["inputs"]
            .as_array()
            .is_some_and(Vec::is_empty),
        req.observations["retained"].is_null(),
    );
    input_stage(Value::Null, !skip, |_| {
        let retired = retired_machine_inputs(old, new);
        let (endpoints, _) = super::transition::ordered_rows(
            &[("base", &req.base, old), ("candidate", &req.candidate, new)],
            (serde_json::Map::new(), store),
            |&(name, endpoint, r), (mut endpoints, store)| {
                let cfg = r.config();
                let required = endpoint_required_files(name, old, new, req.scope.as_ref())?;
                let retained = &req.observations["retained"][name];
                admit_endpoint_snapshot_version(
                    cfg["schema_version"].as_u64(),
                    r.selection().is_some(),
                    retained["schema"].as_str(),
                )
                .map_err(|message| format!("{name}: {message}"))?;
                input_stage((), retained.get("schema").is_some(), |()| {
                    snapshot_shape(retained)?;
                    check_binding(
                        retained["schema"] == snapshot_schema_for(r),
                        retained["config_path"] == req.config_path,
                        retained["config_digest"] == r.source_config_digest,
                        snapshot_uses_selector(retained["schema"].as_str()),
                        retained["effective_config_path"] == r.effective_config_path(),
                        &retained["selection"] == r.selection().unwrap_or(&Value::Null),
                    )
                    .map_err(|message| format!("{name}: {message}"))
                })?;
                let files = cfg["environment"]["inputs"]
                    .as_array()
                    .ok_or("inputs missing")?;
                let strict_environment = new.filemap()["schema_version"] == 2;
                admit_observation(
                    crate::verified_readiness::endpoint_snapshot_matches(
                        retained.get("schema").is_some(),
                        files.len(),
                        strict_environment,
                        cfg["environment"]["inherit"].as_array().unwrap().len(),
                        retained["commit"].as_str(),
                        &endpoint.commit,
                    ),
                    || format!("{name}: retained input snapshot absent or wrong endpoint"),
                )?;
                let inherited = inherited_source(
                    retained.is_object().then(|| &retained["environment"]),
                    name == "candidate",
                    &req.observations["environment"]["inherited"],
                    &Value::Null,
                );
                let effective = environment(cfg, inherited);
                strict_environment_check(
                    strict_environment,
                    name == "candidate",
                    effective.as_ref(),
                    |e| format!("{name}: {e}"),
                    |env| {
                        validate_candidate_environment(
                            cfg,
                            env,
                            &req.observations["environment"],
                            matches!(req.scope, Some(crate::wire::Scope::Collect { .. })),
                        )
                    },
                )?;
                let keys = retained["files"]
                    .as_object()
                    .into_iter()
                    .flat_map(|rows| rows.keys())
                    .collect::<Vec<_>>();
                super::transition::ordered_rows(&keys, (), |&id, ()| {
                    admit_observation(first_match(files, |row| row["id"] == *id).is_some(), || {
                        format!("{name}: unregistered retained input {id}")
                    })
                })?;
                let (evidence, _, _, store) = super::transition::ordered_rows(
                    files,
                    (
                        BTreeMap::new(),
                        Sysroots::default(),
                        crate::sdk_alias::SdkLookup::default(),
                        store,
                    ),
                    |input, (evidence, mut sysroots, mut sdk, store)| {
                        let id = input["id"].as_str().unwrap();
                        let sysroot = input.get("relative_to_sysroot").is_some();
                        let sdk_alias = input.get("sdk_alias");
                        let label = location_label(
                            sysroot,
                            sdk_alias.is_some(),
                            || format!("{id} ({})", input["location"].as_str().unwrap()),
                            || id.to_owned(),
                        );
                        let retired_machine = retire_at_base(name == "base", retired.contains(id));
                        let record = required_record(
                            required.contains(id),
                            retired_machine,
                            retained["files"].get(id),
                            || format!("{name}: missing retained input {label}"),
                        )?;
                        let evidence = check_record(evidence, record, |evidence, value| {
                            admit_observation(
                                value.get("system_alias") == input.get("system_alias"),
                                || {
                                    format!(
                                        "{name}: retained Linux system alias differs from declaration: {label}"
                                    )
                                },
                            )?;
                            let sdk_matches = alias_matches(
                                sdk_alias,
                                value.get("sdk_alias"),
                                |declared, observed| {
                                    crate::sdk_alias::SdkAlias::matches_observation(
                                        declared,
                                        schema::string(&input["location"])?,
                                        observed,
                                        cfg["schema_version"] == 5,
                                    )
                                },
                            )?;
                            admit_observation(sdk_matches, || {
                                format!(
                                    "{name}: retained SDK alias differs from declaration: {label}"
                                )
                            })?;
                            let identity = store
                                .identity(value, originals)
                                .map_err(|e| format!("{name}: retained input {label}: {e}"))?;
                            // Verify the retained original above. A retired machine file is no
                            // longer an effective input even if this host has the same bytes.
                            let step = evidence_step(
                                cfg["schema_version"].as_u64(),
                                input["presence"] == "absent",
                                input["presence"] == "present",
                                input["sha256"].as_str(),
                                input["length"].as_u64(),
                                sysroot || input.get("system_alias").is_some(),
                                &identity,
                                retired_machine,
                                name == "candidate",
                                live,
                                required.contains(id),
                                matches!(req.scope, Some(crate::wire::Scope::Collect { .. })),
                            );
                            publish_record(
                                step,
                                evidence,
                                || {
                                    let path = Path::new(input["location"].as_str().unwrap());
                                    let path = req.candidate.root.join(path);
                                    let source = live_source(
                                        input.get("system_alias").is_some(),
                                        sdk_alias.is_some(),
                                        input.get("xcrun_tool").is_some(),
                                        sysroot,
                                    );
                                    let context =
                                        |e: String| format!("candidate input {label}: {e}");
                                    let env = || effective.as_ref().map_err(|e| context(e.clone()));
                                    let actual = read_source(
                                        source,
                                        || {
                                            crate::system_alias::observe(input)
                                                .map(Some)
                                                .map_err(context)
                                        },
                                        || {
                                            sdk.observe(&req.candidate.root, cfg, input, env()?)
                                                .map(|(_, image)| Some(image))
                                                .map_err(context)
                                        },
                                        || {
                                            crate::sdk_alias::selected_tool(
                                                &req.candidate.root,
                                                cfg,
                                                input,
                                                env()?,
                                            )
                                            .map(|(_, image)| Some(image))
                                            .map_err(context)
                                        },
                                        || {
                                            sysroots
                                                .member(
                                                    &req.candidate.root,
                                                    r,
                                                    input,
                                                    SysrootOrigin::Compiler(env()?),
                                                )
                                                .map(|(_, image)| Some(image))
                                                .map_err(context)
                                        },
                                        || {
                                            live_file(
                                                cfg["schema_version"].as_u64(),
                                                installed_input(&req.candidate.root, cfg, input)?
                                                    .map(|(_, image)| image),
                                                || observe_file(&path),
                                                || file_identity(&path),
                                            )
                                            .map_err(context)
                                        },
                                    )?;
                                    admit_observation(same_image(&actual, &identity), || {
                                        format!("candidate input changed: {label}")
                                    })
                                },
                                |mut evidence, presence| {
                                    let fact = match &identity {
                                        None => {
                                            json!({"presence":"absent","location":input["location"]})
                                        }
                                        Some((digest, length)) => {
                                            json!({"sha256":digest,"length":length,"location":input["location"]})
                                        }
                                    };
                                    let fact = super::apply_if(fact, presence, |mut fact| {
                                        fact["presence"] = json!("present");
                                        fact
                                    });
                                    evidence.insert(id.to_string(), fact);
                                    evidence
                                },
                                || {
                                    format!(
                                        "{name}: retained input digest/presence mismatch: {label}{}",
                                        if sysroot {
                                            " (requires matching length)"
                                        } else {
                                            ""
                                        }
                                    )
                                },
                            )
                        })?;
                        Ok((evidence, sysroots, sdk, store))
                    },
                )?;
                endpoints.insert(name.into(),json!({"commit":endpoint.commit,"environment":effective.ok(),"inherited":inherited,"files":evidence}));
                Ok((endpoints, store))
            },
        )?;
        effective_evidence(effective_schema(old, new), Value::Object(endpoints))
    })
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
