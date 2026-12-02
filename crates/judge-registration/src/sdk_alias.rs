//! SDK alias declarations, selected lookup and exact path observations.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// SDK aliases can occur at the terminal file or replace the selected SDK root with a sibling SDK.
pub fn sdk_alias_at_component(terminal: bool, selected_root: bool, sdk_sibling: bool) -> (allowed: bool)
    ensures allowed == (terminal || (selected_root && sdk_sibling)),
{
    terminal || (selected_root && sdk_sibling)
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{SdkAlias, SdkLookup};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{inputs, runner_session, schema, transition::Process};
    use serde::Deserialize;
    use serde_json::Value;
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs,
        path::{Path, PathBuf},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct SdkAlias {
        platform: String,
        sdk_root: String,
        resolved: String,
        links: Vec<Link>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Link {
        path: String,
        target: String,
    }

    fn normal(path: &str) -> bool {
        schema::relative_path(path).is_ok() && path.split('/').all(|part| !matches!(part, "" | "."))
    }

    fn absolute(path: &str) -> bool {
        path.strip_prefix('/').is_some_and(normal)
    }

    impl SdkAlias {
        pub(crate) fn parse(value: &Value) -> Result<Self, String> {
            let alias: Self = serde_json::from_value(value.clone())
                .map_err(|e| format!("invalid SDK alias declaration: {e}"))?;
            if !matches!(alias.platform.as_str(), "macos-aarch64" | "macos-x86_64")
                || !absolute(&alias.sdk_root)
                || !alias.sdk_root.ends_with(".sdk")
                || !absolute(&alias.resolved)
                || alias.links.is_empty()
                || alias.links.iter().any(|link| {
                    !absolute(&link.path) || !normal(&link.target) || link.target.contains('/')
                })
            {
                return Err(format!(
                    "invalid SDK alias declaration at {}",
                    alias.sdk_root
                ));
            }
            Ok(alias)
        }

        pub(crate) fn bind_platform(&self, selected: Option<&str>) -> Result<(), String> {
            if selected != Some(self.platform.as_str()) {
                return Err(format!(
                    "SDK platform mismatch at {}: declared {}, selected {}",
                    self.sdk_root,
                    self.platform,
                    selected.unwrap_or("<none>")
                ));
            }
            Ok(())
        }

        pub(crate) fn declaration(value: &Value, location: &str) -> Result<Self, String> {
            let alias = Self::parse(value)?;
            alias.walk(location, |_, _, _| Ok(()))?;
            Ok(alias)
        }

        // Apply only the declared sibling hops, at the selected SDK root or the terminal file.
        fn walk(
            &self,
            location: &str,
            mut check: impl FnMut(&Path, Option<&str>, bool) -> Result<(), String>,
        ) -> Result<PathBuf, String> {
            let logical = Path::new(location);
            let mut sdk_root = PathBuf::from(&self.sdk_root);
            if !absolute(location) || logical == sdk_root || !logical.starts_with(&sdk_root) {
                return Err(format!("SDK input outside selected SDK: {location}"));
            }
            let mut links = self.links.iter().peekable();
            let mut visited = BTreeSet::new();
            let mut components = logical.components().peekable();
            let mut path = PathBuf::new();
            while let Some(component) = components.next() {
                path.push(component);
                let terminal = components.peek().is_none();
                loop {
                    if visited.contains(&path) {
                        return Err(format!("repeated SDK alias path: {}", path.display()));
                    }
                    let link = links.next_if(|link| Path::new(&link.path) == path);
                    if let Some(link) = link {
                        if !super::sdk_alias_at_component(
                            terminal,
                            path == sdk_root,
                            link.target.ends_with(".sdk"),
                        ) {
                            return Err(format!("invalid SDK directory alias: {}", path.display()));
                        }
                    }
                    check(&path, link.map(|link| link.target.as_str()), terminal)?;
                    let Some(link) = link else { break };
                    visited.insert(path.clone());
                    path.set_file_name(&link.target);
                    if !terminal {
                        sdk_root.clone_from(&path);
                    }
                }
            }
            if let Some(link) = links.next() {
                return Err(format!("unobserved SDK alias: {}", link.path));
            }
            if path != Path::new(&self.resolved) {
                return Err(format!(
                    "SDK resolved path differs: expected {}, observed {}",
                    self.resolved,
                    path.display()
                ));
            }
            Ok(path)
        }

        fn resolve(&self, location: &str) -> Result<PathBuf, String> {
            self.walk(location, |path, target, terminal| {
                let fail = |message: &str| format!("{}: {message}", path.display());
                let metadata = fs::symlink_metadata(path).map_err(|e| fail(&e.to_string()))?;
                match target {
                    Some(target) => {
                        if !metadata.is_symlink() {
                            return Err(fail("declared SDK alias is no longer a symlink"));
                        }
                        let actual = fs::read_link(path).map_err(|e| fail(&e.to_string()))?;
                        if actual.as_os_str() != std::ffi::OsStr::new(target) {
                            return Err(fail(&format!(
                                "SDK alias target differs: expected {target}, observed {}",
                                actual.display()
                            )));
                        }
                    }
                    None if metadata.is_symlink() => return Err(fail("undeclared SDK symlink")),
                    None if terminal && !metadata.is_file() => {
                        return Err(fail("SDK input is not a regular file"));
                    }
                    None if !terminal && !metadata.is_dir() => {
                        return Err(fail("SDK path component is not a directory"));
                    }
                    None => {}
                }
                Ok(())
            })
        }
    }

    #[derive(Default)]
    pub(crate) struct SdkLookup(Option<String>);

    impl SdkLookup {
        pub(crate) fn observe(
            &mut self,
            root: &Path,
            config: &Value,
            input: &Value,
            environment: &BTreeMap<String, String>,
        ) -> Result<(String, u64), String> {
            let location = schema::string(&input["location"])?;
            let result = (|| {
                let alias = SdkAlias::parse(&input["sdk_alias"])?;
                let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
                alias.bind_platform(Some(&platform))?;
                if self.0.is_none() {
                    self.0 = Some(selected_sdk(root, config, environment)?);
                }
                let selected = self.0.as_deref().unwrap();
                if selected != alias.sdk_root {
                    return Err(format!(
                        "selected SDK differs: expected {}, observed {selected}",
                        alias.sdk_root
                    ));
                }
                let path = alias.resolve(location)?;
                let (digest, length) = inputs::observe_file(&path)?
                    .ok_or_else(|| format!("missing SDK input: {}", path.display()))?;
                alias.resolve(location)?;
                if input["sha256"].as_str() != Some(digest.as_str()) {
                    return Err(format!("SDK input digest differs: {}", path.display()));
                }
                Ok((digest, length))
            })();
            result.map_err(|error: String| format!("E_INPUT_SDK: {location}: {error}"))
        }
    }

    fn selected_sdk(
        root: &Path,
        config: &Value,
        environment: &BTreeMap<String, String>,
    ) -> Result<String, String> {
        const XCRUN: &str = "/usr/bin/xcrun";
        let (digest, _) = inputs::file_identity(Path::new(XCRUN))?;
        let probe_environment = environment
            .iter()
            .filter(|(key, _)| matches!(key.as_str(), "DEVELOPER_DIR" | "SDKROOT"))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        let (timeout, limit) = schema::protocol_limits(&config["protocol"])?;
        let args = ["--no-cache", "--sdk", "macosx", "--show-sdk-path"].map(str::to_owned);
        let record: Process = runner_session::record(
            root,
            XCRUN,
            &args,
            &probe_environment,
            timeout.min(30),
            limit.min(16384) as usize,
            &digest,
            &[],
        )?;
        if record.exit_code != 0 || record.failure.is_some() || !record.stderr.is_empty() {
            return Err(format!(
                "xcrun SDK lookup exited {} ({:?}): {}",
                record.exit_code, record.failure, record.stderr
            ));
        }
        let output = String::from_utf8(record.stdout_bytes).map_err(|error| error.to_string())?;
        let sdk = output.strip_suffix('\n').unwrap_or(&output);
        if !absolute(sdk) || !sdk.ends_with(".sdk") {
            return Err(format!("invalid SDK lookup output: {output:?}"));
        }
        if let Some(value) = environment.get("SDKROOT") {
            if !value.is_empty() && value != sdk {
                return Err(format!("SDKROOT {value:?} differs from selected SDK {sdk}"));
            }
        }
        Ok(sdk.to_owned())
    }
}
