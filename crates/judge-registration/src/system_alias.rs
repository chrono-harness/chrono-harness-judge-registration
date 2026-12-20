//! Resolve the exact system link chain described by a selected Linux input.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn system_alias_node(declared_link: bool, symlink: bool, terminal: bool, regular: bool, directory: bool) -> (allowed: bool)
    ensures allowed == (if declared_link { symlink } else { !symlink && (if terminal { regular } else { directory }) }),
{
    if declared_link { symlink } else { !symlink && (if terminal { regular } else { directory }) }
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{SystemAlias, observe};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{inputs, schema};
    use serde::Deserialize;
    use serde_json::Value;
    use std::{
        collections::VecDeque,
        fs,
        path::{Path, PathBuf},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct SystemAlias {
        platform: String,
        resolved: String,
        links: Vec<Link>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Link {
        path: String,
        target: String,
    }

    fn absolute(path: &str) -> bool {
        path.strip_prefix('/').is_some_and(|tail| {
            schema::relative_path(tail).is_ok()
                && tail.split('/').all(|part| !matches!(part, "" | "."))
        })
    }

    impl SystemAlias {
        pub(crate) fn parse(value: &Value, platform: Option<&str>) -> Result<Self, String> {
            let alias: Self = serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
            if alias.platform != "linux-x86_64"
                || platform != Some(&alias.platform)
                || !absolute(&alias.resolved)
                || alias.links.is_empty()
                // Linux path resolution follows at most 40 symbolic links per lookup.
                || alias.links.len() > 40
            {
                return Err("invalid Linux system alias platform, endpoint or link count".into());
            }
            for link in &alias.links {
                let target = link.target.strip_prefix('/').unwrap_or(&link.target);
                if !absolute(&link.path)
                    || target.split('/').any(|part| {
                        part.is_empty()
                            || (part != ".."
                                && (part == "." || schema::relative_path(part).is_err()))
                    })
                {
                    return Err(format!("invalid Linux system link: {}", link.path));
                }
            }
            Ok(alias)
        }

        pub(crate) fn walk(&self, location: &str, observe: bool) -> Result<PathBuf, String> {
            if !absolute(location) {
                return Err(format!("invalid Linux system input: {location}"));
            }
            let mut path = PathBuf::from("/");
            let mut parts: VecDeque<_> = location[1..].split('/').collect();
            let mut links = self.links.iter().peekable();
            while let Some(part) = parts.pop_front() {
                if part == ".." {
                    if !path.pop() {
                        return Err(format!("system link target goes above root: {location}"));
                    }
                    continue;
                }
                path.push(part);
                let link = links.next_if(|link| Path::new(&link.path) == path);
                if observe {
                    let info = fs::symlink_metadata(&path)
                        .map_err(|e| format!("{}: {e}", path.display()))?;
                    if !super::system_alias_node(
                        link.is_some(),
                        info.is_symlink(),
                        parts.is_empty(),
                        info.is_file(),
                        info.is_dir(),
                    ) {
                        return Err(format!(
                            "system alias declaration differs from node type: {}",
                            path.display()
                        ));
                    }
                    if let Some(link) = link {
                        let target =
                            fs::read_link(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                        if target.as_os_str().as_encoded_bytes() != link.target.as_bytes() {
                            return Err(format!("system link target changed: {}", path.display()));
                        }
                    }
                }
                if let Some(link) = link {
                    let target = if let Some(tail) = link.target.strip_prefix('/') {
                        path = PathBuf::from("/");
                        tail
                    } else {
                        path.pop();
                        &link.target
                    };
                    for component in target.split('/').rev() {
                        parts.push_front(component);
                    }
                }
            }
            if links.next().is_some() || path != Path::new(&self.resolved) {
                return Err(format!(
                    "system link chain differs from declared endpoint: {location}"
                ));
            }
            Ok(path)
        }
    }

    pub(crate) fn observe(input: &Value) -> Result<(String, u64), String> {
        let location = schema::string(&input["location"])?;
        let native = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
        let alias = SystemAlias::parse(&input["system_alias"], Some(&native))?;
        let path = alias.walk(location, true)?;
        let identity = inputs::observe_file(&path)?
            .ok_or_else(|| format!("{location}: missing system alias endpoint"))?;
        if input.get("sha256").is_some()
            && (Some(identity.0.as_str()) != input["sha256"].as_str()
                || Some(identity.1) != input["length"].as_u64())
        {
            return Err(format!(
                "{location}: system alias endpoint digest or length changed"
            ));
        }
        alias.walk(location, true)?;
        Ok(identity)
    }
}
