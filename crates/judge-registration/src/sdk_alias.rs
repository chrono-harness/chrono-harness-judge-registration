//! SDK alias declarations, selected lookup and exact path observations.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn sdk_header(portable:bool, nested:bool, platform:&str, root:bool, suffix:bool, resolved:bool, links:usize)
    -> (ok:bool)
    ensures ok==(!(portable && nested) && (platform@=="macos-aarch64"@ || platform@=="macos-x86_64"@)
        && root && suffix && resolved && links>0),
{
    !(portable && nested) && (platform=="macos-aarch64" || platform=="macos-x86_64")
        && root && suffix && resolved && links>0
}

fn sdk_path<N: FnOnce() -> bool, A: FnOnce() -> bool>(portable: bool, normal: N, absolute: A)
    -> (ok: bool)
    requires normal.requires(()), absolute.requires(()),
    ensures if portable { normal.ensures((), ok) } else { absolute.ensures((), ok) },
{
    if portable { normal() } else { absolute() }
}

fn sdk_link(path:bool,target:bool,nested:bool) -> (ok:bool)
    ensures ok==(path && target && !nested),
{ path && target && !nested }

fn observed_root<T>(value:T,absolute:bool) -> (out:Result<T,&'static str>)
    ensures out==if absolute {Ok(value)} else {Err("SDK observation requires an absolute SDK root")},
{
    if !absolute {return Err("SDK observation requires an absolute SDK root");}
    Ok(value)
}

fn select_root<T,F:FnOnce(T)->Result<T,String>>(state:T,absolute:bool,expand:F) -> (out:Result<T,String>)
    requires expand.requires((state,)),
    ensures if absolute {out==Ok(state)} else {expand.ensures((state,),out)},
{
    if absolute {Ok(state)} else {expand(state)}
}

fn sdk_platform(platform:&str,selected:Option<&str>) -> (ok:bool)
    ensures ok==(selected matches Some(s) && s@==platform@),
{ selected==Some(platform) }

/// The first component names the logical root only for current relative declarations.
fn sdk_member<'a>(current:bool, declared:&str, first:&str, suffix:&'a str)
    -> (member:Option<&'a str>)
    ensures member == if current && declared@ == first@ {Some(suffix)} else {None},
{
    if current && declared == first {Some(suffix)} else {None}
}

fn walk_input(valid:bool,root:bool,within:bool) -> (ok:bool)
    ensures ok==(valid && !root && within),
{ valid && !root && within }

fn sdk_hop(repeated:bool,terminal:bool,root:bool,sibling:Option<bool>) -> (out:Result<(),&'static str>)
    ensures out==if repeated {Err("repeated SDK alias path")}
        else if sibling.is_some() && !terminal && !(root && sibling.unwrap()) {Err("invalid SDK directory alias")}
        else {Ok(())},
{
    if repeated {return Err("repeated SDK alias path");}
    if let Some(sdk)=sibling {
        if !sdk_alias_at_component(terminal,root,sdk) {return Err("invalid SDK directory alias");}
    }
    Ok(())
}

// A failed hop must not trigger filesystem inspection or return a link to follow.
fn checked_hop<T: Copy, E, C>(link: Option<T>, allowed: Result<(), &'static str>, fail: E, inspect: C)
    -> (out: Result<Option<T>, String>)
    where E: FnOnce(&'static str) -> String, C: FnOnce(Option<T>) -> Result<(), String>,
    requires forall|s:&'static str| #[trigger] fail.requires((s,)), inspect.requires((link,)),
    ensures match allowed {
        Err(s) => out matches Err(e) && fail.ensures((s,), e),
        Ok(()) => match out {
            Err(e) => inspect.ensures((link,), Err(e)),
            Ok(selected) => selected == link && exists|r:Result<(),String>|
                r.is_ok() && #[trigger] inspect.ensures((link,), r),
        },
    },
{
    if let Err(reason) = allowed { return Err(fail(reason)); }
    let observed = inspect(link);
    assert(inspect.ensures((link,), observed));
    observed?;
    Ok(link)
}

fn update_root<T,F:FnOnce()->T>(root:&mut T,terminal:bool,update:F)
    requires update.requires(()),
    ensures if terminal {*final(root)==*old(root)} else {update.ensures((),*final(root))},
{ if !terminal {*root=update();} }

fn finish_walk<T,L,U:FnOnce(L)->String,M:FnOnce()->String>(path:T,left:Option<L>,equal:bool,unused:U,mismatch:M)
    -> (out:Result<T,String>)
    requires forall|l:L| unused.requires((l,)),mismatch.requires(()),
    ensures match left {
        Some(l)=>out.is_err() && unused.ensures((l,),out->Err_0),
        None=>if equal {out==Ok(path)} else {out.is_err() && mismatch.ensures((),out->Err_0)},
    },
{
    if let Some(link)=left {return Err(unused(link));}
    if !equal {return Err(mismatch());}
    Ok(path)
}

fn inspect_node<T,F:FnOnce(T)->Result<(),String>,D:FnOnce(&'static str)->String>(
    target:Option<T>,symlink:bool,terminal:bool,regular:bool,directory:bool,read:F,fail:D)
    -> (out:Result<(),String>)
    requires forall|t:T| read.requires((t,)),forall|s:&'static str| fail.requires((s,)),
    ensures match target {
        Some(t)=>if symlink {read.ensures((t,),out)}
            else {out.is_err() && fail.ensures(("declared SDK alias is no longer a symlink",),out->Err_0)},
        None=>if symlink {out.is_err() && fail.ensures(("undeclared SDK symlink",),out->Err_0)}
            else if terminal && !regular {out.is_err() && fail.ensures(("SDK input is not a regular file",),out->Err_0)}
            else if !terminal && !directory {out.is_err() && fail.ensures(("SDK path component is not a directory",),out->Err_0)}
            else {out==Ok(())},
    },
{
    if let Some(t)=target {
        if !symlink {return Err(fail("declared SDK alias is no longer a symlink"));}
        return read(t);
    }
    if symlink {return Err(fail("undeclared SDK symlink"));}
    if terminal && !regular {return Err(fail("SDK input is not a regular file"));}
    if !terminal && !directory {return Err(fail("SDK path component is not a directory"));}
    Ok(())
}

fn require_sdk<T,F:FnOnce()->String>(value:T,valid:bool,error:F) -> (out:Result<T,String>)
    requires error.requires(()),
    ensures if valid {out==Ok(value)} else {out.is_err() && error.ensures((),out->Err_0)},
{
    if !valid {return Err(error());}
    Ok(value)
}

fn cached_sdk<F:FnOnce()->Result<String,String>>(slot:&mut Option<String>,lookup:F) -> (out:Result<(),String>)
    requires lookup.requires(()),
    ensures if old(slot).is_some() {out==Ok(()) && *final(slot)==*old(slot)}
        else {match out {
            Ok(())=>final(slot).is_some() && lookup.ensures((),Ok::<String,String>(final(slot)->Some_0)),
            Err(e)=>final(slot).is_none() && lookup.ensures((),Err::<String,String>(e)),
        }},
{
    if slot.is_none() { *slot=Some(lookup()?); }
    Ok(())
}

fn recheck_sdk<P,R:FnOnce()->Result<P,String>,M:FnOnce()->String>(
    identity:(String,u64),v5:bool,expected:Option<&str>,recheck:R,mismatch:M)
    -> (out:Result<(String,u64),String>)
    requires recheck.requires(()),mismatch.requires(()),
    ensures (out.is_err() && recheck.ensures((),Err::<P,String>(out->Err_0))) ||
        ((exists|p:P| #[trigger] recheck.ensures((),Ok::<P,String>(p))) &&
        if v5 || (expected matches Some(d) && d@==identity.0@) {out==Ok(identity)}
        else {out.is_err() && mismatch.ensures((),out->Err_0)}),
{
    let observed=recheck()?;
    assert(recheck.ensures((),Ok::<P,String>(observed)));
    if !v5 && expected!=Some(identity.0.as_str()) {return Err(mismatch());}
    Ok(identity)
}

fn selection<S:FnOnce()->String,M:FnOnce(&str)->String>(sdk:&str,suffix:bool,configured:Option<&str>,invalid:S,mismatch:M)
    -> (out:Result<(),String>)
    requires invalid.requires(()),forall|s:&str| mismatch.requires((s,)),
    ensures if !suffix {out.is_err() && invalid.ensures((),out->Err_0)}
        else {match configured {
            Some(s) if s@!=""@ && s@!=sdk@=>out.is_err() && mismatch.ensures((s,),out->Err_0),
            _=>out==Ok(()),
        }},
{
    if !suffix {return Err(invalid());}
    if let Some(value)=configured {
        if value!="" && value!=sdk {return Err(mismatch(value));}
    }
    Ok(())
}

fn xcode_tool(macos:bool,name:&str) -> (ok:bool)
    ensures ok==(macos && (name@=="clang"@ || name@=="ld"@)),
{ macos && (name=="clang" || name=="ld") }

fn probe_key(key:&str) -> (allowed:bool)
    ensures allowed==(key@=="DEVELOPER_DIR"@ || key@=="SDKROOT"@),
{ key=="DEVELOPER_DIR" || key=="SDKROOT" }

fn lookup_success(status:i32,failure:bool,empty_stderr:bool) -> (ok:bool)
    ensures ok==(status==0 && !failure && empty_stderr),
{ status==0 && !failure && empty_stderr }

/// SDK aliases can occur at the terminal file or replace the selected SDK root with a sibling SDK.
pub fn sdk_alias_at_component(terminal: bool, selected_root: bool, sdk_sibling: bool) -> (allowed: bool)
    ensures allowed == (terminal || (selected_root && sdk_sibling)),
{
    terminal || (selected_root && sdk_sibling)
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{SdkAlias, SdkLookup, selected_tool};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{inputs, runner_session, schema, transition::Process};
    use serde::{Deserialize, Serialize};
    use serde_json::Value;
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs,
        path::{Path, PathBuf},
    };

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct SdkAlias {
        platform: String,
        sdk_root: String,
        resolved: String,
        links: Vec<Link>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Link {
        path: String,
        target: String,
    }

    // verus-boundary b7084004ebd0e74a8a1b3d325f472641bdfdb0bf237aa556e21466c945e45682 Supply a native relative path to the existing literal spelling and component validator.
    fn normal(path: &str) -> bool {
        schema::literal_path(path).is_ok()
    }

    // verus-boundary b439a2187f679e524e77510c4f95cff6d461b3972736bdd3f73db80688122a57 Strip one native root slash before validating the remaining literal path.
    fn absolute(path: &str) -> bool {
        path.strip_prefix('/').is_some_and(normal)
    }

    impl SdkAlias {
        // verus-boundary 000db46e1e3255992d3b90f21af634f8fe5294995eacc78f28b9451ececd151f Decode SDK fields and literal path observations for sdk_path, sdk_header and declared_links.
        pub(crate) fn parse(value: &Value) -> Result<Self, String> {
            let alias: Self = serde_json::from_value(value.clone())
                .map_err(|e| format!("invalid SDK alias declaration: {e}"))?;
            let portable = !alias.sdk_root.starts_with('/');
            let valid_path =
                |path: &str| super::sdk_path(portable, || normal(path), || absolute(path));
            let header = super::sdk_header(
                portable,
                alias.sdk_root.contains('/'),
                &alias.platform,
                valid_path(&alias.sdk_root),
                alias.sdk_root.ends_with(".sdk"),
                valid_path(&alias.resolved),
                alias.links.len(),
            );
            crate::system_alias::declared_links(
                header,
                &alias.links,
                |link| {
                    super::sdk_link(
                        valid_path(&link.path),
                        normal(&link.target),
                        link.target.contains('/'),
                    )
                },
                |_| format!("invalid SDK alias declaration at {}", alias.sdk_root),
            )?;
            Ok(alias)
        }

        // verus-boundary d91dc613b2f9aed296fdcacb3f194a2a5652709dc15ae43cf0868ebabb6e4bc5 Pass the parsed declaration and native path form to observed_root.
        pub(crate) fn observation(value: &Value) -> Result<Self, String> {
            let alias = Self::parse(value)?;
            let absolute = absolute(&alias.sdk_root);
            Ok(super::observed_root(alias, absolute)?)
        }

        // verus-boundary 1077f3a3dba0d5e6b1cdaa4b8aedd64fc92ea935f8450463ef59ed575f57df55 Supply OS path components to sdk_member and expand relative SDK paths under select_root.
        fn at_root(
            self,
            location: &str,
            selected: &str,
            current: bool,
        ) -> Result<(Self, String), String> {
            super::require_sdk((), absolute(selected) && selected.ends_with(".sdk"), || {
                format!("invalid selected SDK: {selected}")
            })?;
            let is_absolute = self.sdk_root.starts_with('/');
            let (alias, location) = super::select_root(
                (self, location.to_owned()),
                is_absolute,
                |(mut alias, location)| {
                    let parent = Path::new(selected)
                        .parent()
                        .ok_or("missing selected SDK parent")?;
                    let declared = alias.sdk_root.clone();
                    let expand = |path: &str| {
                        let (first, suffix) = path.split_once('/').unwrap_or((path, ""));
                        match super::sdk_member(current, &declared, first, suffix) {
                            Some("") => selected.to_owned(),
                            Some(member) => format!("{selected}/{member}"),
                            None => parent.join(path).to_string_lossy().into_owned(),
                        }
                    };
                    alias.sdk_root = expand(&alias.sdk_root);
                    alias.resolved = expand(&alias.resolved);
                    for link in &mut alias.links {
                        link.path = expand(&link.path);
                    }
                    Ok((alias, expand(&location)))
                },
            )?;
            super::require_sdk((), alias.sdk_root == selected, || {
                format!(
                    "selected SDK differs: expected {}, observed {selected}",
                    alias.sdk_root
                )
            })?;
            Ok((alias, location))
        }

        // verus-boundary 7faab33f02965da5ef30ab4f9a5ec200eb87e2283266e47d9a7b9a9f55ef1855 Rebase the checked declaration and compare its serialized JSON with the supplied observation.
        pub(crate) fn matches_observation(
            declared: &Value,
            location: &str,
            observed: &Value,
            current: bool,
        ) -> Result<bool, String> {
            let selected = Self::observation(observed)?;
            let (expected, actual_location) = Self::declaration(declared, location)?.at_root(
                location,
                &selected.sdk_root,
                current,
            )?;
            expected.walk(&actual_location, |_, _, _| Ok(()))?;
            Ok(serde_json::json!(expected) == *observed)
        }

        // verus-boundary 75631a2db26618d8bbbbd618a8cde74d38f09cb30cfb6504d9fe13fb7dd748dc Render native mismatch details for sdk_platform and require_sdk.
        pub(crate) fn bind_platform(&self, selected: Option<&str>) -> Result<(), String> {
            super::require_sdk((), super::sdk_platform(&self.platform, selected), || {
                format!(
                    "SDK platform mismatch at {}: declared {}, selected {}",
                    self.sdk_root,
                    self.platform,
                    selected.unwrap_or("<none>")
                )
            })
        }

        // verus-boundary c76891c6e88ef0f059aa08cb9258b275280e106aa4a217ce910b42ee084b6b76 Deserialize the declaration and invoke the shared walker without filesystem observation.
        pub(crate) fn declaration(value: &Value, location: &str) -> Result<Self, String> {
            let alias = Self::parse(value)?;
            alias.walk(location, |_, _, _| Ok(()))?;
            Ok(alias)
        }

        // Apply only the declared sibling hops, at the selected SDK root or the terminal file.
        // verus-boundary de3a80e868fcf5dfe26ce6631ecb4749a75ad64334b86bb55406b9965a74df2e Supply OS components, visited paths and native checks to next_link, sdk_hop, checked_hop, update_root and finish_walk.
        fn walk(
            &self,
            location: &str,
            mut check: impl FnMut(&Path, Option<&str>, bool) -> Result<(), String>,
        ) -> Result<PathBuf, String> {
            let logical = Path::new(location);
            let mut sdk_root = PathBuf::from(&self.sdk_root);
            let valid = super::sdk_path(
                !self.sdk_root.starts_with('/'),
                || normal(location),
                || absolute(location),
            );
            super::require_sdk(
                (),
                super::walk_input(valid, logical == sdk_root, logical.starts_with(&sdk_root)),
                || format!("SDK input outside selected SDK: {location}"),
            )?;
            let mut links = self.links.as_slice();
            let mut visited = BTreeSet::new();
            let mut components = logical.components().peekable();
            let mut path = PathBuf::new();
            while let Some(component) = components.next() {
                path.push(component);
                let terminal = components.peek().is_none();
                loop {
                    let (link, remaining) =
                        crate::system_alias::next_link(links, |link| Path::new(&link.path) == path);
                    let allowed = super::sdk_hop(
                        visited.contains(&path),
                        terminal,
                        path == sdk_root,
                        link.map(|l| l.target.ends_with(".sdk")),
                    );
                    let Some(link) = super::checked_hop(
                        link,
                        allowed,
                        |reason| format!("{reason}: {}", path.display()),
                        |selected| check(&path, selected.map(|l| l.target.as_str()), terminal),
                    )?
                    else {
                        break;
                    };
                    links = remaining;
                    visited.insert(path.clone());
                    path.set_file_name(&link.target);
                    super::update_root(&mut sdk_root, terminal, || path.clone());
                }
            }
            let exact = path == Path::new(&self.resolved);
            super::finish_walk(
                (),
                links.first(),
                exact,
                |link| format!("unobserved SDK alias: {}", link.path),
                || {
                    format!(
                        "SDK resolved path differs: expected {}, observed {}",
                        self.resolved,
                        path.display()
                    )
                },
            )?;
            Ok(path)
        }

        // verus-boundary 7a362e78ea54a12e23e7e59f4fd385e5087db99b88b7cd0e634ad100589a87b7 Supply symlink metadata, read_link bytes and path diagnostics to inspect_node and require_sdk.
        fn resolve(&self, location: &str) -> Result<PathBuf, String> {
            self.walk(location, |path, target, terminal| {
                let fail = |message: &str| format!("{}: {message}", path.display());
                let metadata = fs::symlink_metadata(path).map_err(|e| fail(&e.to_string()))?;
                super::inspect_node(
                    target,
                    metadata.is_symlink(),
                    terminal,
                    metadata.is_file(),
                    metadata.is_dir(),
                    |target| {
                        let actual = fs::read_link(path).map_err(|e| fail(&e.to_string()))?;
                        super::require_sdk(
                            (),
                            actual.as_os_str() == std::ffi::OsStr::new(target),
                            || {
                                fail(&format!(
                                    "SDK alias target differs: expected {target}, observed {}",
                                    actual.display()
                                ))
                            },
                        )
                    },
                    fail,
                )
            })
        }
    }

    #[derive(Default)]
    pub(crate) struct SdkLookup(Option<String>);

    impl SdkLookup {
        // verus-boundary c5399efe85c2912bae9ca3fd21fab098869e3d3a7b8aa20064781acd8b8ab972 Read native file identity between alias walks, using cached_sdk and recheck_sdk for selection and digest admission.
        pub(crate) fn observe(
            &mut self,
            root: &Path,
            config: &Value,
            input: &Value,
            environment: &BTreeMap<String, String>,
        ) -> Result<(Value, (String, u64)), String> {
            let location = schema::string(&input["location"])?;
            let result = (|| {
                let alias = SdkAlias::parse(&input["sdk_alias"])?;
                let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
                alias.bind_platform(Some(&platform))?;
                super::cached_sdk(&mut self.0, || selected_sdk(root, config, environment))?;
                let selected = self.0.as_deref().unwrap();
                let (alias, location) =
                    alias.at_root(location, selected, config["schema_version"] == 5)?;
                let path = alias.resolve(&location)?;
                let (digest, length) = inputs::observe_file(&path)?
                    .ok_or_else(|| format!("missing SDK input: {}", path.display()))?;
                let identity = super::recheck_sdk(
                    (digest, length),
                    config["schema_version"] == 5,
                    input["sha256"].as_str(),
                    || alias.resolve(&location),
                    || format!("SDK input digest differs: {}", path.display()),
                )?;
                Ok((serde_json::json!(alias), identity))
            })();
            result.map_err(|error: String| format!("E_INPUT_SDK: {location}: {error}"))
        }
    }

    // verus-boundary 3c76356df98ac630811d3a3e90296325c0854f0031e1f933a9ac902d83c972ce Supply xcrun output and the optional SDKROOT environment entry to selection.
    fn selected_sdk(
        root: &Path,
        config: &Value,
        environment: &BTreeMap<String, String>,
    ) -> Result<String, String> {
        let sdk = xcrun(root, config, environment, &["--show-sdk-path"])?;
        super::selection(
            &sdk,
            sdk.ends_with(".sdk"),
            environment.get("SDKROOT").map(String::as_str),
            || format!("invalid SDK lookup output: {sdk:?}"),
            |value| format!("SDKROOT {value:?} differs from selected SDK {sdk}"),
        )?;
        Ok(sdk)
    }

    // verus-boundary d336aa1dc3841b5100c99004c6249856a477c192bdb99aff43878e32ce6cdf26 Observe platform, selected file and digest for xcode_tool and require_sdk.
    pub(crate) fn selected_tool(
        root: &Path,
        config: &Value,
        input: &Value,
        environment: &BTreeMap<String, String>,
    ) -> Result<(PathBuf, (String, u64)), String> {
        let name = schema::string(&input["location"])?;
        if !super::xcode_tool(cfg!(target_os = "macos"), name) {
            return Err(format!("unsupported Xcode tool or platform: {name}"));
        }
        let path = PathBuf::from(xcrun(root, config, environment, &["--find", name])?);
        super::require_sdk((), path.ends_with(name), || {
            format!("xcrun selected unexpected {name} path: {}", path.display())
        })?;
        let identity = inputs::observe_file(&path)?
            .ok_or_else(|| format!("missing Xcode tool: {}", path.display()))?;
        super::require_sdk(
            (),
            config["schema_version"] == 5 || input["sha256"] == identity.0,
            || format!("Xcode tool digest differs: {}", path.display()),
        )?;
        Ok((path, identity))
    }

    // verus-boundary 904a7249974a256ae3f55eac909503d1b7fa9a17610cee0e0fdb5a11735f99bf Bind the process protocol, output decoding and native limits to probe_key and lookup_success.
    fn xcrun(
        root: &Path,
        config: &Value,
        environment: &BTreeMap<String, String>,
        query: &[&str],
    ) -> Result<String, String> {
        const XCRUN: &str = "/usr/bin/xcrun";
        let (digest, _) = inputs::file_identity(Path::new(XCRUN))?;
        let probe_environment = environment
            .iter()
            .filter(|(key, _)| super::probe_key(key))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        let (timeout, limit) = schema::protocol_limits(&config["protocol"])?;
        let args = ["--no-cache", "--sdk", "macosx"]
            .into_iter()
            .chain(query.iter().copied())
            .map(str::to_owned)
            .collect::<Vec<_>>();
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
        if !super::lookup_success(
            record.exit_code,
            record.failure.is_some(),
            record.stderr.is_empty(),
        ) {
            return Err(format!(
                "xcrun SDK lookup exited {} ({:?}): {}",
                record.exit_code, record.failure, record.stderr
            ));
        }
        let output = String::from_utf8(record.stdout_bytes).map_err(|error| error.to_string())?;
        let path = output.strip_suffix('\n').unwrap_or(&output);
        super::require_sdk((), absolute(path), || {
            format!("invalid xcrun lookup output: {output:?}")
        })?;
        Ok(path.to_owned())
    }
}
