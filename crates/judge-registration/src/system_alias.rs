//! Resolve the exact system link chain described by a selected Linux input.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn parent_component<F:FnOnce()->bool>(part:&str,pop:F) -> (out:Result<bool,()>)
    requires pop.requires(()),
    ensures if part@!=".."@ {out==Ok(false)} else {
        (out==Ok(true) && pop.ensures((),true)) || (out==Err(()) && pop.ensures((),false))
    },
{
    if part!=".." {return Ok(false);}
    if !pop() {return Err(());}
    Ok(true)
}

fn expand_target<'a,S,A:FnOnce(S)->S,R:FnOnce(S)->S>(state:S,full:&'a str,tail:Option<&'a str>,reset:A,pop:R)
    -> (out:(S,&'a str))
    requires reset.requires((state,)),pop.requires((state,)),
    ensures match tail {
        Some(relative)=>out.1==relative && reset.ensures((state,),out.0),
        None=>out.1==full && pop.ensures((state,),out.0),
    },
{
    match tail {Some(relative)=>(reset(state),relative),None=>(pop(state),full)}
}

fn observe_node<T,M,F,D>(observe:bool,link:Option<T>,terminal:bool,metadata:M,read:F,mismatch:D)
    -> (out:Result<(),String>)
    where M:FnOnce()->Result<(bool,bool,bool),String>,F:FnOnce(T)->Result<(),String>,D:FnOnce()->String,
    requires metadata.requires(()),forall|t:T| read.requires((t,)),mismatch.requires(()),
    ensures if !observe {out==Ok(())} else {
        (out.is_err() && metadata.ensures((),Err::<(bool,bool,bool),String>(out->Err_0))) ||
        exists|row:(bool,bool,bool)| #[trigger] metadata.ensures((),Ok::<(bool,bool,bool),String>(row)) &&
        match link {
            Some(t) if row.0=>read.ensures((t,),out),
            None if !row.0 && (if terminal {row.1} else {row.2})=>out==Ok(()),
            _=>out.is_err() && mismatch.ensures((),out->Err_0),
        }
    },
{
    if !observe {return Ok(());}
    let info=metadata()?;
    assert(metadata.ensures((),Ok::<(bool,bool,bool),String>(info)));
    if !system_alias_node(link.is_some(),info.0,terminal,info.1,info.2) {return Err(mismatch());}
    match link {Some(t)=>read(t),None=>Ok(())}
}

pub fn system_alias_node(declared_link: bool, symlink: bool, terminal: bool, regular: bool, directory: bool) -> (allowed: bool)
    ensures allowed == (if declared_link { symlink } else { !symlink && (if terminal { regular } else { directory }) }),
{
    if declared_link { symlink } else { !symlink && (if terminal { regular } else { directory }) }
}

// Linux follows at most 40 symbolic links during one lookup.
fn valid_header(platform: &str, selected: Option<&str>, absolute: bool, count: usize)
    -> (ok: bool)
    ensures ok == (platform@ == "linux-x86_64"@ && (selected matches Some(s) && s@ == platform@)
        && absolute && 1 <= count <= 40),
{
    platform == "linux-x86_64" && selected == Some(platform) && absolute && count > 0 && count <= 40
}

fn target_part(part: &str, relative: bool) -> (ok: bool)
    ensures ok == (part@ == ".."@ || (part@ != ""@ && part@ != "."@ && relative)),
{
    part == ".." || (part != "" && part != "." && relative)
}

fn first_bad_link<T, F>(links: &[T], check: F) -> (bad: Option<&T>)
    where F: Fn(&T) -> bool,
    requires forall|i: int| 0 <= i < links.len() ==> #[trigger] check.requires((&links[i],)),
    ensures match bad {
        None => forall|i: int| 0 <= i < links.len() ==> #[trigger] check.ensures((&links[i],), true),
        Some(link) => exists|i: int| 0 <= i < links.len() && link == &links[i]
            && #[trigger] check.ensures((&links[i],), false)
            && forall|j: int| 0 <= j < i ==> #[trigger] check.ensures((&links[j],), true),
    },
{
    for i in 0..links.len()
        invariant
            forall|j: int| 0 <= j < links.len() ==> #[trigger] check.requires((&links[j],)),
            forall|j: int| 0 <= j < i ==> #[trigger] check.ensures((&links[j],), true),
    {
        if !check(&links[i]) {
            assert(check.ensures((&links[i as int],), false));
            return Some(&links[i]);
        }
    }
    None
}

fn system_link<F: Fn(&&str) -> bool>(absolute: bool, parts: &[&str], check: F) -> (ok: bool)
    requires forall|r:&&str| #[trigger] check.requires((r,)),
    ensures if ok {
        absolute && forall|i:int| 0 <= i < parts.len() ==> #[trigger] check.ensures((&parts[i],), true)
    } else {
        !absolute || exists|i:int| 0 <= i < parts.len() && #[trigger] check.ensures((&parts[i],), false)
    },
{
    absolute && first_bad_link(parts, check).is_none()
}

pub(crate) fn declared_links<T, F, E>(valid: bool, links: &[T], check: F, invalid: E)
    -> (out: Result<(), String>)
    where F: Fn(&T) -> bool, E: FnOnce(Option<&T>) -> String,
    requires forall|r:&T| #[trigger] check.requires((r,)),
        forall|r:Option<&T>| #[trigger] invalid.requires((r,)),
    ensures if !valid { out matches Err(e) && invalid.ensures((None,), e) }
        else { match out {
            Ok(()) => forall|i:int| 0 <= i < links.len() ==> #[trigger] check.ensures((&links[i],), true),
            Err(e) => exists|i:int| 0 <= i < links.len() && #[trigger] check.ensures((&links[i],), false)
                && invalid.ensures((Some(&links[i]),), e)
                && forall|j:int| 0 <= j < i ==> #[trigger] check.ensures((&links[j],), true),
        } },
{
    if !valid { return Err(invalid(None)); }
    match first_bad_link(links, check) {
        Some(link) => Err(invalid(Some(link))),
        None => Ok(()),
    }
}

// A later declaration cannot stand in for the next expected link.
pub(crate) fn next_link<T, F: FnOnce(&T) -> bool>(links: &[T], same: F)
    -> (out: (Option<&T>, &[T]))
    requires links.len() > 0 ==> same.requires((&links[0],)),
    ensures if links.len() == 0 { out == (None, links) } else {
        (same.ensures((&links[0],), false) && out == (None, links))
        || (same.ensures((&links[0],), true) && out.0 == Some(&links[0])
            && out.1@ == links@.skip(1))
    },
{
    if let Some((head, tail)) = links.split_first() {
        if same(head) { return (Some(head), tail); }
    }
    (None, links)
}

fn target_matches(bytes: &[u8], expected: &[u8]) -> (same: bool)
    ensures same == (bytes@ == expected@),
{
    if bytes.len() != expected.len() { return false; }
    assert(bytes@.take(expected@.len() as int) =~= bytes@);
    super::verified_path_components::has_byte_prefix(bytes, expected)
}

fn check_target<F: FnOnce() -> String>(actual: &[u8], expected: &[u8], changed: F)
    -> (out: Result<(), String>)
    requires changed.requires(()),
    ensures if actual@ == expected@ { out == Ok(()) }
        else { out matches Err(e) && changed.ensures((), e) },
{
    if target_matches(actual, expected) { Ok(()) } else { Err(changed()) }
}

// Pop from the end. All components of a link target precede the pending suffix.
fn push_target<'a>(pending: &mut Vec<&'a str>, parts: &[&'a str])
    ensures
        final(pending)@.len() == old(pending)@.len() + parts.len(),
        forall|i:int| 0 <= i < old(pending)@.len() ==>
            #[trigger] final(pending)@[i] == old(pending)@[i],
        forall|i:int| 0 <= i < parts.len() ==>
            #[trigger] final(pending)@[old(pending)@.len() + i] == parts[parts.len()-1-i],
{
    for i in 0..parts.len()
        invariant
            pending@.len() == old(pending)@.len() + i,
            forall|j:int| 0 <= j < old(pending)@.len() ==>
                #[trigger] pending@[j] == old(pending)@[j],
            forall|j:int| 0 <= j < i ==>
                #[trigger] pending@[old(pending)@.len() + j] == parts[parts.len()-1-j],
    {
        pending.push(parts[parts.len() - 1 - i]);
    }
}

fn require_path<F: FnOnce() -> String>(absolute: bool, invalid: F) -> (out: Result<(), String>)
    requires invalid.requires(()),
    ensures if absolute { out == Ok(()) } else { out matches Err(e) && invalid.ensures((), e) },
{
    if !absolute { return Err(invalid()); }
    Ok(())
}

fn endpoint<P, F: FnOnce() -> String>(path: P, remaining: bool, exact: bool, mismatch: F)
    -> (out: Result<P, String>)
    requires mismatch.requires(()),
    ensures if !remaining && exact { out == Ok(path) }
        else { out matches Err(e) && mismatch.ensures((), e) },
{
    if remaining || !exact { return Err(mismatch()); }
    Ok(path)
}

spec fn matches_identity(identity: (String, u64), expected: Option<Option<&str>>, length: Option<u64>) -> bool {
    match expected {
        None => true,
        Some(Some(digest)) => digest@ == identity.0@ && length == Some(identity.1),
        Some(None) => false,
    }
}

fn checked_identity<P, F>(
    identity: (String, u64), expected: Option<Option<&str>>, length: Option<u64>,
    mismatch: impl FnOnce() -> String, recheck: F,
) -> (out: Result<(String, u64), String>)
    where F: FnOnce() -> Result<P, String>,
    requires
        !matches_identity(identity, expected, length) ==> mismatch.requires(()),
        matches_identity(identity, expected, length) ==> recheck.requires(()),
    ensures if !matches_identity(identity, expected, length) {
        out matches Err(e) && mismatch.ensures((), e)
    } else {
        match out {
            Ok(value) => value == identity && exists|path: P| #[trigger] recheck.ensures((), Ok(path)),
            Err(e) => recheck.ensures((), Err(e)),
        }
    },
{
    if let Some(digest) = expected {
        if digest != Some(identity.0.as_str()) || length != Some(identity.1) {
            return Err(mismatch());
        }
    }
    match recheck() {
        Ok(_path) => {
            assert(recheck.ensures((), Ok(_path)));
            Ok(identity)
        }
        Err(e) => Err(e),
    }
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

    // verus-boundary ecf445e6406b15e877ef9be11b25920bc538b72503f3f683d6d65685955c1164 Borrow the tail after the root slash for the existing literal-path validator.
    fn absolute(path: &str) -> bool {
        path.strip_prefix('/')
            .is_some_and(|tail| schema::literal_path(tail).is_ok())
    }

    impl SystemAlias {
        // verus-boundary 382a362807874033428453c7964c9023d144849f5a7f3e74d9eb884deb4cc062 Decode JSON and split paths for valid_header, declared_links, system_link and target_part.
        pub(crate) fn parse(value: &Value, platform: Option<&str>) -> Result<Self, String> {
            let alias: Self = serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
            let header = super::valid_header(
                &alias.platform,
                platform,
                absolute(&alias.resolved),
                alias.links.len(),
            );
            super::declared_links(
                header,
                &alias.links,
                |link| {
                    let target = link.target.strip_prefix('/').unwrap_or(&link.target);
                    super::system_link(
                        absolute(&link.path),
                        &target.split('/').collect::<Vec<_>>(),
                        |part| super::target_part(part, schema::relative_path(part).is_ok()),
                    )
                },
                |link| match link {
                    None => "invalid Linux system alias platform, endpoint or link count".into(),
                    Some(link) => format!("invalid Linux system link: {}", link.path),
                },
            )?;
            Ok(alias)
        }

        // verus-boundary 6bbba715e0187b3c646a6cc4ac0b2f0802836ef53d9146df6d978973b35cbba7 Supply paths, metadata and link bytes to require_path, next_link, observe_node, check_target, expand_target, push_target and endpoint.
        pub(crate) fn walk(&self, location: &str, observe: bool) -> Result<PathBuf, String> {
            super::require_path(absolute(location), || {
                format!("invalid Linux system input: {location}")
            })?;
            let mut path = PathBuf::from("/");
            let mut components: Vec<_> = location[1..].split('/').collect();
            let mut parts = Vec::new();
            super::push_target(&mut parts, &components);
            let mut links = self.links.as_slice();
            while let Some(part) = parts.pop() {
                if super::parent_component(part, || path.pop())
                    .map_err(|()| format!("system link target goes above root: {location}"))?
                {
                    continue;
                }
                path.push(part);
                let (link, remaining) = super::next_link(links, |l| Path::new(&l.path) == path);
                super::observe_node(
                    observe,
                    link,
                    parts.is_empty(),
                    || {
                        let info = fs::symlink_metadata(&path)
                            .map_err(|e| format!("{}: {e}", path.display()))?;
                        Ok((info.is_symlink(), info.is_file(), info.is_dir()))
                    },
                    |link| {
                        let target =
                            fs::read_link(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                        super::check_target(
                            target.as_os_str().as_encoded_bytes(),
                            link.target.as_bytes(),
                            || format!("system link target changed: {}", path.display()),
                        )
                    },
                    || {
                        format!(
                            "system alias declaration differs from node type: {}",
                            path.display()
                        )
                    },
                )?;
                links = remaining;
                if let Some(link) = link {
                    let (next, target) = super::expand_target(
                        path,
                        &link.target,
                        link.target.strip_prefix('/'),
                        |_| PathBuf::from("/"),
                        |mut p| {
                            p.pop();
                            p
                        },
                    );
                    path = next;
                    components.clear();
                    components.extend(target.split('/'));
                    super::push_target(&mut parts, &components);
                }
            }
            let exact = path == Path::new(&self.resolved);
            super::endpoint(path, !links.is_empty(), exact, || {
                format!("system link chain differs from declared endpoint: {location}")
            })
        }
    }

    // verus-boundary c27e2c24693b44ee28afd27edd05ad024b986d4376e83b2a2bea3890b483b979 Look up the live native chain and read the endpoint file. checked_identity compares the JSON fields and requires the second lookup.
    pub(crate) fn observe(input: &Value) -> Result<(String, u64), String> {
        let location = schema::string(&input["location"])?;
        let native = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
        let alias = SystemAlias::parse(&input["system_alias"], Some(&native))?;
        let path = alias.walk(location, true)?;
        let identity = inputs::observe_file(&path)?
            .ok_or_else(|| format!("{location}: missing system alias endpoint"))?;
        super::checked_identity(
            identity,
            input.get("sha256").map(Value::as_str),
            input["length"].as_u64(),
            || format!("{location}: system alias endpoint digest or length changed"),
            || alias.walk(location, true),
        )
    }
}
