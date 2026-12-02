//! Protect Git metadata and classify observed paths against declared artifact files and directories.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {

pub open spec fn metadata_name(name: Seq<u8>) -> bool {
    name.len() == 4 && name[0] == 46
        && (name[1] == 103 || name[1] == 71)
        && (name[2] == 105 || name[2] == 73)
        && (name[3] == 116 || name[3] == 84)
}

pub fn is_git_metadata(name: &[u8]) -> (protected: bool)
    ensures protected == metadata_name(name@),
{
    name.len() == 4 && name[0] == 46u8
        && (name[1] == 103u8 || name[1] == 71u8)
        && (name[2] == 105u8 || name[2] == 73u8)
        && (name[3] == 116u8 || name[3] == 84u8)
}

/// SDK aliases can occur at the terminal file or replace the selected SDK root with a sibling SDK.
pub fn sdk_alias_at_component(terminal: bool, selected_root: bool, sdk_sibling: bool) -> (allowed: bool)
    ensures allowed == (terminal || (selected_root && sdk_sibling)),
{
    terminal || (selected_root && sdk_sibling)
}

pub open spec fn byte_prefix(path: Seq<u8>, prefix: Seq<u8>) -> bool {
    prefix.len() <= path.len() && path.take(prefix.len() as int) =~= prefix
}

pub fn has_byte_prefix(path: &[u8], prefix: &[u8]) -> (matches: bool)
    ensures matches == byte_prefix(path@, prefix@),
{
    if path.len() < prefix.len() { return false; }
    let (head, _) = path.split_at(prefix.len());
    proof { assert(head.deep_view() =~= head@); assert(prefix.deep_view() =~= prefix@); }
    head == prefix
}

pub open spec fn matches_artifact(path: String, declaration: String) -> bool {
    let observed = vstd::utf8::encode_utf8(path@);
    let declared = vstd::utf8::encode_utf8(declaration@);
    matches_artifact_bytes(observed, declared)
}

pub open spec fn matches_artifact_bytes(observed: Seq<u8>, declared: Seq<u8>) -> bool {
    byte_prefix(observed, declared)
        && (observed.len() == declared.len() || (declared.len() > 0 && declared.last() == 47))
}

pub fn artifact_matches(path: &str, declaration: &str) -> (matches: bool)
    ensures matches == matches_artifact_bytes(vstd::utf8::encode_utf8(path@), vstd::utf8::encode_utf8(declaration@)),
{
    let observed = path.as_bytes();
    let declared = declaration.as_bytes();
    has_byte_prefix(observed, declared) && (observed.len() == declared.len()
        || (declared.len() > 0 && declared[declared.len() - 1] == 47))
}

pub open spec fn governed(path: String, directories: Seq<String>) -> bool {
    forall|i: int| 0 <= i < directories.len() ==> !matches_artifact(path, #[trigger] directories[i])
}

fn outside_directories(path: &String, directories: &[String]) -> (keep: bool)
    ensures keep == governed(*path, directories@),
{
    for i in 0..directories.len()
        invariant forall|j: int| 0 <= j < i ==> !matches_artifact(*path, #[trigger] directories@[j]),
    {
        if artifact_matches(path.as_str(), directories[i].as_str()) {
            assert(matches_artifact(*path, directories@[i as int]));
            return false;
        }
    }
    true
}

/// Preserve the order and multiplicity of every governed untracked path.
pub fn outside_artifacts(directories: &[String], paths: &[String]) -> (kept: Vec<String>)
    ensures kept@ == paths@.filter(|path: String| governed(path, directories@)),
{
    let mut kept = Vec::new();
    for i in 0..paths.len()
        invariant kept@ == paths@.take(i as int).filter(|path: String| governed(path, directories@)),
    {
        if outside_directories(&paths[i], directories) {
            kept.push(paths[i].clone());
        }
        proof {
            let before = paths@.take(i as int);
            assert(paths@.take(i + 1) =~= before.push(paths@[i as int]));
            before.lemma_filter_push(paths@[i as int], |path: String| governed(path, directories@));
        }
    }
    assert(paths@.take(paths.len() as int) =~= paths@);
    kept
}

}
