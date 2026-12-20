//! Fixed registration documents and their identities on the runner protocols.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) enum RegistrySource<'a, T> {
    Direct(&'a str),
    Select(Option<&'a T>),
}

/// Only an entry with a schema delegates its identity to the runner.
pub(crate) fn registry_source<'a, T>(
    entry: &'a str, schema_present: Option<bool>, selection: Option<&'a T>,
) -> (result: std::result::Result<RegistrySource<'a, T>, &'static str>)
    ensures match schema_present {
        None => result matches Err(e) && e@ == "missing configuration entry"@,
        Some(false) => result matches Ok(RegistrySource::Direct(path)) && path == entry,
        Some(true) => result matches Ok(RegistrySource::Select(source)) && source == selection,
    },
{
    match schema_present {
        None => Err("missing configuration entry"),
        Some(false) => Ok(RegistrySource::Direct(entry)),
        Some(true) => Ok(RegistrySource::Select(selection)),
    }
}

pub(crate) open spec fn same_text(observed: Option<&str>, expected: &str) -> bool {
    match observed { Some(value) => value@ == expected@, None => false }
}

pub(crate) fn matches_text(observed: Option<&str>, expected: &str) -> (matched: bool)
    ensures matched == same_text(observed, expected),
{
    match observed { Some(value) => value == expected, None => false }
}

/// Identity of the originally requested pair and its combined registration digest.
pub(crate) struct InputViewIdentity<'a> {
    pub base: &'a str,
    pub candidate: &'a str,
    pub registry: &'a str,
}

impl InputViewIdentity<'_> {
    pub(crate) fn matches(&self, base: Option<&str>, candidate: Option<&str>, registry: Option<&str>)
        -> (accepted: bool)
        ensures accepted == (same_text(base, self.base)
            && same_text(candidate, self.candidate) && same_text(registry, self.registry)),
    {
        matches_text(base, self.base) && matches_text(candidate, self.candidate) && matches_text(registry, self.registry)
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 034f462fb1b0c8be1882d0beeb6cc2e81b2c6c719060110623de25bab3cc893d Project the three JSON binding fields and request references into InputViewIdentity::matches.
pub(crate) fn input_view_matches(view: &Value, request: &crate::wire::Request) -> bool {
    let expected = InputViewIdentity {
        base: &request.base.commit,
        candidate: &request.candidate.commit,
        registry: &request.registries.digest,
    };
    let binding = &view["binding"];
    expected.matches(
        binding["base"].as_str(),
        binding["candidate"].as_str(),
        binding["registry"].as_str(),
    )
}

#[cfg(not(verus_keep_ghost))]
use crate::wire;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConfigIdentity {
    pub entry_path: String,
    pub effective_path: String,
    pub selection: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
pub struct RegistrySnapshot {
    pub entry_path: String,
    pub effective_path: String,
    pub selection: Option<Value>,
    pub values: BTreeMap<String, Value>,
    pub bytes: BTreeMap<String, Vec<u8>>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ff7ac3040a289b83a6a64bc6cb6a083547da5b702432f09b1ffb591e1eb9d0aa Forward the public registry request without a prior selection.
pub fn registry_identity(
    documents: &BTreeMap<String, Value>,
    entry: &str,
) -> Result<ConfigIdentity, String> {
    selected_registry_identity(documents, entry, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eacb8a588b0c67504cddeea0864fddcc2a25b4c4569f5778f93c1de961371e8c Read schema presence and encode the direct identity or runner request selected by registry_source.
pub(crate) fn selected_registry_identity(
    documents: &BTreeMap<String, Value>,
    entry: &str,
    source_selection: Option<&Value>,
) -> Result<ConfigIdentity, String> {
    let schema = documents
        .get(entry)
        .map(|config| config.get("schema").is_some());
    match registry_source(entry, schema, source_selection)? {
        RegistrySource::Direct(path) => Ok(ConfigIdentity {
            entry_path: path.into(),
            effective_path: path.into(),
            selection: None,
        }),
        RegistrySource::Select(source) => {
            let mut query =
                json!({"operation":"registry-identity","entry":entry,"documents":documents});
            if let Some(selection) = source {
                query["source_selection"] = selection.clone();
            }
            wire::evidence(query)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c82f1bfc1bd95bf47cca2018cf5d6cb5849b23ec987b7aa7fa40096eebeb4821 Serialize the named base and candidate document maps for the wire digest.
pub fn registry_digest(
    base: &BTreeMap<String, Value>,
    candidate: &BTreeMap<String, Value>,
) -> Result<String, String> {
    wire::digest(&json!({"base":base,"candidate":candidate}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 219e58deb7ae504b1a8de9fbe791cb9bbcfe592135bec03dff1ebdb9c12f872b Forward the supplied JSON configuration to the runner artifact directory query.
pub fn artifact_directories(config: &Value) -> Result<Vec<String>, String> {
    wire::evidence(json!({"operation":"artifact-directories","config":config}))
}

verus! {
pub open spec fn lowercase_hex(b: u8) -> bool {
    (48 <= b <= 57) || (97 <= b <= 102)
}

pub open spec fn oid_spelling(bytes: Seq<u8>) -> bool {
    &&& bytes.len() == 40 || bytes.len() == 64
    &&& forall|i: int| 0 <= i < bytes.len() ==> lowercase_hex(#[trigger] bytes[i])
}

pub open spec fn full_commit(bytes: Seq<u8>) -> bool {
    &&& oid_spelling(bytes)
    &&& exists|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] != 48
}

pub(crate) fn valid_oid(oid: &str, require_nonzero: bool) -> (valid: bool)
    ensures valid == if require_nonzero {
        full_commit(vstd::utf8::encode_utf8(oid@))
    } else {
        oid_spelling(vstd::utf8::encode_utf8(oid@))
    },
{
    let bytes = oid.as_bytes();
    if bytes.len() != 40 && bytes.len() != 64 {
        return false;
    }
    let mut nonzero = false;
    for i in 0..bytes.len()
        invariant
            bytes@ == vstd::utf8::encode_utf8(oid@),
            bytes.len() == 40 || bytes.len() == 64,
            forall|j: int| 0 <= j < i ==> lowercase_hex(#[trigger] bytes@[j]),
            nonzero == (exists|j: int| 0 <= j < i && #[trigger] bytes@[j] != 48),
    {
        let b = bytes[i];
        if !(b'0' <= b && b <= b'9' || b'a' <= b && b <= b'f') {
            return false;
        }
        nonzero = nonzero || b != b'0';
    }
    !require_nonzero || nonzero
}

pub fn full_oid(oid: &str) -> (result: Result<(), String>)
    ensures
        result.is_ok() == full_commit(vstd::utf8::encode_utf8(oid@)),
        result.is_err() ==> result.unwrap_err()@ == "expected full nonzero lowercase commit OID"@,
{
    if valid_oid(oid, true) {
        Ok(())
    } else {
        Err("expected full nonzero lowercase commit OID".to_string())
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e37b8b9cb397ad30fcd917c2a59b525a5b90050b910046a71f62b53ccdc04ba7 Decode Git output with the standard UTF-8 decoder and map its error to the protocol diagnostic.
pub fn utf8(bytes: Vec<u8>) -> Result<String, String> {
    String::from_utf8(bytes).map_err(|_| "E_INPUT_UNSUPPORTED: non UTF-8 Git output".into())
}
