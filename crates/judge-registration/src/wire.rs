//! Registration's inputs and findings on the published judge protocols.
#[cfg(not(verus_keep_ghost))]
use crate::runner_session::Stream;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, path::PathBuf};

#[cfg(not(verus_keep_ghost))]
pub const PROTOCOL: &str = "chrono-judge/v1";
#[cfg(not(verus_keep_ghost))]
pub const INITIAL_PROTOCOL: &str = "chrono-initial-judge/v1";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 53de64a115a761f69bcc15c30810896ea5e94cf87d4bc0584cae0c468c9daa81 Decode with serde, parse quoted duplicate keys with litrs and supply the optional located error to json_diagnostic.
pub fn json(bytes: &[u8]) -> Result<Value, String> {
    let value: serde_yaml_ng::Value =
        serde_json::from_slice(bytes).map_err(|error: serde_json::Error| {
            let message = error.to_string();
            let duplicate = message
                .strip_prefix("duplicate entry with key ")
                .and_then(|tail| tail.rsplit_once(" at line "))
                .and_then(|(quoted, location)| {
                    litrs::StringLit::parse(quoted)
                        .ok()
                        .map(|key| (key, location))
                })
                .map(|(key, location)| {
                    format!("duplicate JSON member {} at line {location}", key.value())
                });
            json_diagnostic(message, duplicate)
        })?;
    serde_json::to_value(value).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 07e84e8af8a192d4d1a18cf88b8da235243cdbd3c171297d4a66008963552655 Pass a checked JSON value to the caller's serde target type.
pub fn decode<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    serde_json::from_value(json(bytes)?).map_err(|e| e.to_string())
}

/// Retain the exact source of an embedded document until duplicate checking.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d880f5f0716a1388e47606b3b8a964c539a374f8637ec599f8c02af1f5817397 Keep the embedded JSON bytes intact for duplicate detection in decode.
pub(crate) fn strict_value<'de, D, T>(d: D) -> Result<T, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::de::DeserializeOwned,
{
    let raw = Box::<serde_json::value::RawValue>::deserialize(d)?;
    decode(raw.get().as_bytes()).map_err(serde::de::Error::custom)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 66b381e028f50ec229f8aa8a11406c544d4d00cca84ae18259a06b490fc68441 Serialize the caller's value using the registered JSON canonicalization library.
pub fn canonical<T: Serialize>(value: &T) -> Result<Vec<u8>, String> {
    serde_jcs::to_vec(value).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 251cf83e68da8442af71e35b203bb173513102f9fa2aa494ffa3910d85a64ebf Encode the SHA-256 library result as hexadecimal for input receipts.
pub fn sha256(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 720d13be8dd41f5a660d66c3d186b8551a8cd6fc958b58168f4a11b1fc1273f6 Forward canonical JSON bytes to sha256 and propagate serialization errors.
pub fn digest<T: Serialize>(value: &T) -> Result<String, String> {
    Ok(sha256(&canonical(value)?))
}

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields))]
pub enum Scope {
    Unit { unit: String },
    Collect { manifest: String },
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Delta {
    pub kind: String,
    pub path: String,
    pub old_blob: Option<String>,
    pub new_blob: Option<String>,
    pub old_mode: Option<String>,
    pub new_mode: Option<String>,
}

verus! {
fn json_diagnostic(message: String, duplicate: Option<String>) -> (out: String)
    ensures match duplicate { Some(detail) => out == detail, None => out == message },
{
    match duplicate { Some(detail) => detail, None => message }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct IndexFlag {
    pub path: String,
    pub tag: String,
}

pub(crate) open spec fn hidden_index_tag(tag: Seq<u8>) -> bool {
    (tag.len() == 1 && tag[0] == 83) || (tag.len() > 0 && 97 <= tag[0] <= 122)
}

pub(crate) fn check_index_tag(bytes: &[u8]) -> (hidden: bool)
    ensures hidden == hidden_index_tag(bytes@),
{
    (bytes.len() == 1 && bytes[0] == b'S')
        || (bytes.len() > 0 && b'a' <= bytes[0] && bytes[0] <= b'z')
}

impl IndexFlag {
    pub(crate) fn hides_changes(&self) -> (hidden: bool)
        ensures hidden == hidden_index_tag(vstd::utf8::encode_utf8(self.tag@)),
    {
        check_index_tag(self.tag.as_str().as_bytes())
    }
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Checkout {
    pub head: String,
    pub tracked: Vec<String>,
    pub untracked: Vec<String>,
    pub index_flags: Vec<IndexFlag>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Endpoint {
    pub root: PathBuf,
    pub commit: String,
    pub tree: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Registries {
    pub base: PathBuf,
    pub candidate: PathBuf,
    pub digest: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Context {
    pub path: PathBuf,
    pub sha256: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Executable {
    pub path: String,
    pub sha256: String,
    pub version: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope: Option<Scope>,
    #[serde(default)]
    pub observations: Value,
    pub protocol: String,
    pub request_id: String,
    pub judge_id: String,
    pub mode: String,
    pub base: Endpoint,
    pub candidate: Endpoint,
    pub delta: Vec<Delta>,
    pub registries: Registries,
    pub context: Context,
    pub impact: Value,
    pub prior_results: Vec<Response>,
    pub config_path: String,
    pub checkout: Checkout,
    pub runner: Executable,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 97d87c1af3e371c7263dbb8db020c212dd54e364ead836808eae7cd4002e8e48 Exchange one JSON operation on the runner's judge-evidence-v1 stream.
pub fn evidence<T: serde::de::DeserializeOwned>(operation: Value) -> Result<T, String> {
    Stream::with("judge-evidence-v1", None, |stream| {
        stream.exchange(&operation)
    })
}

/// Ask the same installed runner that launches judges to verify the fixed binding.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e21a34535847255571ec9674a8dfaae27d6226dca938aa5c7ed9e71fa0943bea Send the original binding and root to the runner for path verification.
pub(crate) fn bound_judge_path(root: &std::path::Path, binding: &Value) -> Result<PathBuf, String> {
    Stream::with("judge-evidence-v1", Some(root), |stream| {
        stream.exchange(&json!({"operation":"bound-judge-path","binding":binding}))
    })
}

#[cfg(not(verus_keep_ghost))]
impl Request {
    // verus-boundary 5aefbf7fb7d83204b01865c2a53f25033c268e88d2e0c18b6947c4370fda57bc Send the normal request to the runner's validate-request operation.
    pub fn validate(&self) -> Result<(), String> {
        evidence(json!({"operation":"validate-request", "request":self}))
    }

    // verus-boundary 88bb2208c473ba5b8b41f10c788d14c50a97f8c64185d761739c12cdc43801bd Copy request and judge identities into the normal protocol response.
    pub fn response(&self, status: Status) -> Response {
        Response::new(PROTOCOL, &self.request_id, &self.judge_id, status)
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InitialRequest {
    pub protocol: String,
    pub request_id: String,
    pub judge_id: String,
    pub mode: String,
    pub candidate: Endpoint,
    pub profile_path: String,
    pub profile_sha256: String,
    pub config_path: String,
    pub registry_digest: String,
    pub checkout: Checkout,
    pub runner: Executable,
    pub observations: Value,
    pub prior_results: Vec<Response>,
}

#[cfg(not(verus_keep_ghost))]
impl InitialRequest {
    // verus-boundary 17a63b9e2794fe482084c6502f112d5fff02abba640c7d761fb3d011ca9dbb3c Send the initial request to the runner's validate-initial-request operation.
    pub fn validate(&self) -> Result<(), String> {
        evidence(json!({"operation":"validate-initial-request", "request":self}))
    }

    // verus-boundary 440b8eee4c50efa2ab83551576ecccb3ad78d079c9ecf49379d0b15be6017ee6 Copy initial request and judge identities into the initial protocol response.
    pub fn response(&self, status: Status) -> Response {
        Response::new(INITIAL_PROTOCOL, &self.request_id, &self.judge_id, status)
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Response {
    pub protocol: String,
    pub request_id: String,
    pub judge_id: String,
    pub status: Status,
    pub findings: Vec<Finding>,
    pub evidence: Vec<Value>,
    pub outputs: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
impl Response {
    // verus-boundary 086eae0f8e5fac0da1673e26ddabf6f6ba71b4ab692a0be1e45baa6a1d9219d4 Initialize a protocol message with caller-supplied identities and empty result collections.
    fn new(protocol: &str, request: &str, judge: &str, status: Status) -> Self {
        Self {
            protocol: protocol.to_owned(),
            request_id: request.to_owned(),
            judge_id: judge.to_owned(),
            status,
            findings: Vec::new(),
            evidence: Vec::new(),
            outputs: BTreeMap::new(),
        }
    }

    // verus-boundary 83194710303abac4159f0fadb2a58ba2379e23b29247fa1b36bd21072ffd1c49 Append the supplied finding and apply the verified with_finding severity ordering.
    pub(crate) fn add_finding(&mut self, severity: Status, finding: Finding) {
        self.status = self.status.with_finding(severity);
        self.findings.push(finding);
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Finding {
    pub code: String,
    pub level: String,
    pub message: String,
    pub delta_refs: Vec<String>,
    pub causes: Vec<String>,
}

use vstd::prelude::*;

verus! {
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "lowercase"))]
pub enum Status {
    Pass,
    Warn,
    Fail,
    Error,
}

impl Status {
    pub open spec fn severity(self) -> nat {
        match self { Self::Pass => 0, Self::Warn => 1, Self::Fail => 2, Self::Error => 3 }
    }

    pub fn with_finding(self, finding: Self) -> (status: Self)
        ensures status.severity() == if self.severity() >= finding.severity() {
            self.severity()
        } else {
            finding.severity()
        },
    {
        match (self, finding) {
            (Self::Error, _) | (_, Self::Error) => Self::Error,
            (Self::Fail, _) | (_, Self::Fail) => Self::Fail,
            (Self::Warn, _) | (_, Self::Warn) => Self::Warn,
            _ => Self::Pass,
        }
    }

    pub fn exit_code(self) -> (code: u8)
        ensures match self {
            Self::Pass | Self::Warn => code == 0,
            Self::Fail => code == 1,
            Self::Error => code == 2,
        },
    {
        match self {
            Self::Pass | Self::Warn => 0,
            Self::Fail => 1,
            Self::Error => 2,
        }
    }
}

fn is_lower_hex_digit(byte: u8) -> (valid: bool)
    ensures valid == (48 <= byte <= 57 || 97 <= byte <= 102),
{
    (48 <= byte && byte <= 57) || (97 <= byte && byte <= 102)
}

pub open spec fn digest_text(text: Seq<char>) -> bool {
    let bytes = vstd::utf8::encode_utf8(text);
    &&& bytes.len() == 64
    &&& forall|i: int| 0 <= i < bytes.len() ==> {
        let b = #[trigger] bytes[i];
        48 <= b <= 57 || 97 <= b <= 102
    }
}

pub fn is_digest(value: &str) -> (valid: bool)
    ensures valid == digest_text(value@),
{
    let bytes = value.as_bytes();
    if bytes.len() != 64 {
        return false;
    }
    for i in 0..bytes.len()
        invariant
            bytes@ == vstd::utf8::encode_utf8(value@),
            bytes.len() == 64,
            forall|j: int| 0 <= j < i ==> {
                let b = #[trigger] bytes@[j];
                48 <= b <= 57 || 97 <= b <= 102
            },
    {
        if !is_lower_hex_digit(bytes[i]) {
            return false;
        }
    }
    true
}
}
