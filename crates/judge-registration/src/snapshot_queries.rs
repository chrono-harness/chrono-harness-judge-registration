//! Interpret fixed registration data for offline snapshot consumers.
use vstd::prelude::*;

verus! {
/// Keep the first query error and never read a candidate after a failed base.
pub(crate) fn required_pair<T, E, F>(base: Result<T, E>, candidate: F)
    -> (out: Result<(T, T), E>)
    where F: FnOnce() -> Result<T, E>,
    requires base.is_ok() ==> candidate.requires(()),
    ensures match base {
        Err(error) => out == Err::<(T, T), E>(error),
        Ok(old) => exists|current: Result<T, E>| #[trigger] candidate.ensures((), current)
            && out == match current {
                Ok(new) => Ok((old, new)),
                Err(error) => Err(error),
            },
    },
{
    let old = match base { Ok(files) => files, Err(error) => return Err(error) };
    let current = candidate();
    assert(candidate.ensures((), current));
    match current { Ok(new) => Ok((old, new)), Err(error) => Err(error) }
}

/// An endpoint's original documents are interpreted under the host's configuration.
pub trait EndpointDocuments: Sized {
    type Snapshot;
    type Error;
    spec fn projected(&self, config: &str) -> Result<Self::Snapshot, Self::Error>;
    fn interpret(self, config: &str) -> (result: Result<Self::Snapshot, Self::Error>)
        ensures result == self.projected(config);
}

/// Interpret the base before the candidate and preserve the first error.
pub fn interpret_pair<T: EndpointDocuments>(originals: (T, T), config: &str)
    -> (result: Result<(T::Snapshot, T::Snapshot), T::Error>)
    ensures result == match originals.0.projected(config) {
        Err(error) => Err(error),
        Ok(base) => match originals.1.projected(config) {
            Err(error) => Err(error),
            Ok(candidate) => Ok((base, candidate)),
        }
    },
{
    let (base, candidate) = originals;
    let base = match base.interpret(config) { Ok(value) => value, Err(error) => return Err(error) };
    match candidate.interpret(config) {
        Ok(value) => Ok((base, value)),
        Err(error) => Err(error),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::inputs;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Read,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Composition {
    config: String,
    base: BTreeMap<String, Value>,
    candidate: BTreeMap<String, Value>,
    selected: BTreeSet<String>,
    unit: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
impl EndpointDocuments for BTreeMap<String, Value> {
    type Snapshot = Registrations;
    type Error = String;

    // verus-boundary 496d8a832af9b9b0600b0d8b2603859cccce679b9c173bb7d2979f5f833b6219 Load the supplied JSON document map through the native registry reader.
    fn interpret(self, config: &str) -> Result<Self::Snapshot, Self::Error> {
        Registrations::load(&self, config)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary efb286e085c14d8e46609465ee23ce429b5ca9e85eac862c46959c5efc6f1519 Decode the snapshot and encode the results of interpret_pair and required_pair.
pub fn composition(input: impl Read) -> Result<Value, String> {
    let query: Composition = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let (old, new) = interpret_pair((query.base, query.candidate), &query.config)?;
    let required = |endpoint| {
        inputs::collection_required_files(
            endpoint,
            &old,
            &new,
            &query.selected,
            query.unit.as_deref(),
        )
    };
    let (base, candidate) = required_pair(required("base"), || required("candidate"))?;
    Ok(json!({"base": base, "candidate": candidate}))
}
