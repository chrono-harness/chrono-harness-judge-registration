//! Fixed Git inputs used while interpreting historical registries.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn session_bound(expected: Option<bool>, observed: bool)
    -> (out: core::result::Result<(), &'static str>)
    ensures
        out.is_ok() == (expected.is_none() || expected == Some(observed)),
        out matches Err(e) ==> e@ == "E_GIT_FACTS: session binding differs from request"@,
{
    if let Some(value) = expected {
        if value != observed { return Err("E_GIT_FACTS: session binding differs from request"); }
    }
    Ok(())
}

pub(crate) fn endpoint_for(root: bool, commit: &str, candidate: &str, base: Option<&str>)
    -> (out: core::result::Result<&'static str, &'static str>)
    ensures if !root { out matches Err(e) && e@ == "Git facts checkout differs from request"@ }
        else if commit@ == candidate@ { out matches Ok(s) && s@ == "candidate"@ }
        else if base matches Some(s) && s@ == commit@ { out matches Ok(s) && s@ == "base"@ }
        else { out matches Err(e) && e@ == "Git facts commit differs from request"@ },
{
    if !root { return Err("Git facts checkout differs from request"); }
    if commit == candidate { return Ok("candidate"); }
    if base == Some(commit) { return Ok("base"); }
    Err("Git facts commit differs from request")
}

pub(crate) fn checkout<T, F>(endpoint: &str, read: F) -> (out: core::result::Result<T, String>)
    where F: FnOnce() -> core::result::Result<T, String>,
    requires endpoint@ == "candidate"@ ==> read.requires(()),
    ensures if endpoint@ == "candidate"@ { read.ensures((), out) }
        else { out matches Err(e) && e@ == "expected candidate checkout"@ },
{
    if endpoint != "candidate" { return Err("expected candidate checkout".to_string()); }
    read()
}

pub(crate) fn original_selection<T>(native: bool, selection: Option<&T>) -> (out: Option<&T>)
    ensures out == if native { selection } else { None },
{
    if native { selection } else { None }
}

pub(crate) fn same_snapshot(values: bool, actual: &str, expected: &str, selection: bool)
    -> (out: core::result::Result<(), &'static str>)
    ensures
        out.is_ok() == (values && actual@ == expected@ && selection),
        out matches Err(e) ==> e@ == "E_SNAPSHOT_IDENTITY: original registry and decoded snapshot differ"@,
{
    if !values || actual != expected || !selection {
        return Err("E_SNAPSHOT_IDENTITY: original registry and decoded snapshot differ");
    }
    Ok(())
}

pub(crate) fn observation<T>(null: bool, value: T) -> (out: Option<T>)
    ensures out == if null { None } else { Some(value) },
{
    if null { None } else { Some(value) }
}

pub(crate) fn finished<T, E, F>(reply: core::result::Result<T,E>, close: F)
    -> (out: core::result::Result<T,E>)
    where F: FnOnce() -> core::result::Result<(), E>,
    requires reply.is_ok() ==> close.requires(()),
    ensures match reply {
        Err(e) => out == Err::<T,E>(e),
        Ok(v) => match out {
            Ok(stored) => stored == v && close.ensures((), Ok(())),
            Err(e) => close.ensures((), Err(e)),
        },
    },
{
    let value = reply?;
    close()?;
    Ok(value)
}

pub(crate) fn read_session<R, T, O, P, E, A, C, F>(
    opened: core::result::Result<R, E>, action: A, close: C, publish: F,
) -> (out: (core::result::Result<T, E>, Option<P>))
    where A: FnOnce(&R) -> core::result::Result<T,E>,
          C: FnOnce(R) -> core::result::Result<O,E>, F: FnOnce(O) -> Option<P>,
    requires
        forall|r:R| opened == Ok::<R,E>(r) ==> #[trigger] action.requires((&r,)),
        forall|r:R| opened == Ok::<R,E>(r) ==> #[trigger] close.requires((r,)),
        forall|o:O| #[trigger] publish.requires((o,)),
    ensures match opened {
        Err(e) => out == (Err::<T,E>(e), None::<P>),
        Ok(r) => exists|result:core::result::Result<T,E>, closed:core::result::Result<O,E>|
            #[trigger] action.ensures((&r,), result) && #[trigger] close.ensures((r,), closed)
            && match closed {
                Ok(o) => out.0 == result && publish.ensures((o,),out.1),
                Err(e) => out.1.is_none() && out.0 == match result {
                    Err(first) => Err::<T,E>(first),
                    Ok(_) => Err::<T,E>(e),
                },
            },
    },
{
    let reader = match opened {
        Ok(reader) => reader,
        Err(error) => return (Err(error), None),
    };
    let result = action(&reader);
    let closed = close(reader);
    complete_read(result, closed, publish)
}

/// Preserve the operation's outcome and publish the observation produced by a successful close.
pub(crate) fn complete_read<T, O, P, E, F>(
    action: core::result::Result<T, E>, closed: core::result::Result<O, E>, publish: F,
) -> (out: (core::result::Result<T, E>, Option<P>))
    where F: FnOnce(O) -> Option<P>,
    requires forall|observation: O| closed == Ok::<O, E>(observation) ==> #[trigger] publish.requires((observation,)),
    ensures match closed {
        Ok(observation) => out.0 == action && publish.ensures((observation,), out.1),
        Err(close_error) => out.1.is_none() && out.0 == match action {
            Err(action_error) => Err::<T, E>(action_error),
            Ok(_) => Err::<T, E>(close_error),
        },
    },
{
    match closed {
        Ok(observation) => (action, publish(observation)),
        Err(close_error) => match action {
            Err(action_error) => (Err(action_error), None),
            Ok(_) => (Err(close_error), None),
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::runner_session::Stream;
#[cfg(not(verus_keep_ghost))]
use crate::wire::{Checkout, Delta, Request, Response};
#[cfg(not(verus_keep_ghost))]
use serde::de::DeserializeOwned;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{cell::RefCell, collections::BTreeMap, path::Path};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg(not(verus_keep_ghost))]
pub(crate) struct InstalledGit<'a> {
    root: &'a Path,
    base: Option<&'a str>,
    candidate: &'a str,
    config: &'a str,
    stream: RefCell<Stream>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
pub(crate) struct Entry {
    pub(crate) kind: String,
    pub(crate) mode: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
pub(crate) struct Inventory {
    pub(crate) entries: BTreeMap<String, Entry>,
    pub(crate) delta: Option<Vec<Delta>>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> InstalledGit<'a> {
    // verus-boundary 7dc9d1e39604325fb9b9e0e97ed952fff7234ac301bf70e598703a268033d936 Borrow a validated request, its two revisions and the git_facts field for the runner's request mode.
    pub(crate) fn open(request: &'a Request) -> Result<Self> {
        request.validate()?;
        Self::start(
            &request.candidate.root,
            Some(&request.base.commit),
            &request.candidate.commit,
            &request.config_path,
            Some(!request.observations["git_facts"].is_null()),
            None,
            json!({"mode":"request","request":request}),
        )
    }
    // verus-boundary 7acf2c822931af3606e18cef8db6173eb5df3f2be4542c0e661d8a4fca534201 Serialize the supplied observations, base and candidate and forward the observed binding to start.
    pub(crate) fn observed(
        root: &'a Path,
        base: Option<&'a str>,
        candidate: &'a str,
        config: &'a str,
        observations: &Value,
    ) -> Result<Self> {
        Self::start(
            root,
            base,
            candidate,
            config,
            Some(!observations["git_facts"].is_null()),
            Some(root),
            json!({"mode":"observed","config":config,"base":base,"candidate":candidate,"observations":observations}),
        )
    }
    // verus-boundary 7bb2b09186fc469f53fcde183ad8f35038a8697656ee162f7bcb6bd775ac9581 Open the fixed history protocol with no expected observation binding.
    pub(crate) fn history(root: &'a Path, base: &'a str, candidate: &'a str) -> Result<Self> {
        Self::start(
            root,
            Some(base),
            candidate,
            "",
            Some(false),
            Some(root),
            json!({"mode":"history"}),
        )
    }
    // verus-boundary 4560e2948a68a9f43a156058c1b03cdc672a5c0a83adf10dde4b6d2664293ae0 Encode the two fixed revisions and configuration for a runner-selected binding.
    pub(crate) fn configured(
        root: &'a Path,
        base: &'a str,
        candidate: &'a str,
        config: &'a str,
    ) -> Result<Self> {
        Self::start(
            root,
            Some(base),
            candidate,
            config,
            None,
            Some(root),
            json!({"mode":"config","config":config,"base":base,"candidate":candidate}),
        )
    }
    // verus-boundary 5a698f18708a80d5f9c51f737752fc2f27677c7a1b3dfde18f30194da04c02fb Open the git-facts-v1 stream and deserialize the binding for session_bound.
    fn start(
        root: &'a Path,
        base: Option<&'a str>,
        candidate: &'a str,
        config: &'a str,
        expected_bound: Option<bool>,
        cwd: Option<&Path>,
        opening: Value,
    ) -> Result<Self> {
        let mut stream = Stream::start("git-facts-v1", cwd)?;
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Open {
            bound: bool,
        }
        let open: Open = stream.exchange(&opening)?;
        session_bound(expected_bound, open.bound)?;
        Ok(Self {
            root,
            base,
            candidate,
            config,
            stream: RefCell::new(stream),
        })
    }
    // verus-boundary 9ebc7e2e1ea7d47eacbaf7ec55d426275c03e46d0c8c0438461225930c99a594 Supply std::path root equality and literal revisions to endpoint_for.
    fn endpoint(&self, root: &Path, commit: &str) -> Result<&'static str> {
        endpoint_for(root == self.root, commit, self.candidate, self.base).map_err(String::from)
    }
    // verus-boundary 9f048639b47fe572219f101d9f9cde0bed3db24ec8c46acabfe63cb674772220 Borrow the active stream for a single typed JSON exchange.
    pub(crate) fn query<T: DeserializeOwned>(&self, op: Value) -> Result<T> {
        self.stream.borrow_mut().exchange(&op)
    }
    // verus-boundary 53688ed6304c06971b24064dc5298cc3a3c08e888a59e420659d7241bd654d67 Pass the real request opener, operation, closing method and JSON null projection to read_session.
    pub(crate) fn with_request<T>(
        request: &'a Request,
        action: impl FnOnce(&Self) -> Result<T>,
    ) -> (Result<T>, Option<Value>) {
        read_session(Self::open(request), action, Self::finish, |value| {
            observation(value.is_null(), value)
        })
    }
    // verus-boundary d20ecfa879451c0ad61cfdc47b2a97fdbf6c18df6349f8c6275faec402cae924 Request the candidate-inventory response from the installed runner.
    pub(crate) fn inventory(&self) -> Result<Inventory> {
        self.query(json!({"op":"candidate-inventory"}))
    }
    // verus-boundary cf87250a6eff6f7fd9cd35f8d50581587fe398aa989b83d8de0a3068a4707e4e Encode a registry-snapshot request for the supplied endpoint without a unit selection.
    pub(crate) fn snapshot(&self, endpoint: &str) -> Result<crate::facts::RegistrySnapshot> {
        self.snapshot_reply(json!({"op":"registry-snapshot","endpoint":endpoint}), false)
    }
    // verus-boundary eb53de4b0e3cae7d21e5941e51ff97315c0661cf64d8cf8d91baf2ed9c50f0b3 Encode the unit snapshot request with both source selection and binding.
    pub(crate) fn unit_snapshot(
        &self,
        endpoint: &str,
        selection: &Value,
        binding: &Value,
    ) -> Result<crate::facts::RegistrySnapshot> {
        self.snapshot_reply(json!({"op":"unit-registry-snapshot","endpoint":endpoint,"source_selection":selection,"source_binding":binding}), true)
    }
    // verus-boundary b98b3313cee13e5a462d24683d204ab4c2ee38242147bb00c204cb2888ba9e06 Decode the original snapshot and compare its JSON maps and selection via same_snapshot using the effective paths.
    fn snapshot_reply(
        &self,
        operation: Value,
        native: bool,
    ) -> Result<crate::facts::RegistrySnapshot> {
        #[derive(serde::Deserialize)]
        struct Snapshot {
            values: BTreeMap<String, Value>,
            originals: BTreeMap<String, String>,
            effective_path: String,
            selection: Option<Value>,
        }
        let row: Snapshot = self.query(operation)?;
        let selection = original_selection(native, row.selection.as_ref());
        let snapshot =
            crate::impact_views::selected_snapshot(self.config, row.originals, selection)?;
        same_snapshot(
            snapshot.values == row.values,
            &snapshot.effective_path,
            &row.effective_path,
            snapshot.selection == row.selection,
        )?;
        Ok(snapshot)
    }
    // verus-boundary 645544773dea28d8ab13440e64b8c1f0c344de8be7190dd4a4663a60fde1c67f Store the non-null observation returned by the finished reader under the git_facts output key.
    pub(crate) fn record(self, response: &mut Response) -> Result<()> {
        let value = self.finish()?;
        if let Some(value) = observation(value.is_null(), value) {
            response.outputs.insert("git_facts".into(), value);
        }
        Ok(())
    }
    // verus-boundary 2cc1a5ed758ecfc6bc2bc63892cfa924cf9254f9c6fd600e746267fa6953f4fd Exchange the fixed observation request and provide the stream close callback to finished.
    pub(crate) fn finish(self) -> Result<Value> {
        let mut stream = self.stream.into_inner();
        let reply = stream.exchange(&json!({"op":"observation"}));
        finished(reply, || stream.finish())
    }
}
#[cfg(not(verus_keep_ghost))]
impl InstalledGit<'_> {
    // verus-boundary 32b4bb232e9dd65e2fb44e6ab7dcb724e2dfc38ffe62ff36d58b907f52e5bd07 Deserialize the tree-entries response and project every entry to its path and mode.
    pub(crate) fn tree_modes(
        &self,
        endpoint: &str,
    ) -> Result<BTreeMap<String, crate::registrations::TreeMode>> {
        #[derive(serde::Deserialize)]
        struct TreeEntry {
            mode: crate::registrations::TreeMode,
        }
        let entries: BTreeMap<String, TreeEntry> = self.query(json!({
            "op":"tree-entries", "endpoint":endpoint, "retain_output_modes":false
        }))?;
        Ok(entries
            .into_iter()
            .map(|(path, entry)| (path, entry.mode))
            .collect())
    }

    // verus-boundary 88a39edb85de3201d52916492645297b804cc120fd42535cb71257b7de31ffe3 Check the fixed endpoint and pass the literal commit and path to blob-bytes.
    pub(crate) fn blob(&self, root: &Path, commit: &str, path: &str) -> Result<Vec<u8>> {
        self.endpoint(root, commit)?;
        self.stream
            .borrow_mut()
            .exchange(&json!({"op":"blob-bytes","commit":commit,"path":path}))
    }
    // verus-boundary e93172f704e4f39a932aea98c0fb29573b49670f20b4233ea439c26b9afe78b4 Provide the candidate-only checkout gate with the checkout-excluding request and declared artifacts.
    pub(crate) fn checkout_excluding(
        &self,
        root: &Path,
        commit: &str,
        artifacts: &[String],
    ) -> Result<Checkout> {
        checkout(self.endpoint(root, commit)?, || {
            self.stream
                .borrow_mut()
                .exchange(&json!({"op":"checkout-excluding","artifacts":artifacts}))
        })
    }
}
