//! A single invocation of an installed runner JSON-lines protocol.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn close_open_session<F: FnOnce() -> Result<(), String>>(open: bool, finish: F)
    -> (out: Option<Result<(), String>>)
    requires open ==> finish.requires(()),
    ensures if open { out matches Some(response) && finish.ensures((), response) }
        else { out.is_none() },
{
    if open { Some(finish()) } else { None }
}

/// The installed runner decodes one JSON header line followed by the unchanged stdin bytes.
pub(crate) fn command_input(mut header: Vec<u8>, input: &[u8]) -> (frame: Vec<u8>)
    ensures frame@ == header@ + seq![b'\n'] + input@,
{
    header.push(b'\n');
    header.extend_from_slice(input);
    header
}

pub(crate) fn response_body(mut line: Vec<u8>) -> (out: Result<Vec<u8>, &'static str>)
    ensures if line@.len() > 0 && line@.last() == b'\n' {
        out matches Ok(bytes) && bytes@ == line@.drop_last()
    } else { out matches Err(e) && e@ == "E_PROTOCOL: incomplete runner response"@ },
{
    match line.pop() {
        Some(b'\n') => Ok(line),
        _ => Err("E_PROTOCOL: incomplete runner response"),
    }
}

pub(crate) fn session_end<F>(trailing: u64, success: bool, failure: F) -> (out: Result<(), String>)
    where F: FnOnce() -> String,
    requires trailing == 0 && !success ==> failure.requires(()),
    ensures if trailing != 0 {
        out matches Err(e) && e@ == "E_PROTOCOL: trailing runner response"@
    } else if success { out == Ok::<(), String>(()) }
    else { out matches Err(e) && failure.ensures((), e) },
{
    if trailing != 0 { return Err("E_PROTOCOL: trailing runner response".to_string()); }
    if success { Ok(()) } else { Err(failure()) }
}

/// A child can reject the request before reading all of stdin.
pub(crate) fn query_result<T, E, F, G>(
    success: bool, written: Result<(), E>, failure: F, decode: G,
) -> (out: Result<T, E>)
    where F: FnOnce() -> E, G: FnOnce() -> Result<T, E>,
    requires !success ==> failure.requires(()), success && written.is_ok() ==> decode.requires(()),
    ensures if !success { out matches Err(e) && failure.ensures((), e) }
        else { match written {
            Err(e) => out == Err::<T, E>(e),
            Ok(()) => decode.ensures((), out),
        } },
{
    if !success { return Err(failure()); }
    match written { Err(e) => Err(e), Ok(()) => decode() }
}

pub(crate) fn failure_message<F>(stderr: String, fallback: F) -> (out: String)
    where F: FnOnce() -> String,
    requires stderr@.len() == 0 ==> fallback.requires(()),
    ensures if stderr@.len() == 0 { fallback.ensures((), out) } else { out == stderr },
{
    proof {
        reveal_strlit("");
        if stderr@.len() == 0 { assert(stderr@ =~= ""@); }
    }
    if stderr.as_str() == "" { fallback() } else { stderr }
}
}

#[cfg(not(verus_keep_ghost))]
use serde::{Serialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{BufRead, BufReader, Write},
    path::Path,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
};
#[cfg(not(verus_keep_ghost))]
type Result<T, E = String> = std::result::Result<T, E>;

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Stream {
    protocol: &'static str,
    child: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
}
#[cfg(not(verus_keep_ghost))]
impl Stream {
    // verus-boundary 6d2fb50989bf547415719e82519081844e475f360862b9cca36861b23d87177a Run the native stream action and pass the owned stream to finish_validation for completion.
    pub(crate) fn with<T>(
        protocol: &'static str,
        cwd: Option<&Path>,
        action: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let mut stream = Self::start(protocol, cwd)?;
        let result = action(&mut stream);
        super::inputs::finish_validation(result, Some(stream), |mut stream| stream.finish())
    }

    // verus-boundary ca41b888f3abfcc34ede9a939493569abfcade86a971723a0105ed160563ddf9 Configure the optional process working directory and open the installed runner with OS pipes.
    pub(crate) fn start(protocol: &'static str, cwd: Option<&Path>) -> Result<Self> {
        let mut command = Command::new("chrono-harness");
        if let Some(cwd) = cwd {
            command.current_dir(cwd);
        }
        let mut child = command
            .arg(protocol)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|error| format!("start chrono-harness {protocol}: {error}"))?;
        Ok(Self {
            protocol,
            input: child.stdin.take(),
            output: BufReader::new(child.stdout.take().unwrap()),
            child,
        })
    }
    // verus-boundary b294e96bdf10dc8708c29ed1b19312f1be17f68f3949d618350fb32bea820c22 Serialize one JSON request to the child and decode the complete line returned by response_body.
    pub(crate) fn exchange<T: DeserializeOwned>(
        &mut self,
        operation: &impl Serialize,
    ) -> Result<T> {
        let input = self.input.as_mut().ok_or("closed runner session")?;
        serde_json::to_writer(&mut *input, operation).map_err(|error| error.to_string())?;
        input
            .write_all(b"\n")
            .and_then(|()| input.flush())
            .map_err(|error| error.to_string())?;
        let mut line = Vec::new();
        self.output
            .read_until(b'\n', &mut line)
            .map_err(|error| error.to_string())?;
        let line = response_body(line)?;
        serde_json::from_slice::<Result<T>>(&line).map_err(|error| error.to_string())?
    }
    // verus-boundary 51a5192383949953fe77e17334077d8a61c093d2a27e765e9f94f9aaca4cbc5e Close stdin, drain stdout and wait for the process before passing byte count and status to session_end.
    pub(crate) fn finish(&mut self) -> Result<()> {
        self.input.take();
        let trailing = std::io::copy(&mut self.output, &mut std::io::sink());
        let status = self.child.wait().map_err(|error| error.to_string())?;
        session_end(
            trailing.map_err(|error| error.to_string())?,
            status.success(),
            || format!("{} {status}", self.protocol),
        )
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Stream {
    // verus-boundary 4afde6d9ebb01172bf9cd26c4c93753f1842d52c0fbd79c3cd56d900b65b9c17 Expose the native input handle state to close_open_session and finish the child on drop.
    fn drop(&mut self) {
        let _ = close_open_session(self.input.is_some(), || self.finish());
    }
}

#[cfg(not(verus_keep_ghost))]
/// Invoke a one-request installed tool and collect the child's original outcome.
// verus-boundary 38133943d71636170ded00f4c403d231e0e36054185630a67684aa498bcdd271 Serialize the single request and forward it to query_bytes.
pub(crate) fn query<T: DeserializeOwned>(
    program: &str,
    operation: &str,
    cwd: Option<&Path>,
    request: &impl Serialize,
) -> Result<T> {
    let bytes = serde_json::to_vec(request).map_err(|e| e.to_string())?;
    query_bytes(program, operation, cwd, &bytes)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e853d408001ae80fea2ed61acabb5131ba78789edf92fff0ff80a7df027e72a6 Bind the child process, joined stdin writer and JSON decoder to query_result and failure_message.
fn query_bytes<T: DeserializeOwned>(
    program: &str,
    operation: &str,
    cwd: Option<&Path>,
    bytes: &[u8],
) -> Result<T> {
    let mut command = Command::new(program);
    if let Some(root) = cwd {
        command.current_dir(root);
    }
    let mut child = command
        .arg(operation)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("start {program} {operation}: {error}"))?;
    let mut stdin = child.stdin.take().unwrap();
    let (output, written) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(bytes));
        let output = child.wait_with_output();
        (output, writer.join().expect("JSON input writer panicked"))
    });
    let output = output.map_err(|error| error.to_string())?;
    query_result(
        output.status.success(),
        written.map_err(|error| error.to_string()),
        || {
            let message = String::from_utf8_lossy(&output.stderr)
                .trim_end()
                .to_owned();
            failure_message(message, || {
                format!("{program} {operation}: {}", output.status)
            })
        },
        || {
            serde_json::from_slice(&output.stdout)
                .map_err(|e| format!("{program} {operation}: {e}"))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
/// Ask the runner which launched the child for the complete original receipt.
// verus-boundary 6f04985f150e4555c869150f2d16c33cda05da162c5be53f4430d79651814b32 Serialize the launch receipt header and pass command_input bytes to the runner.
pub(crate) fn record<T: DeserializeOwned>(
    root: &Path,
    program: &str,
    args: &[String],
    env: &std::collections::BTreeMap<String, String>,
    timeout_seconds: u64,
    output_limit_bytes: usize,
    digest: &str,
    input: &[u8],
) -> Result<T> {
    let header = serde_json::json!({"program":program,"args":args,"env":env,
        "timeout_seconds":timeout_seconds,"output_limit_bytes":output_limit_bytes,"expected_sha256":digest});
    let header = serde_json::to_vec(&header).map_err(|e| e.to_string())?;
    let bytes = command_input(header, input);
    query_bytes("chrono-harness", "record-command-v1", Some(root), &bytes)
}
