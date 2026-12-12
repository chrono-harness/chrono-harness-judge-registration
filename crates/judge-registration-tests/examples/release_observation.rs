//! Release checks before and after the pinned Runner becomes available.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
fn missing_projects(code: i32, line: &String) -> (accepted: bool)
    ensures accepted == (code == 2 && line@ == "projects collection missing"@),
{ code == 2 && *line == "projects collection missing".to_string() }

fn installed(count: usize, fields: usize, path: &String, image: &String) -> (accepted: bool)
    ensures accepted == (count == 1 && fields == 1 && path@ == image@),
{ count == 1 && fields == 1 && *path == *image }
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{installed, missing_projects};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::symlink;
    use std::{
        env, fs,
        io::Write,
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;
    fn execute(cmd: &mut Command, stdin: &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> {
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let write = child.stdin.take().unwrap().write_all(stdin);
        let out = child.wait_with_output()?;
        write?;
        Ok((
            out.status.code().ok_or("child terminated by signal")?,
            out.stdout,
            out.stderr,
        ))
    }

    fn query(run: &mut Run<'_>, cmd: &mut Command, input: Value) -> Result<Vec<u8>> {
        let data = if input.is_null() {
            String::new()
        } else {
            format!("{input}\n")
        };
        let (code, out, err) = run(cmd, data.as_bytes())?;
        std::io::stderr().write_all(&err)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        Ok(out)
    }

    fn observe(output: &[u8], valid: impl Fn(&Value) -> bool) -> Result<()> {
        let mut last = false;
        for row in serde_json::Deserializer::from_slice(output).into_iter::<Value>() {
            last = valid(&row?);
            println!("{last}");
        }
        if !last {
            return Err("unexpected judge response".into());
        }
        Ok(())
    }

    fn registry(binary: &Path, temp: &Path, run: &mut Run<'_>) -> Result<()> {
        std::io::stdout().write_all(&query(
            run,
            Command::new(binary).arg("--version"),
            Value::Null,
        )?)?;
        let sample = json!({"projects":[],"scripts":[{"id":"example","actions":{"verify":{"operation":"example.check","tool":"python3","argv":["check.py"]}}}]});
        let methods = query(
            run,
            Command::new(binary).arg("execution-methods"),
            sample.clone(),
        )?;
        observe(&methods, |row| {
            row["example.check"]
                == json!([{"owner":"script:example","operation":"example.check","tool":"python3","argv":["check.py"]}])
        })?;
        let owners = query(run, Command::new(binary).arg("test-owners"), sample)?;
        observe(&owners, |row| *row == json!({}))?;
        let (code, out, err) = run(Command::new(binary).arg("execution-methods"), b"{}\n")?;
        fs::write(temp.join("registration-error"), &err)?;
        std::io::stdout().write_all(&out)?;
        let mut found = false;
        for line in String::from_utf8_lossy(&err).split('\n') {
            if missing_projects(code, &line.to_string()) {
                println!("{line}");
                found = true;
            }
        }
        if !found {
            return Err(format!("missing projects rejected incorrectly, exit {code}").into());
        }
        Ok(())
    }

    fn binding(binary: &Path, temp: &Path, run: &mut Run<'_>) -> Result<()> {
        let request = json!({"operation":"nonartifact-paths","config":{"artifacts":[{"path":".chrono-harness/state/"}]},"paths":["src/demo.rs",".chrono-harness/state/run"]});
        let output = query(run, Command::new(binary).arg("worktree-inputs-v1"), request)?;
        observe(&output, |row| row["paths"] == json!(["src/demo.rs"]))?;
        let install = temp.join("registration-install");
        let host = temp.join("registration-host");
        fs::create_dir_all(&install)?;
        fs::create_dir_all(host.join(".chrono-harness/bin"))?;
        let image = install.join("chrono-judge-registration");
        fs::copy(binary, &image)?;
        let executable = ".chrono-harness/bin/chrono-judge-registration";
        symlink(&image, host.join(executable))?;
        let digest: String = Sha256::digest(fs::read(binary)?)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let version = query(run, Command::new(binary).arg("--version"), Value::Null)?;
        let version = std::str::from_utf8(&version)?
            .trim_end_matches('\n')
            .rsplit(' ')
            .next()
            .unwrap();
        let request = json!({"operation":"bound-judge-path","binding":{"id":"initial-registration","executable":executable,
            "version":version,"sha256":digest,"argv":["--protocol","chrono-initial-judge/v1"],"selector":"every-initial","after":[],"modes":["inventory"]}});
        let out = query(
            run,
            Command::new("chrono-harness")
                .arg("judge-evidence-v1")
                .current_dir(host),
            request,
        )?;
        let rows = serde_json::Deserializer::from_slice(&out)
            .into_iter::<Value>()
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let row = rows.first().unwrap_or(&Value::Null);
        let expected = image
            .canonicalize()?
            .into_os_string()
            .into_string()
            .map_err(|_| "non-UTF8 image path")?;
        let ok = installed(
            rows.len(),
            row.as_object().map_or(0, |o| o.len()),
            &row["Ok"].as_str().unwrap_or_default().to_string(),
            &expected,
        );
        println!("{ok}");
        if !ok {
            return Err(format!("unexpected installed judge evidence {rows:?}").into());
        }
        Ok(())
    }

    pub fn run() -> Result<()> {
        let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
        let dist = temp.join("dist");
        let package = dist.join(format!(
            "chrono-judge-registration-{}",
            env::var("PLATFORM")?
        ));
        match env::args().nth(1).as_deref() {
            Some("build") => {
                let binary = PathBuf::from(env::var("CARGO_TARGET_DIR")?)
                    .join("release/chrono-judge-registration");
                registry(&binary, &temp, &mut execute)?;
                fs::create_dir(dist)?;
                fs::copy(binary, package)?;
                Ok(())
            }
            Some("binding") => binding(&package, &temp, &mut execute),
            _ => Err("expected build or binding".into()),
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn rejected_collection_must_keep_diagnostic_and_exit() {
            for (code, msg, ok) in [
                (2, "projects collection missing\n", true),
                (0, "projects collection missing\n", false),
                (2, "projects collection missing!\n", false),
            ] {
                let d = tempfile::tempdir().unwrap();
                let mut commands = vec![];
                let res = registry(Path::new("/judge"), d.path(), &mut |cmd, data| {
                    assert_eq!(cmd.get_program(), "/judge");
                    let op = cmd.get_args().next().unwrap().to_str().unwrap();
                    commands.push(op.to_owned());
                    if data == b"{}\n" {
                        return Ok((code, vec![], msg.as_bytes().to_vec()));
                    }
                    if op == "--version" {
                        assert!(data.is_empty());
                        return Ok((0, vec![], vec![]));
                    }
                    let input: Value = serde_json::from_slice(data)?;
                    assert_eq!(input["scripts"][0]["actions"]["verify"]["tool"], "python3");
                    Ok((
                        0,
                        if op == "test-owners" {
                            b"{}".to_vec()
                        } else {
                            br#"{"example.check":[{"owner":"script:example","operation":"example.check","tool":"python3","argv":["check.py"]}]}"#.to_vec()
                        },
                        vec![],
                    ))
                });
                assert_eq!(
                    commands,
                    [
                        "--version",
                        "execution-methods",
                        "test-owners",
                        "execution-methods"
                    ]
                );
                assert_eq!(res.is_ok(), ok);
                assert_eq!(
                    fs::read(d.path().join("registration-error")).unwrap(),
                    msg.as_bytes()
                );
            }
        }

        #[test]
        fn only_one_physical_installed_path_is_admitted() -> Result<()> {
            for n in 0..4 {
                let tmp = tempfile::tempdir()?;
                let binary = tmp.path().join("chrono-judge-registration-test");
                fs::write(&binary, b"abc")?;
                let mut calls = 0;
                let result = binding(&binary, tmp.path(), &mut |cmd, input| {
                    calls += 1;
                    let op = cmd.get_args().next().unwrap().to_str().unwrap();
                    let bytes = match op {
                        "worktree-inputs-v1" => {
                            let req: Value = serde_json::from_slice(input)?;
                            assert_eq!(
                                req["paths"],
                                json!(["src/demo.rs", ".chrono-harness/state/run"])
                            );
                            br#"{"paths":["src/demo.rs"]}"#.to_vec()
                        }
                        "--version" => b"chrono-judge-registration 1.2.3\n".to_vec(),
                        "judge-evidence-v1" => {
                            assert_eq!(cmd.get_program(), "chrono-harness");
                            let req: Value = serde_json::from_slice(input)?;
                            assert_eq!(req["operation"], "bound-judge-path");
                            assert_eq!(req["binding"]["version"], "1.2.3");
                            assert_eq!(
                                req["binding"]["sha256"],
                                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
                            );
                            let link = cmd
                                .get_current_dir()
                                .unwrap()
                                .join(req["binding"]["executable"].as_str().unwrap());
                            assert!(link.is_symlink());
                            let path = if n == 3 { link } else { link.canonicalize()? };
                            format!("{}\n", json!({"Ok":path}))
                                .repeat(if n == 3 { 1 } else { n })
                                .into_bytes()
                        }
                        _ => panic!(),
                    };
                    Ok((0, bytes, vec![]))
                });
                assert_eq!(calls, 3);
                assert_eq!(result.is_ok(), n == 1);
            }
            Ok(())
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    native::run()
}
