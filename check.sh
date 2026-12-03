#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -eq 0 ]]; then
  /bin/sh .chrono-harness/ci/install.sh
  export PATH="$PWD/.chrono-harness/bin:$PATH"
  export CHRONO_CHECK_SOURCE=${CHRONO_CHECK_SOURCE:-local}
  exec .chrono-harness/bin/chrono-harness check
fi
if [[ $# == 1 && $1 == --native ]]; then
  exec chrono-host-bootstrap native-scratch run /bin/bash ./check.sh --native-in-directory
fi
if [[ $# -ne 1 || $1 != --native-in-directory ]]; then
  echo 'usage: ./check.sh [--native]' >&2
  exit 2
fi

scratch=${CHRONO_NATIVE_SCRATCH:?missing native check directory}
export TMPDIR="$scratch"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$scratch/cargo}"
cargo fmt --check --manifest-path crates/registration-fixture/Cargo.toml
cargo fmt --check --manifest-path crates/judge-registration/Cargo.toml
cargo fmt --check --manifest-path crates/judge-registration-tests/Cargo.toml
product=crates/judge-registration/Cargo.toml
tests=crates/judge-registration-tests/Cargo.toml
# Cargo resolves the selected native test's local packages. FILEMAP owns the
# traversal from each manifest to the test that must run when it changes.
cargo metadata --locked --format-version 1 --filter-platform host-tuple --manifest-path "$tests" |
  jq --arg root "$(pwd -P)/" --slurpfile map .chrono-harness/FILEMAP.json '
    [$map[0].files[] | .path as $path | .edges[] | . + {from: ("file:" + $path)}] as $files
    | [.packages[] | select(.source == null) | .manifest_path | ltrimstr($root)
       | {id: ., node: ("file:" + .), reference: ., reason: "local Cargo package"}] as $manifests
    | {base: [], candidate: ($files + $map[0].project_edges), seeds: $manifests, reachable_only: false}
  ' | chrono-judge-filemap closure-v1 |
  jq -e --arg target 'test:judge-registration-tests' '
    (.closure.predecessors | keys) as $manifests
    | [.closure.traversed[] | select(.edge.kind == "test-execution" and .edge.to == $target)
       | .seeds[]] as $covered
    | ($manifests - $covered) as $missing
    | if ($manifests | length) == 0 then error("Cargo reported no local manifests")
      elif ($missing | length) > 0 then
        error("E_INPUT_UNDECLARED: local Cargo manifests missing a registered path to " + $target + ": " + ($missing | join(", ")))
      else true end
  ' > /dev/null
if [ "$(uname -s)" = Linux ]; then
  cat > "$scratch/trace-cc" <<'LINKER'
#!/bin/sh
trace=$(mktemp "$TMPDIR/link-trace.XXXXXXXX")
printf '%s\n' "$@" > "$trace.argv"
/usr/bin/cc -Wl,--trace "$@" > "$trace"
status=$?
cat "$trace"
exit "$status"
LINKER
  chmod 700 "$scratch/trace-cc"
  export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-C linker=$scratch/trace-cc"
fi
export RUSTC_LOG=rustc_codegen_ssa::back::link=info
cargo build --locked --message-format=json-render-diagnostics --manifest-path "$product" > "$scratch/build.jsonl" 2>"$scratch/product-link.log"
export CHRONO_TEST_REGISTRATION="$CARGO_TARGET_DIR/debug/chrono-judge-registration"
CHRONO_TEST_GIT=$(command -v chrono-test-git) || { echo "chrono-test-git is required by registration tests" >&2; exit 1; }
export CHRONO_TEST_GIT
# Cargo invokes the test executables with the fixture first on PATH.
# Build scripts and the compiler keep their normal environment.
mkdir "$scratch/test-bin"
ln -s "$CHRONO_TEST_GIT" "$scratch/test-bin/git"
ln -s "$CARGO_TARGET_DIR/debug/chrono-harness-test-cli" "$scratch/test-bin/chrono-harness"
test_runner=$(jq -cn --arg path "PATH=$scratch/test-bin" '["/usr/bin/env", $path]')
cargo test --locked --manifest-path "$tests" --config "target.'cfg(all())'.runner=$test_runner" --color never -- --format pretty 2>"$scratch/tests-link.log" | tee "$scratch/tests.log"
python3 - "$scratch/product-link.log" "$scratch/tests-link.log" <<'OBSERVE'
import hashlib
import json
from pathlib import Path
import os
import re
import shlex
import shutil
import subprocess
import sys

def command(*args):
    return subprocess.check_output(args, text=True).strip()

def observe(path):
    path = Path(path).absolute()
    if not path.is_file():
        print(json.dumps({"missing": str(path)}))
        return
    links = []
    resolved = Path(path.anchor)
    for part in path.parts[1:]:
        resolved = resolved / part
        while resolved.is_symlink():
            target = os.readlink(resolved)
            links.append([str(resolved), target])
            resolved = Path(os.path.normpath(resolved.parent / target))
    with path.open("rb") as f:
        digest = hashlib.sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            digest.update(block)
    print(json.dumps({"path": str(path), "resolved": str(resolved),
                      "links": links, "length": path.stat().st_size, "sha256": digest.hexdigest()}))

paths = set()
sysroot = Path(command("rustc", "--print", "sysroot"))
sdk = Path(command("xcrun", "--show-sdk-path")) if sys.platform == "darwin" else None
system_libraries = set()
link_commands = 0
for log in sys.argv[1:]:
    for line in Path(log).read_text().splitlines():
        if "rustc_codegen_ssa::back::link " not in line or "-o" not in line:
            continue
        argv = shlex.split(line)
        link_commands += 1
        for index, arg in enumerate(argv):
            if arg.startswith(str(sysroot) + "/") and Path(arg).is_file():
                paths.add(arg)
            if arg.startswith("-l") and len(arg) > 2:
                system_libraries.add(arg[2:])
            if arg == "-isysroot":
                sdk = Path(argv[index + 1])
print(json.dumps({"link_commands": link_commands, "sysroot": str(sysroot),
                  "sdk": str(sdk), "libraries": sorted(system_libraries)}))
if sdk:
    for tool in ("cc", "clang", "ld", "ar"):
        paths.add(command("xcrun", "--find", tool))
else:
    trace_dir = Path(sys.argv[1]).parent
    traces = list(trace_dir.glob("link-trace.*"))
    print(json.dumps({"actual_link_driver_calls": sum(p.suffix == ".argv" for p in traces)}))
    for trace in traces:
        for line in trace.read_text().splitlines():
            path = Path(line.strip().split("(", 1)[0])
            if path.is_absolute() and path.is_file() and not str(path).startswith(str(Path(sys.argv[1]).parent) + "/"):
                paths.add(os.path.normpath(path))
    for name in ("cc", "ld", "as", "ar"):
        path = shutil.which(name)
        if path:
            paths.add(path)
    paths.add(command("/usr/bin/cc", "-print-prog-name=collect2"))
for tool in ("cargo", "rustc", "rustfmt"):
    paths.add(command("rustup", "which", tool))
for tool in ("tee", "grep", "jq", "chrono-judge-filemap", "git", "bash", "rustup", "cargo", "rustc", "mise", "cc", "ar", "verus", "chrono-host-bootstrap"):
    tool_path = shutil.which(tool)
    if tool_path:
        paths.add(tool_path)
paths.update(("/bin/bash", "/usr/bin/git"))
# The same absolute Git program identifies both macOS host policies.
if sdk:
    selected = Path(command("xcrun", "--sdk", "macosx", "--show-sdk-path"))
    print(json.dumps({"selected_sdk": str(selected), "selected_sdk_target": os.readlink(selected) if selected.is_symlink() else None}))
for program in ("cargo", "rustc", "rustfmt", "rustup", "/bin/bash", "jq"):
    print(json.dumps({"version_program": program, "version_stdout": command(program, "--version")}))
print(json.dumps({"system_git_version": command("/usr/bin/git", "--version")}))
for name in sorted(system_libraries) if sdk else []:
    path = sdk / "usr/lib" / ("lib" + name + ".tbd")
    paths.add(str(path))
    if path.is_file():
        for install_name in re.findall(r"/usr/lib/system/lib[A-Za-z0-9_+.\-]+[.]dylib", path.read_text()):
            member = sdk / (install_name[1:-len(".dylib")] + ".tbd")
            paths.add(str(member))
for path in sorted(paths):
    observe(path)
OBSERVE

for consumer in \
  execution_plan_queries_enforce_operation_identity_and_both_resource_limits \
  execution_plan_limits_are_inclusive_and_require_time_and_output \
  classification_preparation_consumes_each_endpoint_and_starts_only_admitted_selectors \
  protocol_field_errors_precede_launch_and_positive_values_are_preserved \
  git_facts::input_closure_bindings_accept_explicit_external_nodes \
  git_facts::required_candidate_snapshot_is_rejected_by_registration \
  retained_input_duplicates_check_each_descriptor_and_refresh_on_each_validation; do
  grep -Fxq "test $consumer ... ok" "$scratch/tests.log" || {
    echo "E_VERUS_COVERAGE: required registration consumer did not pass: $consumer" >&2
    exit 1
  }
done

coverage_failure() {
  echo "E_VERUS_COVERAGE: $*" >&2
  exit 1
}

# Read the exact library selected by Cargo in the build of the tested executable.
stem=$(chrono-host-bootstrap select-native-cargo-library "$(pwd -P)/$product" "$scratch/build.jsonl") ||
  coverage_failure "native library was not identified"
chrono-host-bootstrap check-compiler-sources native "$stem" \
  src/lib.rs src/registrations.rs src/verified_nodes.rs src/verified_path_components.rs \
  src/inputs.rs src/system_alias.rs src/verified_readiness.rs src/input_coverage.rs src/verified_input_coverage.rs \
  src/execution.rs src/classification_inputs.rs src/verified_scheduling.rs src/verified_snapshot_header.rs \
  src/verified_snapshot_records.rs src/schema.rs src/verified_object_fields.rs \
  src/verified_reference_syntax.rs || coverage_failure "native registration decisions differ from required sources"
