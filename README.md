# chrono-harness-judge-registration

For a fresh base capture, Inputs supplies `baseline: true` and `endpoint` with `base`, `candidate` and `commit` to Registration. The commit must be the distinct base. Capture and DELTA queries keep ordinary checkout files and may return an empty set. They skip absolute paths (including system aliases), SDK and Xcode inputs, sysroot members, registered installed programs and their relative members. The candidate still observes its selected machine inputs. Reusing previous results still requires the original evidence.

[中文](README.zh-CN.md) · [Setup and checks](.chrono-harness/USAGE.md) · [Product SPEC](spec/catalog.json) · [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)

Registration validates project registries, execution methods and consumer contracts. It interprets the same fixed base and candidate for the judges that select tests, schedule work and verify results.

## Read your first registry

[Install the selected tools](.chrono-harness/USAGE.md). From the host root, use the installed CLI to inspect the file inventory and query test owners.

```sh
chrono-judge-registration filemap .chrono-harness/FILEMAP.json
chrono-judge-registration test-owners < .chrono-harness/projects.json
```

The first command reads the root table and sibling fragments. The second maps owners to test IDs, including explicit groups. Release previews use the map to select affected units. For a local build use `cargo build --locked --manifest-path crates/judge-registration/Cargo.toml`. The build, tests and proofs use repository sources and locked third-party dependencies.

For the query commands below use JSON on stdin unless a path argument is shown. Read JSON from stdout and diagnostics from stderr. Direct queries normally exit 0 on success and 2 on input, decoding or transport failure. Some queries return a business rejection in JSON even on exit 0. Inspect the documented result before using it.

### Recover from a rejection

For `E_USAGE` run `chrono-judge-registration --help` and check the command and positional arguments. For `E_PROTOCOL` check the request shape, encoding and size. Preserve both endpoints and original files. Use the reported path and JSON pointer to correct the owning registry. Check pinned tool identities if a lookup changed, then repeat the original query on the corrected candidate. For `E_CONTRACT_FREEZE` use the [thaw procedure](#freeze-a-contract).

<a id="filemap-分片--filemap-fragments"></a>
## Register FILEMAP fragments

Place `filemap.template.json` and `filemap.project.json` beside the root in `.chrono-harness/`. Give each a `files` array. Rerun the filemap command after saving. Root rows come first, followed by sibling `filemap.*.json` files in filename order. Duplicates identify both locations.

A derived repository can maintain verification in its own fragment. Use root FILEMAP syntax for optional `execution_plans`, `project_edges` and `test_costs`. Connect local scripts to dedicated tests with project_edges. Duplicate source, kind and destination triples identify both sources. Use project registry arrays for owners, projects and scripts. Include actions with each project or script. Each file row's verification.roots names operations and paths. Corresponding actions supply argv and output_contract. Runner executes the operations and checks the inputs the compiler actually read.

Use `"unit_tests":{"book":["test:chair44-tests"]}` to append locally owned plans to the existing book unit. Full hosts register execution_units.units in the selected platform configuration. Standalone hosts register policy.units in the chrono-ci-check/v3 recipe selected by canonical_check.profile. Supply the original recipe at the same fixed endpoint. Assign each test once. Conflicts between plans, test costs, owners, projects, scripts, operations, test bindings or unit assignments name both files and JSON pointers.

For external inputs, add test_input_closure to the fragment defining the test's execution_plans. Use platform syntax for bindings and coverage. List each test's domains in coverage.required and one coverage.rows entry per domain. Bind to registered tool:, input: or environment: nodes with explicit project_edges to that test. Manuscripts, scripts and data files still use FILEMAP file edges. Tool versions establish tool identity only. Register runtime libraries and downloads using their own evidence. For unknown inputs declare `state: "unresolved"`, empty bindings and a specific reason. The endpoint records that gap and fails if the test is selected.

Use v5 selected-tests. Each endpoint reads its own Git originals. If existing plans lack coverage, add actual declarations to the base configuration supported by the old entry, verify and merge first. When installing the fragment-capable version move those declarations into the fragment. Each plan, binding ID and coverage consumer has one source.

When removing a producer with its paired test, add retirements to the original fragment. Use workflow fields kind, id, replacement and reason. Use script or project for the producer and test for the other row, both with null replacement. Registration checks the original fragment definitions, pairing and remaining candidate references against the fixed base. Collection preserves unresolved domains in input_selection.joint_retirements. Check both environments for active and replacement tests.

<a id="固定-git-树的-filemap-保留登记"></a>
### Reserve files in a fixed Git tree

FILEMAP v1 and v2 roots may declare `reserved_files`. Each row supplies selector, owner, surface, cost and edges, with optional verification as for ordinary files. Select one canonical repository-relative literal path such as `{"path":"dir/Solution.lean"}` or recursively match a literal suffix using `{"directory":"dir/Modules","suffix":".lean"}`.

Send `filemap-tree-view-v1` a JSON object containing the root path in path, fixed endpoint documents indexed by path in documents and Git mode strings indexed by path in tree. Success returns filemap and file_origins with exit 0. Replace reservations with concrete rows for matching regular blobs (100644 or 100755), preserving verification. Each generated row names the root and /reserved_files/<index> pointer. Consumers apply ordinary verification classification to each path. Missing files create no rows. Ordinary inventory checks cover unmatched paths.

Reject selector overlaps with one another or literal root or fragment rows even when no file matches. Also reject matched symlinks (120000) and gitlinks (160000). Input or registration errors exit 2 on stderr. Reservations require explicit fixed trees. Hosts without reservations may use `filemap-view-v1`. For proof-only PRs the caller verifies a protected base and identical reservations on both sides. Normal owner maintenance can add declarations.

Both view commands also accept projects_path and config_path. Include the project root, selected platform configuration or standalone check recipe, root FILEMAP and all its fragments in documents from one Git endpoint. Receive merged projects and config for the requested paths alongside filemap and file_origins. Full registration uses each endpoint's configured paths. Project endpoints independently before comparison.

<a id="从条件定位登记文件"></a>
### Trace criteria to registered files

Send `criterion-bindings-v1` the same path, documents and tree plus repository (owner/name), commit (full lowercase OID) and bindings_path. Include that binding array and all root-directory fragments in documents. The caller verifies commit and original bytes.

In [criterion-bindings.json](.chrono-harness/criterion-bindings.json) use the product requirement ID and the content label after `:criterion:` in the corresponding English `chrono-spec graph` node. The query adds the commit. Copy path and owner from FILEMAP. Each row binds one file. Several criteria may share it.

| kind | Relation |
| --- | --- |
| document | references |
| source | implements |
| test or proof | checks |
| host (consumer) | consumes |

For effective rules use kind rule, requirement, criterion, rule ID in rule, source repository in repository and the chosen language's body digest in sha256. Also bind a file other than documentation for that criterion. Pass the same host's original `chrono-instructions rules --host-root . --trace` result as rules_trace. The caller verifies the originals and actual selection and guide digests.

Registration checks source, language, selection and guide registrations, managed block currency, unique selected ID and digest. Each criterion consumes the host rule instance, which may be shared. Nodes retain catalog, selection and output information. Execution remains unknown. Check necessity against the guide and actual agent decisions. For Linux ARM64 release criteria read the workflow, received bytes and checksums. Filemap checks cross-repository edge type combinations with Registration's node types. Find external results in catalog evidence.

Success returns chrono-concepts/v1 and exits 0. Pass the result file to `chrono-spec graph --fragment` with the same catalog revision to verify criteria. Use full criterion or rule IDs with --reverse to locate files, or a file node ID to locate criteria. Nodes refer to FILEMAP rows and edges to binding rows. Missing files, ownership mismatches and duplicates give locations on stderr and exit 2. The query reads no working tree, leaves test selection untouched and cannot establish test success.

<a id="对照变更两端"></a>
### Compare endpoints

Only source bindings accept a nonempty trace. The implements edge preserves that contract. A changed contract counts as an endpoint difference. Consumers verify originals for supported contracts. Unknown contracts stay unknown.

Pass criteria to criterion-bindings-v1 to enable per-criterion checks. The catalog reader supplies every ID as `product/requirement@commit:criterion:label` from this SPEC revision independently of bindings. To compare, supply one level of base containing the same repository's complete previous request including previous criteria. The current program checks both endpoints.

For removed criteria provide successors with full old ID in from, all new IDs in to, and reason. List multiple targets for a split, use several rows with one target for a merge and an empty array for retirement. These declarations establish identity only. Verify replacements separately.

Exit 2 for wrong repository or version, missing targets and duplicate dispositions. Even with exit 0 inspect coverage.gaps for affected full IDs. Missing files, stale bindings and missing dispositions leave independent paths readable. See base_gaps for historical gaps, added and removed for inventory changes and changed for renames or changed responsibilities. Documentation references alone create no execution obligation. Supply both endpoints in the actual direction of a subsequent switch.

<a id="冻结契约"></a>
## Freeze a contract

In the FILEMAP v1 or v2 root, select a registered regular file or one SPEC v2 requirement in it. Paths are relative to the host root and may name targets registered in fragments.

```json
{
  "contract_freeze": [
    {"path": "spec/catalog.json", "requirement": "judge-registration/registry-evolution"},
    {"path": "crates/judge-registration-tests/tests/reference_syntax.rs"}
  ]
}
```

Run the existing host check with a supporting judge and both endpoints fixed. A new declaration requires one unique candidate target. Once in the base, compare whole files by Git mode and object ID. For requirements compare file mode, catalog ownership, requirement ID, behavior, acceptance and requires, including array order. Other requirements, evidence and indentation may change. Deleting, renaming, moving the declaration or rewriting during thaw fails with E_CONTRACT_FREEZE and the affected path and ID. Malformed declarations fail when FILEMAP is read.

To thaw, keep the contract intact and add `"thaw":{"reason":"Split the return value","impact":"Readers must consume two fields"}` to the same row. Both strings must be nonempty. Merge separately. Verify the next check uses a base containing that record, then migrate implementation, consumers and tests. Remove thaw during migration to refreeze, remove the row to retire or leave thaw unchanged to stay unfrozen. Two commits in one PR still compare only PR endpoints.

Full registration transitions and ci-transition-v1 use the current judge on fixed Git inputs. Without freezes there are no extra Git reads. Listing FILEMAP or querying SPEC alone cannot compare endpoints. The check cannot establish that the thaw rationale is true or that behavior is correct. Run behavioral tests. Keep the root table unfrozen so it can carry thaw declarations.

<a id="rust-生产函数的契约"></a>
## Check Rust production contracts

Register `chrono-judge-registration rust-contracts .chrono-harness/config.json` in initial adoption and registry change plans. Append a production project or script ID for that unit's regular plan. Both commands read candidate sources from the repository root. Test edges from production files must reach the unit's proof plan and contract check.

For a FILEMAP with `reserved_files`, append `"--candidate", "{candidate}"` to both argument lists, after the optional unit ID. The runner substitutes the full commit OID. For a direct check, pass `--candidate "$OID"` with the same fixed OID in a clean checkout. The command uses `chrono-harness git-facts-v1` to check the checkout and expand reservations from the candidate Git modes before checking production sources. Omitting the OID with reservations exits 2.

Use `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or `verus! { ... }` for postconditions on the actual function. For functions limited to external calls or protocol forwarding, put `// verus-boundary <sha256> <reason>` immediately before the declaration. Diagnostics identify function and digest. Recheck the boundary after editing. Normal `chrono-harness check` runs registered whole-root proofs with `--no-cheating --no-external-by-default`. External I/O behavior tests check call results. The CLI exits 1 for reported contract violations and 2 for invocation errors.

## Query reference

The installed execution-methods and test-owners queries accept stdin directly. Full host checks need the host's selected Runner and Routes executables on PATH. Runner's record-command-v1 returns original process records for decoders and classification selectors. Routes verifies units through check-unit-assignments-v1. Install Diagnostics for rolling logs.

### Choosing pipes and files for queries

Ordinary JSON queries work on stdin and stdout. For larger views, use [chrono-bulk](https://github.com/chrono-harness/chrono-harness-runner/tree/6987f8bd72036b7e46fa0acec9380b03c667067d/crates/bulk) to create one `Exchange` per call. Configure `CHRONO_BULK_V1` only for that child and pass `Exchange::input` to stdin. Supply the operation name, both pipe budgets and both logical byte limits. After checking process and stream success, call `finish` on the original stdout before decoding. Drop the exchange on failure.

Each direction independently carries plain JSON below 64 MiB if it fits the pipe. Otherwise an 80-byte receipt binds the private file, invocation, direction, length and SHA-256. A smaller pipe cannot carry the receipt. Failed checks abort delivery. A negotiated response uses plain JSON even with a gzip option present.

A negotiated view is limited to 256 MiB in each direction and any smaller caller limit. The six direct input views (execution methods, test owners, both test bindings, FILEMAP and classification) and direct `classification-inputs-v1` calls retain their 64 MiB input limits. A forwarded `prepare-command-v1` call may carry up to 256 MiB after Runner admission. CI transitions and CI collection replies are limited to 128 MiB. Judge protocols, execution limits and saved evidence keep their own checks. A nested selector uses its own exchange.

### Projects and worktrees

- `execution-methods` reads a projects and scripts registry up to 64 MiB. It maps each operation ID to all declarations, including owner, operation, tool, argv and registered output_contract. Keep duplicate declarations so release recipes can detect ambiguity. Reading, parsing, registration and writing errors go to stderr with exit 2.
- `test-owners` validates the same input using test binding rules. `test-bindings-v1` indexes every owner, action and operation binding by test ID. CI runs registered terminal operations and connects affected tests to owners. `scoped-test-bindings-v1` uses the same shapes. It validates the full v2 schema first and uses scoped CI binding rules for v1.
- `execution-declarations-v1` reads filemap and projects. It validates full plans and per-operation limits, then returns plans and a methods decision. Ok retains all declarations including duplicates. Err preserves errors for Routes after checking unit ownership. Invalid plans exit 2.
- `configuration-edges-v1` reads complete filemap and effective_config for one endpoint. It validates configuration edges and returns an array to append to project_edges, empty for no declarations or a different selection. Duplicate edges or missing required effective configuration exit 2.

For `worktree-inputs-v1` send a JSON object. Worktree supplies data it already read and retains its Git receipts. Success returns JSON and exits 0. Rejection explains why on stderr and exits 2.

| operation | Input | Output |
| --- | --- | --- |
| snapshot | entry and fixed documents by path, plus Git modes by path in tree for reserved_files at the same commit | effective_config path and selected filemap after full validation |
| custody-config | config | filemap_path after host configuration validation |
| custody-filemap | filemap | valid set to true after format validation |
| nonartifact-paths | config and paths | Runner checks artifact directories and returns remaining paths in order |

### Plan snapshot capture

`input-profile-v1` reads config and inspect_execution_units. It returns credential_environment names and, on request, verified has_execution_units. Inputs uses these to omit credentials and decide whether to project per unit.

`collection-inputs-v1` reads config, base, candidate and selected. Both endpoints map paths to registry documents. Return required input IDs as base and candidate arrays. The optional unit adds an explicitly requested candidate unit and projects previous and current assignments onto both endpoints. Omission or null requests ordinary collection. Unknown units exit 2.

`capture-plan-v1` accepts a configuration path in config and fixed registration documents in documents. Supply unit for one unit or pass an endpoint's IDs from collection-inputs-v1 in required. Registration checks every ID and resolves only selected installed files. Both options together, invalid registries and unknown units exit 2. Success returns effective_config, selection, schema and required. Inputs captures actual environment and files and publishes the snapshot.

A present input registered as a tool at the same path may end in a link under `.chrono-harness/bin/` to an external regular release file. The plan returns its resolved local path in installed_paths by ID. Capture reads it while registration and snapshots retain the logical host location. Ordinary inputs use their original paths.

Retired native base fingerprints can skip live capture if the candidate removes both ID and location. This applies to absolute files, SDK aliases and Xcode tools. Still check supplied snapshots against endpoints and originals. Keep observations matching historical declarations in the original snapshot. Unit and collection effective inputs exclude retired entries even if still installed. Continue checking repository files, installed tool members and pinned sysroot members.

### Tool versions and platform files

Use config v5, judges v2 and `chrono-initial-check/v2` together. Keep only `path` in `runner`. Remove `version` and `sha256` from judge bindings, `expected_version` from tools and `length` and `sha256` from inputs. Null is also rejected. Retain the program, probe arguments, input location and presence. Read old registries as historical data. Keep each process record and retained input bound to the original execution.

For a real feature dependency such as book.switch using git switch, declare `"version_requirements":[{"consumer":"book.switch","feature":"git switch","minimum":"2.23.0"}]` on that tool. Use a nonempty array with the project, script or input preparation operation ID, or facts_git for Git facts. Declare a feature once per operation. Runner with tool-version-v1 checks three-part numeric minimums for selected operations only.

**Rust sysroots.** Register `relative_to_sysroot` with `tool` and `target` and a relative `location`. Register the launcher and any required Verus backend `rust_verify` as `relative_to_tool` members. Use the live compiler’s `--print sysroot --print target-libdir` output.

Capture verifies files belong to the selected Rustup toolchain and checks the compiler-reported sysroot and target library directory. Pass the same inherited_environment as the snapshot, with missing values and credentials represented by null. Read installed_paths and verify length and digest. For required members recheck the live candidate directories in that environment. Restrict paths to `$RUSTUP_HOME/toolchains/<toolchain>`, defaulting RUSTUP_HOME to `$HOME/.rustup`. Supported native Rust targets are macOS ARM64 and Linux x86-64. Check historical lengths and digests against originals.

For `baseline-capture-plan-v1`, put the fixed base request in capture and the physical absolute directory of verified release archives in release_toolchains. For v5 supply the verified sysroot directory itself. For older snapshots use full Rust toolchain names for subdirectories. Check native platform, compiler declarations, launch files and backend digests against the base configuration before checking each selected sysroot length and SHA-256. Probe the candidate compiler with capture-plan-v1.

**macOS.** A selected v5 present file may use sdk_alias with platform and SDK name such as MacOSX15.5.sdk. In relative v5 declarations, replace the first component of location, resolved and ordered links[].path only when it equals sdk_root. Use the actual root selected by xcrun. Resolve sibling paths against its parent. Keep link targets literal. Historical declarations still require the registered SDK name. Each link target is a sibling name. Check absolute declarations at their specified paths. With the same inherited_environment, capture-plan-v1 uses system xcrun to locate the SDK. Check every component and permit registered sibling jumps only at SDK roots and file endpoints. Expand paths to actual installations and return `{alias, sha256, length}` per input ID in sdk_aliases. Verify v3 blob aliases against pinned configuration and platform. Reread blobs for length and digest. For required live inputs recheck SDK selection, links and final bytes.

For Xcode tools declare xcrun_tool true, location clang or ld. Run system xcrun with `--no-cache --sdk macosx --find` under the effective DEVELOPER_DIR and SDKROOT, record the digest and return actual paths in installed_paths.

**Linux.** A selected Linux x86_64 v5 present file may declare system_alias, original absolute location. The alias contains platform linux-x86_64, absolute regular file endpoint resolved and ordered links. Each link records absolute path and literal absolute or relative target. Compare every directory and link with actual lookup and return `{alias, sha256, length}` by ID in system_aliases. The v3 blob preserves the origin. Live validation repeats lookup.

### Interpret fixed views

Filemap, Projects and Workflow share the same base-first interpreter. Use one configuration for both ends and prefer the base error. Production and independent proofs constrain order and results. Downstream verifies JSON interpretation and actual commit bindings.

- `filemap-views` checks both endpoints of a sealed chrono-judge/v1 request with historical transitions and existing view bindings. Each reply includes request_id and both endpoints with their FILEMAP paths and node IDs. For judge_id `cost`, each document contains cost_models, test_costs and ordered files with path, owner and cost. Other judges receive the full interpreted document. Rejection carries request_id and original error. With Git observation both outcomes include git_facts. Read, decode and write failures exit 2.
- `classification-views-v1` validates identity and interprets the same sealed endpoints and historical conversions. Each endpoint reports workflow path and changed FILEMAP surfaces and semantic_fields. The documents contain relevant interpreted registries and warning_code comes from that workflow. Mixed reads other documents from the specified commits. Responses bind request_id, base and candidate, preserving original error on rejection and git_facts when bound. Decode or transport errors exit 2.
- `classification-inputs-v1 SELECTOR` reads a sealed native request. It passes DELTA, registration, prior impact and costs with bindings to the absolute program `SELECTOR plan-classification-v1`. The selector returns base and candidate path arrays and context for forwarding. Accept only declared paths present on that DELTA side. Prefer interpreted registries, otherwise read the corresponding commit. Return Runner's judge-pipeline input producer response with completed Git reads on success or business failure.
- `impact-views-v1` reads originals as two path-indexed UTF-8 maps in base then candidate order. Preserve whitespace and newlines. For operation.mode endpoints supply base, candidate, config and optional scheduling. For request or collection pass the sealed request, optionally including migration originals bound to the original units for collection. Receive both configurations, registry documents, original schemas, node definitions, active test aliases, scheduling conflicts and repaired base ambiguities. Execution requests also carry environment decisions and identity. Filemap reads originals and computes DELTA, graph closure and impact. Registration returns Git observations only for additional reads. Rejections use request error or endpoint stderr. Decode or process failures exit 2. When `CHRONO_BULK_V1` and `CHRONO_CI_COLLECTION_FILE` are absent, set `CHRONO_IMPACT_VIEWS_GZIP=1` for this command in the child environment to receive a single gzip member containing the same JSON bytes. The default is plain JSON. FILEMAP limits the decoded reply to 256 MiB. The runner applies the existing output limit to the bytes on the wire.
- `workflow-views-v1` reads a sealed request and original registry documents at both commits. Workflow receives configuration, methods, collection operations, effective inputs and retirement declarations. Consumers check language, execution, previous cost and delivery receipts. With replay true recheck only original registration bindings. Both forms return request ID, commit pair and actual Git observations.

### Routes and retirements

`route-views-v1` takes the original sealed request from the initial launch directory. Registration reads both commits in the requested candidate checkout and interprets historical conversions. Return request ID, commit pair and original Git observations. result.Ok includes configurations, FILEMAPs, projects, registration views and candidate plans, methods, test operations, scheduling and reusable tools. result.Err retains registration refusals.

`test-retirements-v1` reads the querying judge and retired_tests IDs. With endpoints.mode documents supply config and path-indexed base and candidate. For collection run in the candidate checkout with a sealed request and migration bound to the original unit as needed. Routes can use view mode with the registration view and config path after obtaining retired tests from Filemap. The retirements map returns replacements, joint retirement (`Ok: null`) or the original error per old test ID. downstream indicates a registered subsequent judge. request_id is bound for collection and null in document mode. Endpoint or transport errors exit 2 on stderr.

After selection send unchanged request, view and selected to `route-inputs-v1` for effective_inputs bound to the request ID. Collection validates retained inputs for selected execution units. Other scopes use their original input rules. Reject mismatched requests, endpoints, registry digests or context.

### Projects and cross-platform collection

`project-views-v1` reads a sealed request, UTF-8 originals by path at both endpoints and validate_inputs for live checkout checks. Request ID and commits bind views, actual configuration paths, pairing, test operations and retirements. Top-level filemap and projects contain merged fragments for the selected endpoint. Read project and script methods from projects and original documents from view.candidate. Return Git observations for historical conversion and preserve registry failures in error.

Platform selector chrono-registration-view/v2 keeps a full candidate. Without historical conversion, base_from_candidate can reference identical document values by path. Keep unique and changed documents in base. Check reconstruction, commits, entry and selected platform configuration against both fixed snapshots. Keep separate originals and receipts for historical conversions.

Ordinary units on a selected platform emit chrono-registration-view/v3. Filemap and Routes may forward it unchanged. Routes reads candidate judges. Projects reads candidate platform configuration and judges. The candidate retains these documents and pre-merge project originals. Restore other documents from the Git commits in binding. Check original entries, platform selection, digests and the three embedded documents. Reject missing originals or inconsistent bindings. Cross-platform collection uses the original unit's bound platform. Recheck conversions and retained v2 views against their own originals.

`project-evidence-v1` reads original request, interpreted view and evidence. Live mode rechecks inputs after execution. Retained mode reads caller artifact maps and optional transport. Unit mode verifies the original view and projects effective inputs. For same-platform Projects collection, set include_impact true in unit evidence to receive commits and impact_views. Rebuild Filemap inventory from Git-verified unit registrations at both endpoints, resolved ambiguities and effective environment. Require matching unit request, commits and candidate entry environment. Success returns request ID and effective inputs. Failure exits 2 on stderr. `check-project-registry-v1` applies the same structural validation to one projects document and returns JSON null.

For `native-unit-view-v1` in a cross-platform collection checkout, pass native request, original supplied_view, reported effective_inputs, CI-verified source_selection and source_binding, artifacts and nullable transport. Runner rereads both fixed commits. Registration checks the original view, historical conversions and input files and returns original request ID, commit pair and verified effective inputs. Filemap requests projection impact for both endpoints' nodes, ownership and environment. Projects requests projection projects and reads merged projects and scripts in view.projects with corresponding impact_views.

### CI scheduling and collection

- `check-documents-v1` takes entry and path-indexed documents for a Git endpoint. After validating all registries return the effective configuration path as a JSON string and exit 0. Bad input or registration exits 2 with a reason on stderr.
- `scoped-execution-v1` reads filemap, projects and artifacts at one endpoint. FILEMAP may provide only schema_version, execution_plans, execution_scheduling and reference_syntax. Validate projects, plan limits, scheduling declarations and reference syntax. Return the scoped-test-bindings-v1 table. Use host plans in v1. Invalid registration exits 2 on stderr.
- `scoped-startup-v1` takes that same input for CI with startup consumption contracts. bindings keeps the original table. In startup, methods gives owners, tools and arguments, plans gives operations and owners gives test owners. Each has independent success or failure. CI consumes each when needed.
- For changed scoped scheduling declarations send both endpoints to `scheduling-tests-v1`, each with scheduling and operations arrays by test ID. Global parameter changes return tests in all plans on both sides. Local resource or output claim changes return directly affected tests and tests contending for those resources or outputs on either side.

For scoped CI transitions, send `ci-transition-v1` config (registry entry), full base and candidate IDs, documents as two path maps in base-first order, and retired containing only selected removed tests. Schedule with `"mode":"schedule"` or execute live with `"mode":{"execute":{"environment":{}}}` populated for the run. Git-bound callers verify the pinned candidate configuration first and declare git.config and git.git_facts without process lists. Read historical files as needed. Scheduling refuses transitions requiring execution of a historical conversion.

Read previous, candidate, additional git_facts and result. Ok contains candidate tool declarations, conversions and reusable tools plus replacements, original definitions and costs per selected retired test. Err retains registration rejection. Both business results exit 0. Decode or transport failures exit 2.

Without `CHRONO_BULK_V1`, use size-based response delivery by setting `CHRONO_CI_TRANSITION_FILE` for `ci-transition-v1` or `CHRONO_CI_COLLECTION_FILE` for `impact-views-v1`. Supply an absolute path ending in `/reply.json` in a fresh private directory (mode `0700`). The caller removes the directory after success or failure. Registration encodes the plain JSON once and selects delivery by its UTF-8 byte count, including escapes.

- Below 67108864 bytes, read the JSON directly from stdout. Registration creates no file.
- From 67108864 through 134217728 bytes inclusive, Registration exclusively creates the file with mode `0600` and writes the same bytes. After flushing the file it writes only `chrono-ci-file-v1 `, the 64 lowercase hexadecimal digits of the file's SHA-256 and a line feed to stdout. Check file size, bound the read and verify the digest before decoding.
- Larger replies fail before file creation.

The corresponding setting takes precedence even when empty. Invalid paths and delivery failures exit nonzero without switching transports. When the setting is absent, `ci-transition-v1` writes plain JSON to stdout and `impact-views-v1` retains its independent `CHRONO_IMPACT_VIEWS_GZIP=1` option.

For full scheduling use mode full-schedule and empty retired. Read selected configurations, FILEMAPs and projects for both endpoints and all candidate test operation bindings. Preserve rejection when scheduling needs historical decoding.

For full collection send `impact-views-v1` operation.mode ci-collection, sealed request and originals preserving exact UTF-8 at both endpoints. Check commits and request_id. outcome.ready supplies the same planning inputs and outcome.error retains registry errors. Only historical conversions requiring original reports produce outcome.needed units. Retrieve those originals and reuse the request and endpoint documents with units and originals lists in operation.migration. Collection rechecks selected original reports and conversions.

### Git, identity and execution evidence

For sealed impact, project and workflow queries Registration opens one git-facts-v1 session using Runner on PATH. It verifies Git bindings for the request. Historical decoding reads both fixed commits and checks the candidate checkout. Callers receive actual Git process records. Full CI collection opens a session only for Git reads needed by historical decoding.

Ordinary and initial registration use Runner for real checkout roots, fixed trees and original registries. Ordinary checks compare DELTA. Initial checks require a parentless candidate. Both verify judge executable SHA-256 through judge-evidence-v1. Initial inventory also compares the absolute path to the running judge. Hosts can bind external installations through relative `.chrono-harness/bin/<command>` entries. Both check original bytes against decoded values and return bound Git observations. Routes, Filemap, classification and collection retirement queries also read sealed endpoints through Runner.

In projects v2, dedicated tests can use assertion_helpers to associate an owned test with operations performing assertions, for example `{"test:word_count_test":["words.check-result"]}`. Require explicit ownership and a nonempty list of unique operation IDs. Projects checks plans and operation originals.

Preserve the configured chrono-effective-inputs/v1 or v2 schema. New producers set identity_schema to chrono-effective-input-identity/v2. Hash RFC 8785 JCS bytes of `[identity_schema, schema, endpoints]` with SHA-256. Encode lengths from 0 through 9007199254740991 as JSON integers and larger u64 values as decimal strings without leading zeros. Collection and project projection validate the original identity before recomputing it at the same version for filtered endpoints. For manifests without identity_schema use legacy JCS within the safe length range. Regenerate larger historical records from original retained inputs.

FILEMAP plan and per-operation timeout_seconds accept positive u64 integers. Values above 9007199254740991 may also use decimal strings without leading zeros for local worktrees requiring JCS registry digests. Regenerate plans and receipts from fixed sources after changing representations.

<a id="登记决策的证明范围"></a>
## Proof coverage

[Projects](.chrono-harness/projects.json) registers roots, compiler arguments and versions for 14 Verus operations. [FILEMAP](.chrono-harness/FILEMAP.json) selects proofs and native cases by change. PR and dev push collection read original unit reports. Native checks inspect product CLI dep-info and use independent registration-fixture Rust data and the released Git stand-in. Prefix each suffix below with `verify.registration-`.

| Operation suffix | Production use | Boundary |
| --- | --- | --- |
| nodes | Registrations::node_data types files, projects, scripts, inputs, tests, judges, tools and environments for plan selection | NodeKind cloning preserves kind and equality matches identity |
| nodes-tests | Native tests import production types | Enumerate eight kinds independently, compare every pair and verify copies |
| readiness | Check status, input closure and endpoint commits | Exact active status, three input conditions and required bindings |
| readiness-tests | Activation and endpoint inputs | Proposed, unresolved, missing or wrong endpoints and permitted legacy omissions |
| input-coverage | input_coverage::shape checks status and counts, distinguishing absent | bound and absent require bindings, not-applicable and permitted unresolved have none |
| input-coverage-tests | Closure uses registered domain rows | Vary status, binding counts and closure status independently |
| scheduling | execution::scheduling checks participating claims | Each planned operation has a declaration, allowing extra production operations |
| scheduling-tests | Complete and incomplete plans | Distinguish extra claims from a missing claim |
| snapshot-header-tests | inputs::snapshot_shape shares header and selector checks with producers and readers | v1 to v3, unknown schemas, selector fields and links, absence, direct versions, null versus omitted fields and first configured version diagnostic for missing or mismatched endpoints |
| snapshot-records-tests | inputs::retained_shape passes JSON to parse_retained to decode or return the original error | Missing and unknown field order, absent, bytes, blob, paths, digests, lengths and decoder calls |
| path-components and path-components-tests | Enumerate relative host and external absolute components and reject any ASCII case of .git | Four raw bytes, every case, near matches, non-ASCII and SDK sibling-only hops. Native entry also checks full path errors and call order |
| reference-syntax-tests | schema::validate_reference_syntax decodes, asks Runner about paths and checks prefixes, suffixes and base | Independent combinations of prefixes, suffixes, base, empty strings and path results. Native adapter checks paths and 250 versus 251 entries |

Machine proofs cover the named Verus models. Native tests also cover JSON adapters, calls and error propagation using protocol substitutes for Git and Runner. Correctness still depends on actual Cargo, rustc and Verus output, selected binaries, filesystem isolation of temporary directories and digest comparisons. Clean temporary builds after checks. GitHub originals last one day.

<a id="本地检查产物"></a>
## Keep local evidence

Run `mise exec -- ./check.sh` on committed changes. Units and collection publish originals in their own directories. Successful operations release Verus libraries and dependency files after judge readback. Within 24 hours transfer reports and referenced originals with their relative paths intact and read them back outside the checkout.

Run `mise run harness-maintain-checks` to release expired successful reports after reading and delivery finish. Later rounds reclaim unreferenced originals. Without events or explicit maintenance expired files remain on disk.

Update behavior, acceptance and prerequisites in the implementation PR. Maintain the [Chinese translation](spec/catalog.zh-CN.json) with the English catalog. From the entry repository use `mise exec -- chrono-spec list judge-registration`.
