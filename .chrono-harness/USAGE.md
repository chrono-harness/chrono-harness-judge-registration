<a id="chrono-harness-judge-registration-使用说明"></a>
# Developing chrono-harness-judge-registration

[中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [SPEC](../spec/catalog.json) · [Chrono Harness components](https://github.com/chrono-harness/chrono-harness-main)

Registration checks project registrations, execution methods and consumer contracts. Open development PRs against `dev`. Stable releases come from `main`.

## Install the selected tools

Run these commands at the root of a fresh checkout with mise installed.

```sh
mise trust
mise run harness-setup
```

Each setup resolves the latest public stable release of each Chrono command in the [installation request](installer/request.json). After verification it records versions and platform checksums in `.chrono-harness/state/tool-selection/versions.toml` and refreshes the managed guide. Reread [CLAUDE.md](../CLAUDE.md) or its AGENTS.md alias after success. The [mise recipe](../.config/mise/conf.d/chrono-harness.toml) supplies defaults before selection and pins Rust and Verus.

The [template answers](template-answers.yml) select `stable`. Keep the rendered request in sync with per-tool `tool_versions` overrides such as `preview` or an exact release tag.

For a temporary preview run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. Each selected organization tool resolves its own latest preview. Substitute `stable` or an exact `v` tag as needed. Run ordinary setup again to restore this repository's choices. Branches, tags and detached checkouts use the same rules.

CI detection, unit execution and aggregation use the [fixed component actions](ci/fixed-components/action.yml) and [install.sh](ci/install.sh). Dependency PRs update these action pins independently. To identify the Registration CLI that checked a unit, compare its recorded executable digest with the release asset. A development build can report the same version as an earlier release.

<a id="本仓验证"></a>
## Check a change

For a local full check, create a sibling checkout from the prepared main checkout with `mise exec -- chrono-worktree start --host-root . --config .chrono-harness/worktree.json --kind feature --name TASK --path DESTINATION`. Replace TASK with the short branch name and DESTINATION with an unused absolute path outside existing worktrees. This records the origin receipt used to select the fixed base. A plain detached checkout lacks that receipt. Work from the new checkout.

Edit the [product](../crates/judge-registration) and its [native tests](../crates/judge-registration-tests) together. Commit the change on a work branch, then run `mise exec -- ./check.sh` at the repository root. Git fact reads need Git 2.19 for fetch --filter when fetching missing endpoints in shallow clones. Local worktree preparation uses rev-parse --path-format=absolute from Git 2.31. Local and CI checks follow [the frozen dependency requirements](https://github.com/chrono-harness/chrono-harness-main/pull/278). Only explicit authorization from the decision owner can change their scope.

Read local reminders with `mise exec -- chrono-pr pr-reminders` and check GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`. Wait for the required `check` result before merging. Verify the landed commit and push check.

## Recover and retain evidence

If installation fails, read the original error and check the platform, download URL and checksum. Restore access and run the same setup command. For a failed check, retain the commit pair and failing operation report. Correct the input, commit the fix and repeat the registered check.

Native checks launch compilers and tests with `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]`. Each child receives a private directory in `CHRONO_NATIVE_SCRATCH`. It can be reclaimed after success and reader exit. Failure or interruption retains it for 86,400 seconds, longer under an active lease. Export any needed diagnostics within that window and verify digests.

The committed [retention policy](retention.json) applies on first checkout. Run `mise run harness-maintain-checks` to maintain check reports and compilation directories.

<a id="工作树自动维护"></a>
## Automatic worktree maintenance

On a main checkout, `mise run harness-setup` installs the [pinned maintenance worker](maintenance-worker.toml). Every two hours it checks the [cleanup policy](cleanup.json). After six hours of inactivity in a linked checkout, it checks for users and preserves sources first. Original branches stay unchanged. Protected directories remain. For recovery use the original commit, staging and working tree references from the receipt as described in the [worktree recovery guide](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理).

CI and linked checkouts skip installation. Use `CHRONO_WORKTREE_TIMER=off mise run harness-setup` to skip installation for one invocation. To disable an existing service run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` from the main checkout.
