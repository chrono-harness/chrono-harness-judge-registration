# chrono-harness-judge-registration 使用说明

[English](USAGE.md) · [产品使用](../README.zh-CN.md) · [产品规范](../spec/catalog.zh-CN.json)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

验证项目登记、执行方法与消费合同。

## 安装与选版

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。本仓默认安装策略为 `pinned`。固定配方读取 [.config/mise/conf.d/chrono-harness.toml](../.config/mise/conf.d/chrono-harness.toml)。模板答案 `tool_versions` 可以为每个工具选择 stable、preview 或精确标签。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 会为已选组织工具安装各自最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。本仓 CI 由 `.chrono-harness/ci/install.sh` 安装登记的检查工具。各分支、标签和 detached HEAD 使用相同规则。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。[本仓开发步骤](../CLAUDE.md)采用英文，可对照[同版中文规则](https://github.com/chrono-harness/chrono-harness-instructions/blob/8ca5c8c09a47aeececce1a963678d4263520e0eb/rules.json)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 本仓验证

在准备好的主检出运行 `mise exec -- chrono-worktree start --host-root . --config .chrono-harness/worktree.json --kind feature --name TASK --path DESTINATION`。TASK 为短分支名，DESTINATION 为已有工作树外未占用的绝对路径。命令生成本地完整检查用于确定基线的来源回执。普通分离检出缺少此回执。在新检出中工作。

产品位于 [`crates/judge-registration`](../crates/judge-registration)。原生测试位于 [`crates/judge-registration-tests`](../crates/judge-registration-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 执行本仓的检查。

开发检查按操作所需功能准入。Git 事实读取在浅克隆补取端点时使用 Git 2.19 加入的 `fetch --filter`。本地检查的工作树准备使用 Git 2.31 加入的 `rev-parse --path-format=absolute`。CI 与开发机适用同一冻结决定，只有决策人对具体范围单独显式授权才能更改。[组织准入政策](https://github.com/chrono-harness/chrono-harness-main/pull/278)

## 失败恢复和保留

安装失败时先读原始错误，核对下载地址、校验值和平台，恢复后重跑相同的安装命令。检查失败时保留两端提交和失败的操作报告，修正输入后在新提交重跑登记检查。PR 的 `check` 通过后合入，再核对实际落地提交和推送检查。

原生检查入口用 `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]` 启动编译或测试。子程序从 `CHRONO_NATIVE_SCRATCH` 取得本次专用目录。成功且读者退出后即可回收；失败或中断的目录保留 86400 秒，仍持租约时继续保全。需要留存的诊断应在窗口内转存并核对摘要。 本仓现有的 `mise run harness-maintain-checks` 同时执行报告和编译目录的维护。

## 工作树自动维护

在主检出运行 `mise run harness-setup` 会安装[固定版本](maintenance-worker.toml)的维护程序，每两小时检查一次[本仓登记](cleanup.json)。关联工作树连续闲置六小时后，维护程序核对使用者并先保全源码。原分支保持不变。未解除保护的目录继续保留。需要恢复时按[工作树恢复说明](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理)读取回执中的原提交、暂存和工作区引用。

CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。停用已有服务请从主检出执行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。
