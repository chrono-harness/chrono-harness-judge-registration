# chrono-harness-judge-registration

新采集基线时，Inputs 向登记器传入 `baseline: true` 和带 `base`、`candidate`、`commit` 的 `endpoint`。采集提交必须等于基线且与候选不同。采集和 DELTA 查询保留检出内的普通文件，结果可以为空。二者跳过绝对路径（含系统别名）、SDK 和 Xcode 输入、sysroot 成员、已登记的安装程序及相对安装成员。候选仍实测所选机器输入。复用旧结果仍须提供原始证据。

[English](README.md) · [安装与检查](.chrono-harness/USAGE.zh-CN.md) · [中文规范](spec/catalog.zh-CN.json)

验证项目登记、执行方法与消费合同。

## 首次查询

使用 `cargo build --locked --manifest-path crates/judge-registration/Cargo.toml` 构建。按根目录 AGENTS.md 安装本仓工具后，运行 `mise exec -- ./check.sh` 按当前 Git 变更执行登记的原生检查与证明。

在宿主根目录用已安装的命令查看合并后的文件表及每个所有者的测试 ID。

```sh
chrono-judge-registration filemap .chrono-harness/FILEMAP.json
chrono-judge-registration test-owners < .chrono-harness/projects.json
```

遇到 `E_USAGE` 时用 `chrono-judge-registration --help` 核对命令和位置参数。`E_PROTOCOL` 表示须检查请求结构、编码和大小。保留原件与两端提交，根据文件路径和 JSON 指针修正负责仓登记，核对工具身份后用新候选复验。部分查询退出 0 仍可能返回业务拒绝，须读取对应结果。

## FILEMAP 分片

在 `.chrono-harness/` 下放入 `filemap.template.json` 和 `filemap.project.json`，每个文件使用 `{"files": [...]}`。运行 `chrono-judge-registration filemap .chrono-harness/FILEMAP.json` 即可读到合并后的文件行。工具先读根表，再按文件名顺序读取同目录的 `filemap.*.json`。保存后再次运行即可看到修改。 重复登记会标出两处来源。

派生仓库可在同一分片维护自己的验证。除必填的 `files` 外，`execution_plans`、`project_edges` 和 `test_costs` 使用根 FILEMAP 的格式。分片可用 `project_edges` 将自己声明的脚本连到专属测试。起点、种类和终点均相同的边重复登记时，错误列出两处来源。`owners`、`projects` 和 `scripts` 使用项目登记的数组格式；每个项目或脚本连同其 actions 一起登记。验证根在文件行的 `verification.roots` 中指定操作和路径，验证操作的 `argv` 和 `output_contract` 由相应 action 提供。由 runner 执行操作并核验编译器实际读取的输入。

宿主启用执行单元时，分片可用 `"unit_tests":{"book":["test:chair44-tests"]}` 将本分片的计划追加到现有的 `book` 单元。完整宿主在所选平台配置的 `execution_units.units` 登记单元。独立宿主在 `canonical_check.profile` 指定的 `chrono-ci-check/v3` 配方的 `policy.units` 登记单元。调用方提供同一固定端点的配方原件。每个测试只分配一次。根表和分片的计划、测试成本、所有者、项目、脚本、操作、测试绑定或单元归属冲突时，错误包含两处文件路径和 JSON 指针。

为自己的测试登记外部输入时，在定义该 `execution_plans` 的同一分片加入 `test_input_closure`。对象中的 `bindings` 和 `coverage` 使用平台配置的格式。每个 `coverage.required` 列明该测试使用的域，每个域对应一行 `coverage.rows`。已绑定的输入须指向宿主登记的 `tool:`、`input:` 或 `environment:` 节点，并在 `project_edges` 明确连接到该测试。书稿、脚本和数据文件沿用 FILEMAP 文件边。工具的版本声明只能支持该工具的身份，运行时库与下载内容分别按实际证据登记。未知输入填写 `state: "unresolved"`、空绑定及具体原因。判官将该原因计入本端未解决项，选中该测试时报告失败。

分片的生产者和配对测试一起移出宿主时，在原 `filemap.*.json` 中添加 `retirements` 数组。每行沿用 workflow 的 `kind`、`id`、`replacement`、`reason`。生产者填 `script` 或 `project`，测试填 `test`，两行 `replacement` 都为 `null`。判官按固定基线核对原分片的定义、配对和候选的剩余引用。汇总在 `input_selection.joint_retirements` 留下旧测试的未决域，现役或替代测试仍核对双端运行环境。

平台配置须使用 v5 的 `selected-tests`。基线和候选分别读取自身 Git 原件。已有计划缺覆盖时，先在旧入口支持的基线配置补上实际声明，验收并合入默认分支。安装支持分片的版本时，再把同一组声明移入项目分片。宿主定义的 plan、绑定 ID 及覆盖消费者必须有唯一来源。

### 从条件定位登记文件

`chrono-judge-registration criterion-bindings-v1` 从标准输入读一个 JSON 对象。调用方从同一固定 Git 提交提供 `filemap-tree-view-v1` 的 `path`、`documents` 和 `tree`，另填 `repository`（组织名/仓名）、`commit`（完整小写 OID）与 `bindings_path`。把该路径的绑定数组和根表所在目录的全部 FILEMAP 分片也放进 `documents`。调用方负责核实提交和原始字节。

本仓用 [criterion-bindings.json](.chrono-harness/criterion-bindings.json) 连接验收条件及其实际登记文件。每行的 `requirement` 填本产品条款 ID，`criterion` 填 `chrono-spec graph` 中该条件节点的 `:criterion:` 之后的内容标签。查询时自动加上本次提交。按 FILEMAP 填写 `path` 和 `owner`。用 `kind` 显式声明 document、source、test、proof 或 host（使用方），依次产生 references、implements、checks、checks 或 consumes。每项声明指向一个文件，同一文件可以对应多个条件。

核实需求终点时，宿主指南把生效规则交给执行任务的 agent。这类条件按指南与实际决定核对，单独执行登记器无法证明用户的需求。Linux ARM64 发行条件需回读发行工作流、实收字节与校验和。跨仓边的类型组合由 FILEMAP 判官核对，登记器提供节点类型。相应外部结果从产品目录的 `evidence` 定位。

连接生效规则时，在绑定数组中为每个适用条件添加一条 `kind` 为 `rule` 的记录。沿用 `requirement` 和 `criterion`，另填 `rule`（规则 ID）、`repository`（规则来源仓）和 `sha256`（该语言的规则正文摘要）。同一条件还须有至少一个非文档的文件绑定。调用方把同一宿主的 `chrono-instructions rules --host-root . --trace` 原结果放入输入的 `rules_trace`，负责核实原件以及选择文件、指南的实收摘要。

登记器核对规则来源和语言、选择与指南的文件登记、受管块是否当前、同一 ID 是否唯一且已选中、摘要是否匹配。每项条件通过 `consumes` 指向宿主中的规则实例。多个条件可共用一个实例。节点保留规则目录、选择和输出信息，实际执行状态仍为 `unknown`。

成功退出 0，标准输出为 `chrono-concepts/v1`。把结果作为 `chrono-spec graph --fragment` 的参数，在同一版本目录中核对条件存在。按规则或条件的完整 ID 加 `--reverse` 可回查相应文件，按文件节点 ID 可查对应条件。文件节点来源指向 FILEMAP 行，边来源指向绑定行。缺文件、错误归属或重复登记退出 2 并在标准错误标注位置。该查询不读取工作树，不修改选测依据，也不证明测试已通过。

`filemap-view-v1` 和 `filemap-tree-view-v1` 均可额外接收 `projects_path`、`config_path`。调用方把同一 Git 端点的项目根、选定的平台配置或独立检查配方、根 FILEMAP 和该目录的分片都放入 `documents`。返回值按所请求的路径包含合并后的 `projects`、`config`，以及现有的 `filemap` 和 `file_origins`。完整的登记入口使用本端配置指定的路径。基线和候选各自投影，再比较两端。

### 对照变更两端

仅 `kind` 为 `source` 的绑定可选填非空字符串 `trace`。对应的 implements 边保留合同原值。合同变更计入该条件的端点差异。登记器不判定运行事实，使用方按已支持的合同核验实际原件，未知合同保持未知。

在同一个 `criterion-bindings-v1` 输入中提供 `criteria` 数组，启用逐条件核对。由目录读取者从这个版本的 SPEC 提供全部条件的完整 ID，格式是 `产品名/条款@提交:criterion:内容标签`。不能从已登记的绑定反推清单。需要比较时，`base` 放同一仓的完整旧查询输入，也含旧版 `criteria`。只能提供一层。查询器用本次程序分别核验两端数据。

移除条件时，`successors` 数组提供每项旧条件的处置。每行的 `from` 是完整旧 ID，`to` 列出全部新 ID，`reason` 给出处置依据。拆分列出多个新 ID，合并则多行指向同一新 ID，退役时显式给空数组。这些声明只能核对身份，不能证明替代实现已通过验收。

清单与仓库或版本不符、处置目标不存在、同一旧条件重复制定处置时退出 2。输入可解读时退出 0，调用方必须检查 `coverage.gaps` 中各完整条件 ID 的诊断。缺文件、失效绑定和缺处置等只影响相关项。独立路径仍可读。历史缺口在 `base_gaps`，新增和删除在 `added` 与 `removed`。有效端点改名或职责变化在 `changed`。文档引用单独变化不新增执行义务。重新切换版本时按实际方向提交两端。

## 冻结契约

宿主可以在 FILEMAP v1 或 v2 根表增加可选的 `contract_freeze` 数组。每行选择一个已登记的普通文件，或该文件中一个 SPEC v2 条款。路径相对宿主根目录。目标可以登记在分片里。下面展示根表中的一个字段。

```json
{
  "contract_freeze": [
    {"path": "spec/catalog.json", "requirement": "judge-registration/registry-evolution"},
    {"path": "crates/judge-registration-tests/tests/reference_syntax.rs"}
  ]
}
```

在使用支持该字段的登记判官和固定两端登记的宿主运行原有检查。首次加入时，判官核对候选中的目标存在且唯一。声明进入基线后，普通文件按 Git 模式和对象 ID 比较。指定条款时检查文件模式、目录归属、条款 ID、`behavior`、`acceptance` 和 `requires`。数组顺序计入比较。改其他条款、补证据或调整 JSON 缩进不影响选定条款。删除、改名、移走声明和同次解冻并改写均会失败。按路径和条款 ID 查看 `E_CONTRACT_FREEZE` 诊断。登记格式错误在读取 FILEMAP 时报告。

需要演进时，给同一行加上 `"thaw": {"reason": "拆分返回值", "impact": "读取方需改取两个字段"}`，保留契约原文。原因和影响均须为非空文本。等这次变更单独合入，确认下一次检查以含有解冻记录的提交为基线，再迁移实现、使用方和测试。删除 `thaw` 即可在本次迁移中重新冻结，退役时移除整行。保留原样的 `thaw` 表示继续解冻。两个提交放进同一个 PR 时，判官仍按 PR 的两个端点判断。

完整登记转换和调用 `ci-transition-v1` 的检查由当前判官读取固定 Git 输入。未声明冻结时不为此读取 Git。仅查看 FILEMAP 或查询 SPEC 无法执行两端比较。该检查约束登记的内容，无法鉴别解冻理由是否属实，也无法证明实现符合预期，仍须运行行为测试。登记判官拒绝冻结根表自身，以便写入解冻声明。

## Rust 生产函数的契约

在采用逐函数检查的项目中，将 `chrono-judge-registration rust-contracts .chrono-harness/config.json` 登记到首次启用和登记变更的测试计划。在命令末尾加上生产项目或脚本 ID，供该单元的日常测试计划使用。两种调用均从仓库根读取候选源码。生产源码的测试边须能选到本单元的证明计划和契约检查操作。

若 FILEMAP 包含 `reserved_files`，在两种调用的参数末尾追加 `"--candidate", "{candidate}"`，单元 ID 写在这两个参数之前。调度器将占位符替换为完整的候选提交 OID。直接检查时，在干净检出中传入同一固定提交的 `--candidate "$OID"`。命令通过 `chrono-harness git-facts-v1` 核对检出，按候选 Git 模式展开预留行，再检查生产源码。存在预留声明但没有给定提交时退出 2。

在实际生产函数上用 `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` 或 `verus! { ... }` 声明后置条件。仅负责外部调用或协议转发的函数可以用紧邻声明的 `// verus-boundary <sha256> <理由>` 说明边界。诊断会提供重现该声明所需的函数位置和摘要。修改函数后应先核对它仍符合所述边界。宿主通过正常的 `chrono-harness check` 执行登记的 `--no-cheating --no-external-by-default` 整根证明，由外部 I/O 行为测试核对调用结果。 `rust-contracts` 报告违例时退出 1，调用错误时退出 2。

## 固定 Git 树的 FILEMAP 保留登记

宿主可在 FILEMAP v1 或 v2 根文档中添加 `reserved_files` 数组。每行填写 `selector`、`owner`、`surface`、`cost` 和 `edges`，也可填写普通文件行的 `verification`。选择器使用 `{"path":"dir/Solution.lean"}` 或 `{"directory":"dir/Modules","suffix":".lean"}`。路径是规范的仓库相对字面路径。目录选择器递归匹配该目录内具有指定字面后缀的文件。

调用 `chrono-judge-registration filemap-tree-view-v1` 时，将 `{"path":ROOT,"documents":DOCUMENTS,"tree":TREE}` 作为 JSON 写入 stdin。`path` 是根 FILEMAP 的路径，`documents` 是同一固定端点按路径索引的登记文档，`tree` 是该端点 Git 树中按路径索引的模式字符串。成功退出 0 并输出 `filemap` 与 `file_origins`。结果用匹配的常规 blob（`100644` 或 `100755`）生成具体文件行，移除 `reserved_files`，并为生成的行记录根文档路径和 `/reserved_files/<index>` 指针。生成的行原样保留声明中的 `verification`，使用方针对具体路径执行普通文件行的验证分类检查。未出现的文件不生成行，未命中的路径仍由常规清单检查处理。

选择器彼此重叠或与根表及分片中的字面行重叠时，即使没有匹配文件也会拒绝。匹配到符号链接（`120000`）或 gitlink（`160000`）也会拒绝。输入或登记错误写入 stderr 并退出 2。保留登记仅在提供固定 Git 树的入口生效。未采用保留登记的宿主可继续使用 `filemap-view-v1`。

仅提交证明的 PR 由调用方核对受保护的基线和两端的保留声明一致。普通所有者维护可新增保留声明。

## 登记查询

普通 JSON 查询继续使用标准输入和输出。大批量查询由调用方用 [chrono-bulk](https://github.com/chrono-harness/chrono-harness-runner/tree/6987f8bd72036b7e46fa0acec9380b03c667067d/crates/bulk) 创建本次调用独占的 `Exchange`，指定操作名、双向管道预算与正文上限。只给本次子进程设置 `CHRONO_BULK_V1`，将 `Exchange::input` 写入 stdin。检查进程及读写成功后，将原始 stdout 交给 `finish` 核验再解码。失败时释放交换目录。嵌套查询单独协商。

请求和响应分别选择通道。小于 64 MiB 且未超过对应管道限额的 JSON 直接传输，否则传递绑定私有文件、调用、方向、长度和 SHA-256 的 80 字节回执。预算不足以传递回执或核验失败时终止。协商后使用普通 JSON，忽略压缩输出选项。

单向正文上限为 256 MiB，调用方可指定更小的上限。执行方法、测试归属、两种测试绑定、FILEMAP、分类视图和直接调用的 `classification-inputs-v1` 仍对输入执行 64 MiB 上限。经 Runner 接纳并以 `prepare-command-v1` 转发的请求最多 256 MiB。CI 迁移和收集的响应最多 128 MiB。判官协议、执行预算和留存证据继续执行各自的检查。

登记判官的构建、测试和证明只读取本仓源码与锁定的第三方依赖。安装本仓发行后，`execution-methods` 和 `test-owners` 可直接处理 stdin。宿主执行完整登记检查时，通过 PATH 提供宿主选定的 runner 与 routes。runner 通过 `record-command-v1` 返回解码器和分类选择器的原始进程记录，routes 通过 `check-unit-assignments-v1` 校验执行单元。启用滚动日志的宿主同时安装 diagnostics。

`chrono-judge-registration execution-methods` 从标准输入读取一份项目和脚本登记 JSON，沿用判官的 64 MiB 输入上限。成功时输出从操作 ID 到全部方法的 JSON 映射，包含 owner、operation、tool、argv 和已登记的 output_contract。相同操作 ID 的不同声明分别保留，供发布配方检查歧义。成功退出 0，读取、解析、登记或写出失败退出 2，错误发往标准错误。

`chrono-judge-registration test-owners` 接受同一输入，按测试绑定规则验证登记，输出每个所有者对应的测试 ID 列表，包括显式测试组。宿主的发布预览读取这个映射以选择受影响单元。未协商时这些查询只读标准输入。

`test-bindings-v1` 读取同一份项目登记，按测试 ID 输出全部绑定。每条绑定包含 owner、action 和 operation。CI 用它按登记的终止操作执行测试，并把受影响的测试关联到所有者。

`scoped-test-bindings-v1` 用于 scoped CI，输入和输出与上面的绑定查询相同。项目登记 v2 先通过完整 schema 校验，再返回绑定。v1 沿用 scoped CI 读取旧登记时的绑定规则。错误写入 stderr 并退出 2。

`chrono-judge-registration filemap-views` 接受一个封存的 chrono-judge/v1 请求。在两个固定端点上按判官协议核对登记，保留历史转换和已有视图的绑定检查。成功时输出 request_id、base、candidate，每端保留 FILEMAP 登记路径和全部节点 ID。judge_id 为 `cost` 时，文档只传 cost_models、test_costs 和原序 files，每个文件保留 path、owner 和 cost。其他判官仍收到完整文档。登记拒绝时输出相同 request_id 和原始 error。启用 Git 观察时两种结果都带 git_facts。读取、解码或写出失败时退出 2。成本判官据此读取两端的成本声明。

`chrono-judge-registration worktree-inputs-v1` 从 stdin 读取一个 JSON 对象。成功时 stdout 返回 JSON 并退出 0，拒绝输入时在 stderr 给出原因并退出 2。工作树提供已读取的宿主数据，保留自己的 Git 读取收据。

| operation | 输入 | 输出 |
| --- | --- | --- |
| snapshot | entry 和按路径索引的固定 documents。FILEMAP 有 reserved_files 时，tree 按路径提供同一固定提交的 Git 模式 | 完整登记检查后的 effective_config 路径及该配置选定的 filemap |
| custody-config | config | 通过宿主配置校验的 filemap_path |
| custody-filemap | filemap | FILEMAP 格式通过时返回 valid 为 true |
| nonartifact-paths | config 和 paths | 通过已安装 runner 验证产物目录，按原顺序返回其余路径 |

`chrono-judge-registration classification-views-v1` 从 stdin 读取封存的 chrono-judge/v1 请求。它校验请求身份，按相同固定端点和历史转换规则解释登记，返回 request_id、base、candidate。每端的 endpoint 给出 workflow 路径、变更路径在 FILEMAP 的 surfaces 和 semantic_fields；documents 包含此次变更涉及的已解释登记文档，warning_code 取自本端工作流。mixed 可据此选择所需文档，外部文档仍从指定提交读取。登记拒绝返回原始 error，绑定 Git 的请求同时返回 git_facts。解码或传输失败退出 2。

## 输入采集与平台选择

`chrono-judge-registration input-profile-v1` 接收含 `config` 与 `inspect_execution_units` 的 JSON。返回 `credential_environment` 名称，以及需要检查时经核对的 `has_execution_units`。inputs 以此决定采集时省去哪些环境变量，以及组合快照是否需要按单元计算输入。

`chrono-judge-registration capture-plan-v1` 接受 config（配置入口路径）、documents（调用方从固定提交读取的登记文档）。指定 unit 可捕获一个单元。对固定端点调用 collection-inputs-v1 后，可将该端点返回的输入 ID 数组传入 required。登记判官核对每个 ID，并只解析所选安装文件。unit 和 required 同时出现会退出 2。它执行登记校验并返回 effective_config、selection、schema 及该次捕获所需的输入 ID 集合 required。成功退出 0，未知单元或无效登记退出 2 并写出原错误。实际环境、文件和输出快照由 inputs 负责。 对已声明存在且同路径登记为工具的输入，若 `.chrono-harness/bin/` 下最后一级是树外普通发行文件的链接，返回 `installed_paths`，按输入 ID 给出本机解析出的文件地址。采集器用此地址读原件，输入登记和快照继续引用宿主内的逻辑位置。普通输入仍按原路径核对。

当前 `relative_to_sysroot` 只含 `tool` 和 `target`。用 `relative_to_tool` 登记启动器和所需的 Verus 后端 `rust_verify`。按本次 `--print sysroot --print target-libdir` 输出定位目录，核对 Rustup 根、目标库和成员路径，按快照核验原件。

历史基线采集可调用 `baseline-capture-plan-v1`。调用方在 `capture` 中传入固定基线的采集请求，在 `release_toolchains` 中传入已核验发行归档的物理绝对目录。v5 传入经核验的 sysroot 目录本身。旧格式在目录下按完整 Rust 工具链名存放文件。登记器从基线配置核对本机平台、编译器声明、启动文件和后端摘要，再逐项核对所选 sysroot 成员的长度与 SHA-256。候选端继续使用 `capture-plan-v1` 实测编译器。

使用平台选择器的 v5 macOS 配置可在 `present` 文件上登记 `sdk_alias`。登记平台与 SDK 名称（如 `MacOSX15.5.sdk`），相对声明中，仅当 `location`、`resolved` 或有序 `links[].path` 的首组件完整等于 `sdk_root` 时，才把该组件替换为本次 `xcrun` 所选的实际根。同级路径仍相对实际根的父目录展开，历史声明继续核对 SDK 名称。每个链接的 `target` 是同级名称。完整绝对路径的既有声明仍按其指定位置核验。`capture-plan-v1` 依据同一份 `inherited_environment`，用系统 `xcrun` 查找实际的 macOS SDK，核对选择结果及每级路径，只在 SDK 根和文件终点接纳登记的同级跳转。把相对路径展开到本轮所选的实际安装后，在 `sdk_aliases` 按输入 ID 返回 `{alias, sha256, length}`。登记核对 v3 blob 的别名与固定配置、平台一致，并重读 blob 验证摘要和长度。现役必需输入还重新核对 SDK 查找、路径链和最终文件字节。

同一 macOS 配置的 `present` 输入可用 `xcrun_tool: true`、`location: "clang"` 或 `"ld"` 登记 Xcode 工具。`capture-plan-v1` 以该次有效的 `DEVELOPER_DIR`、`SDKROOT` 运行系统 xcrun 的 `--no-cache --sdk macosx --find` 查询，记录返回文件的摘要，并在 `installed_paths` 返回实际路径。

Linux x86_64 的 v5 平台配置可为 `present` 输入登记 `system_alias`、原绝对位置 `location`。别名包含 `platform: linux-x86_64`、普通文件的绝对终点 `resolved` 及有序 `links`。每步保留绝对地址 `path` 与链接原文 `target`，后者可为相对或绝对路径。登记器按实际查找逐级核对目录和链接，在 `system_aliases` 中按输入 ID 返回 `{alias, sha256, length}`。v3 blob 保留来源，现场复验再次查找。

`collection-inputs-v1` 从标准输入读取 `config`、`base`、`candidate` 和 `selected`。两端的登记文档用路径到 JSON 对象的映射表示。命令按选中的测试返回两端收集所需的输入 ID，可选的 `unit` 将显式请求的候选单元加入所选单元，并将原分配和现分配投影到固定两端。省略或传 null 表示普通收集，未知单元退出 2。成功写出 `base` 和 `candidate` 数组，错误写入 stderr 并退出 2。

候选按 ID 和位置均已移除的旧基线本机指纹可省去现场采集。适用对象是绝对路径文件、SDK 别名和 Xcode 工具。已提供的快照仍核对端点和原件，符合旧声明的观测在原快照中保留为历史事实。单元和汇总的有效输入均排除这些退役项，即使本机仍恰好安装了旧文件。仓内文件、安装工具成员和固定 sysroot 成员仍按登记核对。

当前执行使用配置 v5、判官表 v2 和 `chrono-initial-check/v2`。`runner` 只留 `path`。判官绑定删除 `version` 和 `sha256`，工具删除 `expected_version`，输入删除 `length` 和 `sha256`。旧字段填 null 也会失败。保留程序、探测参数、输入位置和存在性。旧登记只读，各次进程和输入证据仍绑定原始执行。

只为实际使用的功能声明最低版本。例如，脚本的操作 ID 为 `book.switch` 且调用 Git switch，可在它使用的工具上登记 `"version_requirements": [{"consumer":"book.switch","feature":"git switch","minimum":"2.23.0"}]`。数组非空，`consumer` 须是使用该工具的项目、脚本或准备输入操作 ID，Git 事实读取器用 `facts_git`。同一操作的同一功能只登记一次。使用支持 `tool-version-v1` 的 Runner 校验三段数字下限，执行时仅检查选中操作。

## 固定视图与路由

`impact-views-v1` 供 FILEMAP 解释两个固定端点的登记。stdin 中的 `originals` 按基线、候选顺序给出两个按仓内路径索引的 UTF-8 原文表，保留换行和空白。`operation.mode` 为 `endpoints` 时提供 `base`、`candidate`、`config` 和可选的 `scheduling`。为 `request` 或 `collection` 时提供已封存的 `request`，收集时还可提供按原单元绑定的 `migration` 原件。未设置 `CHRONO_BULK_V1` 和 `CHRONO_CI_COLLECTION_FILE` 时，仅对这条命令在子进程中设置 `CHRONO_IMPACT_VIEWS_GZIP=1` 即可接收单个 gzip 成员，解压后的 JSON 字节与默认的普通 JSON 完全一致。FILEMAP 对解码结果设置 256 MiB 上限。runner 继续对传输字节执行原有输出上限。

成功响应包含两个端点的配置、登记文档、原始 schema、节点定义、现役测试别名和调度冲突，以及已修复的基线歧义。执行请求还携带输入环境的判定和请求身份。FILEMAP 负责读取原文、计算 DELTA、图闭包及最终影响。登记工具仅在需要额外读取时返回自己的 Git 观察。注册拒绝通过请求响应的 `error` 或普通端点命令的 stderr 返回，解码与进程失败退出 2。

FILEMAP、projects 和 workflow 共用按基线、候选顺序解释登记原文的路径；两端沿用同一配置，优先返回基线的解释错误。生产与独立证明约束这个顺序和结果，JSON 解释及真实提交绑定由下游核对。

工作流判官调用 `workflow-views-v1`，传入封存请求和两个固定 Git 提交的原始登记文档。登记判官返回该请求对应的配置、方法、收集操作、有效输入和退役声明。语言、方法执行、旧成本及交付凭证由相应使用方核验。传入 `replay: true` 时只重检原登记绑定。两种请求均返回请求 ID、提交对及实际产生的 Git 观察。

`test-retirements-v1` 供 routes 核对本次涉及的退役测试。stdin 中的 `judge` 指定查询方，`retired_tests` 列出待核对的原测试 ID。`endpoints.mode` 为 `documents` 时传入 `config` 和按路径索引的 `base`、`candidate`。为 `collection` 时从候选检出执行，提供封存的 `request`，历史转换按需使用绑定原单元的 `migration`。stdout 的 `retirements` 按原测试 ID 返回替代测试、共同退役（`Ok: null`）或原始错误。`downstream` 指明是否有登记的后续判官，`request_id` 在收集时绑定请求，在文档模式为 null。端点或传输失败退出 2，错误写入 stderr。

`execution-declarations-v1` 接受含 `filemap` 和 `projects` 的 JSON 对象。它验证完整的测试计划和各操作的限制，再输出 `plans` 映射及 `methods` 的判定。方法成功时 `Ok` 包含所有声明（含重名），失败时 `Err` 保留原始错误，供 routes 在执行单元归属检查后使用。计划不合法时退出 2 并把原因写入 stderr。

普通 routes 判官从原启动目录向 `route-views-v1` 提交原封存请求。登记判官按请求中的候选检出路径读取两个固定提交，解释历史转换，返回请求 ID、提交对及原 Git 观察。成功的 `result.Ok` 包含两端配置、FILEMAP、项目文档、登记视图及候选的计划、方法、测试操作、调度和可复用工具。登记拒绝保留在 `result.Err`。

routes 取得 FILEMAP 的退役测试后，可以用 `test-retirements-v1` 的 `view` 模式传入这个登记视图和配置路径。选定测试后向 `route-inputs-v1` 提供同一 `request`、`view` 和 `selected`，取得绑定请求 ID 的 `effective_inputs`。调用方负责原样传递已核验的视图。收集时按选中的执行单元核对保留输入，其他范围使用对应的原输入判法。请求、端点、登记摘要或上下文不符时拒绝。

`configuration-edges-v1` 从标准输入读取固定端点的完整 `filemap` 和 `effective_config`。命令验证配置边登记，输出该配置需追加到 `project_edges` 的边数组。重复边或缺少必需的有效配置时退出 2。未登记配置边或选中其他配置时返回空数组。

`scoped-execution-v1` 读取一个固定端点的 `filemap`、`projects` 和 `artifacts`。FILEMAP 可只提供 `schema_version`、`execution_plans`、`execution_scheduling` 和 `reference_syntax`。命令校验项目、计划限额、调度声明与引用语法，成功后输出与 `scoped-test-bindings-v1` 相同的绑定表。v1 使用宿主声明的计划。无效登记写入 stderr 并退出 2。

`chrono-judge-registration classification-inputs-v1 SELECTOR` 从 stdin 接收封存的原生判官请求。它解释两个固定端点，将 DELTA、登记、前置 impact 和 costs 及其绑定传给调用者给出的绝对路径程序 `SELECTOR plan-classification-v1`。选择器返回两个端点所需的路径数组 `base`、`candidate` 和透传的 `context`。registration 只接受已声明且在对应 DELTA 端点存在的路径，优先使用解释后的登记文档，其余从对应提交读取。stdout 返回 runner judge-pipeline 的输入生产者响应，成功和业务失败均保留本次已执行的 Git 读取记录。

## 项目与跨平台汇总

projects 使用 `project-views-v1` 解释固定端点。标准输入提供封存的 `request`、两端按路径索引的 UTF-8 原文 `originals` 和是否在当前检出核验输入的 `validate_inputs`。输出以请求 ID 和提交对绑定登记视图、实际配置路径、配对归属、测试操作及退役声明。顶层 `filemap` 和 `projects` 包含选定端点合并宿主 FILEMAP 分片后的登记。Projects 从 `projects` 读取项目和脚本的方法，原始项目文档可从 `view.candidate` 核对。历史转换产生的 Git 观察随结果返回。登记错误保留在 `error`。

平台选择器的 `chrono-registration-view/v2` 保留完整的候选登记。没有历史转换时，`base_from_candidate` 可以逐路径引用两端相同的文档值，`base` 保留基线特有或有变动的文档。读取器在固定两端的登记快照上核对还原值、提交、入口与实际平台配置。历史转换保留独立的原件和回执。

在选定平台的普通单元中，Registration 输出 `chrono-registration-view/v3`。Filemap 和 Routes 可以按原样转交该视图。Routes 直接读取候选判官登记，Projects 读取候选平台配置和判官登记。`candidate` 保留这两份文档以及合并分片前的项目原文，供读取器复核。其余文档来自 `binding` 指定的两个 Git 提交；读取器逐端恢复原入口和平台选择，核对登记摘要及三份内嵌文档，并拒绝缺失原件或不一致的绑定。跨平台汇总使用原单元的已绑定平台。历史转换与已留存的 v2 视图仍按各自的原件复核。

`project-evidence-v1` 接收原 `request`、已解释的 `view` 和 `evidence`。`live` 模式在执行后复核现场输入，`retained` 从调用方提供的产物映射和可选运输位置读取原件，`unit` 核对原登记视图后将有效输入投影到单元。同平台 Projects 汇总可以在 `unit` 模式的 `evidence` 中传 `include_impact: true`。响应另含 `commits` 和 `impact_views`，用从 Git 复核的原单元两端登记、修复的歧义和有效环境重建 Filemap 库存。单元请求、提交对和候选入口环境必须相符。成功返回请求 ID 和有效输入，失败写入标准错误并退出 2。`check-project-registry-v1` 接收独立的项目登记文档，调用相同的结构校验，成功返回 JSON null。

跨平台汇总使用 `native-unit-view-v1`。在汇总检出内传入原生单元的 `request`、Registration 原件 `supplied_view`、报告中的 `effective_inputs`、CI 已核实的 `source_selection` 与 `source_binding`，以及原件清单 `artifacts` 和可空的 `transport`。Runner 从固定的 base 与 candidate 提交重读该单元的登记。Registration 核对原视图、历史转换及输入文件，返回原请求 ID、提交对和已验证的有效输入。Filemap 请求 `projection: "impact"`，获取两端节点、归属与有效环境。Projects 请求 `projection: "projects"`，从响应的 `view.projects` 读取合并后的项目和脚本，并取得同一原件对应的 `impact_views`。

## CI 调度与收集

CI 向 `check-documents-v1` 的 stdin 提交 JSON，`entry` 为登记入口，`documents` 按路径提供该 Git 端点的文档。程序核验所有登记后向 stdout 写入选中的有效配置路径（JSON 字符串），退出 0。输入或登记有误时向 stderr 写入原因并退出 2。

scoped CI 使用 `ci-transition-v1` 处理两个固定提交之间的登记变更。stdin 的 `config` 是登记入口，`base` 与 `candidate` 为完整提交 ID，`documents` 按基线、候选顺序提供以路径为键的登记文档，`retired` 仅列出本次选中的已移除测试。声明调度传入 `"mode":"schedule"`，现场执行传入 `"mode":{"execute":{"environment":{...}}}`。绑定 Git 的调用方先校验固定候选配置，再用 `git.config` 和不含进程列表的 `git.git_facts` 声明读取条件。历史文件按需读取，调度遇到必须执行的历史转换时拒绝。

stdout 返回 `previous`、`candidate`、本次额外产生的 `git_facts` 和 `result`。成功的 `Ok` 提供候选工具声明、转换及可复用工具，并逐项给出所选退役测试的替代关系、原定义及原成本。登记拒绝保留在 `Err`。两种业务结果都退出 0，输入解码或传输失败退出 2。

完整 CI 调度向 `ci-transition-v1` 提交 `"mode":"full-schedule"` 和空的 `retired`。程序返回两端按登记选定的配置、FILEMAP 和项目，以及候选测试的全部操作绑定。调度需要历史解码器时保留原来的拒绝结果。

完整 CI 收集向 `impact-views-v1` 提交 `operation.mode=ci-collection`、封存的 `request` 及两端保留确切 UTF-8 字节的 `originals`。响应以 `commits` 和 `request_id` 绑定请求。`outcome.ready` 提供相同的计划输入，`outcome.error` 保留登记错误。只有历史转换需要原报告时，`outcome.needed` 才列出单元。调用方取得这些原件后使用同一请求和端点文档，并在 `operation.migration` 中提供 `units` 与 `originals` 清单。收集按所选单元重新核验原报告与转换记录。

`scoped-startup-v1` 接受与 `scoped-execution-v1` 相同的单端点输入，供启用启动消费合同的 CI 使用。`bindings` 保留原绑定表，`startup` 中的 `methods`、`plans`、`owners` 分别给出方法的所有者、工具和参数，计划的操作，以及测试的所有者。三项各有独立的成功或错误结果，CI 在实际需要该项时使用。

仅当 scoped 调度声明变更时，CI 向 `scheduling-tests-v1` 提交两个端点。每端含 `scheduling` 和按测试 ID 给出的 `operations` 数组映射。全局调度参数变更时返回两端所有计划中的测试。局部资源或输出声明变更时返回直接受影响的测试，以及在任一端点上与变更操作争用资源或输出的测试。

## Git 与执行证据

处理封存请求的影响、项目和工作流查询时，registration 使用 PATH 中已安装的 runner 打开一次 `git-facts-v1` 会话。会话按请求核对 Git 绑定，历史解码读取两个固定提交的原字节并检查候选检出。调用者会收到实际 Git 进程记录。完整 CI 收集只在历史解码需要读 Git 时打开会话。

常规登记与首次登记通过已安装的 runner 读取实际检出根、固定提交的树和登记原件。常规登记核对基线到候选的 DELTA。首次登记核对候选没有父提交。两种检查通过 runner 的 `judge-evidence-v1` 接口核验判官可执行文件的 SHA-256。首次盘点还核对返回的绝对路径与正在运行的登记判官一致。工作树外安装的判官可通过宿主的 `.chrono-harness/bin/<命令名>` 相对入口绑定。两种检查均核对登记原字节与解码值，并将绑定的 Git 观察写回判官响应。路由、文件映射、分类和收集时的测试退役查询也通过此接口读取封存请求的端点。

projects v2 的专属测试可以用 `assertion_helpers` 将自己负责的某个测试身份绑定到承担断言的操作。例如 `{"test:word_count_test":["words.check-result"]}`。每条绑定需要该测试行拥有的明确测试身份，以及非空、无重复的操作 ID 列表。执行计划及操作原件由采用此字段的 projects 判官核对。

有效输入证据保留配置选定的 `chrono-effective-inputs/v1` 或 `v2`。新生产者设置 `identity_schema: "chrono-effective-input-identity/v2"`，身份是对三项数组 `[identity_schema, schema, endpoints]` 做 RFC 8785 JCS 后的 SHA-256。文件长度从 0 到 9007199254740991 使用 JSON 整数，更大的 u64 使用无前导零的十进制字符串。收集和项目投影先核对原身份，再为筛选后的端点计算同版本的身份。清单中没有 `identity_schema` 时，读取器按旧版 JCS 验证安全范围内的长度。超出该范围的旧记录需要用原始留存输入重新生成。

FILEMAP 的计划和逐操作 `timeout_seconds` 可直接读取正 u64 整数。大于 9007199254740991 的值也可登记为无前导零的十进制字符串，用于需要 JCS 登记摘要的本地 worktree。更换文件中的表示后，请从固定源重新生成计划和回执。

## 登记决策的证明范围

本仓的 [projects.json](.chrono-harness/projects.json) 登记 14 个 Verus 操作的根、编译参数和版本， [FILEMAP.json](.chrono-harness/FILEMAP.json) 登记变更会选中哪些证明和原生用例。PR 和 dev push 的汇总读取实际执行单元的原始报告。原生检查核对产品 CLI 构建产出的 dep-info，使用独立的 registration-fixture Rust 测试数据和已发布的 Git 替身运行登记判官。下表中的操作名均以 `verify.registration-` 开头。

| 操作 | 产品使用位置和业务条件 | 根所检查的边界 |
| --- | --- | --- |
| `nodes` | `Registrations::node_data` 给文件、项目、脚本、输入、测试、判官、工具及环境赋予类型，计划收集按类型选取节点 | `NodeKind` 的 clone 保持原类型，相等关系等于类型身份 |
| `nodes-tests` | 同一批生产类型在原生测试中来自产品库 | 独立枚举八种类型，两两比较并核对副本 |
| `readiness` | `readiness` 检查登记状态和输入闭包，端点快照校验检查 commit | 只有精确 active、满足三项输入条件、具有所需端点绑定时通过相应判断 |
| `readiness-tests` | 登记激活和端点输入 | 提议状态、未解决输入、缺失或错误端点、允许省略绑定的旧快照分别得到约定结果 |
| `input-coverage` | `input_coverage::shape` 检查状态与绑定数，覆盖查验区分 absent 行 | bound/absent 需要绑定，not-applicable 和允许的 unresolved 不带绑定 |
| `input-coverage-tests` | 输入闭包消费登记的 domain 行 | 输入状态、绑定数和闭包状态逐项变化时核对精确接受条件 |
| `scheduling` | `execution::scheduling` 在执行前检查参与操作的 claims | 计划内每个操作都有显式声明，允许计划之外另有生产操作 |
| `scheduling-tests` | 完整和不完整的执行计划 | 包含额外声明和缺一个声明得到不同结果 |
| `snapshot-header-tests` | `inputs::snapshot_shape`、快照生产和读取共用头与选择器判定 | v1/v2/v3、未知 schema、选择器字段和链接、absent 表示、直接版本边界；JSON 入口区分字段为 null 和字段缺省；端点缺少或版本不符时按配置选择返回首个版本诊断。 |
| `snapshot-records-tests` | `inputs::retained_shape` 把 JSON 字段交给 `parse_retained`，解析器调用字节解码或返回原错误 | 缺失与未知字段的先后，absent、bytes、blob 分支，路径、摘要、长度和解码调用次数 |
| `path-components`、`path-components-tests` | 宿主相对路径和外部绝对路径通过标准库枚举组件，出现精确的 ASCII 大小写混合 .git 名称即拒绝 | 名称的四个原始字节、全部大小写、相近名称与非 ASCII 字节，及 SDK 目录跳转只允许选中 SDK 根的同级 SDK；原生登记入口另核完整路径错误与调用顺序 |
| `reference-syntax-tests` | `schema::validate_reference_syntax` 解码声明，向 runner 查询路径判定，再调用前后缀与 base 检查 | 独立前后缀、base、空串及路径判定组合；原生适配器检查输入路径和 250/251 条边界 |

机器证明作用于表内根的 Verus 模型。原生测试另行检查 JSON 适配、实际调用和错误传播。Git 及 runner 的进程接口在这些测试中使用协议替身。调用正确性还依赖 Cargo/rustc 与 Verus 的真实输出、所选二进制、文件系统对该临时目录的隔离，以及摘要比较。检查完成后清理临时构建目录，GitHub 原件保留一天。

## 本地检查产物

本仓的单元和汇总检查在各自的业务目录发布原件。判官读回本次 Verus 编译库及依赖文件后，成功的操作会释放这两份文件。检查报告的保留窗口为 24 小时，需要长期保存的报告及其引用原件须在窗口内按相对路径转存，并在检出外读回。

运行 `mise run harness-maintain-checks` 可执行一轮本仓的检查产物维护。已到期的成功报告在读取和交付义务结束后释放，后续维护轮次回收失去引用的原件。没有业务事件或显式维护时，到期的文件会继续占用磁盘。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list judge-registration` 浏览本仓条款。[英文规范](spec/catalog.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md) · [中文规范](spec/catalog.zh-CN.json)
