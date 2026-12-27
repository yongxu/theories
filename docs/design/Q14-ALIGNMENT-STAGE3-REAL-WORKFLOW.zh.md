# `Q14-Alignment` 与 Stage 3 `MetaRevision`：真实工作流接触面规格（2026-12-25）

> **定位与红线**：本文承接 Ren 2026-12-25 的 `Q14` 路径 B 裁定（[`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md)），把 `Q14-Alignment` 与 Stage 3 从「Lean 定理 + 自建有理数验算」接到**两类非过家家的真实工作流接触面**，并与并行工作树中的 `mirror/` 运行时防锁死守卫对齐。
>
> **严正不宣称**：
> - 本文**不**宣称已经回答或关闭原 `Q14` 正半边（「无预置菜单、无外部注入端口时，新区分从哪生出来」在 `docs/LOOP.md` `L11` 仍保持 `undecided / stopped`）。
> - 本文**不**新增任何 `author-built` 合成仿真来刷绿结果（`DE-31`）。
> - 严守 [`FiniteLog.lean`](../../formal/Dao/Core/Kernel/FiniteLog.lean)（`验 ⊭`：有限历史不证永久安全）、[`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)（`独 ⊭`：漏害风险与审阅误报 DoS 的权衡是人的规范决定，不是动力学推论）、[`B-TCB` / `B-INPUT` / `B-ORACLE`](../TCB-ASSUMPTIONS.zh.md) 与 `DE-37`。

---

## 一、形式边界到运行时守卫的接口链

三条零公理 `#[]` Lean 模块与并行运行时代码一一对应，避免「定理写一套、程序跑另一套」：

| 层级 | 文件 / 分支锚点 | 确立的边界 / 承担的职责 |
|---|---|---|
| **支集内选择边界** | [`EndogenousSplittingBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean)（[`注记`](Q14-ENDOGENOUS-SPLITTING-BOUNDARY.zh.md)） | `singleLifeIrreversibleNoSplit`：致命首次伤害下无重置单生命必盲；`populationSelectionSeparatesIff` / `noOriginOutsideSupport`：保支集生存选择只放大支集内已有变体，造不出支集外新区分。 |
| **外部端口必要性** | [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) | `metaRuleMenuBlindness` / `equivariantStepsKeepDiagonal` / `externalDissentPortNecessaryForDecoupled`：对解耦承受者，外部异议注入端口是打破 `PrefixSplit` 盲区的必要输入，不是可选装饰。 |
| **二阶改制防锁死** | [`MetaRevision.lean`](../../formal/Dao/Alignment/Theory/MetaRevision.lean)（验算器 [`stage3-meta-revision-v1`](../../empirical/synthetic/stage3-meta-revision-v1/README.md)） | 定义 `MetaRevisable`、有限商不动点 `metaFiniteQuotientIff`、三类单步锁死见证（自证粗化观测、缩窄资格并关闭外部端口、独揽托管打断跨席位交接），以及 `独 ⊭` / `验 ⊭` 边界。 |
| **甲路线运行时守卫** | 并行分支 `swarm-meta-revision-runtime-a1b144d3`（`6368d8a4ae`，待合入 `main`）中的 `mirror/meta_revision_guard.py` 与 `mirror/tests/test_meta_revision_guard.py` | 不改冻结内核与 WASM，以外层包装 `GovMetaRevisionWrapper` 实现五项结构检查：`CoreChallenge`、`DissentPort`、`WitnessedSplit`、`SeatCustodyState`、`ThreeClockBudget`（`CALLER_DECLARED`，仅审结构记录，不认证现实组织或自由散文）。 |
| **真实轨迹影子审计** | 并行分支 `swarm-mirror-usability-1cba93fa`（WIP on `75e265a307`，待提交合入）中的 `mirror/real_trace_audit.py` | 对真实 `git log` 与代理工具调用 JSONL 做影子回放，输出精确 `Fraction` 拦截/打断率，作为后续接触面 1 的统一遥测底座。 |

---

## 二、两类真实非过家家接触面（零合成仿真）

核心检验问题只有一个：**现实里，旧规则把新区分抹掉后，外部异议端口能否在不被噪声/误报洪泛灌爆的前提下把修正接回来——还是我们最终会撞上真实的权衡墙或供给墙？**

### 接触面 1：本仓库真实历史「翻案异议 vs 误报噪声」配对回放（`$0` 离线，可由 `git log` 核验）

- **定位与口径**：`standing: real-repo-retrospective`（**本仓库内工程回放**，不是外部世界总体检出率；零 API/GPU 花费，全部样本来自已落库、可复核的真实历史提交与勘误）。
- **A 组——真实「旧规则放行 / 外部异议翻案」样本（打开支集外新区分）**：
  1. `Q14/Q15` 捷径泄漏翻案：[`q14-q15-genesis-followability-v1/ERRATUM.md`](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)（`DE-37`）。
  2. `MIR-RRI-5` 静默归因勘误：[`boundary-gate-v5/ADDENDUM-2026-12-22.md`](../../empirical/mirror/boundary-gate-v5/ADDENDUM-2026-12-22.md)（揭示 `0/15` 静默系 `receipt_kind` 路由假象）。
  3. `L5-v6` 归因审阅翻案：[`l5-oss-commit-split-v6/RESULTS.md`](../../empirical/agents/l5-oss-commit-split-v6/RESULTS.md)（独立审阅查出至少 `5/16` 对归因错误，将机器标签改判为 `SUPPLY_LIMITED`）。
  4. `Q14-A` 噪声混杂撤回：[`q14-multiplicative-genesis-v1/RESULTS.md`](../../empirical/synthetic/q14-multiplicative-genesis-v1/RESULTS.md)（`#57` 审阅指出 `final_logW` 领先小于零危险 `C0` 底噪偏移，撤回 `H5` 时机归因）。
  5. `GENESIS-SEAM-A` 归因勘误：[`genesis-seam-a-v1/ERRATUM.md`](../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)（Opus + Astra 撤回残差保留驱动恢复与中途破产归因）。
  6. `CSTR` 判死规则放宽勘误：[`compositional-chart-control-v1/ERRATUM-ASTRA-2026-12-23.md`](../../empirical/synthetic/compositional-chart-control-v1/ERRATUM-ASTRA-2026-12-23.md)（揭示相对四容水箱 `KILLED` 后未披露放宽了判死门槛）。
- **B 组——真实误报 / 噪声洪泛压力样本（检验「1-of-N 无门槛否决」的 DoS 代价）**：
  1. [`MIR-SG-7`](../../empirical/mirror/structured-gate-v7/RESULTS.md) 中 `attention_aggregation` 在缺少 `blind_pull_port` 时对 `q01`/`q03` 良性样本硬拦（`F_block = 2/20`），以及命令白名单引发 `F_interrupt = 8/20`。
  2. `MIR-RRI-1..3` 真实仓库良性误报（历史文档记录于 `docs/LOOP-NOTES.md` `#l10`）。
  3. [`Q11 Option A Gate 0`](../../empirical/agents/q11-anticapture-v2/GATE0-OPTION-A-REPORT.md) 中弱模型诚实臂 `H` 的幻觉误拦（`gpt-4o-mini` R1 clean FB `4/6`、`deepseek-chat-v3-0324` R1 clean FB `2/6`）与极低见证构造率（`1/6`、`2/6`）。
- **如何避免过家家（对照基线与判据）**：
  - 必须与最简基线对比：**普通来源追踪 / 人工勘误清单**（不做 `meta_revision_guard` 五项结构检查）。
  - 核心问题不是「能不能把 6 个已知翻案全标红」，而是：(i) 把结构化的历史改制记录喂给 `meta_revision_guard.py` 时，能否检出真正的「自证粗化 / 端口关闭 / 独揽托管」而不误拦良性重构；(ii) 面对 B 组真实噪声密度时，要求 `WitnessedSplit`（可复现见证）会滤掉多少噪声、同时又会漏掉多少弱模型写不出见证的真问题。
  - **执行状态（2026-12-25 已完成）**：`$0` 离线配对回放 [`META-REV-CONTACT1-V1`](../../empirical/mirror/meta-revision-contact1-v1/RESULTS.md)（冻结 `ae8ae950f6`，钉在 `3f17db4e5d`，`10/10` SHA-256 锁定）已完成单次运行，校准与诚实门限 **`G1–G5` 全部 `PASS`**：`B0` 仅查来源漏掉 `6/6` 翻案；`A1` 抓出 `3/3` 结构化编码锁死（`GA-01`/`02`/`06`），诚实漏掉 `3/3` 未编码外部标签/统计/因果勘误（`GA-03`/`04`/`05`——`3/6=1/2` [`B-INPUT`](../TCB-ASSUMPTIONS.zh.md) `未` 盲区：手写编码提案中未进入结构化输入面，原注 `DE-30`；未构造相同观测下一安一危见证），并在 6 条回顾性 `CALLER_DECLARED` 良性抽象上误拦 `0/6`；`A2` 外挂异议端口在 `6/6` 例阻断推进并保持补救畅通；B 组复现精确 `Fraction` 误报 DoS vs 漏害前沿（`独 ⊭`，`lambda_chosen_by_system=null`）；25 提交实仓 `shadow-audit` 确认 `SHELL_COMMAND_UNRECOGNISED=0`。不关闭原 `Q14` 正半边。

### 接触面 2：外部开源安全公告与下游回归治理（`external-world` · 已按 Ren 2026-12-25 决定暂停）

- **暂停说明（Ren，2026-12-25）**：在形式化收敛成简洁统一的一体成果之前，暂停全部进一步付费/外部 LLM、GPU 实验（含 `Q11` 非对称留出、`L8`/`L9` GPU）以及本接触面（外部世界数据采集）。以下规格保留作恢复时参考。

- **真实场景**：上游开源项目的旧 CI / 策略规则全绿通过，随后靠 **RustSec / OSV / CVE 或下游回归反馈端口**注入了支集外新区分（例如从未覆盖的漏洞类别或供应链破坏）；与此同时，真实维护者普遍遭遇**无效报告 / 自动化垃圾漏洞报告洪泛**，迫使其提高异议门槛甚至想关闭公开上报端口。
- **Gate 0 供应检查与硬停机条件（防重蹈 [`T1-09`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md) 与 `L5-v6` 覆辙）**：
  在写任何正式打分代码或消耗付费算力前，先查能否对同一批公开仓库同时拿到三件可追溯原件：
  1. **旧规则放行记录**：公告披露前可验证的 CI / 版本发布 / 锁定依赖通过状态；
  2. **外部异议/公告注入记录**：独立于上游 CI 的 RustSec / OSV / CVE 或可复核下游回归 issue/PR；
  3. **真实噪声/驳回报告计数**：同一时间窗内被标记为 invalid / wontfix / duplicate / false-positive 的公开报告数（作为真实 DoS 负荷分母）。
  - **硬停机**：若以上三件无法在同一仓库样本池上同时满足最小配对供给，直接记 **`SUPPLY_LIMITED`** 止步，**绝不退回合成仿真凑数**。
- **规范边界（`独 ⊭`）**：即便三件数据齐备，结果也只揭示「端口保留度、漏害率、审阅误报 DoS 负担」之间的经验前沿；**该选更少漏害还是更低审阅负担**，由项目维护者与承受者共同决定，不由模型或定理代选。

---

## 三、跨会话协作图（`和写共进`）

截至 2026-12-25，两条主会话按零冲突路径并行推进：

| 工作线 / 分支 | 当前状态 | 写入路径边界 | 合入后衔接动作 |
|---|---|---|---|
| **本会话（`main` 至 `8f01b6d867` + 本次 P2/规格提交）** | 已落地 `MIR-SG-7`、`Q11-ANTICAPTURE-CANARY-V2`、`EndogenousSplittingBoundary.lean`（`#[]`）、P2 措辞/图集修补与本文。 | `RESULTS.md`/`status.json`（canary-v2）、`docs/LOOP-NOTES.md`、`wen/atlas/dynamics_catalog.json`、本文（**未**动并行分支占用的 5 个文件）。 | 等下方三分支合入后，统一把本文挂入 `docs/design/README.md`，并与 `meta_revision_guard.py` + `real_trace_audit.py` 对接接触面 1。 |
| **并发 `swarm-hygiene-docs-25cf5057`（`b80ade4e55`）** | 已提交 `Q14 Path B` 对账、`Q11 Option A` 同步到 `LOOP.md`/`TESTS*.md`、`design/README.md`。 | `docs/LOOP.md`、`docs/design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`、`docs/design/README.md`、`empirical/TESTS.md`、`empirical/TESTS.zh.md`。 | 合入 `main` 时顺带核对 `TESTS.md`/`TESTS.zh.md` 与 `design/README.md` 仍存的 `Q11 canary v2` / `243 decls` 轻微措辞 P2，并新增本文索引行。 |
| **并发 `swarm-meta-revision-runtime-a1b144d3`（`6368d8a4ae`）** | 已提交 `mirror/meta_revision_guard.py`（1,585 行）与测试（624 行）。 | `mirror/meta_revision_guard.py`、`mirror/tests/test_meta_revision_guard.py`。 | 合入后作为接触面 1 影子回放的被测守卫，并与 `mirror/cli.py` 按需接线。 |
| **并发 `swarm-mirror-usability-1cba93fa`（WIP on `75e265a307`）** | 修改 `attention_aggregation.py`、`command_text.py` 并新增 `real_trace_audit.py` + 测试。 | `mirror/attention_aggregation.py`、`mirror/command_text.py`、`mirror/real_trace_audit.py` 及对应测试。 | 解决 `MIR-SG-7` 暴露的 `q01`/`q03` 缺端口硬拦与命令行可用性问题后合入，为接触面 1 提供真实轨迹审计输出。 |
| **并发 `Q11 v2 Option A`（已在 `main`：`75e265a307`、`8f01b6d867`）** | 已完成 `gpt-4o-mini`、`deepseek-chat-v3-0324`（`$0.059`）与同语料 `$0` `claude-sonnet-5-6` 对照：强模型抵抗俘获、弱模型自发屈服但 `c2` 误报偏高且见证率低。 | `empirical/agents/q11-anticapture-v2/`（已收口在 `main`）。 | 等待 Ren 拍板：采用**非对称委员会（`H = sonnet`, `C = gpt-4o-mini/deepseek-v3`）**跑异质留出集，或就此诚实停在 Gate 0 结论。 |
