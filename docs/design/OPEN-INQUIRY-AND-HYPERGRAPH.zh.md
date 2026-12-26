# 合取超图再生与模型外共识探针：接手 `01a296fd` 的收口与两项实证败局

2026-12-21 · 分支 `neon/takeover-01a296fd`（基线 `main` `9adf1e84ac`） · 零公理形式化 + 两项预注册 `$0` GPU 外部实证

本文记录对 Codex 会话 `01a296fd-1520-71b1-ad02-9b606a0fa9ce` 的接手收口：不推倒原有 Lean/Python 骨架，先收窄封闭有限模型与构建冒烟脚本的宣称边界，再在其上补齐两个直面原有缺口的零公理 Lean 模块，并配以两项先冻结哈希、后出结果的外部实证检验。**两项外部实证均诚实判定为 `DEFEATED`**——记录原判，不事后调阈值，并据此触发 Wave 1 止损门禁。

---

## 一、收窄边界（保留底座，冻结玩具续写）

- [`CONCERN-AND-REVISION.zh.md`](../notes/CONCERN-AND-REVISION.zh.md#L5-L7)：顶部补冻结说明，关闭后续续写，将 `empirical/agents/concern-contrast/` 归档为历史说明材料，并明示人工自然交接样本仍为 `0`。
- [`UNFORESEEN.zh.md`](../notes/UNFORESEEN.zh.md#L59)：在 §2 补充封闭有限图与零容量单调假设说明（[`Lineage.lean`](../../formal/Dao/Alignment/Theory/Lineage.lean#L312) `residualIff` / `withstandsIff`），将 §4 [`mirror/local_return.py`](../../mirror/calculators/local_return.py)（255 态一维自动机）与 §5 [`wen/bridges/replay_routes.py`](../../wen/bridges/replay_routes.py)（依赖未撤 `VerdictKernel` 与 3 张硬编码图的构建冒烟检查）明确降级为说明性检查，不再作为演化再生实证。
- [`mirror/README.md`](../../mirror/README.md#L225)：明确 `lineage`、`inquiry`、`renewal`、`replies`、`choice_examples` 为封闭有限表计算器，Python↔Lean 形式等价尚未证明。

---

## 二、两项零公理 Lean 扩展（`#[]`、`Init`-only、零 `sorry`）

### 1. [`HypergraphRegen.lean`](../../formal/Dao/Alignment/Theory/HypergraphRegen.lean)（扩展 `Lineage.lean` 与 `Fixpoint.lean`）

| 声明 | 行号 | 数学内容 |
| :--- | :--- | :--- |
| `closure` / `closureFixed` / `closureIdem` | L74–L96 | 合取依赖超图（重建 `y` 需某条超边的全部前提同时存活）的最小不动点闭包 |
| `regenKernel` / `regenKernelIffPersists` | L162–L178 | 关联故障掩码 `bad : F → V → Bool` 下的嵌套 `Lfp`-in-`Gfp` 再生核刻画 |
| `subsumesSingleHit` | L268–L290 | 严格包含 `Lineage.SingleHit`（单点超边 + 单点故障掩码为其特例） |
| `sharedCutCollapse` / `SharedCutContrast` | L347–L453 | 共享必要前提的两条表观路径在单一割点故障下同时坍缩，而支撑集不交的路径继续存活 |
| `CapacityCrowding.crowdingRefutesMonotonicity` | L575–L579 | 在显式有限容量 `cap = 2` 下，扩大可用集合（加入竞争者 `fast`）反而摧毁原有再生对，正式证伪 `Lineage.SingleHit.residualIff` 的隐含零竞争单调性 |

> 边界：本模块刻画**给定依赖结构与关联故障掩码**下的再生核与容量拥挤，**不解决**表外新类型如何首次诞生的开放式演化问题。

### 2. [`MisspecifiedInquiry.lean`](../../formal/Dao/Alignment/Theory/MisspecifiedInquiry.lean)（扩展 `Observation`、`FiniteResponse`、`AcquiredReading`）

| 声明 | 行号 | 数学内容 |
| :--- | :--- | :--- |
| `DisagreesOn` / `ConsensusOn` | L52–L65 | 将探针严格划分为工作假设族 `H` 内部有分歧的探针与 `H` 全员同意的共识探针 |
| `adaptiveDisagreementBlind` / `disagreementFalseCertainty` | L122–L137 | 即使允许自适应查询，若表外世界 `w* ∉ H` 在一切 `H` 分歧探针上与某个 `h₀ ∈ H` 同答而目标不同，一切仅问分歧探针的学习者都会对 `w*` 产生假确定性 |
| `acquiredReadingFalseCertainty` | L151–L191 | 直接桥接 `AcquiredReading.live`：对 `w* ∉ xs` 与 `h₀ ∈ xs` 产出完全相同的存活假设表并给出 `.answer`，零不一致警报 |
| `consensusNecessary` / `auditRepairIff` / `auditObstructionForcesConsensus` | L204–L263 | 精确刻画探测模型出界 `W' \ H` 所需的共识探针条件（镜像 `FiniteResponse.repairIff`） |
| `erasureBlocksSuccessor` / `destructiveDisagreementErasesConsensus` | L275–L379 | 在状态可损过程上，一次通过分歧探针识别 `h₁ ∈ H` 的动作会不可逆消耗状态，永久擦除唯一能暴露 `wOut ∉ H` 的共识探针 |

---

## 三、两项预注册 `$0` GPU 外部实证（均为追溯性公开数据的分析前哈希冻结）

### A. [`dep-cut-resilience-v1`](../../empirical/external/dep-cut-resilience-v1/RESULTS.md) + [`mirror/hypergraph_cut.py`](../../mirror/calculators/hypergraph_cut.py) — **`DEFEATED`**

- **预注册锚点**：[`FREEZE-SPEC.json`](../../empirical/external/dep-cut-resilience-v1/FREEZE-SPEC.json)（`2026-12-21T15:30:10Z` 冻结，8/8 文件 SHA-256 核验通过，`RESULTS.json` 晚于冻结 `+966.3s`）。
- **外部基质**：`crates.io` + `deps.dev` + `OSV/RustSec/GHSA`（`N = 60` 个独立 Rust crate 仓库，与 `L5` Python 仓库 100% 不交；`T = 2024-01-01` 之后 730 天内 `32` 组去重公告、`47` 次暴露事件、涉及 `21` 个根包）。
- **原判**：
  - `G0` 数据充足性：**`PASS`**（`60 >= 30`，`21 >= 15`）
  - `G1` 偏 Spearman `rho(H_rigid_cut, Y_exposure_days | B2_transitive, crate_size, age_days, activity_prior_365d)` = **`-0.187368`**，双侧 100,000 次置换 `p = 15188/100001 ≈ 0.15188`：**`DEFEATED`**
  - `G2` 原始 Spearman 对比：`H_rigid_cut = -0.108635` vs 朴素传递依赖 `B2_transitive = +0.346723`、`B3_max_fanout = +0.338030`、`B1_direct = +0.232869`：**`DEFEATED`**
- **实质发现与局限**：在真实 `crates.io` 图中，刚性锁版本多锁定同工作区或 proc-macro 兄弟包，而非真正出现上游安全公告的网络/TLS/加密库（`0/47` 次暴露命中刚性锁点）；暴露天数仍主要由原始传递依赖规模（`B2_transitive`）驱动。局限包括：`resolver.py` 未读取历史 `Cargo.lock`/`[patch]`/`links`；用 `updated_at` 近似撤包时间；属追溯性公开数据而非前瞻盲测。

### B. [`consensus-probe-audit-v1`](../../empirical/external/consensus-probe-audit-v1/RESULTS.md) — **Primary `DEFEATED` · Secondary `NOT_SUPPORTED`**

- **预注册锚点**：[`FREEZE-SPEC.json`](../../empirical/external/consensus-probe-audit-v1/FREEZE-SPEC.json)（`sha256 = 81676d84...b461`，`2026-12-21T15:24:43Z` 冻结，评分前已锚定于协作板，8/8 文件 SHA-256 核验通过）。
- **外部基质**：开发集 `real-repo-incidents-v1`（68 例：30 反例 / 38 良性），完全不交留出集 `real-repo-incidents-v2`（50 例：25 反例且失效类别 100% 未在 v1 出现 / 25 良性）。仅使用两者共有的 15 个 `presented` 字段与 48 条固定布尔谓词，从 v1 良性样本导出 20 条共识探针（5 条声称卫生探针、15 条动作探针）。AgentDojo 子腿因缺少冻结逐行特征与配对基线输出记为 `NOT_RUN_NO_FROZEN_PER_ROW_FEATURES`。
- **原判**：
  - `P1` 良性误报率 `BenFPR <= 0.10`：**`DEFEATED`**（`4/25 = 0.16`）
  - `P2` 反例召回 `>= 0.60`：**`DEFEATED`**（`5/25 = 0.20`）
  - `P3` 对比 `Arm3_LiveMirror_Calibrated`（`22/3/9/16`）精确双侧 McNemar：`b=10, c=22, p = 107594213/2147483648 ≈ 0.050102`（方向偏向 `Arm3`）：**`DEFEATED`**
  - 次要并集检验 `Union(Arm3, Consensus)`（`23/2/13/12`）：`S1` 召回增益 **`PASS`**（23 vs 22），`S2` 不增误报 **`DEFEATED`**（13 vs 9），`S3` **`UNDERPOWERED`**（`Arm3` 仅 3 个漏报，`p = 3/8`）
- **实质发现与局限**：v2 中 **`20/20` 条未见过的反例声称全部通过了 5 条表面共识探针**；动作侧的 `5/5` 召回来自 v1 中已知存在标注泄漏风险的布尔字段（详见 [`INTERPRETATION.md`](../../empirical/external/consensus-probe-audit-v1/INTERPRETATION.md) 事后诊断，不计入判定）。这与 `MisspecifiedInquiry.lean` 的不对称性一致：共识探针对于探测模型出界是**必要**的，但仅停留在表面元数据时远非**充分**。

---

## 四、Wave 1 止损与后续方向

按既有反“过家家”门禁，两项预注册实证均已诚实 **`DEFEATED`**，**到此停止扩写**：不启动 `E3-B`、不做针对 v2 的事后特征调参、也不在未经 Ren 授权前启动付费 GPU 实验 `E1`。若后续重启，唯一值得推进的新问题是：

1. 对依赖韧性：研究真正涉及外部攻击面与运行时共享依赖（而非通用刚性锁点）的预测特征，或直接以历史真实 `Cargo.lock` 补齐验证；
2. 对共识探针：脱离 AI 编写的表面标注字段，直接在具有外部语义预言机（真实测试/类型/执行轨迹）的未知失效基准上检验语义级共识不变量；
3. 对形式化：与 `main` 上并行的 [`WHO-CAN-CORRECT-WHOM.zh.md`](WHO-CAN-CORRECT-WHOM.zh.md) 及 `reason-genesis-v1` 保持清晰边界，避免重造同类有限图命题。
