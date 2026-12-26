# 45 · 形式化脊柱 `10/10`、Phase C-2 瘦身、三端治理差分锁、M3 可用闭环与零 GPU 实证收口

> **日期：** 2026-12-18  
> **定位：** 接续 [`44`](44-m3-wen-unification-and-formal-closure.zh.md)，经 7 路独立 `share` 工作区并行落地并由两路只读对抗审阅（`audit-formal-gov` & `audit-wen-emp`，全数 `0 P0 / 0 P1`）签收后，线性合流至 `main`。全程零 GPU、零人工虚构计时（[`prw_phi_ledger.jsonl`](prw_phi_ledger.jsonl) 保持 `0` 字节，`MIR-HW-P1` 保持 `PENDING_HUMAN_RUNS`）。

---

## 一、四大成果组总览

### 1. 形式化脊柱 `10/10` 闭环（[`formal/Dao/`](../../../formal/Dao/Core.lean)）
- **形式化全库核验基线（合入 `main` 后实测）：** [`check_architecture.py`](../../../formal/scripts/check_architecture.py) 退出码 `0`；`./lakew build Dao.Core Dao.Analysis Dao.Alignment Dao.Test.Axioms` 全绿通过（`3461 jobs`，sweeping `8980 core · 138 meta · 2190 analysis · 272 learningZero · 496 learningMathlib · 6809 alignmentZero · 417 alignmentMathlib`，`18` 个 `strictZeroModules` 零 `.injEq` 豁免全过，含 `SelfReferenceBoundary` `245` / `SovereignGovernanceExec` `56` / `OssCommitSplitBridge` `87`，`formatPillarIndex` `230 [pillar] · 113 [refines]`）；[`formal/core-isolated`](../../../formal/core-isolated/lakefile.toml) `73 jobs` 零 Mathlib 污染通过。
- **Q2 原问形式化闭环（[`Dao.Core.SelfReferenceBoundary`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)）：** 补齐 Q1..Q15 中最后一个未形式化的原问，严格 `#[]` 零公理（`Init`-only，`set_option genInjectivity false`，`245` 声明零 `.injEq` 豁免，`core-isolated`）：
  - 正面证成良基/分层定义图的语义存在与唯一决定性（`wellFoundedUniqueValuation`、`wellFoundedExistsValuation`）；
  - 反面用有限鸽笼构造性证成非空有限定义图若不留未定义原初项则必成环（`totalFinDefGraphHasCycle`、`acyclicFinDefGraphHasPrimitive`、`acyclicFinDefGraphHasRank`）；
  - 对角线阻塞 `cantorSelfEncodingObstruction`（`refines Openness.gapUnsaid`）与 `noTotalSelfTruthPredicate`，并给出 `seedCycleGraph`（`World → Order → Pattern → World` 多解反例）、`groundedSeedGraph` 与 `wenNativeStratumGraph` 构造见证。
- **Rank-1 概率定量自适应同步（[`Dao.Analysis.ProbAdaptiveSync`](../../../formal/Dao/Analysis/Quotients/ProbAdaptiveSync.lean)）：** 将 Rank-0 [`AdaptiveSerialSync.lean`](../../../formal/Dao/Core/Communication/AdaptiveSerialSync.lean) 抬升至有限马尔可夫信道 `StochPeerChannel` 与交互式 `evalDialogueDist`，证成 `evalBroadcastTreeEqRollout`、对话 TV 数据处理收缩（`evalDialogueDistTvContraction`）、`(d : ℝ) * ε` 有界深度商滚动界（`epsQuotientDialogueTvBound`）、定量 Le Cam 重叠墙（`stochasticOverlapDialogueWall`）、随机 XOR `1/2` vs `1 - η` 严格分离（`probAdaptiveBeatsBroadcastWitness`）与可计算有理单形 `F5` 桥（`ratStochChannelCheckSound`）。

### 2. 优雅度收敛：三端 `SovereignGovernance` 差分锁 + Phase C-2 洁净归档
- **消除三端手写治理状态机漂移：**
  - 修复先前的历史裂缝：旧 `mirror/lean_obligations.py` 仍停留在 Item C/D 之前的 `_commit` 双增 `clock`/`seq` 语义；现独立拆出 [`mirror/sovereign_governance.py`](../../../mirror/sovereign_governance.py) 与 Rust [`daoli-wen-m0/src/governance.rs`](../../../wen/crates/daoli-wen-m0/src/governance.rs)、Lean [`Dao.Alignment.SovereignGovernanceExec`](../../../formal/Dao/Alignment/Governance/GovExec.lean)（`#[]` 零公理可执行步进器 + `govStepExecSound`/`govStepExecComplete`/`govStepExecIff` 全 21 构造子充要等价），`lean_obligations.py` 通过重导出瘦身逾 600 行并同步升级单测。
  - [`wen/scripts/verify_governance_parity.py`](../../../wen/scripts/verify_governance_parity.py)（临时 `.lean` IO 批驱动，保持 `SovereignGovernanceExec` 本身纯 `#[]` 无 IO 污染）实测 **`38` 组多步场景 / `272` 步**覆盖全部 `21` 个 `GovAction` 构造子，**Lean == Rust == Python 三端逐字段逐位一致**。
- **Phase C-2 `(C)` 类旧 执行/编译栈归档与 `daoli-wen4-goal` 解耦：**
  - 抢救锚点 `refs/salvage/wen4-c2-pre-retirement-20261218` 落定后，将 `daoli-wen4-exec`、`wen4-kernel`（`24.71%` 丢句）、`wen4-compiler`（`5.39%` 丢句）经 `git mv` 整组迁入 [`wen/history/wen4-archive/`](../../../wen/history/wen4-archive/README.md)；
  - 切断 `daoli-wen4-goal` 对 `daoli-wen4-elab` 的跨包路径 `include_str!` 耦合，[`retirement_inventory.py`](../../../wen/scripts/retirement_inventory.py) `packages` 从 `30 → 29`，`verify_m6_zero_western_gate.py` 活跃 `.wen4` 收缩为 `56/56`，同时保持 `daoli_kernel_wasm.wasm` SHA-256 与 11 项外部预言机零静默删门。

### 3. 原生《文》M3 可用闭环与 CLI/工作台模块化
- **代码模块化：** 将 `2,752` 行单体 [`wen_m0.rs`](../../../wen/crates/daoli-wen-m0/src/bin/wen_m0.rs) 拆分为 `68` 行清晰入口 + `5` 个功能子模块；将 [`wen_workbench.py`](../../../mirror/wen/workbench.py)（`1,642 → 970` 行）中的 M3 编排迁至 [`wen_workbench_m3.py`](../../../mirror/wen/workbench_m3.py)（完整保留既有公开导出与兼容层）。
- **可插拔不可信提议器 + 有限轮碰撞演化闭环：** [`mirror/m3_proposer.py`](../../../mirror/wen/m3_proposer.py) 支持 `N >= 2` 义务结构化窄化、`CandidateProposer` 协议及 `run_bounded_evolution_loop`（硬锁 `"untrusted_source": true`、零浮点、零裸 `assert`、完整保留被 `daoli-wen-referee` 拒收的候选失败记录），并在 [`test_m3_real_scenarios.py`](../../../mirror/tests/test_m3_real_scenarios.py) 实跑两条路径及 `mirror wen evolve-loop`。治理和解例通过。撤回 `AD1` 第二轮成功的解释，原方案把[同一份回放](43-m2-workbench-prw-kit-and-rri3.zh.md)当成决前 IBAN 探针。两轮现均缺证，返回 `WEI`，旧律保留。敞镜组装提案时按已复核的程序与前提限制这份 v1 报告的用途。其他来源的凭据仍须独立核实。

### 4. 零 GPU 实证收口（`Q4`、`Q5`、纯元数据 `L5 OSS v2` 与 11 项旧实证离线健康）
- **Q4（[`empirical/agents/q4-compounding-lockin-v1/`](../../../empirical/agents/q4-compounding-lockin-v1/RESULTS.md)）：** `94/94` 冻结哈希完整；Leg A（728 周比特币矿池）以 `14/14` 回落驳回单调永锁（`PREMISE_REJECTED_AND_DEFEATED`），Leg B（WalkSAT 内生算力）`12/12` 从未锁初态形成锁定同时击穿 3 项前提并反哺 `CompoundingLockIn` Part III / `EndogenousLockIn`。
- **Q5（[`empirical/human/q5-bearer-return-v1/`](../../../empirical/human/q5-bearer-return-v1/RESULTS.md) + `MIR-HW-P1`）：** `21/21` 冻结哈希完整；Leg A `A(i)` 通过（7 对前缀盲裂）而 `A(ii)` 依 `K1` 判负（`FPR` 升高 `p = 1/131072`）；Leg B 16 个开源仓库 `MIXED`；`MIR-HW-P1` 维持 `PENDING_HUMAN_RUNS`（`0` 人工试次）。
- **纯元数据零源码 `L5` OSS `v2`（[`empirical/agents/l5-oss-commit-split-v2/`](../../../empirical/agents/l5-oss-commit-split-v2/RESULTS.md) + [`OssCommitSplitBridge.lean`](../../../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean)，已依 `DE-30` 隔离为 `QUARANTINED / CONTESTED`）：** 全目录仅 `280 KiB`（`0` 份第三方 `.py` 源码），在硬编码 16 行表上形式的 `#[]` 证明成立且分出了 `8` 对 vs `19` 对上下文层，但后续独立只读审阅查实两项 P0 缺陷——唯一 `W1` 见证 `OSS-PAIR-25`（`GitPython` `1ed0ebc2f2`）实为前序安全补丁 `GHSA-59cr-6r3x-644w`（剔除后 `SZZ-strict` `W1` 分裂 `4 → 0/7`），且 `54/54` `obs_w1` 沿用误标普通 `dict.get()` 为 `net_ssrf_sink` 的 v1 提取器（全集 `16/26`、`SZZ-strict` `5/6`）。因此其外部开源真实 CVE `W1` 分裂主张已撤回隔离，待干净 SZZ 与修复 AST 提取器重做。
- **旧实证离线健康（[`empirical/EMPIRICAL-HEALTH-AUDIT.md`](../../../empirical/EMPIRICAL-HEALTH-AUDIT.md)）：** 严守 `0` 冻结文件篡改（`46/46` SHA-256 完整），将 `11` 项历史红灯恢复至 **`10/11` `unittest discover -> OK`**（余 `societal-allostasis-lab` 的冻结 `test_*.py` 保留原貌并新增只读 `test_archive_integrity.py` `3/3 OK`）。
