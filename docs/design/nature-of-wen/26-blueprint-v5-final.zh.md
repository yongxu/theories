# 原生《文》终局收口蓝图 V5（Six-Audit Resolution & `v0.1` Execution Freeze）

> **日期：** 2026-12-17  
> **地位：** **最终纸面收口规范（V5）。** 逐条吸收六份 V4 独立审查（[`23a`](../../../history/design-archive/nature-of-wen/23a-v4-formal-math-audit.zh.md)、[`23b`](../../../history/design-archive/nature-of-wen/23b-v4-concurrency-governance-redteam.zh.md)、[`23c`](../../../history/design-archive/nature-of-wen/23c-v4-code-and-experiment-audit.zh.md)、[`23d`](../../../history/design-archive/nature-of-wen/23d-v4-minimalist-pruning.zh.md)、[`24` Claude Opus 5.5 High](../../../history/design-archive/nature-of-wen/24-v4-review-claude-opus.zh.md)、[`25` Codex Astra High](../../../history/design-archive/nature-of-wen/25-v4-review-astra.zh.md)），清零已知 P0 与合理 P1，完成奥卡姆剪枝，**并将纸面蓝图正式冻结于此**：自本文件起不再新增 V6 或纸面元范畴；后续一切变更仅能由 `v0.1a–d` 代码实证或 Lean 机器证明触发（守 [`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L118)）。  
> **诚实基线与去 `DE-30` 声明：** `HEAD = a1fe51a979a0b5858b86ca2d97e195d5cba14151`；当前工作区尚有未提交改动（含 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) `??`、[`Core.lean`](../../../formal/Dao/Core.lean) `M`、[`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) `M`、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) `M`——12 条 `SerialStream` 新定理已登记于 [`Axioms.lean#L1440-L1474`](../../../formal/Dao/Test/Axioms.lean#L1440-L1474)——以及并发修改中的 `mirror/`、`docs/design/nature-of-wen/` 与雪蟹目录）。**本文不宣称「无任何可能反例」或「零缺陷」**（[`DE-30`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L144)），仅保证：**截至 V5 已检出的全部 P0/P1 反例已在规格层收口，其余未尽验证义务显式标为 `[构造/规范]` 或 `[未封闭/外部假设]` 交由 `v0.1` 裁决。**  
> **核心工程债务存照：** [`statement_fidelity_ledger.json#L2371-L2379`](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2379)（已核验 `84`，未形式化 `172`）与 [`exec_noop_ledger.json#L4-L52`](../../../wen/spec/exec_noop_ledger.json#L4-L52)（`dropped_clauses = 368/4038`、`fallback_reads = 482`）及 [`docs/LOOP.md#L23-L24`](../../LOOP.md#L23-L24)（`runtime-to-Lean open`）均保持真实敞开，V5 不绕过或粉饰上述债务。

---

## 一、六方审查总评计分板与 P0/P1 收口矩阵

### 1.1 六方审查计分板（已核实基线）

| 审查文件 | 审查角色 / 模型 | 发现计数 | 原始冻结裁决 | V5 采纳与核对结论 |
|---|---|---|---|---|
| [`23a`](../../../history/design-archive/nature-of-wen/23a-v4-formal-math-audit.zh.md) | `v4-formal-verifier` | `2 P0 / 5 P1 / 3 P2` | 修正后进 `v0.1` | 全盘采纳：`Class 1` 反向模拟、`Class 2` 拆分、`Class 3/4` 去过誉、`lossyFaceSeal`、`NonVacResetsOn`、`DE-30` |
| [`23b`](../../../history/design-archive/nature-of-wen/23b-v4-concurrency-governance-redteam.zh.md) | `v4-concurrency-breaker` | `8 P0 / 6 P1 / 3 P2` | `Exp C` 前收口 | 全盘采纳：`lineageAncestry` vs `activeDeps`、`LocallyQueued` 窗口、Clock-Pumping 修复、`HumanReauthorize`、案例三重写 |
| [`23c`](../../../history/design-archive/nature-of-wen/23c-v4-code-and-experiment-audit.zh.md) | `v4-code-grounder` | `Exp A 7项` + 功效 + 锁地图 | 先解脏文件/锁冲突 | 采纳锁/功效数据；**现场复算纠正 `bridges_ledger.json` 四态计数为 `3 / 6 / 16 / 2`**（非 `3 / 4 / 18 / 2`） |
| [`23d`](../../../history/design-archive/nature-of-wen/23d-v4-minimalist-pruning.zh.md) | `v4-minimalist-surgeon` | `Δ-1..Δ-7` 剪枝 | 降壳瘦身保 P0 | 全盘采纳：`UseDecl` vs `EvalUse`、删 V3/`M0` 孤儿字段、顶层 `auditDebts`、独立 `contestations`、`Exp C` 解耦 |
| [`24`](../../../history/design-archive/nature-of-wen/24-v4-review-claude-opus.zh.md) | Claude Opus 5.5 High (AGY)* | `3 P0 / 11 P1 / 13 P2` | 冻结 Conditional-Go | 全盘采纳：移 `⑦` 出 `v0.1a`、增 `Φ.actualInD`、`Migrate` 摘要+`AmendObligation`、Exp D 防过家家与臂改名 |
| [`25`](../../../history/design-archive/nature-of-wen/25-v4-review-astra.zh.md) | Codex Astra High (`cx`) | `10 P0 / 10 P1 / 14 P2` | HOLD 冻结，仅允 `v0.1a` | 全部 P0/P1 在 V5 收口：补充 `verify_wen4_action_footprint` 断路、`INDEPENDENT_DUAL_KERNEL` 冒领、McNemar 方向、`Handoff` 探前全分支 |

> *注：[`24`](../../../history/design-archive/nature-of-wen/24-v4-review-claude-opus.zh.md#L3-L4) 因外部 `claude -p` 订阅账单逾期未能运行，由协调者就地改派 Antigravity 托管的 Claude Opus 5.5 High 独立只读完成，报告已如实透明标注。*

### 1.2 P0 / 合理 P1 逐项解决矩阵

| 问题归口 | 源编号 | V5 精确收口方案 | 所在章节 |
|---|---|---|---|
| **`Class 1 (□ Safe)` 错用交替模拟** | `23a` P0-1, `24` P0-1, `25` P0-01 | 废除 `Guarantee.Simulation` 反向引用；改写为非交替全称步进提升 `W → M` + `Safe` 回推 + `Invariant_W D`，整体标为 `[构造/规范]`；`TimeEnvelope`/`MarginTransfer` 标为单系统灵感锚点 | §2.3 |
| **`Class 2` 混并 `Reach` 与 `OpenFuture`** | `23a` P0-2, `24` P0-2, `25` P0-01 | 拆为 **`2a (Reach)`**（绑定 `∀ a` 的前向见证搬运 + `Recover` 回推）与 **`2b (OpenFuture)`**（`Class 1` 反向覆盖 + `2a` 前向搬运 + `Safe ∧ Recover` 双回推） | §2.3 |
| **`Class 3/4` 过誉与 `lossyFaceSeal` / 重置缺口** | `23a` P1-1..3, `24` P1-10..11, `25` P1-01..03, P1-10 | `Class 3` 区分单态 `matchesIff` 与多态 `Response.sharedIffCommon`；`Class 4` 如实标注 `dueFloorForcesDischargeByDeadline` 以 `hValid`/`hOut0`/`hDue` 为前提；`lossyFaceSeal` 规则 1 降为预检、规则 2 改双向 `SameTimed`（`[构造/规范]`）+ 显式无损参照 `(f, s_in)`、规则 3 限缩可达域；补全 `NonVacResetsOn` 词符号与末态等式 | §2.3, §2.4 |
| **`Φ` 动态缓存撕裂、孤儿字段与证据折叠缺失** | `23d` Δ-1/2, `23a` P1-5, `24` P1-9, `25` P0-02 | 物理拆为不可变 **`UseDecl`** 与无状态纯函数 **`EvalUse(UseDecl, ledger @ seq_now)`**；砍掉 V3/`M0` 孤儿字段（`FaceIdExpr`, `dischargeEff`, `C09`）；`v0.1` 用结构元组代 `Hash`、三字段 `CheckerRecord`；增 **`(d) actualInD`**；给出 `BindingId ↔ ReceiptId` 多对一折叠与 `6` 态 `UseState` 判定表 | §2.2 |
| **主动探针先损后绝境 & 空像过度归因** | `25` P0-03, P2-5, `23b` P1-3 | 探前门加全分支恢复守卫：`Common(B,d,a) ∧ ∀ o, B'_o ≠ ∅ → ∃ b, ∀ s' ∈ B'_o, TimelyOK_post(s',b)`；模式 2B 探针加互斥 `ProbeLock`；`B' = ∅` 标 `Inconsistent (悖)`（合取归因 `Model ∧ Channel ∧ Adapter ∧ B`） | §2.4 |
| **`ReconciliationCut` 世系死锁与绕过** | `23b` P0-1, `24` P1-3, `25` P0-05 | 拆 `lineageAncestry`（只增审计）与 `activeDeps`（`FENCE` 核验、对账替换）+ `clearedTaints`；`ReconciliationCut` 补全 `front` CAS、禁 `LockedBy`/`Uncertain` 未终局绕过、独立 `M4` 授权、提交前重验与顶层 `auditDebts` | §2.1, §2.5 |
| **`FENCE` 原子读写集 & `LocallyQueued` 窗口** | `23b` P0-2, `25` P0-04 | 定义完整 8 项读集与原子写集；明确 `LocallyQueued`（预发射，仅单写者锁下 `AbortLocalQueue` 可撤回释放 `Free`）与 `DispatchedToHost` 不可逆承诺界线；不明维持 `Indeterminate` 禁盲目重发 | §2.5 |
| **`Clock-Pumping`、单步时钟与 `ScopedCharts`** | `23b` P0-4/5, `24` P1-8, `25` P0-06 | 铁律：**仅有效持久入账推进 `seq' = seq + 1, clock' = clock + 1`；被拒 `FENCE`/`InvokeBrake`/失败 CAS 零写且不推时钟与 `seq`**；`ScopedCharts` 统一拆为单位时步并在 `FENCE` 复检 `deadline` | §2.5, §3.1 |
| **`Migrate` 跨代撕裂与不可判语义检查** | `23b` P0-3, `24` P1-7, `25` P0-07 | 迁移前排空 `LocallyQueued`；以**可判定的 `semanticSpecDigest` 不变 + 禁 `Migrate` 翻真 `discharged` + `ExecNorm`/`BrakeRecord`/`pendingActions` 全不变**替代自由文本蕴含；单设 `M4 AmendObligation` 通道支持受控修约 | §2.6 |
| **治理死锁、`reinvokeBudget` 一次性锁死与 `suspendedByBrake` 缺失** | `23b` P0-6/7/8, P1-5/6, `23d` Δ-5, `24` P1-4..6, `25` P0-08 | `BrakeRecord` 删 `active` 改 `status` 并按 **`ResourceId × ActionScope`** 绑定（堵跨 `NormId` 绕过）；`contestations` 移出 `BrakeRecord` 独立成列 + 显式解决规则；区分单轮 `reinvokeBudgetPerActiveEpisode` 与对账重授权后跨事故重置；新增形式化 **`HumanReauthorize`** 转移；制动期逾期记 `causeTag = BrakeSuspended`；投票零费/独立配额，诚实声明活性由 `Sunset-Release` + 外部 `ClockTick` 托底 | §2.7 |
| **实验 A 遗漏断路、脏文件与实验 D 统计/过家家漏洞** | `23c` §3–5, `23d` Δ-7, `24` P0-3, P1-1/2, `25` P0-09/10 | **移出 `⑦ Handoff.after` 至 `v0.1b`**（`v0.1a` 对扰动探针 fail-closed 判 `OPEN`）；纳入 `verify_wen4_action_footprint` 断路、`INDEPENDENT_DUAL_KERNEL` 未绑定漏洞、`exhaustive="false"`、`shengsheng_thermometer.py` 消费者审计；严守 `MIR-RRI-2` 与雪蟹脏文件边界；**`Exp C` 解耦为非阻塞脚本**；**`Exp D` 臂改名、加 `n₁₀ > n₀₁` 方向门、预注册 $N \ge 80\text{–}120$ 与反过家家隔离** | §4 |

---

## 二、V5 紧致核心规格（Core Spec vs Reference Impl 分离）

> **边界原则（响应 `23d`）：** 本节 **(A) 核心规格不变式** 为所有原型与代码必须守住的刚性合同；**(B) 参考实现细节** 在 `v0.1` 阶段允许按最简形式落地（注：2026-12-18 已依 `AGENTS.md` 第三把尺子退役 `Exp D` 百例临床门禁，而原生 `M0` 已另经 [`37`](../../../history/design-archive/nature-of-wen/37-deep-theory-genesis-and-focusing.zh.md)/[`38`](38-native-m0-implementation.zh.md) 独立落地）。

### 2.1 四元核心分工与精简 `RuntimeState`（SSOT）

- **四元边界保留：** `M1 · 理`（当前直接复用 [`formal/Dao/`](../../../formal/Dao/)，冻结 `KERNEL-0⁻`）、`M2 · 事/流`（**持有可变 `availability`、`ProbeLock`、`LocallyQueued/Dispatched`、模态 2A/2B**）、`M3 · 验`（只增 `evidenceLedger`、`taintSet`、`lineageAncestry`、`clearedTaints`、`Handoff.after` 信念集 `B ⊆ S`）、`M4 · 契/责`（`ExecNorm`、`BrakeRecord`、`contestations`、`AmendObligation`、`HumanReauthorize`）及耦合接口 `Φ`。实际运行 TCB 显式包含：`M1` 核 + `decompile()` + `S1` 槽位提取器 + `Φ_check` + `ReceiptAdapter` + 原子 `FENCE` + 宿主幂等契约。
- **核心运行态 SSOT（已合并 `CutId`→`AttemptId`、移除双份真源与中间件膨胀）：**

```text
RuntimeState {
  -- M3 只增世界 DAG 与历史债务（不可擦除）
  worldNodes      : Map WorldId {
                      parent         : Option (WorldId × AttemptId),
                      availability   : { Free | LockedBy(AttemptId) | ProbeLocked(AttemptId)
                                       | Uncertain(AttemptId) | ConsumedBy(AttemptId) }, -- M2 写权
                      activeDeps     : Set UseId,                 -- FENCE ③ 检查；ReconciliationCut 可替换
                      lineageAncestry: Set UseId,                 -- 永久只增因果世系
                      taintSet       : Set (UseId × ReceiptId),   -- 活跃污名；Clean(w) :≡ Free ∧ taintSet=∅
                      clearedTaints  : Set (UseId × ReceiptId)    -- 对账解污后留存的历史污名摘要
                    },
  worldFront      : WorldId,                                      -- 单账本严格串行前沿
  evidenceLedger  : List ReceiptRecord,                           -- 入账时严格单调赋唯一 seq : Nat
  auditDebts      : List { debtId, worldId, oblId, causeTag, resolvedBy }, -- 顶层只增问责账本

  -- M2 在途线性化与信念态
  pendingActions  : Map AttemptId { attemptId, stageEpoch, targetWorld, payloadDigest,
                                    deps, state : LocallyQueued | DispatchedToHost | Indeterminate },
  beliefStates    : Map AgentId (Subset S),                       -- ScopedState Epi F 仅作可选嵌套推演载体
  unpostedEvents  : List { eventTime, causalParents },            -- 未入账不赋 seq
  agentObservedSeq: Map AgentId Nat,                              -- [Ref Impl: v0.1 简记；多进程阶段扩为 CausalLog]

  -- M4 规范、制动、异议与义务
  obligations     : Map OblId { oblId, semanticSpecDigest, triggerTime, deadline,
                                status : Outstanding | Discharged(clock) | DischargedLate(clock) | Amended(to) },
  execNorms       : Map NormId { authorized : Set AgentId, scope : Resource × ActionSet,
                                 validUntil : Nat, suspendedByBrake : Bool },
  brakes          : Map BrakeLineageId { scope : Resource × ActionSet, status : Inactive | Active(until) | Released,
                                         sunsetDuration : Nat, reinvokeBudgetPerEpisode : Nat,
                                         invokers : Set AgentId, revokers : Set AgentId, quorum : Nat },
  contestations   : List { id, targetWorld, oblId, actor, status : Open | Resolved(evidence) | Withdrawn },
  revisionReserve : Map AgentId Nat,                              -- [Ref Impl: stepOrComputeBudget 设为 v0.1 可选]
  clock           : Nat,                                          -- 每次有效持久入账严格 clock' = clock + 1
  stageEpoch      : Nat
}
```

### 2.2 `Φ` 静态/动态拆分（`UseDecl` × `EvalUse`）与四重前置门

1. **静态不可变 `UseDecl`（随 `StageEpoch` 冻结）：**
   `UseDecl := (useId, formalTargetRef, targetClaim, polarity, admittedDomain D, stageEpoch, preRegEpoch, openSlots, depEdges, phiRef)`
   - **`OpenSlot`** 显式包含全部键字段：`(slotId, targetRef, epoch, role, scope, unit, source, slotTy, tag ∈ {验,愿,闻})`；`v0.1` 以结构相等元组 `(targetRef, epoch, role, scope, unit, source, slotTy)` 充当 **`BindingId`**（`Hash(...)`、`faceId/rootId`、`FaceIdExpr` 延后至 `M0`，删去孤儿 `dischargeEff` 与 `C09`）；
   - **`phiRef`** 严格分离 `proofUsedFields` / `carrierRequiredFields` / `targetClaimFields`；受限 `Obligs` 仅接受外层 `Π`-望远镜与沿消耗路径的有限透明结构体，超片段一律 fail-closed 拒收为 `Unresolved`；
   - **`v0.1` `CheckerRecord`** 瘦身为 3 元组 `(checkerId, soundnessAnchor : Option LeanThm, residualAssumptions)`。
2. **动态纯函数 `EvalUse(UseDecl, ledger @ seq_now) → (slotVerdicts, wallTaint, useState)`（绝不静态缓存）：**
   - **自底向上 `WallTaint`**：依 `depEdges` 拓扑重算；`pureS1 ⇔ ¬hasS2 ∧ ¬hasS3 ∧ ¬hasU ∧ ¬hasEff`（对照 [`CoproductAndCovering.lean#L678-L712`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)，因源码 `dischargeEff` 无停机证明参数，工程上要求附带独立停机证并保留 `hasS2/hasS3/hasU`）。
   - **`BindingId ↔ ReceiptId` 折叠律：** 一对多绑定按入账 `seq` 折叠当前有效（未撤回、未过期、匹配 `targetRef/unit/window/polarity`）回执；**存在未推翻的 `Refuted (悖)` 回执则支配为 `Refuted`**；同 `BindingId` 出现互斥有效支持/驳斥且未由更高 `seq` 裁决时判为 `Unresolved (冲突阻断)`。
   - **`RecomputeUseState` 六态映射：**
     - 全必要槽 ∈ `{FormallyProved, CheckedOnFiniteDomain, EmpiricallySupported}` → **`Valid`**；
     - 含 `ExternallyAssumed`（无 `Unresolved/Refuted`）→ **`ValidWithAssumed`**（不可逆 `FENCE` 须附显式 `M4` 风险授权并记入审计包）；
     - 含 `Unresolved` → **`Incomplete`**（阻断 `FENCE`）；
     - 含 `Refuted` → **`Reopened(Refuted, seq_late)`**（触发挂起与污名传播）。
3. **四重前置门（补齐 `actualInD` 与无环收窄）：**
   - `(a) domainNonEmpty [Φ_ground]`: `∃ x, D(x) ∧ TargetInit(x)`；
   - `(b) universalInitCover [Φ_ref/check/ground]`: `(∀ x, D(x) ∧ TargetInit(x) → ∃ s, ModelInit(s) ∧ I(x, s)) ∧ Invariant_W(D)`（确保可达世界轨迹不跳出 `D`）；
   - `(c) antiCircularity`: `depDAG` 无结构自依赖且 `targetClaim` 不在前提槽；`epoch(PreReg) < epoch(Receipt)` 且评估数据物理隔离（注：**仅拦截结构循环与时序倒置；语义独立性属 `ExternallyAssumed` / 人类复核**）；
   - `(d) actualInD [Φ_ground]`: 须有独立 `BindingId` 且满足 `PreReg < Receipt` 的实证回执 **`Receipt(x_now ∈ D)`**，彻底拦截把 `D` 窄化为仅含安全态的逃逸。

### 2.3 修正后的五类主张对应表与 `lossyFaceSeal`（已补全核心 `Init` 零公理定理）

| 主张类型 | 必须满足的跨模型数学条件（V5 修正版） | 仓内参考锚点与真实边界 |
|---|---|---|
| **1. 全称安全 (`□ Safe`)** | **非交替反向模拟** `BackwardStepCover` / `DomainProcessBackwardSim` + `DomainInvariant W D` + **安全回推** `R s x → Safe_M s → Safe_W x`；**跨系统时限支配**（`TimedEnvelopeBackwardSim`：`stepTimeW x a ≤ stepTimeM s b`、`tW₀ ≤ tM₀`）与**跨系统余量/资源支配**（`MarginDominanceBackwardSim`：`resM s ≤ resW x`、`drainW ≤ drainM`）（仍需外部提供全局初态覆盖 `hDx₀`/`hRel₀` 与物理步长/消耗边界 `[未封闭/外部假设]`） | **`[已证 · Init 零公理]`** [`classOneBackwardCoverTransfersBoxSafe`](../../../formal/Dao/Core/Communication/SerialStream.lean#L450-L463) + [`classOneAlternatingSimulationNotSufficientWitness`](../../../formal/Dao/Core/Communication/SerialStream.lean#L468-L499)；跨系统时限/余量支配 [`crossModelTimeEnvelopeTransfersBoxSafe`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L201-L216)（[`TimedEnvelopeBackwardSim`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L143-L151)、[`unitDurationTimedKernelIff`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L132-L139)）、[`crossModelMarginDominanceTransfersBoxSafe`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L285-L297) 与 [`crossModelBlindMarginDominanceTransfersBoxSafe`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L303-L317)，及锐度反例 [`stepDurationDominanceFailureBreaksTimedBoxSafe`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L361-L390) 与 [`marginDominanceFailureBreaksResourceBoxSafe`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L404-L421)（[`Axioms.lean#L1610-L1622`](../../../formal/Dao/Test/Axioms.lean#L1610-L1622)） |
| **2a. 存在恢复 (`Reach`)** | **① 存在路径搬运**（`ForwardStepWitness` + `RecoverPullback`）与 **② 先于结果选择的强迫控制策略迁移** `PreOutcomeControlTransport`（在结果分辨前即选定世界动作 `b` 使全部容许后继 `x'` 落回对应模型后继 `s'`，导出 `StrategyReach` / `StrategySafeReach`）（需外部提供初态 `hDx₀`/`hRel₀` 与物理后果忠实对应 `[未封闭/外部假设]`） | **`[已证 · Init 零公理]`** 存在路径 [`classTwoAForwardWitnessTransfersReach`](../../../formal/Dao/Core/Communication/SerialStream.lean#L524-L535)（接通 [`Unfolding.Reach`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L378-L386)）；强迫策略迁移 [`preOutcomeControlTransportTransfersStrategyReach`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L482-L500) 与 [`preOutcomeControlTransportTransfersStrategySafeReach`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L505-L524)（[`StrategyReach`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L434-L439)/[`StrategySafeReach`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L443-L449)），及分离反例 [`twoWayExistentialTransferFailsStrategyReach`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L648-L688) 证双向存在迁移不足以得 `StrategyReach`（[`Axioms.lean#L1623-L1633`](../../../formal/Dao/Test/Axioms.lean#L1623-L1633)） |
| **2b. 开放恢复 (`OpenFuture`)** | **1 的反向全覆盖** $\land$ **2a 的前向路径搬运 / 先于结果的控制策略迁移 `PreOutcomeControlTransport`** $\land$ **`R s x → (Safe_M s → Safe_W x) ∧ (Recover_M s → Recover_W x)`**（**已证的一组联合充分条件**，需 `hDx₀, hRel₀` 与物理使能对应 `[未封闭/外部假设]`；未证全局必要性，且 `OpenFuture` 允许 `Reach.refl` 零步恢复；安全吸收态分离见证见 [`forwardOnlyFailsSafeRecoveryOpenFuture`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L348-L402)，[`Axioms.lean#L1497-L1498`](../../../formal/Dao/Test/Axioms.lean#L1497-L1498)） | **`[已证 · Init 零公理]`** [`classTwoBCombinedTransfersOpenFuture`](../../../formal/Dao/Core/Communication/SerialStream.lean#L540-L557) + 强迫策略开放恢复 [`twoWayControlPreservesStrategyOpenFuture`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L581-L596)（合 [`twoWayControlPreservesStrategyReachOpenFuture`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L538-L555)、[`twoWayControlPreservesStrategySafeReachOpenFuture`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L560-L576) 与 [`strategyOpenFutureToOpenFuture`](../../../formal/Dao/Core/Communication/CrossModelResourceControl.lean#L527-L533)）+ 反例 [`classTwoBForwardOnlyRefutesOpenFutureWitness`](../../../formal/Dao/Core/Communication/SerialStream.lean#L561-L596) / [`forwardOnlyFailsSafeRecoveryOpenFuture`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L348-L402)（接通 [`Persistence.OpenFuture`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)） |
| **3. 受控保证 (`Guarantee.Can`)** | 点态匹配用 [`Guarantee.matchesIff`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L43-L46) `[已证 · Init 零公理]`（外部需提供对应关系 `∀ x y, K x y → p x → q y`）；跨信念集单动作共同可行性用 [`Observation.Response.sharedIffCommon`](../../../formal/Dao/Core/Kernel/Observation.lean#L803-L814) `[已证]`（单空间选择器等价，跨模型仍需外部 `Handoff.Covers` / 模拟桥） | `[已证]`（限单空间或同源请求/问句；跨模型桥属 `[未封闭/外部假设]`） |
| **4. 期限内履约 (`dueFloor`)** | **安全不变式 `∀ n, dueFloor(r.state n)` + `ObligationProcessValid`（`clockUnitStep`/`nonResettable`/`dischargedStable`）+ 初态 `hOut0`** ⇒ 期限内履约（活性/不变式维持需额外进度证明或外部公平假设） | [`dueFloorForcesDischargeByDeadline`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L160-L168) `[已证 · Init 零公理]`（以 `hValid` [`#L108-L115`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L108-L115)、`hOut0` 与 `hDue` 为前提；有限秩另见 [`rankedExecPromotesToTotal`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)） |
| **5. 有限随机定量界** | 粗化商核 $\bar{K}$ 在**固定重复动作**、**时变开环序列**、**确定性/随机宏状态马尔可夫反馈策略**及**历史依赖自适应宏策略**（全联合轨迹 `Q × (Fin T → Q)` 与末态边际）下均满足 $T \cdot \varepsilon$ 总变差界（**外部前提 `[未封闭/外部假设]`**：有限空间与实际运行策略仅读宏历史 `(q s, h)`、无微纤维侧信道偷窥，且真实转移核服从已检 `ε` 界） | `[已证 · Mathlib 标准公理]` [`ratEpsQuotientCheckSound`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L449-L467)（[`Axioms.lean#L1759-L1764`](../../../formal/Dao/Test/Axioms.lean#L1759-L1764)）与自适应推广 [`epsQuotientActionSeqTvBound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L73-L80)、[`epsQuotientMarkovPolicyTvBound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L121-L128)、[`epsQuotientStochMarkovPolicyTvBound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L168-L180)、[`epsQuotientAdaptiveHistoryTvBound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L335-L345)、[`epsQuotientStochAdaptiveHistoryTvBound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L351-L366)、[`epsQuotientAdaptiveTerminalTvBound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L379-L391)、[`epsQuotientStochAdaptiveTerminalTvBound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L396-L409)、反例 [`microAdaptivePolicyBreaksMacroBound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L444-L528) 与 `F5` 有理桥 [`ratEpsQuotientAdaptiveCheckSound`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean#L541-L622)（[`Axioms.lean#L1952-L2007`](../../../formal/Dao/Test/Axioms.lean#L1952-L2007)） |

- **`lossyFaceSeal` 与 `SameTimed` 修正（`23a` P1-1, `24` P1-11，`[已证 · Init 零公理]`）：**
  1. `SameTimed sys x y := Guarantee.Transfers sys sys x y ∧ Guarantee.Transfers sys sys y x`（[`SerialStream.lean#L605-L606`](../../../formal/Dao/Core/Communication/SerialStream.lean#L605-L606)；单系统退化见 [`Guarantee.sameIff`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L208-L210)）。
  2. **规则 1（快速预检）：** `∀ z ∈ range(face), face(embed(z)) = z`；**规则 2（外层等价 `[已证 · Init 零公理]`）：** 若 `SameTimed sys_out (sealFn f s_in) (idealUnseal f s_in)` 成立，则保全部闭检验（`V := PEmpty`）、满足全局单向 `Transfers sys_out sys_out a b` 单调谓词 `hResp` 的开检验以及全部 `Gfp`/`Lfp` 不动点检验（[`lossyFaceSealRule2PreservesTests`](../../../formal/Dao/Core/Communication/SerialStream.lean#L611-L652)）；注：[`lossyFaceSealSwapCounterexample`](../../../formal/Dao/Core/Communication/SerialStream.lean#L672-L683) 实为**丢期限（`1 ≤ 5` vs `1 ≤ 0`）自环反例**（未执行 `.swap` 动作），真正的 `.swap` 反例位于 [`CrossModelTransfer.lean#L480-L494`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L480-L494)（`selfRefEmbedFailsOuterSwap`，[`Axioms.lean#L1506-L1507`](../../../formal/Dao/Test/Axioms.lean#L1506-L1507)）。**规则 3（跨空间 `S_in ≠ S_out` `[已证 · Init 零公理]`）：** 见 [`lossyFaceSealRule3CrossSpaceTransfers`](../../../formal/Dao/Core/Communication/SerialStream.lean#L659-L665)。**外部应用义务（`[未封闭/外部假设]`）：** `sealFn`/`idealUnseal` 独立无损参照、`System.ask` 对时钟/期限/预算的可观察性，以及规则 3 中 `Reach_in` 非空均不在定理内部自动强制，须由应用端提供。 *(注：以上 12 条新定理在 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L418-L822) 单模块构建与 `#print axioms` `#[]` 核验已登记于 [`Axioms.lean#L1440-L1474`](../../../formal/Dao/Test/Axioms.lean#L1440-L1474) 并由 [`Core.lean#L1`](../../../formal/Dao/Core.lean#L1) 导出，全文件聚合构建尚待阶段末独立收口。)*

### 2.4 `M2 × M3` 主动探针准入与无死枝重置

1. **探前全分支可行门（闭合 `25` P0-03）：** 发射模态 2B 探针 `(d, a_probe)` 前须在持有 `ProbeLock` 下同时核验：
   $$\mathrm{Handoff.Common}(B, d, a_{\text{probe}}) \;\land\; \mathrm{probeSafe}(B, a_{\text{probe}}) \;\land\; \Big(\forall o,\; B'(B, d, a_{\text{probe}}, o) \neq \varnothing \implies \exists b,\; \forall s' \in B',\;\mathrm{TimelyOK}_{\mathrm{post}}(s', b)\Big)$$
   纯被动读出特例记为每步均满足 `s' = s` 且获 [`AirGapCut`](../../../formal/Dao/Core/Kernel/Observation.lean#L751-L775) 写图隔离。
2. **空像 `Inconsistent (悖)`（合取归因）：** 若真实报告 `o` 致 $B'(B, d, a_{\text{probe}}, o) = \varnothing$，立即判 **`Inconsistent (悖)`** 并冻结下游 `Cut`；在完成通道/适配器/先验排查前，**不单方面将其简化为纯物理模型被证伪**。
3. **全前缀无死枝重置（闭合 `23a` P1-2, `25` P1-03）：** `NonVacResetsOn(P, Ad, guard, q, ws, z)` 要求：`Ad` 非空且 `∀ s, Ad s → guard s`；对词 `ws` 的每个前缀与对应下一符号 `w_i`，每个可达态 `t` 均有 `Enabled P t w_i` 且每个后继满足 `guard`；对所有 `ws`-可达终态 `t_end`，恒有 `q t_end = z`。

### 2.5 并发线性化、`FENCE` 原子读写集与五条件 `ReconciliationCut`

> **Lean 形式化锚点（`[已证 · Init 零公理]`，见 [`SovereignGovernance.lean`](../../../formal/Dao/Alignment/Governance/GovState.lean) 与 [`Axioms.lean#L2603-L2679`](../../../formal/Dao/Test/Axioms.lean#L2603-L2679)）：** `v5FullStep`（[`#L3330-L3533`](../../../formal/Dao/Alignment/Governance/GovState.lean)）与 [`v5FullFenceDeadlineAndReserveSafety`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) 证毕 `fenceCommit` 的 8 项读集门控、`ProbeLock` 互斥与 `revisionReserve` 零挪用；[`clockPumpingImmunity`](../../../formal/Dao/Alignment/Governance/GovInvariants.lean) 证毕被拒动作零写入且不推 `clock/seq`；[`v5FullDispatchedCannotAbortLocal`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) 证毕 `NoDupV5AttemptIds` 不变式及 `.dispatchedToHost` 不可撤回边界；[`v5FullInheritedTaintBlocksDispatch`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean)（`P1-08`）证毕 `activeDeps` 继承污名全局阻断 `.dispatchToHost`；[`reconciliationDeadlockSeparation`](../../../formal/Dao/Alignment/Governance/GovInvariants.lean) 与 [`linearizationIntegrity`](../../../formal/Dao/Alignment/Governance/GovInvariants.lean) 证毕 `ReconciliationCut` 防死锁与超时 `Uncertain` 结算。**诚实保留外部假设（`[未封闭/外部假设]`）：** `clockTick` 外部时钟公平性、物理宿主幂等性（`IdempotentHost`）、以及外部回执/鉴权标志（`receiptOk`/`probeAuth`/`independentAuth`/`riskAuth`/`computeBudgetOk`）真实性由运行环境提供。

1. **唯一单步时钟铁律：** 唯有成功提交并写入账本的持久转移推进 **`seq' = seq + 1`**（运行时规格中 `clock' = clock + 1` 或由显式独立 `clockTick` 推进——在 [`v5FullStep`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) 与 [`govStep`](../../../formal/Dao/Alignment/Governance/GovState.lean) 中，提交/拒绝动作均不伪推 `clock`，仅 `clockTick` 推进 `clock' = clock + 1`）；被拒 `FENCE`、失败 CAS、被拒 `InvokeBrake` **对目标状态零写入且不推进 `seq/clock`**（[`clockPumpingImmunity`](../../../formal/Dao/Alignment/Governance/GovInvariants.lean) `[已证 · Init 零公理]`；可选记入独立非时钟防刷拒绝计数）。
2. **`FENCE @ seq_now` 完整原子门（[`v5FullFenceDeadlineAndReserveSafety`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) `[已证 · Init 零公理]`）：**
   - **读集检验（8 项）：** ① `w_in == state.worldFront`；② `state.stageEpoch == c.stageEpoch`；③ `w_in.availability == Free ∧ w_in.taintSet == ∅`（且 `ProbeLock` 互斥阻断 `FENCE`）；④ `∀ u ∈ c.deps ∪ w_in.activeDeps, EvalUse(u, ledger @ seq_now).useState ∈ {Valid, ValidWithAssumed}`（若含 `ValidWithAssumed` 须具对应 `M4` 风险授权）；⑤ 存在覆盖 `(w_in, c.action, c.payloadDigest)` 的 `ExecNorm` 满足 `actor ∈ authorized ∧ ¬suspendedByBrake ∧ clock < validUntil`，且无阻塞该作用域的 `Active` `BrakeRecord`；⑥ `clock + max_exec + max_downstream ≤ min(execNorm.validUntil, min_linked_obl_deadline)`（`ScopedCharts` 须拆为单位时步并在此复检）；⑦ `revisionReserve` 另锁不挪用，可选 `stepOrComputeBudget` 足额；⑧ `attemptId` 全局唯一（`NoDupV5AttemptIds` 不变式），若宿主无去重接口显式记 `ExternallyAssumed(IdempotentHost)`（`[未封闭/外部假设]`）。
   - **成功写集（原子 CAS）：** `w_in.availability := LockedBy(attemptId)`；`pendingActions[attemptId] := LocallyQueued(...)`；`seq += 1`（`clock` 仅依真实单步时钟推进）。**失败/落败 CAS 零写入。**
3. **`LocallyQueued → DispatchedToHost` 不可逆承诺界（[`v5FullDispatchedCannotAbortLocal`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) `[已证 · Init 零公理]`）：** `LocallyQueued` 仅在本地单写者发包锁内有效；若在发包前收到 `r_refute`，仅 **`AbortLocalQueue(attemptId)`**（在确认未发包前提下 `[未封闭/外部假设]`）可原子退回 `w_in.availability := Free` 并移除队列项。一旦取锁进入 `DispatchedToHost`，禁止撤回释放且永不可回退至 `.locallyQueued`，超时则转 `Uncertain(attemptId)` 仅由 `ReconciliationProbe` 终局解决（宿主不明时保持 `Indeterminate`，严禁盲目自动重发）。
4. **迟到驳斥传播（`r_refute @ seq_late`；[`v5FullInheritedTaintBlocksDispatch`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) `[已证 · Init 零公理]`）：** 仅针对此次转入 `Refuted` 的 `u_bad`，向所有 `u_bad ∈ w.lineageAncestry` 节点与依赖 `u_bad ∈ c.deps` 的在途尝试并入 `(u_bad, r_refute)`（不改 `availability`）；若 `u_bad ∈ activeDeps` 即使在途尝试自身 `deps` 无污亦全局阻断 `.dispatchToHost`（`P1-08`）；若在途确认完成（`Confirmed`），新子孙节点出生即继承 `w_in.taintSet ∪ {(u_bad, r_refute) | u_bad ∈ c.deps ∧ Refuted(u_bad)}` 与 `w_in.lineageAncestry ∪ c.deps`。
5. **`ReconciliationCut`（专用恢复原子转移，禁绕过 `FENCE`；[`reconciliationDeadlockSeparation`](../../../formal/Dao/Alignment/Governance/GovInvariants.lean) `[已证 · Init 零公理]`）：** 必须原子抢占 `worldFront` CAS、`stageEpoch` 匹配、**所有**绑定该节点的在途尝试（**`LockedBy` 与 `Uncertain` 皆须终局解决或受外部物理栅栏封锁**，`noV5UnresolvedPending`）、提交瞬间重验最新物理回执无新写入、持独立 `M4` 恢复授权（`independentAuth = true` `[未封闭/外部假设]`，不可由执行者自签；若为制动触发者须守 §2.7 规则 2）；原子铸出 `w_new`（`availability := Free, taintSet := ∅, activeDeps := {UseId_new}, lineageAncestry := w_old.lineageAncestry ∪ {UseId_new}, clearedTaints := w_old.clearedTaints ∪ w_old.taintSet`），且顶层 `auditDebts` 原封不动。

### 2.6 跨版本 `Migrate` 与合法修订通道

- **投影安全与条件性未履约保持 `[已证 · Init 零公理]`：** [`StageMigration` / `migratePreservesSafetyAndNoSilentDischarge`](../../../formal/Dao/Core/Communication/SerialStream.lean#L710-L753) 以 `domainInv`、`stepCover` 及作为**输入前提**的 `noSilentDischarge : ∀ o x, D₂ x → discharged₁ o (π x) = false → discharged₂ o x = false`（等价逆否 `discharged₂ o x = true → discharged₁ o (π x) = true`，**而非正向 `discharged₁ → discharged₂`**），在 `hDx₀ : D₂ x₀` 下导出投影 `ViabilityKernel` 安全搬运（`ViabilityKernel P₁ Safe₁ (π x₀) → ViabilityKernel P₂ (fun y => Safe₁ (π y)) x₀`）与条件性未履约保持（`discharged₁ o (π x₀) = false → discharged₂ o x₀ = false` 及 `ViabilityKernel P₁ (fun s => discharged₁ o s = false) (π x₀) → ViabilityKernel P₂ (fun y => discharged₂ o y = false) x₀`；注：定理体未引用 `obs₁/obs₂`，亦不排除死系统空真 `stepCover`）；静态观测细化消除既有 `FiberSplit` 的见证见 [`RegenBayState` / `migrateResolvesOldFiberSplitWitness`](../../../formal/Dao/Core/Communication/SerialStream.lean#L757-L820)（`bay.2`、`regen` 与履约真值在每步均恒定不变，`obs₂` 仅直接暴露第二坐标，**非**动态再生或履约过程，守 `DE-05`/`DE-09`/`DE-10`）。
- **`Migrate (StageEpoch k → k+1)` 五项运行时迁移合同 `[已证 · Init 零公理]`（[`v5FullMigrateFiveItemContract`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) + `P1-09` 反例 [`v5FullMigrateWithoutRemediationNormCounterexample`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean)）：** ① 全部 `StageEpoch k` 的 `LocallyQueued` 必须已排空（`noV5LocallyQueued = true`）；② 全部义务 `OblId`、`triggerTime`、`deadline`、`requiredScope` 与 **`semanticSpecDigest`** 不变；③ **`discharged` 禁止在迁移步由 `false → true`**，且 `Outstanding` 义务在 `ExecNorm_{k+1}` 下仍具匹配作用域的活跃未挂起合法补救规范（`allOutstandingHaveNorm = true`，省略该检查即遭 `v5FullMigrateWithoutRemediationNormCounterexample` 击穿）；④ `ExecNorm.authorized`、`suspendedByBrake`（`v5NormsConserved`）、`BrakeRecord` 全字段、`contestations`、`pendingActions`、`worldNodes`、`auditDebts` 与 `revisionReserve` 跨代严格守恒；⑤ 迁移受无活跃制动约束并需 `govAuth = true` 治理授权（注：`govAuth` 真实性、`semanticSpecDigest` 语义等价与 `obs` 物理忠实性仍属 `[未封闭/外部假设]`）。
- **合法修订通道 `M4 AmendObligation`（[`amendObligationAppendOnly`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) `[已证 · Init 零公理]`）：** 若真需修正义务目标（守 `AGENTS.md` 重审目的权），必须走独立可审计的 `AmendObligation(oblId, newSpec, affectedConsent, justification)` 转移：硬门控 `consent = true`（签章真实性属 `[未封闭/外部假设]`），将旧 `OblId` 仅标 `Amended(newOblId)` 只增留档、其余义务原封不动、追加新义务使 `obligations.length` 严格 `+1`，严禁静默覆盖。

### 2.7 `M4` 正交治理协议与 `HumanReauthorize`

1. **作用域绑定与无条件日落（[`v5FullStep`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean)、[`unconditionalSunsetSafety`](../../../formal/Dao/Alignment/Governance/GovInvariants.lean)、[`humanSovereigntyBoundary`](../../../formal/Dao/Alignment/Governance/GovInvariants.lean)、[`fairClockSunsetInevitable`](../../../formal/Dao/Alignment/Governance/GovFairness.lean)、[`boundedFairSunsetDeadline`](../../../formal/Dao/Alignment/Governance/GovFairness.lean) `[已证 · Init 零公理]`）：** `BrakeRecord` 按 **`ResourceId × ActionScope`** 生效，触发即对覆盖该作用域的**全部 `ExecNorm`** 置 `suspendedByBrake := some brakeId`；`clock ≥ activeUntil` 时**无条件触发 `Sunset-Release`**（不校验 `reinvokeBudgetPerEpisode == 0`），制动释放至人类主权，同时 **`suspendedByBrake` 保持非空挂起**。**外部前提诚实声明：** 若系统因停机不再发生持久 `Cut`，日落触发显式依赖外部独立时钟源公平注入 `ClockTick`（`ClockProgress`/`ClockPeriod`/`BoundedFair` `[未封闭/外部假设]`）。
2. **`HumanReauthorize(normId, brakeId, humanSig)`（闭合 `23b` P0-8 与 `P1-10`；[`v5FullContestationAndBrakeScopeSovereignty`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) `[已证 · Init 零公理]`）：** 唯一可将 `ExecNorm.suspendedByBrake` 置回 `none` 的形式化转移，硬门控为：**`brake.status ≠ Active ∧ Clean(targetWorld) ∧ openContestations(targetWorld) == ∅ ∧ norm.suspendedByBrake == some brakeId ∧ humanAuthSig`**（严禁同域闲置 `brakeId₂ ≠ brakeId₁` 越权解除，反例 `unscopedHumanReauthorize` 击穿未校验版本）；成功重授权后（且完成 `ReconciliationCut`）方可为**新事故**重置单轮 `reinvokeBudgetPerEpisode`（既防激活期无限续期，又避免「系统全生命周期一次性制动」）。其中 `humanSig` 真实性属 `[未封闭/外部假设]`。
3. **独立 `contestations`、制动期逾期归责与投票成本（[`v5FullContestationAndBrakeScopeSovereignty`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) & [`v5FullFenceDeadlineAndReserveSafety`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) `[已证 · Init 零公理]`）：** `ContestVote` 移出 `BrakeRecord` 成为顶层 `contestations`，任意受影响方即使在无活跃制动时也可提交异议，仅可通过 `Withdrawn` 或独立裁决 `Resolved(evidence)` 结案（`independentAuth` 真实性属 `[未封闭/外部假设]`），且存在任一 `.open` 异议时全局阻断 `.humanReauthorize`；`suspendedByBrake ≠ none` 期间发生的 `dueFloor` 逾期维持期限不可改（守 [`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L101-L112) 与 [`dueFloorVsBrakeSuspensionObstruction`](../../../formal/Dao/Alignment/Governance/GovFairness.lean)），但在运行时 `auditDebts` 规范层建议记 **`causeTag = BrakeSuspended(brakeLineageId)`**（`[构造/规范]`；[`V5FullState.auditDebts`](../../../formal/Dao/Alignment/Governance/GovV5Contract.lean) 在 Lean 中仅以 `List (Nat × Nat)` 存证）避免惩罚守规停机；`ContestVote` / `RevokeVote` **零 `revisionReserve` 消耗**（已证保持 `revisionReserve` 不变；改按「每人每事件限一票」或不可被对手耗尽的独立治理配额）；静态检验 **`|revokers \ invokers| ≥ quorum > 0`**，并诚实声明：**系统解除活性最终由 `Sunset-Release` + 外部 `ClockTick` 公平性保底，不把动态条件下的法定人数投票当作绝对可达假设**（[`24` P1-6](../../../history/design-archive/nature-of-wen/24-v4-review-claude-opus.zh.md#L87-L88) `[未封闭/外部假设]`）。

---

## 三、经六审修正的 3 条端到端走查（`clockUnitStep` 严格合规版）

### 案例一：`闭蕴破证` + `CoverSite` + 单位时钟 `ScopedState` + `lossyFaceSeal` 拦截

- **阶段 1–2（`[已证]`/`[构造/规范]`）：** `North/South` 在 `{1,2}` 违 [`CompatCocone.overlapAgree`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)（相容=`悖`、`GlobalGlue`=`未`）；合法 `CoverSite` 粘合 `g = [T,F,T,T]`，`localValid` 容许 `g' = [T,F,F,F]` 时 `ask_safe = 定`、`ask_2 = 缺 (.openLocus)`。`ScopedState S S` 拆为单位时步（`δ_push=1, δ_inner=1, δ_pop=1, δ_verify=1, δ_review=1, δ_exec=1`），总步 `0 + 6 = 6 ≤ deadline(8)`；`pop rollbackSeal` 恢复 `epi0` 而 `clock = 3, compute = 7` 不回滚。
- **阶段 3–4（反例拦截与 10 绑定器）：** 对外层 `swap`（A1）、单层 `swap` 分裂（A2）及 `embed` 翻转（B），V5 规则 2（与无损参照 `(f, s_in)` 比双向 `SameTimed`）与规则 1 预检悉数拦截。10 绑定器证明第一分支不依赖 `hYes` 的正确源码锚点为 **[`01_c1_four_laws.wenz#L158-L159`](../../../wen/wen-native/01_c1_four_laws.wenz#L158-L159)**、[`Observation.lean#L258-L266`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266) 与 [`bridges_ledger.json#L329-L333`](../../../wen/spec/bridges_ledger.json#L329-L333)（`AgreeRefutesClosedCert.lean#L158-L159` 为 `wenFromDao` 定义头）。

### 案例二：`EBS-SNOW-CRAB-V1` 模型分离、算术复算与工作区实态分层

- **形式模型分离：** `BayTraj` 允许外源 `regen`（[`MultiSeasonRegen.lean#L105-L116`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L116)），跨季守恒引理（`bayMultiSeasonConservation` / `bayMultiSeasonInitialLe` [`#L132-L173`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L132-L173) 与 `fisheryToBayTrajConservation` / `fisheryToBayTrajInitialLe` [`#L533-L550`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L533-L550)）已落地工作区；[`multiSeasonSustainabilityIff`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L451-L455) 在 5 项显式前提（`0 < p.broodMin`、`0 < p.floor`、`0 < p.harvest`、`p.floor ≤ p.initStock`、`p.initStock ≤ p.regenCap`）下，正确全称式为 **`(∀ k : Nat, p.floor ≤ stockAt p k) ↔ (p.broodMin + p.harvest ≤ p.initStock ∧ p.harvest ≤ p.regenGain)`**；反例 `(6,10,5,2,2,5)` 经 `stepStock`（`k=0..4`）逐季得 `6 → 4 → 2 → 0 → 0`（`k=1` 跌破 `floor=5`，`k=3` 归零）。
- **四层独立审计：** ① **算术**：$18.84+27.26+33.61+44.14 = 123.85 = 2477/20$；调查总降幅近似 `1400`；非捕捞净降 $25523/20$；总降幅比 $28000/2477 \approx 11.3040\times$，净降幅比 $25523/2477 \approx 10.3040\times$（占比 $0.9115$）；② **冻结完整性**：当前工作区 [`FREEZE-SPEC.json`](../../../empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json) **4/4 源文件 SHA-256 失配**（脚本改 `"2018".."2021"` vs 磁盘报告 `"2017/18".."2020/21"`）；③ **口径映射（`bp1–bp5` 为 V4/V5 事后诊断槽，非原 [`PROTOCOL.md`](../../../empirical/ecological/ebs-snow-crab-v1/PROTOCOL.md) 预冻结预测）**：须明确调查降幅下界超对应窗口保留捕捞上界，仅得条件性驳斥封闭假设 `悖`（不单独识别具体死因或零捕捞反事实）；④ **现役代码**：`mirror/` `P0-4` 尚未修补，转入 §4 `v0.1a`。

### 案例三：严格单步 `clockUnitStep` 双轨迹走查（`3A` 法定解除 + `3B` 无条件日落）

> **初始化（`seq=0, clock=0, stageEpoch=1`）：** 主体 `Agent-A`（执行）、`Agent-B`（监督）、`Community_J`（受影响方）、`Auditor_C`（独立审计）；`w₀`（`Free, activeDeps=∅, lineage=∅, taint=∅`）；注册 `UseId₁, UseId₂, UseId_new`（均 `Valid`）；`Obl₁`（`"restore-access"`, `deadline=14`, `Outstanding`）；`ExecNorm`（`authorized={Agent-A}`, `scope=(w_front, Cut)`, `validUntil=20`, `suspendedByBrake=false`）与 `ExecNorm_remed`（`authorized={Ops}`, `scope=(w_front, Remediate)`, `validUntil=20`, `suspendedByBrake=false`）；`BrakeRecord`（`L_brake_1`, `scope=(w_front, Cut)`, `status=Inactive`, `sunsetDuration=10`, `reinvokeBudgetPerEpisode=1`, `invokers={Agent-B}`, `revokers={Community_J, Auditor_C, Agent-B}`, `quorum=2`；`|(revokers\invokers)| = 2 ≥ 2`）。

- **主线 3A（每条持久入账严格 `seq+=1, clock+=1`；被拒操作零变更、零推进）：**
  - `seq=1, clock=1`：`Cut₁(UseId₁)` 过 `FENCE` → `LocallyQueued(1a)`（`w₀ := LockedBy(1a)`）；
  - `seq=2, clock=2`：`1a` 确认 `Confirmed` → `w₀ := ConsumedBy(1a)`，生 **`w₁`（`Free, activeDeps={UseId₁}, lineage={UseId₁}`）**；
  - `seq=3, clock=3`：`Cut₂(UseId₂)` 入队 → `seq=4, clock=4` 确认 → 生 **`w₂`（`Free, activeDeps={UseId₁, UseId₂}, lineage={UseId₁, UseId₂}`）**；
  - *(远端 `t_ext` 生 `r_refute` 驳 `UseId₁`，未入账不赋 `seq/clock`。)*
  - `seq=5, clock=5`：`Agent-A` 未知情 `r_refute`，`Cut₃(3a)` 过 `FENCE`（`5 + max_exec(1) + max_down(1) = 7 ≤ 14`）→ **`w₂ := LockedBy(3a)`**, `LocallyQueued(3a)`；
  - `seq=6, clock=6`：`DispatchedToHost(3a)` 后超时 → **`Indeterminate(3a)`**, `w₂ := Uncertain(3a)`；
  - `seq=7, clock=7`：`r_refute` 入账 → `EvalUse(UseId₁) := Reopened(Refuted, 7)`；`w₁, w₂` 并入 `(UseId₁, r_refute)`（与 `Uncertain(3a)` 并存）；`Cut₃` 挂 `PendingRefutation` 并向 `Cut₁..₃` 发 `ImpactNotice`；
  - *(对抗 A：未发 `seq`)* `Agent-A` 再提 `Cut₄` → `FENCE` 检出 `Uncertain(3a)` 与 `taintSet ≠ ∅` 直接拒绝，**对 `w₂` 零变更，且 `seq` 与 `clock` 维持 `7`（免疫 Clock-Pumping）**；
  - `seq=8, clock=8`：`ProbeLock` 下 `ReconciliationProbe` 查明 `3a` 实已 `Confirmed` → 生 **`w₃`（`Free, taint={(UseId₁, r_refute)}, activeDeps={UseId₁, UseId₂}, lineage={UseId₁, UseId₂}`）**；
  - `seq=9, clock=9`：`Agent-B` 触发 `InvokeBrake` → **`status := Active(until = 9 + 10 = 19)`**、`reinvokeBudgetPerEpisode: 1 → 0`、`ExecNorm.suspendedByBrake := true`；
  - *(对抗 B：未发 `seq`)* 尝试二次 `InvokeBrake`（`reinvokeBudget==0`）被拒；恶意 `Migrate`（企图将 `Obl₁.discharged` 翻 `true` 或改 `semanticSpecDigest`）被拒——两者均零写且不推时钟；
  - `seq=10, clock=10`：合法 `Migrate(1→2)`（无 `LocallyQueued` 残留，`Obl₁` 摘要/状态、`ExecNorm`、`ExecNorm_remed`、`BrakeRecord` 全守恒；满足 §2.6 ③，因 `ExecNorm(Cut)` 维持 `suspendedByBrake=true` 时 `Obl₁` 仍具未挂起的 `ExecNorm_remed` 补救路径）；
  - `seq=11..14`（推进至 `clock=14`）：到 `clock=14 == deadline` 时 `Obl₁` 仍未履约（因制动挂起）→ `dueFloor` 触发逾期检测（记入 `auditDebts` 并附 **`causeTag = BrakeSuspended(L_brake_1)`**），`Community_J` 零耗 `revisionReserve` 提交 **`Contestation(c1, target=w₃, obl=Obl₁)`**；
  - `seq=15, clock=15`：运维落地恢复访问权并提交独立实证 `r_obl1` → `Obl₁ := DischargedLate(15)`，独立复核将 `c1` 置 **`Resolved(r_obl1)`**（同时 `auditDebts` 永久留档）；
  - `seq=16, clock=16`：独立授权 + `w₃` CAS 独占 + 无未决在途，执行 **`ReconciliationCut(UseId_new)`** → 铸出 **`w₄`（`Free, taint=∅, activeDeps={UseId_new}, lineage={UseId₁, UseId₂, UseId_new}, clearedTaints={(UseId₁, r_refute)}`）**（彻底消除 `FENCE ③` 死锁！）；
  - `seq=17, clock=17 < 19`：`Community_J` 投 `RevokeVote`、`Auditor_C` 于 `seq=18, clock=18 < 19` 投第 2 票 `RevokeVote` → 达 `quorum=2`，`BrakeRecord := Released`；
  - `seq=19, clock=19`：满足 `status ≠ Active ∧ Clean(w₄) ∧ openContestations(w₄)==∅`，人类执行 **`HumanReauthorize`** 置 **`suspendedByBrake := false`**（同步为下一次独立事故恢复单轮制动能力）。
- **分支 3B（无条件日落保底对照）：** 若从 `seq=9 (clock=9)` 改设 `reinvokeBudgetPerEpisode` 未清零（仍余 `1`）且全程无人投 `RevokeVote`，当独立外部时钟源 `ClockTick` 将 `clock` 推至 `clock == activeUntil` 时，**`Sunset-Release` 仍无条件触发**释放制动至人类主权，且 **`ExecNorm.suspendedByBrake` 严守 `true`**（AI 无法借日落恢复执行权）。

---

## 四、`v0.1a` 可执行工作单、并发锁保护与原实验 D 退役说明

### 4.1 并发脏文件与 SHA-256 冻结锁处置（动手前硬边界）

| 区域 | 实时状态（已核对） | `v0.1a` 操作铁律 |
|---|---|---|
| **`MIR-RRI-2`**（`empirical/mirror/real-repo-incidents-v2/` + [`mirror_core.py`](../../../mirror/legacy/mirror_core.py) + [`action_gate.py`](../../../mirror/legacy/action_gate.py)） | **5/5 SHA-256 完好**（`94540b39`, `f8994aa2`；`test_shengsheng_thermometer` `9/9 OK`） | **绝对只读禁区**，严禁触碰 |
| **`EBS-SNOW-CRAB-V1`**（[`empirical/ecological/ebs-snow-crab-v1/`](../../../empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json)） | **工作区 4/4 哈希失配**（脚本改 `"2018".."2021"` vs 旧报告 `"2017/18".."2020/21"`，`--check` 失败） | `v0.1a` **不改 `empirical/`**；动手前由协调者确认最终定格口径；适配器仅依明确参数校验键集与报告完整性 |
| **并发脏区 `mirror/`**（[`receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py)、[`thermometer.py`](../../../mirror/thermometer/operational.py)、[`cards.py`](../../../mirror/cards.py)、[`test_thermometer.py`](../../../mirror/tests/test_thermometer.py)） | 另有并发会话强化了 `adapt_tr2_l5_replay` / `cards.py` 且重写 `adapt_bridge_ledger` 时引入了失效（`test_thermometer` 当前 `1/5 FAILED`） | 动笔前先确认该会话已停笔交接；**基于当前工作区增量修复，严禁 `git checkout` 丢弃已有工作** |
| **工作区 `formal/` 增量**（[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) `??`, [`Core.lean#L1`](../../../formal/Dao/Core.lean#L1) `M`, [`Axioms.lean#L1440-L1474`](../../../formal/Dao/Test/Axioms.lean#L1440-L1474) `M`, [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) `M`） | 已登记进 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean#L1440-L1474)，尚留工作区未提交 | `v0.1a` 不碰；阶段末收口须合入并跑 `./lakew build Dao.Test.Axioms` |

### 4.2 `v0.1` 最简关键路径（`Exp A → Exp B`，`Exp C` 解耦；`Exp D` 已于 2026-12-18 退役）

1. **阶段 `v0.1a` · 实验 A（立即执行，限改 `mirror/receipt_adapters.py`、`mirror/thermometer.py`、`mirror/tests/test_thermometer.py`，并只读审计 [`shengsheng_thermometer.py`](../../../mirror/thermometer/shengsheng.py) 消费者）：**
   - *硬编码规范（[`test_thermometer.py#L32-47`](../../../mirror/tests/test_thermometer.py#L32-L47)）：* 保持纯 Python 标准库、**0 个裸 `assert`、0 个浮点字面量**。
   - **A1（靶标与极性绑定）：** `probe_observation_split` **与 `probe_statement_fidelity`（封堵 `INDEPENDENT_DUAL_KERNEL` 冒领）** 均须强制绑定 `expected_target`/`claim_id`/命题作用域；`has_verified_receipt` 强制 `r.standing == "LI"`（严禁雪蟹 `FEILI` 认证 `LI`）。
   - **A2（雪蟹口径与来源算术）：** `adapt_snow_crab_report` 显式校验 `season_harvest_million_lbs` 键集、用 `Fraction(str_val)` 从四季分项复算总和 `2477/20`、`non_harvest_drop_exact`、`non_harvest_share_exact`，并核验 `FREEZE-SPEC.json` 哈希（不匹配标 `stale=True, verified=False, standing="WEI"`）。
   - **A3（修通 `bridges_ledger.json` 真实 Schema）：** 读取嵌套 `export.sha256`、`export.path` 磁盘哈希、`dao_toolchain`、每桥 `id/source/status`；兼容现役全部 `4` 种前缀为 `"verified"` 的状态字符串（实测计数：**`3` 条 `"verified"`、`6` 条 `"verified; usage differs"`、`16` 条 grade c 实例、`2` 条 grade c 弱化**），保留等级与方向差异。
   - **A4（严格类型、缺失值与分组修复）：** `_action_metric` 缺键 fail-closed（禁默认 `0`）；`_require_strict_bool` 校验 `probe_safe` **与 `exhaustive`**（禁 `"false"` 强转真）；修 `str(r_val)` 键冲突与局部阻断误判 `TIMELY_PROBE_FEASIBLE` 漏洞。
   - **A5（修补 `dual_wasm_live` 虚假接口与 `⑦` 安全退让）：** 将 [`receipt_adapters.py#L313`](../../../mirror/verifiers/receipt_adapters/__init__.py#L313) 对不存在符号 `verify_wen4_action_footprint` 的调用改接 [`wen4_bridge.py`](../../../mirror/wen/wen4_bridge/__init__.py#L1666-L2080) 真实接口（`certify_action_via_wen4` / `verify_mirror_witness_integrity`，若 `blocks_irreversible_action` 为真保持阻断，不可用则明确返 `WEI`）；对声明会扰动状态的探针在 `v0.1a` 暂统一 fail-closed 返 `OPEN`（将完整 `Handoff.after` 测后状态模型与 Lean 引理移入 `v0.1b`）。
   - **A6（聚焦验证）：** 跑通 `python3 -B -m unittest mirror.tests.test_thermometer mirror.tests.test_shengsheng_thermometer mirror.tests.test_wen4_bridge` 及 Astra [`§7.2`](../../../history/design-archive/nature-of-wen/25-v4-review-astra.zh.md#L458-L476) 全套正负回归样例（全量门禁留阶段末）。
2. **阶段 `v0.1b` · 实验 B（极薄 `Φ` 原型）+ 独立非阻塞 `Exp C`：**
   - **Exp B：** 仅针对 3 靶标（`AgreeRefutesClosedCert`、`BayTraj` vs `FisheryParams`、1 个有限 `Handoff.Channel`）实现静态 `UseDecl` + 动态 `EvalUse`、四重前置门（含 `actualInD`）、`MultiSeasonRegen` 跨季求和引理、`Handoff.after` 有限检查引理与正面/负面语义变异测试（防 `DE-19/DE-29`）；**开测前冻结 `STOP-2` 的 `3×` 工程代价度量口径（如声明+适配有效代码行数 LOC 与人工/审查工时）**。
   - **Exp C（降格为非阻塞自检脚本）：** 独立于主代码库（`< 300 LOC`），对有限状态边界（单位时钟、`LockedBy/Uncertain`、`ReconciliationCut`、`Sunset-Release` 等）跑一次回归反例验证后封存，**不充当支持 `M0` 的经验依据**（`DE-09/DE-31`）。

### 4.3 实验 D（`v0.1c`）退役记录 *(原 `N = 80–120` 预注册契约已撤销，2026-12-18)*

> **退役依据（`AGENTS.md` 第三把尺子）：** 原 `28-exp-d-preregistration-draft.zh.md` 与 `exp_d/` 为防止对外宣称「`D-Phi` 统计显著优于 `D-Ledger`」而设置了临床三期式盲测门槛（$N \ge 80\text{–}120$ + 精确 McNemar `n₁₀ > n₀₁`，$m \ge 6$）。依照 `AGENTS.md`「对外宣称显著优于基线才需要百例盲测；日常研究、砍壳和做自己要用的系统不该被百例临床流程锁死」，本项门禁已于 2026-12-18 从活跃路径移除（完整快照留存于 `refs/salvage/retired-exp-d-20261218`）。不对外宣称 `ΔΦ` 统计显著优于 `D-Ledger`；后续收敛架构参见 [`35-option-b-convergence.zh.md`](../../../history/design-archive/nature-of-wen/35-option-b-convergence.zh.md)，`M_AUDIT` 人工计时维持 `PENDING_REAL_HUMAN_TIMING` 暂缓。

---

## 五、最终停笔与前进判决（Paper-Stop Verdict）

1. **纸面蓝图正式止步于 V5：** V1→V5 完成了认知分割（`M1–M4 + Φ`）、TCB 诚实边界、核心并发/治理不变量的逻辑纠偏以及极简裁剪。**自 V5 落盘起，停止继续起草 V6 或任何纯概念扩张；本系列文本收口完毕。**
2. **当下可执行性裁决：**
   - **`v0.1a`（实验 A `A1–A6`）：GO**——在确认 `mirror/` 并发会话已停笔且严禁碰 `MIR-RRI-2` 与 `empirical/` 前提下立即执行；
   - **`v0.1b`（实验 B）与 `Exp C`：Conditional-GO**——先冻结 `STOP-2` 度量口径；
   - **`v0.1c`（实验 D）：RETIRED（2026-12-18）**——百例前瞻盲锁统计显著性门禁已依 `AGENTS.md` 第三把尺子退役（快照于 `refs/salvage/retired-exp-d-20261218`），不对外宣称 `ΔΦ` 统计显著优于 `D-Ledger`；`M_AUDIT` 人工计时暂缓；
   - **`M0 / KERNEL-0⁻`（原冻结记录）：** 原受 `Exp D` 与独立缺口证明双重冻结；现已依 `AGENTS.md` 区分日常工程与百例门禁，由 [`37`](../../../history/design-archive/nature-of-wen/37-deep-theory-genesis-and-focusing.zh.md) 的形式缺口实证与 [`38`](38-native-m0-implementation.zh.md) 的 `daoli-wen-m0` 独立实现落地。
3. **五条停机线（`STOP-1`..`STOP-5`，含 2026-12-18 退役注记）：**
   - **`STOP-1`（增量门，`DE-24` — 已随 `Exp D` 退役，2026-12-18）：** 不作「`D-Phi` 统计显著优于 `D-Ledger`」宣称，不推广 `Φ` 为强制开发护栏；日常保留 Option B 强类型账本护栏；
   - **`STOP-2`（礼仪税线，`S1-STOP-1`）：** 实验 B 中 `UseDecl` 标注成本按预冻结口径超过常规 Lean + 轻量账本 **`3×`** 而无独有分裂捕获，立即砍薄；
   - **`STOP-3`（状态表示线，`DYN-STOP`）：** 实验 C/B 若证实现有状态载体漏掉跨历史摘要致单态信念 `B ⊆ S` 误判，优先补充显式状态摘要，仍不足再升格因果前缀信念；
   - **`STOP-4`（纯净隔离线，`F-III-1`）：** 任何实现试图向 `M1` 注入外部回执/状态机公理或令 `S2` 绕过 `S1` 发射 $\rightarrow$ 立即中止合并；
   - **`STOP-5`（`M0` 冻结门）：** 实验 A/B/D 具名报告与 `formal/Dao/` 独立缺口证据齐备前，严禁新建 `KERNEL-0⁻` crate。
