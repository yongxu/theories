# 1D 串行同步升级：非确定信念收缩、带噪容差、期限守卫与决前探针暴露（`Dao.Core.NondetSerialSync`）

> **日期：** 2026-12-18  
> **定位：** 针对 [`SerialStream.lean#L90-L202`](../../../formal/Dao/Core/SerialStream.lean#L90-L202) 与 [`26-blueprint-v5-final.zh.md#L132`](26-blueprint-v5-final.zh.md#L132) 的形式化收口：将 1D 串行同步从「确定性 `foldl` + 全局无条件重置」正式升至「非确定关系过程 / 信念集 $B \subseteq S$ / 可达有界域 $Ad$ / 无死枝全前缀守卫 + 局部观测噪声 + 时限与动作余量守卫 + 决前探针暴露与及时消歧」，在零外部公理下证穿充要条件与分离反例。  
> **Lean 源码真源：** [`formal/Dao/Core/NondetSerialSync.lean`](../../../formal/Dao/Core/NondetSerialSync.lean)（`0` 外部公理 `Init`-only，覆盖 `85` 个声明严格 `#[]` 零公理；独立于 [`SerialStream.lean`](../../../formal/Dao/Core/SerialStream.lean) 与 [`CrossModelTransfer.lean`](../../../formal/Dao/Core/CrossModelTransfer.lean)，不破坏既有文档与 `exp_b2` 行号/哈希锚点）。

---

## 一、从确定性 `foldl` 升至一般真实协作的五个结构跃迁

| 维度 | 旧底座（`SerialStream.lean#L92-L201`） | 新底座（[`NondetSerialSync.lean`](../../../formal/Dao/Core/NondetSerialSync.lean)） | 关键形式化定理与精确锚点 |
|---|---|---|---|
| **1. 非确定性与有界无死枝重置** | `step : S → W → S`、`∀ s, q (ws.foldl step s) = z` | 关系过程 `Process S W`、非空域 `Ad`、全分支 `AllPrefixesSafeAndEnabled P guard s ws`、`RelSyncedOn` 与 `BeliefResetsOn` | [`relSyncedOnIffJointNonVacReset`](../../../formal/Dao/Core/NondetSerialSync.lean#L123-L151)、[`beliefResetsOnIffNonVacResetsOn`](../../../formal/Dao/Core/NondetSerialSync.lean#L201-L216)、[`relSyncedOnIffJointBeliefReset`](../../../formal/Dao/Core/NondetSerialSync.lean#L221-L236)、[`detRelSyncedOnIffSynced`](../../../formal/Dao/Core/NondetSerialSync.lean#L286-L304) |
| **2. 死枝与有界域分离** | 仅覆双射对合 `involutionNeverSyncs` | 拦截「有好枝却存在半路卡死分支」的空真同步（闭合 [`21#L124`](21-v3-review-astra.zh.md#L124)）；刻画域内可同而全域永不合 | [`nondetDeadBranchRefutesNonVacReset`](../../../formal/Dao/Core/NondetSerialSync.lean#L351-L378)、[`adSurjectiveProcessNeverRelSyncs`](../../../formal/Dao/Core/NondetSerialSync.lean#L319-L335)、[`boundedDomainSyncsWhenGlobalFails`](../../../formal/Dao/Core/NondetSerialSync.lean#L398-L414) |
| **3. 局部观测噪声** | 无传感器噪声模型 | 区分「商解码精确同意 `NoisyQuotientSyncedOn`」与「非传递容差覆盖 `NoisyCompatSyncedOn`」 | [`noisyQuotientSyncedIffJointReset`](../../../formal/Dao/Core/NondetSerialSync.lean#L451-L474)、[`irreducibleNoiseRefutesExactSync`](../../../formal/Dao/Core/NondetSerialSync.lean#L479-L494)、[`noisyCompatSyncedIffCompatibleCover`](../../../formal/Dao/Core/NondetSerialSync.lean#L522-L554)、[`toleranceSyncWithoutExactResetWitness`](../../../formal/Dao/Core/NondetSerialSync.lean#L569-L589) |
| **4. 时限与动作余量边界** | 不计耗时与后续动作余量 | 接入 [`TimeEnvelope.timedProcess`](../../../formal/Dao/Core/TimeEnvelope.lean#L17-L18) 与 `deadlineGuard deadline reserve safe` | [`timedTraceIff`](../../../formal/Dao/Core/NondetSerialSync.lean#L605-L636)、[`timedNonVacResetsOnIff`](../../../formal/Dao/Core/NondetSerialSync.lean#L683-L712)、[`timedRelSyncedOnIff`](../../../formal/Dao/Core/NondetSerialSync.lean#L717-L746)、[`syncAfterDeadlineFailsTimelyGuard`](../../../formal/Dao/Core/NondetSerialSync.lean#L754-L765) |
| **5. 决前探针暴露与及时消歧** | `preCutProbeRestoresShared` 单例 | **暴露**（`ProbeCertifiesSplit ↔ Common ∧ DisjointReportSupport`）与**及时可解**（`PreCutProbeResolves ↔ Common ∧ probeSafe ∧ Response.Shared`）双向分立 + `Handoff.Covers` 迁移 | [`probeCertifiesSplitIffDisjointSupport`](../../../formal/Dao/Core/NondetSerialSync.lean#L823-L839)、[`probeSeparatesBoolOfDecidableDisjoint`](../../../formal/Dao/Core/NondetSerialSync.lean#L844-L862)、[`preCutProbeResolvesIffShared`](../../../formal/Dao/Core/NondetSerialSync.lean#L878-L893)、[`preCutProbeConflictObstruction`](../../../formal/Dao/Core/NondetSerialSync.lean#L899-L911)、[`preCutProbeResolvesOfDisjointRegimes`](../../../formal/Dao/Core/NondetSerialSync.lean#L917-L938)、[`handoffCoversTransfersPostRecoverable`](../../../formal/Dao/Core/NondetSerialSync.lean#L943-L954) |

---

## 二、核心充要条件与关键结构洞察

1. **同步 $\iff$ 联合非空无死枝重置 $\iff$ 信念集收缩（[`#L123-L236`](../../../formal/Dao/Core/NondetSerialSync.lean#L123-L236)）：**
   - 在非空起始域 `Ad₁` / `Ad₂`、安全守卫 `guard₁` / `guard₂` 与全前缀无死枝约束 `AllPrefixesSafeAndEnabled` 下，[`relSyncedOnIffJointNonVacReset`](../../../formal/Dao/Core/NondetSerialSync.lean#L123-L151) 证明双侧关系同步 `RelSyncedOn` 当且仅当存在公共读出 `z` 使双方各自满足 [`CrossModelTransfer.NonVacResetsOn`](../../../formal/Dao/Core/CrossModelTransfer.lean#L509-L514)。
   - 经由 [`postWordIffExistsTrace`](../../../formal/Dao/Core/NondetSerialSync.lean#L156-L175) 与 [`beliefAllPrefixesIffPointwise`](../../../formal/Dao/Core/NondetSerialSync.lean#L179-L197)，该条件与直接追踪信念集演化 `postWord P B ws` 的 [`BeliefResetsOn`](../../../formal/Dao/Core/NondetSerialSync.lean#L109-L114) 严格等价（[`relSyncedOnIffJointBeliefReset`](../../../formal/Dao/Core/NondetSerialSync.lean#L221-L236)）。
   - 取 `detProcess step` 与全域平凡守卫时，[`detNonVacResetsOnIffResetsOn`](../../../formal/Dao/Core/NondetSerialSync.lean#L268-L281) 与 [`detRelSyncedOnIffSynced`](../../../formal/Dao/Core/NondetSerialSync.lean#L286-L304) 精准还原 `SerialStream.syncedIffJointReset` 为特例。
   - **死枝反例闭合（[`nondetDeadBranchRefutesNonVacReset`](../../../formal/Dao/Core/NondetSerialSync.lean#L351-L378)）：** 在 `deadBranchProc` 中存在完整好轨迹且所有完整 `[false, true]` 轨迹都读作 `true`，但中间存在 `0 --false--> 2` 死枝，被 `NonVacResetsOn` 严格拒收。

2. **带噪观测：商坍缩不可能界 vs 矩形容差覆盖（[`#L451-L589`](../../../formal/Dao/Core/NondetSerialSync.lean#L451-L589)）：**
   - 当传感器全定义（`ObsTotalOn`）且允许经解码器 `decᵢ` 做商坍缩时，精确带噪同步当且仅当双方各把全部噪声实现坍缩到同一 `decᵢ o = z`（[`noisyQuotientSyncedIffJointReset`](../../../formal/Dao/Core/NondetSerialSync.lean#L451-L474)）；若不经商映射压缩（即恒等解码 `dec₁ = id, dec₂ = id`，直接比对原始带噪观测）且每个 `guard₁` 状态均存在两点不可消除抖动 `obs₁ t z₁ ∧ obs₁ t z₂ ∧ z₁ ≠ z₂`，任何词列都不可能实现原始观测精确同步（[`irreducibleNoiseRefutesExactSync`](../../../formal/Dao/Core/NondetSerialSync.lean#L479-L494)）。
   - 放宽到不要求传递性的相容关系 `Compat : O₁ → O₂ → Prop` 时，[`noisyCompatSyncedIffCompatibleCover`](../../../formal/Dao/Core/NondetSerialSync.lean#L522-L554) 证明 `NoisyCompatSyncedOn` 当且仅当双方非空无死枝可达且噪声像落入满足矩形相容覆盖 `U₁ × U₂ ⊆ Compat` 的非空集合 `(U₁, U₂)`。[`toleranceSyncWithoutExactResetWitness`](../../../formal/Dao/Core/NondetSerialSync.lean#L569-L589) 在 `NatNear 1`（`0 ~ 1, 1 ~ 2, 0 ≁ 2`）下给出了原始观测精确同步全败而容差同步成立的见证。

3. **时限与动作余量精确算术等价（[`#L605-L765`](../../../formal/Dao/Core/NondetSerialSync.lean#L605-L765)）：**
   - [`timedNonVacResetsOnIff`](../../../formal/Dao/Core/NondetSerialSync.lean#L683-L712) 与 [`timedRelSyncedOnIff`](../../../formal/Dao/Core/NondetSerialSync.lean#L717-L746) 证穿：携带时钟推进与决后余量守卫 `x.1 + reserve ≤ deadline` 的同步成立，**当且仅当** `t₁₀ + ws.length + r₁ ≤ d₁ ∧ t₂₀ + ws.length + r₂ ≤ d₂` 且无时限本体的 `RelSyncedOn` 成立。[`syncAfterDeadlineFailsTimelyGuard`](../../../formal/Dao/Core/NondetSerialSync.lean#L754-L765) 证出「无时限重置成功、超时限即败」的精确分离。

4. **决前探针：何时必然暴露分岔 vs 何时才真正救回（[`#L823-L954`](../../../formal/Dao/Core/NondetSerialSync.lean#L823-L954)）：**
   - **暴露充要条件（[`probeCertifiesSplitIffDisjointSupport`](../../../formal/Dao/Core/NondetSerialSync.lean#L823-L839)）：** 在信念集 `B` 上对隐藏分岔 `C₁` vs `C₂`，探针 `(d, a)` 存在隔离证书 `cert : O → Prop` 当且仅当 `(d, a)` 在 `B` 上一致可行（`Handoff.Common`）且两组分岔在探针下诱导的带噪报告像完全不相交（`DisjointReportSupport`）。若报告像成员可判定，[`probeSeparatesBoolOfDecidableDisjoint`](../../../formal/Dao/Core/NondetSerialSync.lean#L844-L862) 构造性生成布尔分类器 `O → Bool`。
   - **暴露 $\ne$ 及时可救（[`preCutProbeResolvesIffShared`](../../../formal/Dao/Core/NondetSerialSync.lean#L878-L893) & [`preCutProbeConflictObstruction`](../../../formal/Dao/Core/NondetSerialSync.lean#L899-L911)）：** 探针不仅要暴露，而且必须满足 `probeSafe` 并在探后信念集上存在及时策略 `Response.Shared`；任两条可达探针执行撞上相同噪声报告且探后无共同可行动作（含单分支探后超时耗尽，即 `s₁ = s₂` 情形），立即证伪 `PreCutProbeResolves`。跨通道细化覆盖 `Handoff.Covers` 保持逐点探后可恢复性（[`handoffCoversTransfersPostRecoverable`](../../../formal/Dao/Core/NondetSerialSync.lean#L943-L954)）。
   - **统一状态空间 `Nat × SyncBody` 三连见证（[`#L958-L1168`](../../../formal/Dao/Core/NondetSerialSync.lean#L958-L1168)）：**
     1. 在由 `postWord` 直接算出的表层同步后信念集 [`postSloganBelief`](../../../formal/Dao/Core/NondetSerialSync.lean#L969-L971) 上，[`noisySurfaceSyncWithHiddenConflictAndTimelyProbeWitness`](../../../formal/Dao/Core/NondetSerialSync.lean#L1005-L1087) 证出：表面标语在 `t₀=0, d=4, r=2` 下同步 `pub = true`，但 `postSloganBelief` 对隐藏位 `latent` 发生 `Response.conflict`；紧接着带噪探针（`o ∈ {0,1}` vs `o ∈ {2,3}`）严格隔离分岔并在 `t = 2, 2 + 1 ≤ 4` 内及时选对后继动作；
     2. 在同一个 `postSloganBelief` 上，[`noisyOverlapRefutesProbeExposureAndResolutionWitness`](../../../formal/Dao/Core/NondetSerialSync.lean#L1093-L1124) 证出噪声扩大一格致 `o = 2` 重叠时，同步击穿 `DisjointReportSupport`、`ProbeCertifiesSplit` 与 `PreCutProbeResolves`；
     3. 在逼近截止时刻的信念集 [`latePostSloganRange`](../../../formal/Dao/Core/NondetSerialSync.lean#L995-L996)（`clock = 2`）上，[`exposedButLateOrExhaustedProbeRefutesResolutionWitness`](../../../formal/Dao/Core/NondetSerialSync.lean#L1130-L1166) 证出虽完美分离 `o ∈ {0,1}` vs `{2,3}`，但时钟跨过 `deadline = 3, reserve = 1`（`3 + 1 > 3`），「露而不救」严格失败。

---

## 三、诚实边界（Honest Boundaries）

1. **固定词广播同步 vs 自适应多轮对话：** `RelSyncedOn` / `BeliefResetsOn` 刻画的是固定广播词列 `ws : List W` 对非空可容许初态集 `Ad₁ × Ad₂` 的收缩同步，不声称穷尽依据对端实时回应动态调整下一词的自适应多轮博弈协议（此类互动通道在 `Handoff.histories` 与上层协议中刻画）。
2. **集合值可能噪声 vs 概率分布定量界：** 本模块 `obs : S → O → Prop`、`NoisyCompatSyncedOn` 与 `DisjointReportSupport` 属非概率的集合/关系噪声与容差边界，严守 Rank-0 纯 `Init` 零公理（不引入测度论与总变差范数）；定量概率总变差与样本复杂度界留归 Rank-1 [`RationalStochasticSlice.lean`](../../../formal/Dao/Analysis/RationalStochasticSlice.lean) 与 [`ProbeControl.lean`](../../../formal/Dao/Analysis/ProbeControl.lean)。
3. **构造性分类器条件：** [`probeCertifiesSplitIffDisjointSupport`](../../../formal/Dao/Core/NondetSerialSync.lean#L823-L839) 给出的是命题级 `cert : O → Prop` 充要条件；要无古典公理地提升到可执行布尔判决器 `cls : O → Bool`（[`probeSeparatesBoolOfDecidableDisjoint`](../../../formal/Dao/Core/NondetSerialSync.lean#L844-L862)），调用方必须提供 `Decidable (ReportFrom ch B.mem C₁ d a o)` 实例。
4. **独立审计记录：** 采用全新只读原生 `research` 子代理（`Read-Only Formal Sync Auditor`）对 Lean 源码与本说明文档逐条复核：确认 `0` 项 `P0` 空真/可靠性漏洞，并按审阅意见修正了文档锚点与 `irreducibleNoiseRefutesExactSync` / `latePostSloganRange` 精度表述后接入 [`Core.lean`](../../../formal/Dao/Core.lean) 与 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) 严格零公理扫检（按仓库当前准则未调用外部 Codex / Astra）。
