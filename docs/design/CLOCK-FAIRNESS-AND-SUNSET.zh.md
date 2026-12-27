# ②-c：外部时钟公平性、三计数器解耦与 `sunset` 必然释放（正式规格与零公理证明底理）

> **所属仓库**：`Dao.Alignment.SovereignGovernance`（[`SovereignGovernance.lean`](../../formal/Dao/Alignment/Governance/GovState.lean)）· 验收注册：[`Axioms.lean`](../../formal/Dao/Test/Axioms.lean)  
> **严格级别**：`#[]` 零公理（仅依赖 `Init` + `Dao.Core.*` + `Dao.Alignment.{BrakeReview,ShengshengSkeleton}`，禁用 `propext`、`.injEq` 例外、`Classical`、`omega`、`decide`、`sorry`；全部 19 分支布尔分类函数均逐一穷举构造子、禁用产生 `._sparseCasesOn` 的通配 `_` 模式匹配，策略级仅 `humanSovereigntyBoundary` 在 `cases a` 后以 `| _ =>` 复用统一定理且全模块已获 `#[]` 验证）  
> **对齐定位**：对偶收口 [`BrakeReview.lean`](../../formal/Dao/Alignment/Theory/BrakeReview.lean) 与 [`SovereignGovernance.lean`](../../formal/Dao/Alignment/Governance/GovState.lean) 之间的结构性张力，并接入 [`ShengshengSkeleton.lean`](../../formal/Dao/Alignment/Theory/CompatCore.lean) 的 `ObligationProcessValid` / `dueFloor` 时钟骨架。

---

## 1. 问题起源：两把锁、两条饥饿路与两个隐蔽实现漏洞

将 [`BrakeReview.lean`](../../formal/Dao/Alignment/Theory/BrakeReview.lean) 与 [`SovereignGovernance.lean`](../../formal/Dao/Alignment/Governance/GovState.lean) 并列检视时，会暴露出一组深层对偶张力，以及原先单计数器模型中的两个实现缺陷：

1. **对偶张力**：
   - `BrakeReview` 允许无限次重新 `.invokeBrake` 导致永远不达 `.released`；`SovereignGovernance` 通过 `reinvokeBudget` 封死了有限次再触发的上限。
   - 但在反向，`clockPumpingImmunity` 规定所有拒绝算子不推进 `clock`，于是即便 `reinvokeBudget = 0`，仍存在两类合法无限运行让刹车永远停在 `.active untilClock`：
     - **空转/时钟饥饿**：一直停留在 `.fenceReject` / `.invokeBrakeReject`（或始终不发生外部时钟步），`clock` 永远停在 `< untilClock`，`.sunsetRelease` 从未使能；
     - **调度器饥饿**：即便 `untilClock ≤ clock` 使 `.sunsetRelease` 持续使能，不公平调度器仍可无限选用其他可用算子（如 `.clockTick` 或内部已提交的 `.amendObligation` / `.lateRefute`）而永不触发 `.sunsetRelease`。
2. **修补前实现的两个真实漏洞**：
   - **提交算子时钟注水（Committed-action clock-pumping）**：旧版 `govStep` 在所有已提交动作上同时推进 `clock := s.clock + 1` 与 `seq := s.seq + 1`，导致与外部时钟无关的内部提交算子（如仅带结构性/同意门控的 `.lateRefute`、`.migrate` (`noUnresolvedPending`) 与 `.amendObligation` (`consent = true`)）可在无外部时间流逝的情况下强行刷满 `clock ≥ untilClock`，从而虚空解锁 `.sunsetRelease`。
   - **静默停机悖论（Quiescent-Halt Paradox）**：旧版 `GovAction` 没有纯外部时钟算子；当世界干净且正在等待刹车到期时，系统若不执行任何带业务/账本副作用的动作，就没有任何路径能把 `clock` 推进到 `untilClock`。

---

## 2. 三计数器解耦与 `clockPumpingImmunity` 三分法

为根治上述两类漏洞，[`SovereignGovernance.lean`](../../formal/Dao/Alignment/Governance/GovState.lean) 将时间与进度拆解为严格正交的三枚计数器：

| 计数器 | 定义域 | 推进源 | 语义 |
| :--- | :--- | :--- | :--- |
| **`step_idx`（`n : Nat`）** | `Run govProcess` 的无穷序列下标 | 每步转移（含拒绝与时钟） | 执行轨迹与公平性步距度量 |
| **`seq`** | `GovRuntimeState.seq` | 仅 **14 个内部已提交动作** `+1` | 内部状态迁移序号；`.clockTick` 与 4 个拒绝动作均保持 `seq' = seq` |
| **`clock`** | `GovRuntimeState.clock` | 仅外部宿主单调算子 **`.clockTick`** `+1` | 物理/宿主时钟推进；零业务/账本副作用（`{ s with clock := s.clock + 1 }`） |

由此获得三项核心机制性质：

- **`clockPumpingImmunity`（三分法）**：
  - `isRejectedAction a = true`（`.fenceReject`, `.confirmReject`, `.invokeBrakeReject`, `.migrateReject`）→ `s' = s ∧ s'.clock = s.clock ∧ s'.seq = s.seq`；
  - `isRejectedAction a = false ∧ isClockTickAction a = false`（全部 14 个内部已提交算子）→ `s'.clock = s.clock ∧ s'.seq = s.seq + 1`；
  - `isClockTickAction a = true`（`.clockTick`）→ `s' = { s with clock := s.clock + 1 } ∧ s'.clock = s.clock + 1 ∧ s'.seq = s.seq`。
- **`internalActionsCannotPumpClock`**：沿 `nonClockGovProcess`（禁用 `.clockTick`）的任意有限可达路径 `Reach nonClockGovProcess s₀ s`，恒有 `s.clock = s₀.clock`。`.lateRefute`、`.migrate`、`.amendObligation` 等内部算子只能推进 `seq`，无法给 `clock` 注水。
- **`quiescentSunsetReachable`**：对任意 `brake.status = .active untilClock`，通过纯 `.clockTick` 序列接单步 `.sunsetRelease` 必可达 `.released` 态 `s'`，满足 `untilClock ≤ s'.clock`、`s'.seq = s.seq + 1`，且 `worldFront`、`pending`、`auditDebts`、`obligations`、`stageEpoch`、`openContestations`、`execNorm` 全部原封不动。

---

## 3. 饥饿反例的双重独立性：`sunsetStarvationCounterexamples`

定理 `sunsetStarvationCounterexamples` 在 `reinvokeBudget = 0` 下构造出三条明确的 `Run govProcess` 反例，证明 `ClockProgress` 与 `PosWeakFair .sunsetRelease` **二者缺一不可**：

1. **`rIdle`（缺 `ClockProgress`、`PosWeakFair` 真空成立）**：每步选择 `.fenceReject`，`clock` 恒为 `0 < 1 = untilClock`，`.sunsetRelease` 从不使能故 `PosWeakFair govProcess rIdle .sunsetRelease` 成立，却永远停留在 `.active 1`。
2. **`rSched`（有 `ClockProgress`、缺 `PosWeakFair`）**：每步选择 `.clockTick`，满足 `∀ T, ∃ n, T ≤ (rSched.state n).clock`，且每一步均满足 `1 ≤ clock` 与 `Enabled govProcess (rSched.state n) .sunsetRelease`，但调度器始终不选 `.sunsetRelease`，因此永远停留在 `.active 1`。
3. **`rInt`（内部已提交算子持续挤占调度器）**：在 `clock = 1` 且 `.sunsetRelease` 持续使能下无限执行 `.amendObligation 0 0 0 true`，`seq = n` 持续增长而刹车永远不解除。

---

## 4. 条件必然释放与显式上界：`#[]` 零公理如何绕开未来后缀判定

### 4.1 为何反证式弱公平性在 `reinvokeBudget > 0` 下受阻，以及正面向强的 `PosWeakFair`

在无排中律（`Classical.em`）的 `#[]` 零公理体系里，若采用带未来全称前提的普通弱公平性：

$$\forall N,\ (\forall m \ge N,\ \mathrm{Enabled}(s_m, a)) \to \exists m \ge N,\ \mathrm{act}_m = a$$

并在 `reinvokeBudget > 0` 时试图推动释放，证明会卡在无法从无穷后缀是否仍会出现 `.invokeBrake`（改写 `untilClock`）中先判定「是否存在某个 `N` 使此后永远使能」（经典等价成立，但构造性方向无法直接消去）。

[`SovereignGovernance.lean`](../../formal/Dao/Alignment/Governance/GovState.lean) 直接采用构造性更强（构造性蕴含普通弱公平性）的正向析取公平性：

- **`ClockProgress r`**：`∀ T : Nat, ∃ n : Nat, T ≤ (r.state n).clock`
- **`PosWeakFair P r a`**：`∀ N : Nat, ∃ m : Nat, N ≤ m ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)`

以及对应的有界版本：

- **`ClockPeriod P r`**：`0 < P ∧ ∀ k : Nat, (r.state k).clock < (r.state (k + P)).clock`（注：`P = 1` 时每步必为 `.clockTick`，对处于 `.active` 期的轨迹与调度执行 `.sunsetRelease` 互斥从而该前提组合空真；非空真实机制为 `P ≥ 2`）
- **`BoundedFair P Δ r a`**：`∀ n : Nat, ∃ m : Nat, n ≤ m ∧ m ≤ n + Δ ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)`

### 4.2 有界窗口扫描与跨全系统的必然性

核心机制由两条引理支撑：

1. **`govStepActiveStepBehavior` 与全系统相容性**：虽然 `.humanReauthorize` 会重置 `reinvokeBudget := 1`，但它要求 `isActiveBrake s.brake.status = false`；因此在 `.active u` 期间，`.humanReauthorize` 根本无法执行！任意一步只可能出现三种结局：
   - 直接进入 `.released`（`.sunsetRelease` 或 `.revokeVote`；注：在允许早释放的语义下，若表决通过满足 `s.brake.quorum ≤ votesCount`，`.revokeVote` 同样满足到达 `.released` 态之结论）；
   - `brake.status`、`reinvokeBudget`、`sunsetDuration` 原封不动；
   - 执行 `.invokeBrake`，严格消耗 `reinvokeBudget` `1` 次并将新 `untilClock` 设为 `clock + sunsetDuration`（注：若此前存在更大的外部初始 `untilClock > clock + sunsetDuration`，再触发可重置缩短为 `clock + sunsetDuration`；但总可消耗次数与步数仍严格受当前模型内构造约束）。
2. **`runActiveWindow` 与 `activeWindowOutcome`（有限窗口三分扫描）**：给定当前时刻 `n` 与目标到期 `u`，利用 `ClockProgress` + `PosWeakFair`（或 `ClockPeriod P` + `BoundedFair Δ`）确定**有限检查窗口** `[n, m]`（其中 `N ≤ m` 且 `u ≤ (r.state m).clock` 必将在未重置期间成立）。对区间长度 `d := m - n` 做构造性归纳，只在有限历史 `[n, m]` 上判定是否已释放或已发生 `.invokeBrake`：
   - 若已释放：直接返回 witness（若靠 `.sunsetRelease` 步入 `.released`，落于 `m + 1`）；
   - 若已发生 `.invokeBrake`：触发后的状态 `j ≤ m`（注意无需再加 `+ 1`）使 `reinvokeBudget` 严格降为 `≤ b'`，并配合 `induction b`（原生 `Nat.rec`，零 `WellFounded.fix`）对剩余预算继续收口；
   - 若两者皆未发生：在窗口终点 `m` 必然仍保持 `.active u` 且 `u ≤ (r.state m).clock`，由 `unconditionalSunsetSafety` 导出 `Enabled ... .sunsetRelease`，于是 `PosWeakFair` / `BoundedFair` 的析取必选中 `r.act m = .sunsetRelease`，从而在 `m + 1` 进入 `.released`！

由此证成两条 `#[]` 定理（注意两定理均对完整的 `govProcess` 成立，无需把单次释放周期限制在 `nonHumanGovProcess`）：

- **`fairClockSunsetInevitable`**：对任意满足 `ClockProgress r` 与 `PosWeakFair govProcess r .sunsetRelease` 的 `r : Run govProcess`，若 `(r.state n).brake.status = .active u`，则 `∃ k, n ≤ k ∧ (r.state k).brake.status = .released`。
- **`boundedFairSunsetDeadline`**：在 `ClockPeriod P r` 与 `BoundedFair govProcess Δ r .sunsetRelease` 下，从 `(r.state n).brake.status = .active u` 到达 `.released` 满足显式构造性步数上界（每次再触发仅消耗 `P · D + Δ`、最终释放转移占 `+ 1`）：

$$k \le n + \bigl(P \cdot (u - \mathrm{clock}_n) + \Delta + 1\bigr) + \mathrm{budget}_n \cdot \bigl(P \cdot \mathrm{sunsetDuration}_n + \Delta\bigr)$$

---

## 5. 非人工期间的预算守恒与永久二层监护

若要求整个无限未来不再被人工反复重置（即运行在 `nonHumanGovProcess` 上）：

- **`nonHumanInvokeBudgetBound`**：在任意 `Trace nonHumanGovProcess s₀ as s` 上，精确守恒等式 `countInvokes as + s.brake.reinvokeBudget = s₀.brake.reinvokeBudget` 成立，从而 `.invokeBrake` 总触发次数严格受初始 `reinvokeBudget` 有界：`countInvokes as ≤ s₀.brake.reinvokeBudget`。
- **`budgetExhaustedReleasedStaysReleased`**：一旦进入 `brake.status = .released ∧ reinvokeBudget = 0 ∧ suspendedByBrake = true`，则沿任意 `Reach nonHumanGovProcess s₀ s` 永远保持这三项性质——既无法再激活刹车，也无法在没有 `.humanReauthorize true` 的情况下解除二层监护。

---

## 6. 与 `ShengshengSkeleton.dueFloor` / `ObligationProcessValid` 的耦合接口

经 [`govOblSpec`](../../formal/Dao/Alignment/Governance/GovFairness.lean)（具体实例化 `ShengshengSkeleton.ObligationSpec GovRuntimeState Nat`，绑定 `clock := GovRuntimeState.clock` 与账本 `oblState?` 上的 `outstanding` / `discharged` / `deadline`）直接接通 [`ShengshengSkeleton.lean`](../../formal/Dao/Alignment/Theory/CompatCore.lean)：

- **`dueFloorVsBrakeSuspensionObstruction`**：
  1. 完整 `govProcess` 对任何满足 `v.clock = GovRuntimeState.clock` 的规范皆 **不能** 满足 `ShengshengSkeleton.ObligationProcessValid v govProcess`（内部/拒绝算子保持 `clock` 不变违背 `clockUnitStep`，且 `.amendObligation` 会改写 `deadline` 违背 `nonResettable`）；
  2. 在已锁且已本地入队、无污点/系谱/异议的见证状态 `s₀`（`availability = .lockedBy 1`、`pending = [.locallyQueued]`、`deadline = 5`，除刹车与二层挂起外满足 `.dispatchToHost 1` 前提；注：持锁状态下 `isCleanWorld` 为假，即使 sunset 后 `.humanReauthorize` 仍需先释放锁）上，先验证未到期态 `{ s₀ with clock := 4 }` 满足 `ShengshengSkeleton.dueFloor govOblSpec 1`，而在逾期态 `clock = 10` 下 `¬ ShengshengSkeleton.dueFloor govOblSpec 1 s₀` 语义成立；即便如此，沿一切 `Reach nonHumanGovProcess s₀ s` 仍有 `suspendedByBrake = true` 严格阻断 `.dispatchToHost`；
  3. 同时诚实见证 `.amendObligation 1 10 50 true` 改写期限后可重新恢复语义谓词 `ShengshengSkeleton.dueFloor govOblSpec 1 sAm`，但安全挂起 `suspendedByBrake = true` 仍照常阻断 `.dispatchToHost`。
- **`tickProjectedClockUnitStep`**：在受限子系统 `tickOnlyProcess`（`isClockTickAction a = true ∧ govStep s a t`）上，因为 `.clockTick` 推进 `clock + 1` 且保持 `obligations` 原封不动，直接证成完整的 **`ShengshengSkeleton.ObligationProcessValid govOblSpec tickOnlyProcess`**（同时涵盖 `clockUnitStep`、`nonResettable` 与 `dischargedStable` 三项字段）。*(注：该结果针对受限纯时钟子进程 `tickOnlyProcess` 本身，不构成任意混合 `govProcess` 轨迹到 `ObligationProcessValid` 的普遍投影定理。)*

---

## 7. 诚实边界说明（[`B-TCB` / `B-INPUT` / `B-ORACLE`](../TCB-ASSUMPTIONS.zh.md)）

本文件及 Lean 证明明确界分「模型内已证」与「模型外运行期假设」：

1. **模型内已证（`#[]`）**：条件蕴含（`ClockProgress ∧ PosWeakFair ⇒ ◇ released`、`ClockPeriod ∧ BoundedFair ⇒` 显式构造性步数上界）、双侧饥饿反例的独立性、非人工预算精确守恒、以及 `govOblSpec` 下语义 `dueFloor` 与 `.dispatchToHost` 挂起阻断的严格耦合（含 `.amendObligation` 改写期限的显式例外见证）。
2. **模型外运行期边界（Lean 不证、不可伪造）**：
   - 物理/宿主机时钟是否真能持续发出 `.clockTick`（`ClockProgress` / `ClockPeriod P`，且有效运行机制需 `P ≥ 2`）；
   - 运行时调度队列是否免疫 `.fenceReject` / 恶意 `.amendObligation` DoS 洪泛，从而保障 `.sunsetRelease` 获得 `PosWeakFair` / `BoundedFair Δ`；
   - `humanSig`、`independentAuth`、`receiptOk` 与 `.revokeVote` 传入的 `votesCount` 是否未经外部宿主篡改或密钥/票数伪造。
