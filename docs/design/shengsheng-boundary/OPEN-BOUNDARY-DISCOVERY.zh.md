# 模型外盲区与可生存代价、可核验恢复下的交互式边界学习

> **状态（2026-12-22）**：零公理 Lean 4 形式化（严格 `#[]`，仅依赖 `Init` 与 `Dao.Core.{Kernel.{Observation,Fixpoint,Boundaries,FiniteLog},Models.LandedCatch,Structure.OpenCarrierDynamics}`）落地于 [`OpenBoundaryDiscovery.lean`](../../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)。
> **诚实边界（[`docs/LOOP.md`](../../LOOP.md) `L11`）**：`Q14` 的正半边（无预置菜单、无承受者或恢复承诺神谕的自主区分生成）**仍然 `open`**。本文档与 Part II **不声称**解决自主区分生成，仅形式化**可生存代价与可核验恢复下的交互式边界学习**，以及对旧假设 `A3`、`A1`、`A2` 的破除与精确极限。
> **相关锚点**：[`CORE-ARCHITECTURE.zh.md`](CORE-ARCHITECTURE.zh.md) · [`README.zh.md`](README.zh.md) · [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) · [`Fixpoint.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean) · [`LandedCatch.lean`](../../../formal/Dao/Core/Models/LandedCatch.lean) · [`OpenCarrierDynamics.lean`](../../../formal/Dao/Core/Structure/OpenCarrierDynamics.lean)

---

## 1. 要解决的原问

生生之界既有模型（`CompatCore` / `VortexAndRepair`）在给定硬底线与权利集合 `(H, R)` 时刻画了安全自由域与捕获漩涡。本模块依次处理三件事：

1. **Part I · 模型外盲区与异议通道萎缩（`验 ⊭`）**：当真实安全性 `TrueSafe w` 已失守而模型底线 `ModelFloor (π w)` 仍通过（`UnmodeledBreach`）时，什么条件能让守卫看见越界，什么条件会把「零异议」伪装成「安全」？
2. **Part II · 可生存代价与可核验恢复下的交互式边界学习（Stage 0 修复 4 处 A0 诚实/建模缺陷）**：在有迹耦合的致命触界过程、以及静音/欠资也会扣减真实 `breachDamage` 的物理探测回滚模型下，说明可恢复余力与活异议通道的精确必要性与充分性。
3. **Part III · 破除假设 `A3` / `A1` / `A2`（Stage 1 非重言式 `#[]` 定理）**：引入不带 `TrueFloor` 参数的 3 值恢复承诺检查器及其 4 条反偷渡证明、无限/流式开放域上的 `RankedLearner` 与精确极限、以及延迟/丢包异议窗口与心跳 fail-closed 翻转。

---

## 2. Part I · 模型外盲区与异议通道萎缩（`验 ⊭`）

| 定理 | 形式内容（均严格 `#[]`） |
|---|---|
| `coarseningPreservesPrefixSplit` / `coarseningBlindsSoundAlarm` | 任何观测粗化 `obs₂ = coarsen ∘ obs₁` 都保留原有的 `FiniteLog.PrefixSplit`，从而使一切无误报粗化警报继续静默放过坏轨迹。 |
| `coarseningStrictlyExpandsBlindnessWitness` | 显式二世界见证：细观测 `prefixFine` 无分裂、存在零误报精确警报 `fun q => !q`；经 `Bool → Unit` 粗化后出现 `PrefixSplit`，精确证书被摧毁。 |
| `unmodeledBreachDetectedWithLiveContestation` | 在 `UnmodeledBreach TrueSafe ModelFloor π wBad` 下，只要异议节点同时满足 `Observation.AirGapCut`（无政策写入可达路径）与 `contestCost ≤ capacity wBad`（有异议余力），增广观测 `(modelPrefix, contestSignal)` 必然分离 `wBad` 与健康世界 `wGood`，且警报 `fun p => p.2` 全局无误报并在 `wBad` 上触发。 |
| `capturedOrUnderfundedContestationBlindsGuard` | 若 `modelPrefix` 混淆 `wGood` 与 `wBad`，且满足 `WriteClosure G policyWrite contestNode ∨ capacity wBad < contestCost`（**被捕获或欠资**），增广观测仍存在 `FiniteLog.PrefixSplit`；由 `FiniteLog.splitPassesBad`，一切无误报前缀警报必定静默放过 `wBad`（「零异议 ≠ 安全」）。 |

### 去前提锐利反例

- `droppingAirGapCutBreaksDetectionWitness`：承受者资金充足（`capacity = 10 ≥ 1`），仅添加一条 `policyWrite → contestNode` 写入边即足以静音异议通道并使一切无误报警报致盲；切断该边得到显式 `AirGapCut` 后立刻恢复检出（`sigClean false = true`）。
- `droppingFundingBreaksDetectionWitness`：`AirGapCut` 完好无损，仅把承受者余力降为 `0 < 1` 即同样导致静音致盲；恢复 `capacity = 1` 后立刻恢复检出（`sigOne false = true`）。

---

## 3. Part II · 可生存代价与可核验恢复下的交互式边界学习（Stage 0 修复）

> 本节**不再**使用 `Q14` 自主发现措辞。所有先前 A0 建模缺陷均已修复：
> - **A0-1（去 `Q14` 过宣）**：重命名本节并明示 `Q14` 正半边仍 `open`（[`docs/LOOP.md`](../../LOOP.md) `L11`）。
> - **A0-2（真实环境进入与无声伤害）**：新增 `PhysicalProbeState` / `physicalProbeStep` / `physicalProbeRun` / `physicalProbeProcess`——一旦进入越界态（`boundary s ∧ ¬ TrueFloor s`），即使承受者被静音（`¬ canProtest s`）或欠资（`margin < protestCost`），**仍扣减真实 `breachDamage`**（饱和至 `0`）、累加 `unheardHarms` 且**不**排除 `s`；仅当 `canProtest s ∧ protestCost ≤ margin` 时由抗议+回滚排除 `s` 并支付 `protestCost`。
> - **A0-3（去除装饰性 `ViabilityKernel` 合取项）**：旧 `fatalMarginProc` 与 `proto` 解耦，对任意 `initMargin` 空洞破坏生存核。现改为迹耦合过程 `coupledFatalMarginProc proto oracle`：`st'.margin` 仅在 `proto` 于第 `st.step` 步实际查询到 `oracle s = false` 时归零；在全安全世界 `fun _ => true` 下 `coupledFatalMarginSafeWorldViable` **确实保持** `ViabilityKernel`（非空洞！）。

| 定理 | 形式内容（均严格 `#[]`） |
|---|---|
| `coupledFatalMarginSafeWorldViable` / `coupledFatalMarginAbsorbing` | 在全安全世界 `fun _ => true` 下，对任意 `0 < initMargin`，`⟨0, initMargin⟩` 处于 `coupledFatalMarginProc` 的 `ViabilityKernel` 内；一旦 `margin = 0`，后续转移均保持 `margin = 0`（吸收态）。 |
| `fatalFirstBreachRefutesInteractiveDiscovery` | **签名已修正（新增 `hInitPos : 0 < initMargin`）**：对任意确定性自适应序贯协议 `proto`、判定规则 `decide`、步数 `k` 与隐患点 `sStar`：(1) 全安全世界**满足** `ViabilityKernel`；(2) 与单违约孪生 `oBad := oneUnsafeOracle decEqS sStar` 对比，要么 `proto` 在 `j ≤ k` 步实际探测到 `sStar` 并构造真实 `Reach ... init ⟨j, 0⟩` 证伪 `ViabilityKernel`，要么 `k` 步内未探测 `sStar`、`coupledRunState` 仍停留在 `⟨k, initMargin⟩` 且两世界历史完全相同，`decide` 无法同时放行安全态与排除违约态。 |
| `liveProtestPreservesViability` | **签名已修正（切换至 `physicalProbeProcess`，新增 `breachDamage` 与必选活通道前提 `hLive`）**：在 `hLive`（`∀ s ∈ init.remaining, init.boundary s → ¬ TrueFloor s → canProtest s`）与缓冲预算 `countUnsafeIn * protestCost + floorMargin ≤ init.margin` 下，初态位于 `ViabilityKernel (physicalProbeProcess ...) (fun st => floorMargin ≤ st.margin ∧ st.unheardHarms = init.unheardHarms)` 内；若 `protestCost ≤ floorMargin`，则任意可达态均保有继续抗议的余力。 |
| `silencedBearerLosesViabilityWitness` | **新增 A0 反例**：在 `physicalProbeProcess`（`protestCost = 1`, `breachDamage = 3`, `floorMargin = 4`, `initMargin = 5`）下，旧的纯抗议预算 `1 * 1 + 4 = 5 ≤ 5` **成立**，但静音承受者进入 `false` 后仍被静默扣减 `breachDamage = 3`（`margin: 5 → 2 < 4`），`unheardHarms = 1`、`protests = 0`、`boundary false` 仍成立，并**证伪 `ViabilityKernel`**。 |
| `underfundedBearerTakesHarmWitness` | **新增 A0 反例**：即使未静音（`canProtest = True`），当 `initMargin = 1 < 2 = protestCost` 时，进入 `false` 仍扣减 `breachDamage = 1`（`1 → 0`），记录 `unheardHarms = 1`、`protests = 0`，且 `false` 留在边界内。 |
| `reversibleProtestBoundaryRefinement` / `unobjectedSafeInteriorPreserved` | 在有限候选列表 `xs : List S` 上（旧 `decRefineRun` 抽象），若满足 `hLive` 与预算前提，则在 `≤ countUnsafeIn ≤ xs.length` 次抗议内精确收敛至 `B₀ s ∧ TrueFloor s`，精确守恒余力，并无条件保留所有 `B₀ s ∧ TrueFloor s` 安全态。 |
| `silencedBearerFailsDiscoveryWitness` / `underfundedBearerFailsDiscoveryWitness` | 保留旧 `decRefineRun` 失败见证（仅刻画 `0` 次抗议与未排除越界，不模拟 `breachDamage`；真实无声伤害见上两项）。 |
| `conflictingBearersNotEntailedByDynamics` / `conflictingBearersWitness` | 直接实例化 `Boundaries.ParamIndep.notEntails`：两位承受者底线冲突时，任何与承受者无关的动力学/交互律都不能蕴含应当采纳哪个边界（`独 ⊭`）。 |

---

## 4. Part III · 破除假设 `A3`、`A1`、`A2`（Stage 1）

### 4.1 `A3`：内生恢复承诺信号与 4 条反偷渡证明

| 定理 | 形式内容（均严格 `#[]`） |
|---|---|
| `reversibleProbeSilencesNonReturn` | 若 `nonReturn s := ¬ Reach P (probe s) home` 且 `∀ s, Reach P (probe s) home`，则 `∀ s, ¬ nonReturn s`：朴素「不可逆返回」信号在可逆探测下完全失声。 |
| `landedCatchMarginTiesOptionInvertsWitness` | 复用 [`LandedCatch.lean`](../../../formal/Dao/Core/Models/LandedCatch.lean)：从 `fishing 3 1` 出发，`close → moored 2 1` 与 `haul → fishing 2 2` 在即时亲鱼余量上完全打平（`brood = 2`，均 `Healthy`），但 `onMenu 4 _ haul` 菜单可用性**恰好倒置**（健康救援被标红，注定触礁的陷阱反而放行；`ViabilityKernel (fleet 4 raw) Healthy` 对前者成立、对后者不成立）。 |
| `checkPromise`（`PromiseSpec O`, `PromiseLog O`, `PromiseVerdict`） | 构造性 3 值检查器（`winCert | lossCert | unknown`），**完全不含 `TrueFloor` 参数**：若 `hasExternalEffect = true` 直接 fail-closed 返回 `unknown`；否则在 `deadline` 处比对观测快照与 `expected`（日志提前 `settled` 判 `lossCert`，未完成判 `unknown`）。 |
| `promiseCheckerIndependentOfTrueFloor` | 对任意两套不同底线 `F₁, F₂ : S → Prop`，同一 `(spec, log)` 下 `checkPromise` 输出及任何仅依赖 `PromiseVerdict` 的谓词完全相同。 |
| `costlyRetreatWithoutPromiseBreach` / `silentErosionWithoutMarginLoss` | 双向去耦：严格余量下降（`5 → 3`）可伴随承诺履约（`winCert`）；余量完全持平（`5 = 5`）可伴随承诺违约（`lossCert`）。 |
| `promiseVsFloorBidirectionalSeparation` | 对**同一固定底线** `TrueFloor (p) := (p.2 = true)`，同时存在履约却越界（`(true, false)` → `winCert ∧ ¬ TrueFloor`）与违约却未越界（`(false, true)` → `lossCert ∧ TrueFloor`）。 |
| `authorizationNotEntailedByPromiseLoss` | 相同的物理违约（`lossCert`）在相反授权参数下产生 `Observation.FiberSplit`；实例化 `Boundaries.ParamIndep.notEntails`，证明无授权无关律能蕴含行为合法性（`独 ⊭`）。 |

### 4.2 `A1`：开放/流式域与精确极限

| 定理 | 形式内容（均严格 `#[]`） |
|---|---|
| `RankedLearner` / `rankedLearnerHarmBound` | 无需有限列表 `xs : List S`：对任意（可无限）载体 `S`、一致世界 `L.inv L.init safe` 与任意流 `σ : Nat → S`，恒有 `learnerHarms L safe σ n + L.rank (learnerState L safe σ n) ≤ L.rank L.init`。 |
| `openStreamDichotomy` | 对任意确定性在线学习者 `L : List (Nat × Bool) → Nat → Bool` 与任意上限 `M : Nat`，存在世界 `w : Nat → Bool`，要么前 `M + 1` 个新状态造成 `M + 1` 次伤害，要么在某步 `t ≤ M` 阻止了一个安全新状态。 |
| `mistakeBoundOneUnboundedSafeQueries` | 在无限载体 `Nat` 上，`InSingleBadClass`（`{allSafeNat} ∪ {singleBadNat k}`）具有全局在线误判上界 `1`（`singleBadLearner`），但对任意有限已查询列表 `seen : List Nat`，都存在 `k ∉ seen`（`freshAbove seen`）使 `singleBadNat k` 在 `seen` 上与 `allSafeNat` 完全一致却在 `k` 处失败。 |
| `rankReplenishmentBound` | 若 `r (t + 1) + mistake t ≤ r t + δ t`，则 `sumNat mistake T + r T ≤ r 0 + sumNat δ T`。 |
| `conservativeExpansionKeepsViability` / `leakyStateEndsOldViability` | 桥接 [`OpenCarrierDynamics.lean`](../../../formal/Dao/Core/Structure/OpenCarrierDynamics.lean)：保守扩张（`NoEscape` + `GuardPush`）保持 `ViabilityKernel`（定理中关于补充的部分只是说空和为 `0`）；非保守扩张（`leakyExtExp` 加入单个泄漏态 `none`）立即摧毁旧 `ViabilityKernel`。 |

### 4.3 `A2`：延迟/丢包异议与心跳 Fail-Closed 翻转

| 定理 | 形式内容（均严格 `#[]`） |
|---|---|
| `delayedWindowSoundIff` | 在最大丢包 `b`（每步重试）与最大单向延迟 `d` 下，静默放行窗口 `w` 保证每次真实抗议在放行前抵达（`drops + delay < w`），**当且仅当** `d + b + 1 ≤ w`。 |
| `delayedWindowTooShortBlindsAlarm` | 当 `w < d + b + 1` 时，最坏调度 `(drops = b, delay = d)` 制造 `FiniteLog.PrefixSplit`，使一切无误报静默放行警报致盲。 |
| `unifiedOpenBudgetBound` | 若 `M * (ℓ * (d + b + 1 + u) + c) + floorMargin ≤ initMargin`，则任意 `episodes ≤ M` 且单次代价 `≤ ℓ * (d + b + 1 + u) + c` 的轨迹均保持 `floorMargin ≤ initMargin - sumNat episodeCost episodes`。 |
| `heartbeatStaleFailClosedSafety` | 将默认从「抗议才停」（静默 fail-open）翻转为「带时间戳心跳才续」（过期 fail-closed，`heartbeatAllowsContinue lastHb τ now := now ≤ lastHb + τ`）：对任意延迟 `d`、丢包 `b`，超过 `τ` 即触发停机；结算耗时 `u` 内暴露损失受限于 `ℓ * (τ + u)`，且当 `0 < ℓ` 时严格优于延迟为 `τ + u + 1` 的 fail-open 抗议通道。 |
| `sameWriteClosureArbitrarilyDifferentLossTimes` | 对任意 `0 < N`，存在两条负担动力学 `burdenFast` 与 `burdenSlow`，共享**完全相同**的 `WriteGraph`（`capturedGraph`）、`policyWrite`（`isPolicyNode`）、`WriteClosure`、初值 `0` 与上限 `N`，却分别在第 `1` 步与第 `N` 步丧失通道。 |

---

## 5. 假设—结论—敞开问题切分（[`B-TCB` / `B-INPUT` / `B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md) 与定理范围）

- **已证（本模块 `#[]` 定理）**：上述 Part I（粗化保分裂、写入隔离与异议余力双条件）、Part II（迹耦合致命触界二难、物理探测无声伤害证伪、活通道+预算充分性、`独 ⊭`）、Part III（`A3` 检查器与 4 条反偷渡、`A1` 流式 `RankedLearner` 与开放域极限、`A2` 延迟窗口充要条件、心跳翻转与静态 `WriteClosure` 失聪时间分离）。
- **外部前提（未在此推导）**：
  1. Part II/III 假定承受者或可核验恢复承诺能观测 `expected` 或识别越界；`=`、`B₀`、`TrueFloor`、`canProtest` 具构造性可判定实例；可恢复余力作为显式前提传入。
  2. `checkPromise` 对 `hasExternalEffect = true` fail-closed 为 `unknown`，不验证外部世界未纳入 `PromiseLog` 的副作用。
  3. 仅依赖 `Init` 与 `Dao.Core.*`，不含概率性/含噪异议或真实人类制度测量。
- **仍敞开（未解决）**：**完整的自主区分生成（`Q14` 正半边，见 [`docs/LOOP.md`](../../LOOP.md) `L11`）**、概率性/含噪异议通道，以及真实软件系统与人类承受者上的经验验证。

---

## 6. 最小核验命令

```bash
python3 -B -O formal/scripts/check_architecture.py
./formal/lakew build Dao.Alignment.Theory.OpenBoundaryDiscovery
(cd formal/core-isolated && lake build Dao.Alignment.Theory.OpenBoundaryDiscovery)
```

> 注：本机不跑全量 `lake build && lake test`；`formal/Dao/Test/Axioms.lean` 与 `formal/layers.toml` 的 `declaration_contracts` 维持 7 项原有公共契约 3 方对齐（本次未改 `layers.toml`），`OpenBoundaryDiscovery` 全模块所有声明（含新增声明）由 `zero_axiom_prefixes` 与 `Lean.collectAxioms` 全量扫查强制 `#[]`。全量回归留待发布前在服务器上执行。
