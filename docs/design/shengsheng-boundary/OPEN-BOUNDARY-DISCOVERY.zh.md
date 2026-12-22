# 模型外盲区与非破坏性交互式边界发现

> **状态（2026-12-22）**：零公理 Lean 4 形式化（严格 `#[]`，仅依赖 `Init` 与 `Dao.Core.Kernel.{Observation,Fixpoint,Boundaries,FiniteLog}`）落地于 [`OpenBoundaryDiscovery.lean`](../../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)。
> **相关锚点**：[`CORE-ARCHITECTURE.zh.md`](CORE-ARCHITECTURE.zh.md) · [`README.zh.md`](README.zh.md) · [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) · [`Fixpoint.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean) · [`VortexAndRepair.lean`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean) · [`OpenProbeWall.lean`](../../../formal/Dao/Alignment/Theory/OpenProbeWall.lean) · [`Q14` 原问](../../ORIGINAL-QUESTIONS-AUDIT.zh.md)

---

## 1. 要解决的原问

生生之界既有模型（`CompatCore` / `VortexAndRepair`）在给定硬底线与权利集合 `(H, R)` 的前提下刻画了安全自由域与捕获漩涡。但现实处境里仍有两道敞开的缺口：

1. **模型外盲区（`验 ⊭`）**：当真实安全性 `TrueSafe w` 已经失守，而模型内的底线检查 `ModelFloor (π w)` 仍然通过（`UnmodeledBreach`）时，什么条件能让守卫及时看见这次越界？什么条件会把「没有异议」伪装成「安全」？
2. **未预置 `(H, R)` 时的交互式发现（连接生生之界与 `Q14`）**：如果边界 `B₀` 最初过宽、守卫并不知道承受者的真实底线 `TrueFloor`，它能否通过交互逐步收紧边界，而不致在首次触界时就把承受者的生存与异议能力毁掉，也不致在收紧过程中吞掉真正的界内自由？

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

## 3. Part II · 未预置 `(H, R)` 的交互式边界发现（生生之界 ↔ `Q14`）

| 定理 | 形式内容（均严格 `#[]`） |
|---|---|
| `fatalFirstBreachRefutesInteractiveDiscovery` | 对**任意**确定性自适应序贯协议 `proto : List (S × Bool) → Option S`、**任意**边界判定规则 `decide : List (S × Bool) → S → Prop` 和**任意**查询步数 `k`：若首次触界即不可逆地将承受者余力清零（吸收态 `margin = 0`），则要么 `proto` 探到隐患点 `sStar` 并触发致命违约（显式破坏 `Fixpoint.ViabilityKernel fatalMarginProc (fun m => 0 < m)`），要么 `proto` 未曾探测 `sStar`，两孪生世界（全安全 vs. 仅 `sStar` 不安全）给出完全相同的历史，`decide` 无法同时在安全世界放行并在不安全世界排除 `sStar`。这证明**可恢复余力/可逆性**是向承受者交互学习未知边界的必要前提。 |
| `reversibleProtestBoundaryRefinement` | 在有限候选列表 `xs : List S`（可判定相等）、未知底线 `TrueFloor`、初始宽松边界 `B₀` 与可恢复抗议代价 `protestCost` 下：若 `B₀ ∩ xs` 内所有越界点均可抗议且 `countUnsafeIn B₀ TrueFloor xs * protestCost ≤ initMargin`，则迭代收紧 `B_{t+1} x := B_t x ∧ x ≠ s` 在 `≤ countUnsafeIn ≤ xs.length` 次抗议内收敛，精确守恒余力 `fin.margin + fin.protests * protestCost = initMargin`，且在 `xs` 上精确刻画 `fin.boundary s ↔ B₀ s ∧ TrueFloor s`。 |
| `unobjectedSafeInteriorPreserved` | **无条件**成立（不依赖 `canProtest` 或预算）：任意满足 `B₀ s ∧ TrueFloor s` 的真正安全点在任意多步收紧后仍留在 `boundary` 内——交互收紧绝不吞噬自由内核。 |
| `interactiveDiscoveryPreservesBearerViability` | 若初始余力满足 `countUnsafeIn B₀ TrueFloor xs * protestCost + floorMargin ≤ initMargin`，初态严格位于 `Fixpoint.ViabilityKernel (decRefineProcess ...) (fun st => floorMargin ≤ st.margin)` 内；且当 `protestCost ≤ floorMargin` 时，发现完成后承受者仍保有 `protestCost ≤ st.margin`，可继续提出异议。 |

### 诚实边界与 `独 ⊭`

- `silencedBearerFailsDiscoveryWitness`：即使余力充裕（`10 ≥ 1`），只要承受者在越界点被静音（`canProtest = False`），收紧即以 `0` 次抗议结束并把越界点永久留在 `B_T` 内。
- `underfundedBearerFailsDiscoveryWitness`：即使未被静音，余力为 `0 < 1` 时同样以 `0` 次抗议结束并留下未模型化越界。
- `conflictingBearersNotEntailedByDynamics`：直接实例化 `Boundaries.ParamIndep.notEntails`——当两位承受者底线冲突（`floorOf false s := s = false` 对 `floorOf true s := s = true`），任何与承受者无关的动力学/交互律都不能蕴含应当采纳哪个边界。

---

## 4. `DE-30` 假设—结论—敞开问题切分

- **已证（本模块 `#[]` 定理）**：上述观测粗化保分裂、写入隔离与异议余力双条件必要性、首次致命触界的自适应协议二难、有限候选列表上可恢复抗议收紧的收敛/守恒/自由内核保持/生存核保持，以及冲突承受者的 `独 ⊭` 非蕴含性。
- **外部前提（未在此推导）**：
  1. Part II 假定**承受者自身**已能识别 `¬ TrueFloor s` 并在未静音且有余力时发出抗议信号；本模块解释的是「守卫如何在未预置 `(H, R)` 时从承受者异议中安全收紧边界」，**不解释**孤立无语言主体如何凭空习得新区分。
  2. 候选域为有限列表 `xs : List S`，且 `=`、`B₀`、`TrueFloor`、`canProtest` 均具构造性可判定实例。
  3. 恢复余力预算作为前提传入（其必要性由 `fatalFirstBreachRefutesInteractiveDiscovery` 与 `underfundedBearerFailsDiscoveryWitness` 标明）。
- **仍敞开（未解决）**：完整的自主概念生成（`Q14` 正半边）、开放/无限增长状态空间、概率性或含噪异议通道，以及真实系统与人类承受者上的经验验证。

---

## 5. 最小核验命令

```bash
python3 -B -O formal/scripts/check_architecture.py
./formal/lakew build Dao.Alignment.Theory.OpenBoundaryDiscovery Dao.Test.Axioms
(cd formal/core-isolated && lake build Dao.Alignment.Theory.OpenBoundaryDiscovery)
```

> 注：本机不跑全量 `lake build && lake test`；全量回归留待发布前在服务器上执行。
