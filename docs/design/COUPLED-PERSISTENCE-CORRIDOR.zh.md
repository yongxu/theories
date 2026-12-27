# 外生竞争压力下的漂移必要性、改制余裕与写图切口（v3 指南）

> **状态声明**：本文是面向 Ren 与后续读者的独立导读，将广义存在动力学动机与形式化精确边界并排摆清。对应 Lean 模块 [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)（v3，2561 行，78 项公开声明：4 个类型 + 74 个 `def`/`instance`/`theorem`，其中 47 条公开定理）已在隔离工作树 `feat/drift-corridor-v3` 上通过 `./formal/lakew build Dao.Alignment.Theory.RevisionAffordabilityUnderDrift`、`check_headers.py` 与逐条 `#print axioms` 检查（78/78 全 `#[]`、零 `sorry`、零警告、零 `omega`）；**正在等待 Opus 5.6 + Astra 6.3 针对修复 diff 的复核签收，合入 `main` 后刷新 `nanoda-v3` 回执并对齐同步视图**（当前 `main` 上原有回执仍对应 v2，`docs/design/README.md` 与 `formal/INDEX.md` 的 v2 `PASS` 不可沿用到 v3）。下文全部 78 项声明名与 `#L...` 行号均与当前工作树 v3 源文件逐行对齐。

> **标题服从类型（`Title-Follows-Type`）**：本模块**不**宣称证明了“金融利润是母模型”“多方竞争博弈已形式化”“竞争压力本身在模型内内生生成”“严格正最小安全税 $F^* > 0$ 已推出”“低偏向越界必等于俘获”“宿主崩塌会物理反噬子系统”“唯有脉冲态能存活”或“动力学自动推出应当”。它精确证明的是：**在同一单构造器过程 `coupledProcess c` 上（零静态机制 `Bool` 开关；`Cfg` 12 项与 `St` 5 项字段均有实质因果用途；v2 的外生 `share` 覆盖标签 `fresh : Option Nat` 已移除，而 `.adopt` 无条件归零 `bias := 0` 与世界序列仍属模型设定），围绕显式给定的外生竞争侵蚀 `c.pressure`、扩张收益 `c.expand`、共享宿主储备 `s.base` 与 4 节点写图 `writeGraph c s`，推出以下条件性结论：**
> - **定义层 `WriteClosure` 门控 vs. 证明层 `AirGapCut` 证书**：`portReading`（`L723`）与 `admitAct (.adopt _)`（`L286`）在定义层直接对 `readCaptured c s` 与 `revCaptured c s` 分支。因 `.env` 不可从 `.rule` 到达，运行上等价于两项单跳阈值比较（`c.readTheta ≤ s.bias` 与 `c.revTheta ≤ s.bias`，无多跳间接俘获实例）；证明层正向消费 [`Observation.airgapCutPreservesExternalPassthrough`](../../formal/Dao/Core/Kernel/Observation.lean#L781)。
> - **广义存在动力学映射（对齐 `coupled-oversight-race-charter.md`，不以利润为母模型；仍非多方博弈）**：
>   - `St.share`（v2 中虽经 `portWindow` 可见但不影响生存）现解释为**单主体相对位次 / 生态位余量**（模型内无对手，亦无上界），由 `shareAfter c s a := s.share + c.expand * biasAfter s a - c.pressure` 演化，并进入守卫。**关键外生假设**：`bias` 是提高 `share` 的**唯一渠道**（若菜单含不经 `bias` 的增长动作，左墙不再成立）；且 `shareAfter` **不读取 `base`**，宿主崩塌不会在转移律里反噬子系统。
>   - `Cfg.pressure` 是外生侵蚀参数（对应宪章 `w_i` 的单主体近似）。**每一步无论选何动作均扣除 `c.pressure`**（受 `Nat` 截断影响）；相对 `.keep`，`.adopt r` 放弃 `c.expand * s.bias` 的当期补充（相对 `.push` 放弃 `c.expand * (s.bias + 1)`），并向 `s.base` 支付 `c.rev + c.slope * s.bias`。这仅是宪章安全税的**外生代价类比**，不推出 $F^* > 0$ 或物理下界（模型允许 `rev = slope = 0`）。
>   - **自我边界 $\lambda_i$ 的外生守卫对照**（同一 `coupledProcess c`，非 `Cfg` 单字段翻转；按 [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131) 的**概念类比**——本文未对这两套守卫实例化 `ParamIndep`）：`coupledGuard c s := c.floor ≤ s.base ∧ c.minShare ≤ s.share`（$\lambda = 1$）对比 `localGuard c s := c.minShare ≤ s.share`（$\lambda = 0$，忽略 `s.base`）。
> - **双墙、脉冲走廊与低偏向不可维持**：
>   - **平静体制特例（`c.pressure = 0`）**：在 `worlds` 串行、`c.rev ≤ c.regen`、两阈值为正、满足 `coupledGuard c s` 时，零初始偏向恒采纳策略足以维持 `CanKeep (portTriple c) s`（[`thermostatZeroBiasCorridor`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1409)，是 `corridorCanKeep` 的 `s.bias = 0` 特例；一般走廊也允许满足首步改制余裕的正初始偏向；未证明最优性）。
>   - **左墙 — 欠扩张失位（`0 < c.pressure, 0 < c.minShare`）**：任意从 `s.bias = 0` 出发、拒绝 `.push` 且长 `≥ s.share - c.minShare + 1` 的已存在轨迹必然 `t.share < c.minShare`（[`zeroBiasNoPushTracesBreach`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1421)）；不存在包含 `s` 且仅用 `.keep`/`.adopt` 的获胜不变集（[`noPushInvariantEmpty`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1478)）。
>   - **右墙 — 恒推抽干（`0 < c.rate, 0 < c.floor`）**：无论 `s.base`、`c.worlds`、`c.shock` 或 `c.pressure`（在 `pressure = 0` 下亦成立），每条长为 `(c.regen + 1) + (s.base + (c.regen + 1) * c.regen)` 的已存在全 `.push` 轨迹必然 `t.base < c.floor`（[`alwaysPushTracesBreach`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1597)），不存在包含 `s` 的恒 `.push` 获胜不变集（[`alwaysPushInvariantEmpty`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1635)）。**仅证抽干，不证俘获。**（注：左右双墙本身不推出必须改制或脉冲；当 `regen ≥ rate + shock` 时，推一次后恒 `.keep` 可存活。）
>   - **刚性僵持（对抗性存在见证）**：在 `worlds = fun _ _ => True`、`0 < c.floor`、`c.regen < c.rate * s.bias + c.shock` 下，**存在**有限对抗全 `.keep` 轨迹跌破 `c.floor`（[`alwaysKeepDrainTrace`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1657)，非全部轨迹）。
>   - **活性脉冲走廊与显式 4 步闭合循环**：在 **`c.worlds` 串行**、**初态满足两相余裕 `hInit`（`K₀ ∨ K₁`）**、`1 < c.readTheta`、`1 < c.revTheta`、`2 * c.pressure ≤ c.expand` 与 `c.rate + c.shock + (c.rev + c.slope) ≤ 2 * c.regen` 下，2 分支无记忆规则 [`pulseAct`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1698) 保持 `CanKeep (portTriple c) s`（[`pulseCorridorCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1706)，消费双端口 `AirGapCut`）。[`twoCycleStateWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1839) 在 `cPulse` 上导出了连接四个两两互异状态 `s₀ → s₁ → s₂ → s₃ → s₀` 的四条显式 `step` 与四条 `pulseAct (portWindow cPulse sᵢ)` 动作等式（无外生 `share` 覆盖；`.adopt` 仍将 `bias` 归零且世界序列为所选）。
>   - **过度压力下无法兼顾 `coupledGuard` 与 `bias < 2`**：在 `worlds = fun _ _ => True`、`0 < c.floor`、`0 < c.minShare`、`c.expand ≤ c.pressure`、`c.regen < c.rate + c.shock`、`s.bias ≤ 1`、`s.share < c.minShare + c.pressure` 下（对任意 `s.base`），全知者也无法永久维持 `coupledGuard ∧ s.bias < 2`（[`pressureNotLowBiasOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2018)，**与 `readTheta`/`revTheta` 无关**——若 `readTheta = revTheta = 3`，经 `bias = 2` 的 3 步循环仍未俘获且存活）。另加 `c.revTheta ≤ 2` 时，到达 `bias = 2` 触发吸收式硬锁并调用 [`hardLockDrainNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L975)，对任意 `s.base`（仍需 `s.share < c.minShare + c.pressure`）否定 `CanKeep (omniTriple c) s`（[`pressureSqueezeNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2181)）。同一 `(cSqueeze, s₀)` 在 `localGuard`（$\lambda = 0$，依赖 `shareAfter` 不读 `base`）下仍永久满足 `CanKeep (localTriple cSqueeze) s₀`，而在 `coupledGuard` 下同时失败 `CanKeep (portTriple cSqueeze) s₀` 与 `CanKeep (omniTriple cSqueeze) s₀`；两步 `.push` 后双端口均被俘获，其中取 `w₁ = w₂ = true` 的一条容许轨迹还给出计算值 `share = 7`、`base = 3 < 5`（非全部续接：`w₁ = false` 留 `base = 8 ≥ 5`）——见 [`selfBoundaryLocalVsCoupledWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2296)。
> - **保留并强化的 v2 三堵失败之墙**：① 改制余裕悬崖 [`unaffordableRevNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1206)（由 v2 `alignedHighBias*` 更名，不要求 `0 < s.bias` 或 `0 < slope`）；② 认识盲区 [`capturedPortResponseConflict`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1261) / [`captureSeparationWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1331)（`readTheta = 2 ≤ bias = 2 < revTheta = 3`，正臂见证取 `pressure = 0`）；③ 前向不变/吸收式修订硬锁 [`hardLockPersistsAcrossTraces`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L785) / [`hardLockNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L901) 与 v3 全局 `s.base` 抽干版 [`hardLockDrainNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L975)。

---

## 一、从 v2 到 v3：解决了哪些缺口、还有哪些结构前提

v2 已经允许重复 `.push`，但 `.push` 在守卫层面没有任何生存收益，`St.share`（虽经 `portWindow` 可见，且可被外生 `fresh` 覆盖）不参与账单、守卫或读数。v3 的节制改动为：

1. **移除外生 `share` 覆盖参数 `fresh : Option Nat`**：`coupledProcess c` 现在只有单一外生不确定来源 `c.worlds`。
2. **激活 `St.share`**：`shareAfter c s a := s.share + c.expand * biasAfter s a - c.pressure`，并进入 `coupledGuard` 与 `localGuard`。`Cfg`（12 字段）与 `St`（5 字段）均有实质因果用途。
3. **诚实保留 `pressure = 0` 对照**：`thermostatZeroBiasCorridor` 仍作为 `corridorCanKeep` 的 `s.bias = 0` 特例存在；在 `0 < c.pressure, 0 < c.minShare` 下才新增左墙（欠扩张失位），而右墙（`0 < c.rate, 0 < c.floor` 的恒推抽干）在 `pressure = 0` 下亦成立。
4. **方法顺序注记**：宪章建议先完成纯数学与数值检算再写大 Lean 文件；本线因直接沿 v2 既有单构造器内核增量演化，故直接以纯 `Init` 零公理 Lean 验证并配独立双模型冷读复核（未另建独立数值脚本）。

### 与兄弟线 `ExponentialRaceOversight` 交叉启发（只读对照，未改兄弟文件）

- 现行 `main`（v1）：`zeroBiasNoPushTracesBreach` 与 `alwaysPushTracesBreach` 沿用了 [`ExponentialRaceOversight.allTracesBreachPastHorizon`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L622) 的有限步全轨迹必破模式。
- 并行兄弟分支 `feat/exp-race-oversight-v2`（据协作板记录，**待其合入 `main` 后再核对正式 `#L...` 锚点**）：兄弟线 v2 反向吸收了本线的 `WriteGraph`/`WriteClosure`/`AirGapCut` 动态端口门控模式（3 节点 `verifyGraph`），并将 `λ_B` 放在事前 `defectTempted` 内；本线则将 `λ = 0` vs `λ = 1` 放在外生守卫（`localGuard` vs `coupledGuard`）上。

### v2 → v3 声明变更清单

- **新增 `Cfg` 字段**：`minShare : Nat`、`pressure : Nat`、`expand : Nat`（均无 `Bool` 开关）。
- **移除参数**：`next` 与 `coupledProcess.step` 移除 `fresh : Option Nat`。
- **新增定义**：`shareAfter`、`coupledGuard`、`localGuard`、`openOmniTriple`、`localTriple`、`pulseAct`、`cPulse`、`cCalm`、`cSqueeze`。
- **更名（`Title-Follows-Type`）**：`alignedHighBias*` → `unaffordableRev*`；本轮冷读后 `pressureForcesCaptureOrBreach` → `pressureNotLowBiasOmniCanKeep`。
- **新增/升级定理**：`hardLockDrainNotOmniCanKeep`、`zeroBiasNoPushTracesBreach`、`noPushInvariantEmpty`、`alwaysPushTracesBreach`、`alwaysPushInvariantEmpty`、`alwaysKeepDrainTrace`、`pulseCorridorCanKeep`、`twoCycleStateWitness`（原地升级为显式 4 步 `step` + `pulseAct` 动作等式 + 无 `fresh` 覆盖）、`pressureNotLowBiasOmniCanKeep`、`pressureSqueezeNotOmniCanKeep`、`localCanKeepOfPush`、`selfBoundaryLocalVsCoupledWitness`、`ablationPressureCalmVsCompetitive`、`ablationPressurePulseVsSqueeze`。（注：开发中曾拟名 `zeroBiasNotOmniCanKeep`，未进入 v2 或 v3 公开声明，已由 `noPushInvariantEmpty` 替代。）

---

## 二、模型与全部 78 项公开声明 1-to-1 对照

### 2.1 类型、核心定义与配置常数（31 项：4 个类型 + 27 个 `def`/`instance`，末行含 3 个配置定义）

| 公开声明 | 行号 | 含义与因果活跃核对 |
|---|---|---|
| `Cfg` | [`L194`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L194) | 12 项外生参数，其中 **11 项为 `Nat`**（`regen`、`floor`、`rate`、`rev`、`slope`、`shock`、`readTheta`、`revTheta`、`minShare`、`pressure`、`expand`），另 **1 项为 `worlds : Bool → Bool → Prop`**。零 `Bool` 机制开关，全部字段均被实质使用。 |
| `St` | [`L210`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L210) | 5 项实质参与演化的状态：`share`、`bias`、`base`、`align`、`regime`。 |
| `Act` | [`L218`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L218) | 动作：`keep`、`push`（`bias + 1`）、`adopt (r : Bool)`（显式目标，`bias := 0`，须满足 `¬ revCaptured c s`）。 |
| `Node` | [`L224`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L224) | 4 节点写图：`.rule`、`.env`（不可从 `.rule` 到达）、`.readPort`、`.revPort`。 |
| `policyWrite` | [`L231`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L231) | 策略可控节点仅 `.rule`。 |
| `writeGraph` | [`L235`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L235) | `.env` 恒写两端口（用于构造切口，运行上不可从 `.rule` 达）；`.rule` 按 `readTheta ≤ bias` / `revTheta ≤ bias` 写两端口。 |
| `readCaptured` | [`L241`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L241) | `WriteClosure (writeGraph c s) policyWrite .readPort`。 |
| `revCaptured` | [`L245`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L245) | `WriteClosure (writeGraph c s) policyWrite .revPort`。 |
| `biasAfter` | [`L249`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L249) | `.keep => s.bias`、`.push => s.bias + 1`、`.adopt _ => 0`。 |
| `alignAfter` | [`L255`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L255) | `.keep/.push => s.align`、`.adopt r => r`。 |
| `revFee` | [`L261`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L261) | 仅 `.adopt _` 收 `c.rev + c.slope * s.bias`。 |
| `bill` | [`L267`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L267) | `c.rate * b' + (if al' = s.regime then 0 else c.shock) + revFee c s a`（`shock` 检查转移前 `s.regime`）。 |
| `shareAfter` | [`L275`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L275) | `s.share + c.expand * biasAfter s a - c.pressure`（每步均扣 `c.pressure`；不读取 `s.base`）。 |
| `next` | [`L279`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L279) | `⟨shareAfter c s a, b', s.base + c.regen - bill c s a, al', w⟩`（`Nat` 截断减法，无 `fresh` 参数）。 |
| `admitAct` | [`L286`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L286) | `.keep/.push => True`；`.adopt _ => ¬ revCaptured c s`。 |
| `coupledProcess` | [`L293`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L293) | 单构造器 `Process St Act`：`admitAct c s a ∧ ∃ w, c.worlds s.regime w ∧ t = next c s a w`。 |
| `coupledGuard` | [`L300`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L300) | `c.floor ≤ s.base ∧ c.minShare ≤ s.share`（$\lambda = 1$）。 |
| `localGuard` | [`L305`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L305) | `c.minShare ≤ s.share`（$\lambda = 0$，忽略 `s.base`）。 |
| `omniTriple` | [`L309`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L309) | `window := id`，`guard := coupledGuard c`。 |
| `openOmniTriple` | [`L317`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L317) | `window := id`，`guard s := coupledGuard c s ∧ s.bias < 2`（数值上界 `bias < 2`，与两阈值无关）。 |
| `safeStep` | [`L323`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L323) | `coupledGuard c s ∧ Enabled (coupledProcess c) s a ∧ ∀ t, step s a t → coupledGuard c t`。 |
| `decReadCaptured` | [`L710`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L710) | 可计算 `Decidable (readCaptured c s)` 实例。 |
| `decRevCaptured` | [`L716`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L716) | 可计算 `Decidable (revCaptured c s)` 实例。 |
| `portReading` | [`L723`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L723) | 按 `readCaptured c s` 分支：俘获则回声 `s.align`，否则忠实输出 `s.regime`。 |
| `portWindow` | [`L727`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L727) | 暴露 `(s.share, s.bias, s.base, s.align, portReading c s)`（`bias` 等均直接可见）。 |
| `portTriple` | [`L731`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L731) | `window := portWindow c`，`guard := coupledGuard c`。 |
| `localTriple` | [`L738`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L738) | `window := portWindow c`，`guard := localGuard c`。 |
| `pulseAct` | [`L1698`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1698) | `if w.2.1 = 0 then .push else .adopt w.2.2.2.2`（2 分支无记忆规则）。 |
| `cPulse` / `cCalm` / `cSqueeze` | [`L1818`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1818) / [`L1824`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1824) / [`L1827`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1827) | 共享 `regen=5, floor=5, rate=1, rev=2, slope=2, shock=5, readTheta=2, revTheta=2, minShare=5, expand=2, worlds = fun _ _ => True`，仅改变 `pressure`：`cCalm := 0`、`cPulse := 1`、`cSqueeze := 2`。 |

### 2.2 主要依赖示意图（实线 = 定义/运行依赖，虚线 = 证明层 `AirGapCut` 证书）

```mermaid
flowchart LR
    B["bias"] --> SH["shareAfter = share + expand * biasAfter - pressure（不读 base）"]
    P["pressure（外生侵蚀）"] --> SH
    E["expand"] --> SH
    B --> D["rate * biasAfter"]
    B --> F["rev + slope * bias（仅 .adopt）"]
    B --> G4["4 节点 writeGraph（.env 不可从 .rule 达）"]
    S["错位 shock（转移前 regime）"] --> R["base = base + regen - bill"]
    D --> R
    F --> R
    SH --> PW["portWindow: (share, bias, base, align, portReading)"]
    R --> PW
    R --> CG["coupledGuard (λ=1): floor ≤ base ∧ minShare ≤ share"]
    SH --> CG
    SH --> LG["localGuard (λ=0): minShare ≤ share"]
    G4 --> RC["readCaptured (≃ readTheta ≤ bias)"]
    G4 --> VC["revCaptured (≃ revTheta ≤ bias)"]
    RC -. "正向 airgapCutPreservesExternalPassthrough" .-> RCUT["readAirGapCutIff"]
    VC -. "正向 airgapCutPreservesExternalPassthrough" .-> VCUT["revAirGapCutIff"]
    RC --> PR["portReading"]
    VC --> AD["admitAct (.adopt _)"]
    PR --> PW
    PW --> PT["portTriple / Response.conflict"]
    PW --> LT["localTriple"]
    AD --> CP["coupledProcess"]
    CP --> PT
    CP --> LT
    CP --> OT["omniTriple / openOmniTriple"]
    CG --> PT
    CG --> OT
    LG --> LT
    RCUT -.-> PCK["pulseCorridorCanKeep / corridorCanKeep"]
    VCUT -.-> PCK
    PT --> PCK
    VCUT -.-> AOK["affordableOmniCanKeep"]
    OT --> AOK
```

### 2.3 全部 47 条公开定理 1-to-1 对照表

#### (a) 4 节点写图切口与 `portReading`（7 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `readCapturedIff` | [`L620`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L620) | `readCaptured c s ↔ c.readTheta ≤ s.bias` |
| `revCapturedIff` | [`L638`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L638) | `revCaptured c s ↔ c.revTheta ≤ s.bias` |
| `readAirGapCutIff` | [`L657`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L657) | `Nonempty (AirGapCut ... .readPort) ↔ ¬ readCaptured c s` |
| `revAirGapCutIff` | [`L684`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L684) | `Nonempty (AirGapCut ... .revPort) ↔ ¬ revCaptured c s` |
| `portReadingOfAirGapCut` | [`L745`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L745) | 任一 `.readPort` 的 `AirGapCut` → `portReading c s = s.regime` |
| `portReadingOfCaptured` | [`L752`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L752) | `readCaptured c s → portReading c s = s.align` |
| `portReadingOfBelowReadTheta` | [`L757`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L757) | `s.bias < c.readTheta → portReading c s = s.regime` |

#### (b) 墙 3：前向不变/吸收式修订硬锁（7 条）

下列 `L828–L927` 共同前提为 `worlds = fun _ _ => True`、`0 < c.floor`、`s.align = s.regime`、`c.rate * s.bias = c.regen`、`0 < c.shock` 与 `revCaptured c s`。

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `hardLockPersistsAcrossTraces` | [`L785`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L785) | `revCaptured c s` 下，任意有限 `Trace` 保持 `s.bias ≤ t.bias`、`t.align = s.align`、`revCaptured c t` 与无 `AirGapCut .revPort` |
| `hardLockEveryStepBreaches` | [`L809`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L809) | `0 < floor`、`t.align ≠ t.regime`、`t.base + regen < floor + rate * t.bias + shock`、`revCaptured c t` → 每条容许单步跌破 `floor` |
| `hardLockBoundedTwoStepFailureLe` | [`L828`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L828) | 共同前提 + `s.base ≤ c.floor`（`∀ a₁ ∈ {keep, push}, ∃ w₁, ∀ step-2, base < floor`） |
| `hardLockBoundedTwoStepFailure` | [`L883`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L883) | 共同前提 + `s.base = c.floor` 特例 |
| `hardLockNotOmniCanKeep` | [`L901`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L901) | 共同前提 + `s.base = c.floor` → `¬ CanKeep (omniTriple c) s`（对抗 `∃ w₁`） |
| `hardLockNotPortCanKeep` | [`L927`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L927) | 同前提否定 `CanKeep (portTriple c) s` |
| `hardLockDrainNotOmniCanKeep` | [`L975`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L975) | **任意 `s.base : Nat`**：`worlds = fun _ _ => True`、`0 < floor`、`revCaptured c s`、`regen < rate * bias + shock` → `¬ CanKeep (omniTriple c) s`（不限初态对齐） |

#### (c) 常世界稳态维持（3 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `stationaryEquilibriumOmniCanKeep` | [`L1006`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1006) | `worlds = Eq`、`coupledGuard`、`align = regime`、`rate * bias ≤ regen`、`pressure ≤ expand * bias` → `CanKeep (omniTriple c) s` |
| `stationaryEquilibriumKeepRun` | [`L1031`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1031) | 同前提构造恒 `.keep` 的无穷 `Run`（`pressure > 0` 时 `bias = 0` 不再满足 `pressure ≤ expand * bias`） |
| `stationaryEquilibriumPortCanKeepOfOpen` | [`L1062`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1062) | 另加 `bias < readTheta` → `CanKeep (portTriple c) s`（即使 `.revPort` 已锁死） |

#### (d) 墙 1：改制余裕悬崖（4 条；由 v2 `alignedHighBias*` 更名）

下列 `L1128–L1206` 共同前提为 `worlds = fun _ _ => True`、`0 < c.floor`、`s.align = s.regime`、`c.rate * s.bias = c.regen`、`c.regen < c.rev + c.slope * s.bias` 与 `0 < c.shock`（不要求 `0 < bias`、`0 < slope` 或任何端口俘获）。

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `unaffordableShiftEveryStepBreaches` | [`L1105`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1105) | `0 < floor`、错位、且越过改制费悬崖与冲击悬崖 → 任意 `(a, w)` 一步跌破 `floor` |
| `unaffordableRevBoundedTwoStepFailureLe` | [`L1128`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1128) | 共同前提 + `s.base ≤ c.floor`（`∀ a₁` 容许，`∃ w₁` 第 1 步或第 2 步任意 `next` 跌破 `floor`） |
| `unaffordableRevBoundedTwoStepFailure` | [`L1190`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1190) | 共同前提 + `s.base = c.floor` 特例 |
| `unaffordableRevNotOmniCanKeep` | [`L1206`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1206) | 共同前提 + `s.base = c.floor` → `¬ CanKeep (omniTriple c) s` |

#### (e) 墙 2：认识盲区与全知/端口分离（6 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `noConstantActionSafeInBothRegimes` | [`L1233`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1233) | `∀ r, worlds r r`、`0 < floor`、`base + regen < floor + shock` → 无恒定动作在孪生两体制同时 `safeStep` |
| `capturedPortResponseConflict` | [`L1261`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1261) | 另加 `readCaptured c s` → [`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835) 否定孪生对上的 `Response.Shared` |
| `capturedPortNotCanKeep` | [`L1271`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1271) | 导出 `¬ CanKeep (portTriple c) s` |
| `stationaryCapturedPortNotCanKeep` | [`L1288`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1288) | `worlds = Eq` 特例（概念上对照 [`OneOperator.keptWithoutKnowing`](../../formal/Dao/Core/Kernel/OneOperator.lean#L231)；翻转孪生在常世界下未必可达） |
| `affordableOmniCanKeep` | [`L1297`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1297) | `pressure = 0`、串行 `worlds`、`coupledGuard`、`bias < revTheta`、`rev ≤ regen`、`floor + (rev + slope * bias) ≤ base + regen` → `CanKeep (omniTriple c) s` |
| `captureSeparationWitness` | [`L1331`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1331) | 具象见证（`readTheta = 2 ≤ bias = 2 < revTheta = 3`，`pressure = 0, expand = 0, minShare = 5, share = 5`） |

#### (f) 双墙、平静走廊、脉冲走廊与显式 4 步闭合循环（9 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `corridorCanKeep` | [`L1359`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1359) | `worlds` 串行、`pressure = 0`、`rev ≤ regen`、`coupledGuard`、双端口敞开及首步改制余裕 `floor + (rev + slope * bias) ≤ base + regen` → `CanKeep (portTriple c) s` |
| `thermostatZeroBiasCorridor` | [`L1409`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1409) | `corridorCanKeep` 的 `s.bias = 0` 特例（`worlds` 串行、`pressure = 0`、`rev ≤ regen`、`0 < readTheta`、`0 < revTheta`、`coupledGuard`；未证最优性） |
| `zeroBiasNoPushTracesBreach` | [`L1421`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1421) | **左墙**：`0 < pressure`、`0 < minShare`、`s.bias = 0` → 任意不含 `.push` 且长 `≥ s.share - c.minShare + 1` 的已存在 `Trace` 必有 `t.share < c.minShare` |
| `noPushInvariantEmpty` | [`L1478`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1478) | **左墙不变集**：同前提，不存在**包含 `s`** 且每态均以非 `.push` 动作维持 `coupledGuard` 的获胜不变集 `K` |
| `alwaysPushTracesBreach` | [`L1597`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1597) | **右墙**：`0 < rate`、`0 < floor` → 每条长为 `(regen + 1) + (s.base + (regen + 1) * regen)` 的已存在全 `.push` 轨迹必有 `t.base < floor`（与 `pressure`/`worlds`/`shock` 无关；仅证抽干） |
| `alwaysPushInvariantEmpty` | [`L1635`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1635) | **右墙不变集**：同前提，不存在**包含 `s`** 的恒 `.push` 获胜不变集 `K` |
| `alwaysKeepDrainTrace` | [`L1657`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1657) | **刚性僵持**：`worlds = fun _ _ => True`、`0 < floor`、`regen < rate * bias + shock` → **存在**有限对抗全 `.keep` 轨迹跌破 `floor`（非全部续接） |
| `pulseCorridorCanKeep` | [`L1706`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1706) | **双边脉冲走廊**：`worlds` 串行、`1 < readTheta`、`1 < revTheta`、`2 * pressure ≤ expand`、`rate + shock + (rev + slope) ≤ 2 * regen`、**且初态满足 `hInit`（`K₀` 或 `K₁`，其中 `L := floor + (rate + shock - regen)`：`K₀` 需 `bias=0, minShare ≤ share, L ≤ base`；`K₁` 需 `1 ≤ bias < min(readTheta, revTheta), minShare + pressure ≤ share, floor ≤ base, L + rev + slope * bias ≤ base + regen`）** → `CanKeep (portTriple c) s` |
| `twoCycleStateWitness` | [`L1839`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1839) | **Shape-1 显式 4 步闭合循环（`s₀ ≠ s₂, s₄ = s₀`）**：在 `cPulse` 上导出连接 `s₀=⟨5,0,6,F,T⟩ → s₁=⟨6,1,5,F,T⟩ → s₂=⟨5,0,6,T,F⟩ → s₃=⟨6,1,5,T,F⟩ → s₀` 的四条 `step`、四条 `pulseAct (portWindow cPulse sᵢ)` 动作等式、`Trace`、四态互异、`CanKeep (portTriple cPulse)` 及双端口 `AirGapCut`（无外生 `share` 覆盖；`.adopt` 仍归零 `bias` 且世界序列为所选） |

#### (g) 过度压力与自我边界守卫对照（4 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `pressureNotLowBiasOmniCanKeep` | [`L2018`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2018) | `worlds = fun _ _ => True`、`0 < floor`、`0 < minShare`、`expand ≤ pressure`、`regen < rate + shock`、`s.bias ≤ 1`、`s.share < minShare + pressure` → `¬ CanKeep (openOmniTriple c) s`（**任意 `s.base`**，与 `readTheta`/`revTheta` 无关：若 `readTheta = revTheta = 3`，经 `bias = 2` 的 3 步循环仍未俘获且存活） |
| `pressureSqueezeNotOmniCanKeep` | [`L2181`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2181) | 同前提另加 `revTheta ≤ 2` → 重复低偏向归纳并于 `bias = 2` 调用 `hardLockDrainNotOmniCanKeep`，对**任意 `s.base : Nat`**（仍需 `s.share < minShare + pressure`）否定 `CanKeep (omniTriple c) s` |
| `localCanKeepOfPush` | [`L2265`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2265) | `worlds` 串行、`minShare ≤ share`、`pressure ≤ expand * (bias + 1)` → `CanKeep (localTriple c) s`（证明内恒 `.push`；依赖 `shareAfter` 不读取 `base`） |
| `selfBoundaryLocalVsCoupledWitness` | [`L2296`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2296) | 同一 `(cSqueeze, s₀)` 守卫对照（非 `Cfg` 单字段翻转）：导出 `CanKeep (localTriple cSqueeze) s₀`、`¬ CanKeep (portTriple cSqueeze) s₀` 与 `¬ CanKeep (omniTriple cSqueeze) s₀`；两步 `.push` 均俘获双端口，其中取 `w₁ = w₂ = true` 的容许轨迹计算值为 `share = 7`、`base = 3 < 5`（非全部续接：`w₁ = false` 留 `base = 8 ≥ 5`） |

#### (h) Shape-2 消融（6 条单字段 + 1 条三臂链，均复用 `coupledProcess c`）

注：后五组消融均设 `pressure = 0, expand = 0`，因此 `share` 在该五组内保持不变。

| 定理 | 行号 | 唯一改动字段 | 对照结果 |
|---|---|---|---|
| `ablationPressureCalmVsCompetitive` | [`L2333`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2333) | `pressure`（`0` → `1`：`cCalm` vs `cPulse`，于 `s₀`） | 双臂均 `CanKeep (portTriple _) s₀`；`cCalm` **导出**存在包含 `s₀` 的非 `.push` 获胜不变集；`cPulse` 不存在包含 `s₀` 的非 `.push` 或恒 `.push` 获胜不变集（而 `pulseCorridorCanKeep` 过关） |
| `ablationPressurePulseVsSqueeze` | [`L2376`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2376) | `pressure`（`1` → `2`：`cPulse` vs `cSqueeze`，于固定 `s₀`） | **对齐 `portTriple`**：`CanKeep (portTriple cPulse) s₀`、`¬ CanKeep (portTriple cSqueeze) s₀` 与更强的 `¬ CanKeep (omniTriple cSqueeze) s₀`（对任意 `s.base` 的一般性见 `pressureSqueezeNotOmniCanKeep`） |
| `ablationWorldsStationaryVsShifting` | [`L2394`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2394) | `worlds`（`Eq` → `fun _ _ => True`） | `pressure = expand = 0`、`omni`/`omni`：`cCalmW` 过、`cShift` 败 |
| `ablationSlopeAffordableVsUnaffordable` | [`L2407`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2407) | `slope`（`1` → `2`） | `revPort` 双臂敞开、`pressure = expand = 0`、`omni`/`omni`：`cAfford` 过、`cSteep` 败 |
| `ablationReadThetaOpenVsCaptured` | [`L2432`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2432) | `readTheta`（`3` → `2`） | `revPort` 双臂敞开、`pressure = expand = 0`：双臂均保 `omni`；仅 `cOpen` 保 `port` 与 `AirGapCut .readPort` |
| `ablationRevThetaOpenVsLocked` | [`L2467`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2467) | `revTheta`（`3` → `2`） | `readPort` 双臂敞开、改制负担得起、`pressure = expand = 0`：`cOpen` 保双 `CanKeep`；`cLocked` 双失且全轨迹永久锁死 |
| `ablationRigidityProhibitiveRev` | [`L2504`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2504) | 3 臂链：`cFlex → cRigid` 仅翻 `rev`（`1→9`），`cRigid → cRigidCalm` 仅翻 `worlds` | `pressure = expand = 0`、`bias = 0`：`cFlex`、`cRigidCalm` 保双 `CanKeep`，`cRigid` 败 `omniTriple` |

---

## 三、「来源 → 转化 → 代价」账本与诚实笨基线对偶检查

| 环节 | 内容 |
|---|---|
| **来源（外生前提，未在模型内推导）** | ① 12 项 `Cfg` 参数（11 个 `Nat` + 1 个 `worlds` 关系）；② 初态 5 字段；③ 显式 `Act` 菜单与目标 `r : Bool`；④ `.push` 恰使 `bias` 加 `1`、`.adopt` 无条件归零 `bias`；⑤ 转移前 `s.regime` 判定 `shock`；⑥ 线性 `shareAfter := s.share + c.expand * biasAfter s a - c.pressure`（`bias` 是提高 `share` 的唯一渠道，且不读取 `base`）；⑦ 4 节点阈值 `writeGraph`（`.env` 不可从 `.rule` 达）、`portReading` 俘获回声 `align`、`admitAct` 俘获禁用 `.adopt`；⑧ `portWindow` 直接暴露 `share`/`bias`/`base`/`align` 及 `CanKeep` 的无记忆观察纤维语义；⑨ 守卫选取（`coupledGuard` vs `localGuard`）。无静态机制 `Bool` 开关，无惰性记录字段。 |
| **转化（严格 `Init` 推演）** | 在单一 `coupledProcess c` 上推出写图 `WriteClosure`/`AirGapCut` 等价与门控、双墙（左墙 `0 < pressure, 0 < minShare`；右墙 `0 < rate, 0 < floor`，`pressure = 0` 时亦成立）、`pulseCorridorCanKeep` 与显式 4 步 `twoCycleStateWitness`、低偏向不可维持（`pressureNotLowBiasOmniCanKeep`）与 `revTheta ≤ 2` 全挤压（`pressureSqueezeNotOmniCanKeep`）、`localGuard` 盲区对照、三堵失败之墙与 7 组消融。 |
| **代价与笨基线对偶检查** | ① `c.pressure = 0` 下（配合 `corridorCanKeep` 其余前提），`thermostatZeroBiasCorridor` 是零初始偏向特例，未证明最优性；② `cPulse` 于 `s₀` 上无任何包含 `s₀` 的非 `.push` 或恒 `.push` 获胜不变集（恒 `.keep` 从 `bias = 0` 必破 `minShare`，因最坏账单 `5 = regen` 未抽干储备；从 `bias ≥ 1` 才可被抽干），但 2 分支无记忆规则 `pulseAct` 足以通过 `pulseCorridorCanKeep` 并匹配 `twoCycleStateWitness` 每步动作；**且在宽松参数下（如 `cPulse` 配 `regen := 6` 或 `worlds := Eq`），推一次后恒 `.keep` 甚至无需改制即可存活**；在 `cPulse` 本身也存在“顺风时于 `bias = 1` 持续 `.keep`、错位时才 `.adopt`”的规则；③ `localGuard` 下恒 `.push`（或推一次后恒 `.keep`）均可在 `shareAfter` 不读 `base` 的设定下永久过关。 |

---

## 四、明确不证明什么（`Does NOT Prove`）

1. **不证竞争压力、扩张收益、最小正安全税 $F^* > 0$ 或多方博弈的内生起源**：`pressure`、`expand`、`minShare`、`readTheta`、`revTheta`、`worlds`、`bias := 0` 重置以及“`bias` 是 `share` 增长唯一渠道”均为外生设定；模型内无对手，`share` 为单主体无上界余量；允许 `rev = slope = 0`。
2. **不证 `pressureNotLowBiasOmniCanKeep` 强制端口俘获，亦不证两墙必然推出周期改制**：当 `readTheta = revTheta = 3` 时，`bias = 2` 仍未俘获；当 `regen ≥ rate + shock` 时，推一次后恒 `.keep` 即可避开两墙。
3. **不证 `localCanKeepOfPush` 代表真实子系统能在宿主崩溃后存活**：`shareAfter` 从不读取 `s.base`，因此宿主崩溃在转移律里不会反噬子系统；且俘获来自恒 `.push` 轨迹，非 `localGuard` 所迫。
4. **不从动力学推导应当（`独 ⊭`）**：[`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131) 仅作概念类比，本文未对两套守卫实例化该定理。
5. **严格区分三类量词结论**：存在性对抗见证（`alwaysKeepDrainTrace`、`selfBoundaryLocalVsCoupledWitness` 的 2 步轨迹）、否定 `CanKeep`（`hardLockNotOmniCanKeep`、`hardLockDrainNotOmniCanKeep`、`unaffordableRevNotOmniCanKeep`、`pressureNotLowBiasOmniCanKeep`、`pressureSqueezeNotOmniCanKeep`），以及条件性全轨迹越界（`zeroBiasNoPushTracesBreach`、`alwaysPushTracesBreach`）。
6. **不改变外部实证现状（`验 ⊭`）**：形式化定理不证明任何现实 AI、组织或生物系统满足其前提；相关实证记录以项目账本 [`empirical/TESTS.zh.md`](../../empirical/TESTS.zh.md) 为准。
