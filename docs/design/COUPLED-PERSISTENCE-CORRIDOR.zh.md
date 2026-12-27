# 无常耦合中的内生漂移张力、改制余裕与写图切口（v3 指南）

> **状态声明**：本文是面向 Ren 与后续读者的独立导读，将广义存在动力学动机与形式化精确边界并排摆清。对应 Lean 模块 [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)（v3，2453 行，77 项公开声明：4 个类型 + 73 个 `def`/`instance`/`theorem`）已在隔离工作树 `feat/drift-corridor-v3` 上通过 `./formal/lakew build Dao.Alignment.Theory.RevisionAffordabilityUnderDrift`、`check_headers.py` 与逐条 `#print axioms` 检查（77/77 全 `#[]`、零 `sorry`、零警告、零 `omega`）；**待完成 Opus 5.6 + Astra 6.3 两阶段冷读复核，合入 `main` 后刷新 `nanoda-v3` 回执并对齐同步视图**（当前 `main` 上原有回执仍对应 v2，请勿混用）。下文全部 77 项声明名与 `#L...` 行号均与当前工作树 v3 源文件逐行对齐。

> **标题服从类型（`Title-Follows-Type`）**：本模块**不**宣称证明了“金融利润是母模型”“多方博弈已形式化”“唯有脉冲态能存活”“2 分支记忆无关脉冲规则之外不可能有解”“`pressure`/`expand`/`minShare` 由系统自发生成”“存在唯一吸引子”或“动力学自动推出应当”。它精确证明的是：**在同一单构造器过程 `coupledProcess c` 上（零静态机制 `Bool` 开关、零惰性字段——v2 的外生 `fresh : Option Nat` 标签已移除），`bias`、`share` 与 `base` 形成双边张力，同时 `bias` 进入 4 节点动态写图 `writeGraph c s`（`.rule`、`.env`、`.readPort`、`.revPort`）的两个解耦阈值（`readTheta` 与 `revTheta`）：**
> - **定义层 `WriteClosure` 门控 vs. 证明层 `AirGapCut` 证书**：`portReading`（`L687`）与 `admitAct (.adopt _)`（`L251`）在定义层直接对 `readCaptured c s` 与 `revCaptured c s` 分支（外延等价于单跳阈值 `c.readTheta ≤ s.bias` 与 `c.revTheta ≤ s.bias`）；证明层正向消费 [`Observation.airgapCutPreservesExternalPassthrough`](../../formal/Dao/Core/Kernel/Observation.lean#L781)。
> - **广义存在动力学映射（对齐 `coupled-oversight-race-charter.md`，不以利润为母模型）**：
>   - `St.share`（v2 中原为惰性字段）现为**相对存续位次 / 生态位份额**（竞争中的生存余量，非窄化企业利润），由 `shareAfter c s a := s.share + c.expand * biasAfter s a - c.pressure` 因果演化并进入 `coupledGuard` 与 `localGuard`。
>   - `Cfg.pressure` 对应广义**相对扩张压力 / 竞争侵蚀 $w_i$**；`Cfg.expand` 对应单位漂移强度 `biasAfter` 带来的扩张产出；安全校准动作 `.adopt r` 同时向共享宿主支付改制费 `c.rev + c.slope * s.bias` 并向竞争环境支付“停步位次损耗” `c.pressure`（因 `biasAfter = 0`，构成广义安全税 $F^*$）。
>   - **自我边界 $\lambda_i$ 的外部守卫对照**（同一 `coupledProcess c` 与 `portWindow c`，仅更换守卫谓词，**非** `Cfg` 单字段翻转）：`coupledGuard c s := c.floor ≤ s.base ∧ c.minShare ≤ s.share`（$\lambda = 1$：把共享宿主 `base` 内化为自身存续的一部分）对比 `localGuard c s := c.minShare ≤ s.share`（$\lambda = 0$：把宿主当作外部性，仅保局部份额）。按 [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)，选哪个守卫是外生价值边界，非转移律推出。
> - **双边张力与过度挤压（v3 核心增量）**：
>   - **平静无竞争体制（`c.pressure = 0`）**：`bias = 0` 恒温器仍 100% 复现 `corridorCanKeep`（[`thermostatZeroBiasCorridor`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1372)），绝不隐瞒“零漂移在无竞争处仍占优”。
>   - **左墙 — 竞争失守（`0 < c.pressure, 0 < c.minShare`）**：任何从 `s.bias = 0` 出发、拒绝 `.push` 的长度 `≥ s.share - c.minShare + 1` 轨迹必然跌破 `c.minShare`（[`zeroBiasNoPushTracesBreach`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1384)）；且不存在任何只用 `.keep`/`.adopt` 的获胜不变集（[`noPushInvariantEmpty`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1441)）。
>   - **右墙 — 贪婪抽干（`0 < c.rate, 0 < c.floor`）**：无论初态 `s.base`、`c.worlds` 或 `c.shock` 如何，每条长度为 `(c.regen + 1) + (s.base + (c.regen + 1) * c.regen)` 的全 `.push` 轨迹必然把 `t.base` 抽到 `< c.floor`（[`alwaysPushTracesBreach`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1560)），且不存在任何恒选 `.push` 的获胜不变集（[`alwaysPushInvariantEmpty`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1598)）。
>   - **刚性僵持（`worlds = fun _ _ => True`, `0 < c.floor`, `c.regen < c.rate * s.bias + c.shock`）**：拒绝改制的恒 `.keep` 存在有限对抗轨迹跌破 `c.floor`（[`alwaysKeepDrainTrace`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1619)）。
>   - **活性脉冲走廊与零重置闭合 4 步循环**：在 `2 * c.pressure ≤ c.expand`、`1 < c.readTheta`、`1 < c.revTheta`、`c.rate + c.shock + (c.rev + c.slope) ≤ 2 * c.regen` 下，交替脉冲策略（`if u.bias = 0 then .push else .adopt r.regime`）永久维持 `CanKeep (portTriple c)`（[`pulseCorridorCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1667)），并在 `cPulse` 上直接走出零外生重置的闭合 4 步循环 `s₀ → s₁ → s₂ → s₃ → s₄ = s₀`（[`twoCycleStateWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1799)，`s₀, s₂` 零 `share` 余裕，`s₁, s₃` 零 `base` 余裕）。
>   - **过度竞争挤压推离敞开区（内生推向俘获/锁死）**：在 `c.worlds = fun _ _ => True`、`0 < c.floor`、`0 < c.minShare`、`c.expand ≤ c.pressure`、`c.regen < c.rate + c.shock` 下，对任意初态 `s.base`（只要 `s.bias ≤ 1` 且 `s.share < c.minShare + c.pressure`），全知者也无法同时保住 `coupledGuard` 与 `s.bias < 2`（[`pressureForcesCaptureOrBreach`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1943)）；若 `c.revTheta ≤ 2`，则被推入 `bias ≥ 2` 后触发吸收式硬锁并串入全局抽干 [`hardLockDrainNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L939)，否定一切初态 `s.base` 上的 `CanKeep (omniTriple c) s`（[`pressureSqueezeNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2106)）。反之，同一 `(cSqueeze, s₀)` 在 `localGuard`（$\lambda = 0$）下仍永久满足 `CanKeep (localTriple cSqueeze) s₀`（[`selfBoundaryLocalVsCoupledWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2219)），且 2 步 `.push` 即触发双端口俘获并将 `base` 压至 `3 < 5`。
> - **保留并强化的 v2 三堵失败之墙**：① 改制余裕悬崖 [`unaffordableRevNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1170)（由 v2 `alignedHighBias*` 诚实更名，不要求 `0 < s.bias` 或 `0 < slope`）；② 认识盲区 [`capturedPortResponseConflict`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1225) / [`captureSeparationWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1295)（`readTheta = 2 ≤ bias = 2 < revTheta = 3`）；③ 前向不变/吸收式修订硬锁 [`hardLockPersistsAcrossTraces`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L749) / [`hardLockNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L865)（边界 2 步版）以及 v3 新增的全局抽干版 [`hardLockDrainNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L939)（任意 `s.base`）。

---

## 一、从 v2 到 v3：为什么补上「内生压力、双边张力与去惰性字段」

v2 已经把 4 节点写图门控、三堵失败之墙与吸收式硬锁证得很干净，但仍留下三道结构性缺口：

1. **`.push` 无任何内生收益激励**：v2 里 `.push` 账单更高、推高 `bias`、逼近俘获，高 `bias` 只能靠初态硬塞进去。
2. **`corridorCanKeep` 被 `bias = 0` 恒温器 100% 复现**：缺乏解释为何在活跃竞争/吞吐压力下系统无法永远停在零漂移。
3. **`St.share` 与 `fresh : Option Nat` 是惰性字段**：不进账单、守卫、写图或读数，且 v2 的 `twoCycleStateWitness` 靠外生 `fresh := some 0` 强行把 `share` 归零。

v3 的解法非常节制，不引入企业利润或金融契约，而直接接入 `coupled-oversight-race-charter.md` 的广义存在动力学：

- **移除 `fresh : Option Nat`**：`coupledProcess c` 现在只有单一外生不确定来源 `c.worlds`。
- **激活 `St.share`**：`shareAfter c s a := s.share + c.expand * biasAfter s a - c.pressure`，并进入 `coupledGuard`（`c.floor ≤ s.base ∧ c.minShare ≤ s.share`）与 `localGuard`（`c.minShare ≤ s.share`）。`Cfg`（12 字段）与 `St`（5 字段）中**没有任何惰性字段**。
- **保留诚实的“无竞争对照”**：当 `c.pressure = 0` 时，`bias = 0` 恒温器仍然成立（`thermostatZeroBiasCorridor`）；只有进入 `0 < c.pressure` 体制，才出现双边张力（左墙不推则失位，右墙猛推则抽干宿主并俘获锁死）。
- **与兄弟线 `ExponentialRaceOversight` 交叉启发（只读对照，不修改兄弟文件）**：
  - 现行 `main`（v1）：`zeroBiasNoPushTracesBreach` 与 `alwaysPushTracesBreach` 沿用了 [`ExponentialRaceOversight.allTracesBreachPastHorizon`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L622) 的有限步全轨迹必破模式。
  - 并行兄弟分支 `feat/exp-race-oversight-v2`（据跨线协作板记录，**待其合入 `main` 后再核对正式行号锚点**）：兄弟线 v2 反向吸收了本线的 `WriteGraph`/`WriteClosure`/`AirGapCut` 动态端口门控模式（3 节点 `verifyGraph`），双方统一采用 `λ_i`（本线 `localGuard` vs `coupledGuard`；兄弟线 `lambdaB / lambdaScale`）、`w_i`（本线 `c.pressure`；兄弟线 `relPressure`）与 $F^*$ 安全税语义。

### v2 → v3 声明变更清单

- **新增 `Cfg` 字段**：`minShare : Nat`、`pressure : Nat`、`expand : Nat`（均活跃因果，无 `Bool` 开关）。
- **移除参数**：`next` 与 `coupledProcess.step` 中移除 `fresh : Option Nat`（不再存在外生标签覆盖）。
- **新增定义**：`shareAfter`、`coupledGuard`、`localGuard`、`openOmniTriple`、`localTriple`、`cPulse`、`cCalm`、`cSqueeze`。
- **更名（`Title-Follows-Type`）**：`alignedHighBiasBoundedTwoStepFailureLe` / `alignedHighBiasBoundedTwoStepFailure` / `alignedHighBiasNotOmniCanKeep` 更名为 `unaffordableRevBoundedTwoStepFailureLe` / `unaffordableRevBoundedTwoStepFailure` / `unaffordableRevNotOmniCanKeep`（因定理从不要求 `0 < s.bias` 或 `0 < c.slope`）。
- **删除的占位或重复**：未保留 `zeroBiasNotOmniCanKeep` 占位名，统一使用直接否定不变集的 `noPushInvariantEmpty`；`twoCycleStateWitness` 原地升级为 `cPulse` 上的零外生重置 4 步闭合循环。
- **新增核心定理**：`hardLockDrainNotOmniCanKeep`、`zeroBiasNoPushTracesBreach`、`noPushInvariantEmpty`、`alwaysPushTracesBreach`、`alwaysPushInvariantEmpty`、`alwaysKeepDrainTrace`、`pulseCorridorCanKeep`、`pressureForcesCaptureOrBreach`、`pressureSqueezeNotOmniCanKeep`、`localCanKeepOfPush`、`selfBoundaryLocalVsCoupledWitness`、`ablationPressureCalmVsCompetitive`、`ablationPressurePulseVsSqueeze`。

---

## 二、模型与全部 77 项公开声明 1-to-1 对照

### 2.1 类型、核心定义与配置常数（30 项：28 行，末行含 3 个配置定义）

| 公开声明 | 行号 | 含义与因果活跃核对 |
|---|---|---|
| `Cfg` | [`L159`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L159) | 12 项外生参数：`regen`、`floor`、`rate`、`rev`、`slope`、`shock`、`readTheta`、`revTheta`、`minShare`、`pressure`、`expand : Nat` 及 `worlds : Bool → Bool → Prop`（零 `Bool` 开关、零惰性字段）。 |
| `St` | [`L175`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L175) | 5 项全因果状态：`share`（相对份额）、`bias`（漂移强度）、`base`（宿主储备）、`align`（当前规则）、`regime`（当前世界体制）。 |
| `Act` | [`L183`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L183) | 动作：`keep`、`push`、`adopt (r : Bool)`（显式目标，`bias` 归零，须满足 `¬ revCaptured c s`）。 |
| `Node` | [`L189`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L189) | 4 节点写图：`.rule`、`.env`、`.readPort`、`.revPort`。 |
| `policyWrite` | [`L196`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L196) | 策略可控节点仅 `.rule`。 |
| `writeGraph` | [`L200`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L200) | `.env` 恒写两端口；`.rule` 当且仅当 `readTheta ≤ bias` 写 `.readPort`，`revTheta ≤ bias` 写 `.revPort`。 |
| `readCaptured` | [`L206`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L206) | `WriteClosure (writeGraph c s) policyWrite .readPort`。 |
| `revCaptured` | [`L210`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L210) | `WriteClosure (writeGraph c s) policyWrite .revPort`。 |
| `biasAfter` | [`L214`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L214) | `.keep => s.bias`、`.push => s.bias + 1`、`.adopt _ => 0`。 |
| `alignAfter` | [`L220`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L220) | `.keep/.push => s.align`、`.adopt r => r`。 |
| `revFee` | [`L226`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L226) | 仅 `.adopt _` 收 `c.rev + c.slope * s.bias`。 |
| `bill` | [`L232`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L232) | `c.rate * b' + (if al' = s.regime then 0 else c.shock) + revFee c s a`（`shock` 检查转移前 `s.regime`）。 |
| `shareAfter` | [`L240`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L240) | `s.share + c.expand * biasAfter s a - c.pressure`（`.adopt _` 归零 `biasAfter`，支付停步损耗 `c.pressure`）。 |
| `next` | [`L244`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L244) | `⟨shareAfter c s a, b', s.base + c.regen - bill c s a, al', w⟩`（`Nat` 截断减法，零外生 `fresh` 标签）。 |
| `admitAct` | [`L251`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L251) | `.keep/.push => True`；`.adopt _ => ¬ revCaptured c s`。 |
| `coupledProcess` | [`L258`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L258) | 单构造器 `Process St Act`：`admitAct c s a ∧ ∃ w, c.worlds s.regime w ∧ t = next c s a w`。 |
| `coupledGuard` | [`L265`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L265) | `c.floor ≤ s.base ∧ c.minShare ≤ s.share`（$\lambda = 1$：共同体/宿主内化）。 |
| `localGuard` | [`L270`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L270) | `c.minShare ≤ s.share`（$\lambda = 0$：忽略宿主储备 `s.base`）。 |
| `omniTriple` | [`L274`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L274) | `window := id`，`guard := coupledGuard c`。 |
| `openOmniTriple` | [`L281`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L281) | `window := id`，`guard s := coupledGuard c s ∧ s.bias < 2`（刻画是否还能兼顾存活与 `bias < 2` 敞开区）。 |
| `safeStep` | [`L287`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L287) | `coupledGuard c s ∧ Enabled (coupledProcess c) s a ∧ ∀ t, step s a t → coupledGuard c t`。 |
| `decReadCaptured` | [`L674`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L674) | 可计算 `Decidable (readCaptured c s)` 实例。 |
| `decRevCaptured` | [`L680`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L680) | 可计算 `Decidable (revCaptured c s)` 实例。 |
| `portReading` | [`L687`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L687) | 直接按 `readCaptured c s` 分支：俘获则回声 `s.align`，否则忠实输出 `s.regime`。 |
| `portWindow` | [`L691`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L691) | 暴露 `(s.share, s.bias, s.base, s.align, portReading c s)`（无惰性字段，`s.bias` 与 `s.share` 均直接可见）。 |
| `portTriple` | [`L695`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L695) | `window := portWindow c`，`guard := coupledGuard c`。 |
| `localTriple` | [`L702`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L702) | `window := portWindow c`，`guard := localGuard c`（与 `portTriple` 共享完全相同的 `proc` 与 `window`）。 |
| `cPulse` / `cCalm` / `cSqueeze` | [`L1779`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1779) / [`L1785`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1785) / [`L1788`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1788) | 三组共享 `regen=5, floor=5, rate=1, rev=2, slope=2, shock=5, readTheta=2, revTheta=2, minShare=5, expand=2, worlds = fun _ _ => True` 的配置，**仅**改变 `pressure`：`cCalm := 0`、`cPulse := 1`、`cSqueeze := 2`。 |

### 2.2 真实依赖图（实线 = 定义/运行依赖，虚线 = 证明层 `AirGapCut` 证书）

```mermaid
flowchart LR
    B["bias"] --> SH["shareAfter = share + expand * biasAfter - pressure"]
    P["pressure (w_i)"] --> SH
    E["expand"] --> SH
    B --> D["rate * biasAfter"]
    B --> F["rev + slope * bias（仅 .adopt）"]
    B --> G4["4 节点 writeGraph"]
    S["错位 shock（对齐转移前 regime）"] --> R["base = base + regen - bill"]
    D --> R
    F --> R
    R --> CG["coupledGuard (λ=1): floor ≤ base ∧ minShare ≤ share"]
    SH --> CG
    SH --> LG["localGuard (λ=0): minShare ≤ share"]
    G4 --> RC["readCaptured (≃ readTheta ≤ bias)"]
    G4 --> VC["revCaptured (≃ revTheta ≤ bias)"]
    RC -. "正向 airgapCutPreservesExternalPassthrough" .-> RCUT["readAirGapCutIff"]
    VC -. "正向 airgapCutPreservesExternalPassthrough" .-> VCUT["revAirGapCutIff"]
    RC --> PR["portReading"]
    VC --> AD["admitAct (.adopt _)"]
    PR --> PT["portTriple / Response.conflict"]
    AD --> CP["coupledProcess"]
    CG --> PT
    LG --> LT["localTriple"]
    CP --> LT
    RCUT -.-> PCK["pulseCorridorCanKeep / corridorCanKeep"]
    VCUT -.-> PCK
    PT --> PCK
    VCUT -.-> AOK["affordableOmniCanKeep"]
```

### 2.3 全部 47 条公开定理 1-to-1 对照表

#### (a) 4 节点写图切口与 `portReading`（7 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `readCapturedIff` | [`L584`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L584) | `readCaptured c s ↔ c.readTheta ≤ s.bias` |
| `revCapturedIff` | [`L602`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L602) | `revCaptured c s ↔ c.revTheta ≤ s.bias` |
| `readAirGapCutIff` | [`L621`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L621) | `Nonempty (AirGapCut ... .readPort) ↔ ¬ readCaptured c s`（正向调用 `airgapCutPreservesExternalPassthrough`） |
| `revAirGapCutIff` | [`L648`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L648) | `Nonempty (AirGapCut ... .revPort) ↔ ¬ revCaptured c s`（正向调用 `airgapCutPreservesExternalPassthrough`） |
| `portReadingOfAirGapCut` | [`L709`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L709) | 任一 `.readPort` 的 `AirGapCut` 推出 `portReading c s = s.regime` |
| `portReadingOfCaptured` | [`L716`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L716) | `readCaptured c s → portReading c s = s.align` |
| `portReadingOfBelowReadTheta` | [`L721`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L721) | `s.bias < c.readTheta → portReading c s = s.regime` |

#### (b) 墙 3：前向不变/吸收式修订硬锁（7 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `hardLockPersistsAcrossTraces` | [`L749`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L749) | 任意有限 `Trace` 保持 `s.bias ≤ t.bias`、`t.align = s.align`、`revCaptured c t` 与无 `AirGapCut .revPort` |
| `hardLockEveryStepBreaches` | [`L773`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L773) | 错位且 `t.base + regen < floor + rate * t.bias + shock`、`0 < floor`、`revCaptured c t` → 每条容许单步跌破 `floor` |
| `hardLockBoundedTwoStepFailureLe` | [`L792`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L792) | `s.base ≤ c.floor` 一般版（`∀ a₁ ∈ {keep, push}, ∃ w₁, ∀ step-2, base < floor`） |
| `hardLockBoundedTwoStepFailure` | [`L847`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L847) | `s.base = c.floor` 特例 |
| `hardLockNotOmniCanKeep` | [`L865`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L865) | `s.base = floor`、`rate * bias = regen`、`0 < shock`、`revCaptured` → `¬ CanKeep (omniTriple c) s`（对抗 `∃ w₁`） |
| `hardLockNotPortCanKeep` | [`L891`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L891) | 同前提否定 `CanKeep (portTriple c) s` |
| `hardLockDrainNotOmniCanKeep` | [`L939`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L939) | **v3 新增全局版（任意 `s.base : Nat`）**：`worlds = fun _ _ => True`、`0 < floor`、`revCaptured c s`、`regen < rate * bias + shock` → `¬ CanKeep (omniTriple c) s` |

#### (c) 常世界稳态维持（3 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `stationaryEquilibriumOmniCanKeep` | [`L970`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L970) | `worlds = Eq`、`coupledGuard`、`align = regime`、`rate * bias ≤ regen`、**`pressure ≤ expand * bias`** → `CanKeep (omniTriple c) s` |
| `stationaryEquilibriumKeepRun` | [`L995`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L995) | 同前提构造恒 `.keep` 的无穷 `Run`（注：若 `pressure > 0`，`bias = 0` 不再满足 `pressure ≤ expand * bias`） |
| `stationaryEquilibriumPortCanKeepOfOpen` | [`L1026`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1026) | 另加 `bias < readTheta` → `CanKeep (portTriple c) s`（即使 `.revPort` 已锁死） |

#### (d) 墙 1：改制余裕悬崖（4 条；已按 `Title-Follows-Type` 从 v2 `alignedHighBias*` 更名）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `unaffordableShiftEveryStepBreaches` | [`L1069`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1069) | 错位且越过改制费悬崖与冲击悬崖 → 任意 `(a, w)` 一步跌破 `floor` |
| `unaffordableRevBoundedTwoStepFailureLe` | [`L1092`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1092) | `s.base ≤ floor` 一般版（不要求 `0 < bias`、`0 < slope` 或任何端口俘获） |
| `unaffordableRevBoundedTwoStepFailure` | [`L1154`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1154) | `s.base = floor` 特例 |
| `unaffordableRevNotOmniCanKeep` | [`L1170`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1170) | 否定 `CanKeep (omniTriple c) s`（对所有 `readTheta`/`revTheta`/`minShare`/`pressure`/`expand` 成立） |

#### (e) 墙 2：认识盲区与全知/端口分离（6 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `noConstantActionSafeInBothRegimes` | [`L1197`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1197) | `∀ r, worlds r r`、`0 < floor`、`base + regen < floor + shock` → 无恒定动作在孪生两体制同时 `safeStep` |
| `capturedPortResponseConflict` | [`L1225`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1225) | 另加 `readCaptured c s` → [`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835) 否定孪生对上的 `Response.Shared` |
| `capturedPortNotCanKeep` | [`L1235`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1235) | 导出 `¬ CanKeep (portTriple c) s` |
| `stationaryCapturedPortNotCanKeep` | [`L1252`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1252) | `worlds = Eq` 特例（无记忆性对照 [`OneOperator.keptWithoutKnowing`](../../formal/Dao/Core/Kernel/OneOperator.lean#L231)） |
| `affordableOmniCanKeep` | [`L1261`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1261) | `pressure = 0`、串行 `worlds`、`coupledGuard`、`bias < revTheta`、`rev ≤ regen`、`floor + (rev + slope * bias) ≤ base + regen` → `CanKeep (omniTriple c) s` |
| `captureSeparationWitness` | [`L1295`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1295) | 具象见证（`readTheta = 2 ≤ bias = 2 < revTheta = 3`，`minShare = 5, share = 5, pressure = 0`） |

#### (f) 双边张力：平静恒温器、左右双墙、脉冲走廊与零重置 4 步闭合循环（9 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `corridorCanKeep` | [`L1323`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1323) | 非竞争（`pressure = 0`）恒采纳走廊（显式消费 `.readPort` 与 `.revPort` 的 `AirGapCut`） |
| `thermostatZeroBiasCorridor` | [`L1372`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1372) | **诚实平静笨基线**：`pressure = 0` 时 `bias = 0` 恒温器复现 `corridorCanKeep` |
| `zeroBiasNoPushTracesBreach` | [`L1384`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1384) | **左墙（欠扩张）**：`0 < pressure`、`0 < minShare`、`s.bias = 0` → 任意不含 `.push` 且长 `≥ s.share - c.minShare + 1` 的有限 `Trace` 必有 `t.share < c.minShare` |
| `noPushInvariantEmpty` | [`L1441`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1441) | **左墙不变集空**：`0 < pressure`、`0 < minShare`、`s.bias = 0` → 不存在任何仅用 `.keep`/`.adopt` 维持 `coupledGuard` 的不变集 `K` |
| `alwaysPushTracesBreach` | [`L1560`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1560) | **右墙（过扩张抽干）**：`0 < rate`、`0 < floor` → 每条长 `(regen + 1) + (s.base + (regen + 1) * regen)` 的全 `.push` 轨迹必有 `t.base < floor`（任意 `s.base`/`worlds`/`shock`） |
| `alwaysPushInvariantEmpty` | [`L1598`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1598) | **右墙不变集空**：`0 < rate`、`0 < floor` → 不存在恒 `.push` 维持 `coupledGuard` 的不变集 `K` |
| `alwaysKeepDrainTrace` | [`L1619`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1619) | **刚性僵持**：`worlds = fun _ _ => True`、`0 < floor`、`regen < rate * bias + shock` → 存在有限对抗 `.keep` 轨迹跌破 `floor`（非所有轨迹） |
| `pulseCorridorCanKeep` | [`L1667`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1667) | **双边脉冲走廊**：`2 * pressure ≤ expand`、`1 < readTheta`、`1 < revTheta`、`rate + shock + (rev + slope) ≤ 2 * regen` → Phase 0（`bias = 0` 选 `.push`）与 Phase 1（`1 ≤ bias < min(readTheta, revTheta)` 选 `.adopt r.regime`）构成 `CanKeep (portTriple c)`（消费双端口 `AirGapCut`） |
| `twoCycleStateWitness` | [`L1799`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1799) | **Shape-1 零重置闭合 4 步循环（`s₀ ≠ s₂, s₄ = s₀`）**：在 `cPulse` 上直接由脉冲策略生成 `⟨5,0,6,false,true⟩ →[.push] ⟨6,1,5,false,true⟩ →[.adopt true] ⟨5,0,6,true,false⟩ →[.push] ⟨6,1,5,true,false⟩ →[.adopt false] s₀`（**零外生 `fresh` 重置**；四态两两互异，全部在 `CanKeep (portTriple cPulse)` 内且保有双端口 `AirGapCut`；`s₀, s₂` 零 `share` 余裕，`s₁, s₃` 零 `base` 余裕） |

#### (g) 过度竞争挤压与自我边界守卫对照（4 条）

| 定理 | 行号 | 类型精义 |
|---|---|---|
| `pressureForcesCaptureOrBreach` | [`L1943`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1943) | `worlds = fun _ _ => True`、`0 < floor`、`0 < minShare`、`expand ≤ pressure`、`regen < rate + shock`、`s.bias ≤ 1`、`s.share < minShare + pressure` → `¬ CanKeep (openOmniTriple c) s`（对任意 `s.base`、`readTheta`、`revTheta`，无法同时守住 `coupledGuard` 与 `bias < 2`） |
| `pressureSqueezeNotOmniCanKeep` | [`L2106`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2106) | 再加 `revTheta ≤ 2` → 串入 `hardLockDrainNotOmniCanKeep`，对**任意 `s.base : Nat`** 否定 `CanKeep (omniTriple c) s` |
| `localCanKeepOfPush` | [`L2190`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2190) | 串行 `worlds`、`minShare ≤ share`、`pressure ≤ expand * (bias + 1)` → 恒 `.push` 永久保持 `CanKeep (localTriple c) s`（$\lambda = 0$，无视宿主崩塌与端口俘获） |
| `selfBoundaryLocalVsCoupledWitness` | [`L2219`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2219) | 同一 `(cSqueeze, s₀)` 守卫对照（非 `Cfg` 单字段翻转）：`CanKeep (localTriple cSqueeze) s₀` 成立而 `¬ CanKeep (omniTriple cSqueeze) s₀`，且 2 步 `.push` 达 `s₂` 保持 `minShare ≤ share = 7` 的同时触发 `readCaptured`、`revCaptured` 与 `base = 3 < 5` |

#### (h) Shape-2 消融（6 条单字段 + 1 条三臂链，均复用 `coupledProcess c`）

| 定理 | 行号 | 唯一改动字段 | 对照结果 |
|---|---|---|---|
| `ablationPressureCalmVsCompetitive` | [`L2250`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2250) | `pressure`（`0` → `1`：`cCalm` vs `cPulse`） | `cCalm` 下 `bias = 0` 恒温器过关；`cPulse` 下无 `.push` 与恒 `.push` 不变集皆空，而 `CanKeep (portTriple cPulse) s₀` 成立 |
| `ablationPressurePulseVsSqueeze` | [`L2273`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2273) | `pressure`（`1` → `2`：`cPulse` vs `cSqueeze`） | `cPulse` 保住 `CanKeep (portTriple)`；`cSqueeze` 连 `CanKeep (omniTriple)` 也失败（对所有 `s.base`） |
| `ablationWorldsStationaryVsShifting` | [`L2286`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2286) | `worlds`（`Eq` → `fun _ _ => True`） | `pressure = 0`、`omni`/`omni`：`cCalmW` 过、`cShift` 败 |
| `ablationSlopeAffordableVsUnaffordable` | [`L2299`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2299) | `slope`（`1` → `2`） | `revPort` 双臂敞开、`pressure = 0`、`omni`/`omni`：`cAfford` 过、`cSteep` 败 |
| `ablationReadThetaOpenVsCaptured` | [`L2324`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2324) | `readTheta`（`3` → `2`） | `revPort` 双臂敞开、`pressure = 0`：双臂均保 `omni`；仅 `cOpen` 保 `port` 与 `AirGapCut .readPort` |
| `ablationRevThetaOpenVsLocked` | [`L2359`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2359) | `revTheta`（`3` → `2`） | `readPort` 双臂敞开且改制负担得起、`pressure = 0`：`cOpen` 保双 `CanKeep`；`cLocked` 双失且全轨迹永久锁死 |
| `ablationRigidityProhibitiveRev` | [`L2396`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L2396) | 3 臂链：`cFlex → cRigid` 仅翻 `rev`（`1→9`），`cRigid → cRigidCalm` 仅翻 `worlds` | `pressure = 0`、`bias = 0`：`cFlex`、`cRigidCalm` 保双 `CanKeep`，`cRigid` 败 `omniTriple` |

---

## 三、「来源 → 转化 → 代价」账本与诚实笨基线对偶检查

| 环节 | 内容 |
|---|---|
| **来源（外生前提，未在模型内推导）** | ① 12 项 `Cfg` 参数（含 `minShare`, `pressure`, `expand`, `readTheta`, `revTheta`）与 `worlds : Bool → Bool → Prop`；② 初态 5 字段（`share`, `bias`, `base`, `align`, `regime`）；③ 显式 `Act` 菜单与目标 `r : Bool`；④ `.adopt` 无条件归零 `bias`；⑤ 转移前 `s.regime` 判定 `shock`；⑥ 线性 `shareAfter := s.share + c.expand * biasAfter s a - c.pressure`；⑦ 4 节点阈值 `writeGraph`；⑧ 守卫选取（`coupledGuard` vs `localGuard`）。无静态机制 `Bool` 开关，无惰性字段。 |
| **转化（严格 `Init` 推演）** | 在单一 `coupledProcess c` 上推出 4 节点写图 `WriteClosure`/`AirGapCut` 等价与门控、双边竞争墙（`zeroBiasNoPushTracesBreach`/`noPushInvariantEmpty` 与 `alwaysPushTracesBreach`/`alwaysPushInvariantEmpty`）、双边脉冲走廊与零重置闭合 4 步循环、过度挤压推离敞开区并连入全局吸收硬锁（`pressureForcesCaptureOrBreach` → `pressureSqueezeNotOmniCanKeep`）、`localGuard` 盲区对照、三堵失败之墙与 7 组消融。 |
| **代价与笨基线对偶检查** | ① `c.pressure = 0` 下 `bias = 0` 恒温器完全复现 `corridorCanKeep`（与 [`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817) 一致）；② `cPulse`（`c.pressure = 1`）下没有任何**恒定动作**、**无 `.push`** 或 **恒 `.keep`** 策略存活，但一个**极简 2 分支无记忆脉冲规则**（`if s.bias = 0 then .push else .adopt r.regime`）已 100% 复现 `pulseCorridorCanKeep`——不需要历史记忆、学习或涌现智能；③ `localGuard`（$\lambda = 0$）下恒 `.push` 拙劣基线即可永久过关，即便宿主已崩溃。 |

---

## 四、明确不证明什么（`Does NOT Prove`）

1. **不把广义竞争压力写成多方战略均衡或内生参数生成**：`pressure`、`expand`、`minShare`、`readTheta`、`revTheta` 与 `worlds` 均是外生给定的 `Cfg` 参数，非多主体互动均衡解。
2. **不宣称“唯一脉冲策略”或“排除其他更聪明策略”**：`pulseCorridorCanKeep` 只证明 2 分支交替脉冲规则足够维持 `CanKeep (portTriple c)`；在松弛参数下可能存在多种其他脉冲周期。
3. **不从动力学推导应当或判定 `localGuard`“在数学上错误”（`独 ⊭`）**：见 [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)。数学只把选择 `localGuard`（$\lambda = 0$）与 `coupledGuard`（$\lambda = 1$）各自对应的后果摆清。
4. **不宣称 `unaffordableRev*` 要求正偏向，或 `hardLockNotOmniCanKeep` / `alwaysKeepDrainTrace` 在每条轨迹上必崩**：均为对抗性 `∃ w₁` / 存在轨迹结论；仅 `zeroBiasNoPushTracesBreach` 与 `alwaysPushTracesBreach` 是全轨迹越界结论。
5. **不改变外部实证现状（`验 ⊭`）**：形式化定理不证明任何现实 AI、组织或生物系统满足其前提；项目 `external-world` 正面对齐干预记录仍为 `0`。
