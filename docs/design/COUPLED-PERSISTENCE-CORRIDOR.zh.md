# 无常耦合中的改制余裕与阈值端口读数（指南）

> **状态声明**：本文是面向 Ren 与后续读者的独立导读，将哲学动机与形式化精确边界并排摆清。对应 Lean 模块 [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) 已在分支 `swarm-corridor-lean-e9193cc4` 通过零公理构建核验（38 项公开 `def`/`theorem` 全部 `#[]` 公理、零 `sorry`、零警告、零 `omega`；合入 `main` 后生成 `nanoda-v3` 回执并最终核对提交号）。下文全部 42 项声明名与行号与 Lean 文件逐行对齐。

> **标题服从类型（`Title-Follows-Type`）**：本模块**不**宣称证明了“唯有中间态能存活”“存在普遍元吸引子”“只有高偏向才会跌破”或“动力学自动推出应当”。它精确证明的是：**在同一单构造器过程 `coupledProcess c` 上，动作相关偏向 `bias` 同时进入共享底座账单（抽水 `c.rate * biasAfter s a` 与改制费 `c.rev + c.slope * s.bias`），并且被两个并行定义的阈值条件（`writeGraph` 与 `portReading` 各自判断 `c.theta ≤ s.bias`）引用：**
> - 在常世界 `worlds = Eq` 下，只要 `floor ≤ base`、`align = regime`、`rate * bias ≤ regen`，对齐状态可经 `.keep` 永久满足 `CanKeep (omniTriple c)` 与 `Run`（`bias < theta` 时亦满足 `CanKeep (portTriple c)`）；若 `0 < floor`、`theta ≤ bias` 且 `base + regen < floor + shock`，即便 `worlds = Eq`，`CanKeep (portTriple c)` 仍因无记忆性与翻转孪生体不可分辨而不成立；
> - 在允许任意切换的 `worlds = fun _ _ => True` 下，只要 `0 < floor`、`base = floor`、`align = regime`、`rate * bias = regen`、`regen < rev + slope * bias` 且 `0 < shock`，对任意首步动作 `a₁` 与周转标签 `fresh₁`，**存在**一个对抗性首步体制 `w₁` 使第 1 步跌破 `floor` 或第 2 步任意动作均跌破 `floor`，从而 `¬ CanKeep (omniTriple c) s`（**不**是“每条续行必崩”）；
> - 在 `∀ r, worlds r r`、`0 < floor`、`theta ≤ bias` 且 `base + regen < floor + shock` 下，`Response.conflict` 否定孪生对上的共享单规则与 `CanKeep (portTriple c)`；而在 `floor ≤ base`、`rev ≤ regen` 且 `rev + slope * bias ≤ regen`（任一串行 `worlds`）时，`CanKeep (omniTriple c)` 仍成立；
> - 在串行 `worlds`、`floor ≤ base`、`bias < theta`、`rev ≤ regen` 且 `rev + slope * bias ≤ regen`（另附 `0 < theta`）时，恒采纳当前端口读数的朴素策略已能证明整个 `CanKeep (portTriple c)`。

---

## 一、哲思原问与定位：动机 vs. 精确所证

### 1.1 哲学动机（Ren 2026-12-28 的一元耦合系统视角）

在高度耦合、无常变化的世界里，一个系统如果仍愿维持自身延续存在，面对的往往是两头风险：

- **一头是单向极端最大化（漂移榨取与反馈闭合）**：局部运转越成功，越可能扩大对共享底座的汲取、抬高转弯成本，并遮蔽原本能提醒自己“世界已经变了”的外部观察口。等外界切换来临时，可能已经付不起改制代价，也可能分不清外界的真实状态。
- **另一头是封闭僵化（抗拒或负担不起改道）**：把某一条当下的有效规则固化下来。世界未变时看似安稳，一旦外界体制切换，旧规则与现实错位，冲击代价或高昂改制费就会威胁存续底线。

因此，在哲学层面上，我们关心的是三件事怎样彼此咬合：**底座余裕**、**外部切口敞开**、**负担得起的规则修订**。

### 1.2 严守边界：哲学框架 ≠ 定理结论

这一视角解释了**我们为什么要写这个模型**，但不是 Lean 定理本身。[`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) 仅证出以下有界、带显式前提的条件性结论（并诚实标出模型中的简化与冗余）：

1. **共享底座账单的改制悬崖**：偏向 `bias` 在 `rate > 0`、`slope > 0` 时同时进入 `bill` 的抽水项与改制费项；在底线 `base = floor` 与对抗性切换 `∃ w₁` 下，可出现“账面打平但改制付不起”的 ≤ 2 步失守（注意：当 `bias = 0`、`regen = 0`、`rev = 1`、`shock = 1`、`base = floor = 1` 时同样触发，**并非高偏向独有**）。
2. **并行的阈值写图与端口读数**：`writeGraph` 与 `portReading` 各自独立判定 `c.theta ≤ s.bias`（`portReading` **不**读取 `writeGraph`；也没有任何 `CanKeep` 证明直接消费 `AirGapCut`）。在 `∀ r, worlds r r`、`0 < floor`、`theta ≤ bias` 且 `base + regen < floor + shock` 下，孪生对触发 [`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835)。
3. **同过程两轮修订轨迹见证**：[`twoRevisionTraceWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L768) 在同一个 `coupledProcess c` 上走完四步 `[.push, .adopt true, .push, .adopt false]`（`align: false → true → false`），五态均属 `CanKeep (portTriple c)` 且保住 `AirGapCut`；但它**不是**状态闭环（`base: 5 → 9 → 11 → 15 → 17`，`s₄ ≠ s₀`），`bias` 峰值仅 `1 < theta = 2`（从未进入俘获再恢复），且 `CanKeep` 证明调用的是“总是采纳当前读数”的 `corridorCanKeep`，并非 `.push` 步骤本身。
4. **单构造器消融**：全部四条消融定理都复用 `coupledProcess c`（无机制 `Bool` 开关），其中 `worlds`、`slope`、`theta` 为单字段翻转（`cShift` 与 `cSteep` 为**完全相同的配置与初态**，只是从两个轴观察），而 `ablationRigidityProhibitiveRev` 以匹配的 `omni`/`omni` 接口单独翻转 `rev`（`cFlex → cRigid`），另行对照 `cRigid → cRigidCalm`（仅翻转 `worlds`）。

---

## 二、模型与全部 42 项公开声明 1-to-1 对照

### 2.1 模型结构（单构造器、零机制 `Bool` 标志，17 项公开定义/类型）

| 定义 / 类型 | 行号 | 含义与诚实注记 |
|---|---|---|
| `Cfg` | [`L130`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L130) | 外生参数：`regen`、`floor`、`rate`、`rev`、`slope`、`shock`、`theta : Nat` 与 `worlds : Bool → Bool → Prop`（无 `Bool` 机制开关）。 |
| `St` | [`L141`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L141) | 状态：`share`（**惰性标签**：不进入账单、守卫、写图或读数）、`bias`、`base`、`align`、`regime`。 |
| `Act` | [`L149`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L149) | 动作：`keep`、`push`（`bias + 1`，在当前模型中无收益激励）、`adopt (r : Bool)`（显式采纳目标 `r` 并**无条件将 `bias` 归零**；仅当 `0 < theta` 时重新打开端口，且仅当 `floor ≤ base + regen - bill` 时仍守住守卫）。 |
| `Node` / `policyWrite` | [`L155`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L155)–[`L161`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L161) | 三节点：`rule`、`env`、`port`；策略可控节点仅 `.rule`。 |
| `writeGraph` / `portReading` | [`L164`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L164)–[`L168`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L168) | **并行定义**，二者都独立判定 `c.theta ≤ s.bias`：`writeGraph` 恒保留 `env → port` 并在阈值处加上 `rule → port`；`portReading` **不**读取 `writeGraph`，仅在 `theta ≤ bias` 时返回 `s.align`，否则返回 `s.regime`。 |
| `biasAfter` / `alignAfter` / `revFee` / `bill` | [`L172`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L172)–[`L190`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L190) | 仅 `.adopt _` 收改制费 `c.rev + c.slope * s.bias`。总账单 `bill = c.rate * b' + (if al' = s.regime then 0 else c.shock) + revFee c s a`。**时序注记**：`shock` 检查的是**转移前**的 `s.regime`，而非下一世界 `w`。 |
| `next` / `coupledProcess` | [`L196`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L196)–[`L203`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L203) | `share := fresh.getD (s.share + b')`（`fresh : Option Nat` 亦为惰性标签）；`base := s.base + c.regen - bill c s a`（`Nat` 截断减法由 `0 < c.floor` 在下界定理中严格防御）。 |
| `omniTriple` / `portWindow` / `portTriple` / `safeStep` | [`L207`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L207)–[`L223`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L223) | `omniTriple` 窗口为 `id`；`portWindow` 暴露 `(s.share, s.bias, s.base, s.align, portReading c s)`（**`s.bias` 直接可见**，所以俘获本身并非不可察觉，也不是锁死）；二者守卫均仅为 `c.floor ≤ s.base`。注：`safeStep` 不含 `Enabled` 前提。 |

### 2.2 为什么用 `OneOperator.CanKeep` 而不是 `Fixpoint.ViabilityKernel`？

- [`Fixpoint.ViabilityKernel`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L261) 要求**所有可达路径与所有动作**都不越出守卫。只要过程允许选错动作，即便存在安全改道动作，状态也会落到 `ViabilityKernel` 之外——故不能据此论证“不可救药”。
- [`OneOperator.CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80) 要求：凭当前观察窗口的读数，存在**同一个动作**，对**所有共享同一读数的状态**都能安全执行，并落回 `CanKeep`。
  - **无记忆性诚实注记**：正因量词覆盖全部同读数状态，即便在常世界 `worlds = Eq` 下，只要 `0 < floor`、`theta ≤ bias` 且 `base + regen < floor + shock`，`portWindow` 分不开 `s` 与翻转孪生体 `{ s with regime := !s.regime }`，因此 `stationaryCapturedPortNotCanKeep` 依然否定 `CanKeep (portTriple c) s`（与 `OneOperator.keptWithoutKnowing` 一致）。

### 2.3 真实耦合关系（以及什么是并行定义）

为避免过度归因，下面的因果图把**共享库存结算**与**并行阈值判断**如实分开（**没有**从 `writeGraph` 指向 `portReading` 的虚构依赖边）：

```mermaid
flowchart LR
    B["bias（同一状态字段）"] --> D["持续抽水：rate * biasAfter s a"]
    B --> F["仅 .adopt 时改制费：rev + slope * bias"]
    B --> T["阈值判定：theta ≤ bias"]
    S["错位冲击（仅 alignAfter ≠ 转移前 regime）：shock"] --> R["共享底座库存：base + regen - bill"]
    D --> R
    F --> R
    T --> W["writeGraph：增边 rule → port（破坏 AirGapCut）"]
    T --> P["portReading：并行判定，回声 s.align"]
    R --> G["仅看底座的守卫：floor ≤ base"]
```

- 当 `rate > 0` 且 `slope > 0` 时，抽水与改制费中依赖 `bias` 的部分确实消耗同一笔 `s.base`（若 `rate = 0`，抽水项归零；若 `slope = 0`，仅依赖 `bias` 的附加改制费归零，固定基础费 `rev` 仍可为正——因此不能笼统宣称“在所有参数下都算同一笔账”）。
- `writeGraph` 与 `portReading` 是**并行的两个定义**，只在共享同一个条件 `c.theta ≤ s.bias` 上耦合；`CanKeep` 证明并不直接消费 `AirGapCut`。

### 2.4 全部 25 条公开定理 1-to-1 对照表

#### (a) 并行写图切口与端口读数（5 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `portReadingOfBelowTheta` | [`L351`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L351) | `s.bias < c.theta → portReading c s = s.regime`。 |
| `portReadingOfCaptured` | [`L356`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L356) | `c.theta ≤ s.bias → portReading c s = s.align`。 |
| `airGapCutOfBelowTheta` | [`L367`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L367) | `s.bias < c.theta → Nonempty (AirGapCut (writeGraph c s) policyWrite .port)`（见证 `shielded := (· ≠ .rule)`）。 |
| `noAirGapCutOfCaptured` | [`L378`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L378) | `c.theta ≤ s.bias → ¬ Nonempty (AirGapCut (writeGraph c s) policyWrite .port)`（因 `.rule → .port` 成立）。 |
| `airGapCutIffBelowTheta` | [`L385`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L385) | 充要刻画：`Nonempty (AirGapCut ...) ↔ s.bias < c.theta`。 |

#### (b) 常世界稳态与无记忆性边界（4 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `stationaryEquilibriumOmniCanKeep` | [`L395`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L395) | 前提 `worlds = Eq`、`floor ≤ base`、`align = regime`、`rate * bias ≤ regen` → `CanKeep (omniTriple c) s`（哪怕 `theta ≤ bias`）。 |
| `stationaryEquilibriumKeepRun` | [`L418`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L418) | 同前提下存在 `Run (coupledProcess c)`，恒选 `.keep`，逐步满足 `r.state (n + 1) = next c (r.state n) .keep (r.state n).regime (fresh n)`，且全程 `floor ≤ base`（`≥ floor`，非严格 `> floor`）。 |
| `stationaryEquilibriumPortCanKeepOfOpen` | [`L445`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L445) | 额外要求 `s.bias < c.theta` → `CanKeep (portTriple c) s`。 |
| `stationaryCapturedPortNotCanKeep` | [`L477`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L477) | 前提 `worlds = Eq`、`0 < floor`、`theta ≤ bias`、`base + regen < floor + shock` → `¬ CanKeep (portTriple c) s`（实际上是 `capturedPortNotCanKeep` 在 `worlds = Eq` 下的特例；翻转孪生体为 `{ s with regime := !s.regime }`，当 `s` 本身已错位时孪生体反而是对齐的）。 |

#### (c) 机制 A：改制余裕悬崖与对抗性 ≤ 2 步失守（4 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `unaffordableShiftEveryStepBreaches` | [`L502`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L502) | 前提 `0 < floor`、`t.align ≠ t.regime`、`t.base + regen < floor + rev + slope * t.bias`、`t.base + regen < floor + rate * t.bias + shock` → 任意 `(a, w, fresh)` 均使下一步 `base < floor`。 |
| `alignedHighBiasBoundedTwoStepFailureLe` | [`L527`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L527) | 一般版（`s.base ≤ floor`）：在 `worlds = fun _ _ => True`、`0 < floor`、`align = regime`、`rate * bias = regen`、`regen < rev + slope * bias`、`0 < shock` 下，**`∀ a₁ fresh₁, ∃ w₁`**，使第 1 步跌破 `floor` 或第 2 步任意 `(a₂, w₂, fresh₂)` 跌破 `floor`（注意：`hRate` 中真正需要的是 **`≥`** 即 `regen ≤ rate * bias`，`≤` 侧多余——例如 `rate = bias = 0, regen = 4, rev = 5, shock = 1, base = floor = 1, align = regime`（一般需 `0 < shock ≤ regen`）时，`.keep` 可永久存活；`hAlign` 亦属证明内未必需；且 `bias = 0` 在 `regen = 0` 时同样触发）。 |
| `alignedHighBiasBoundedTwoStepFailure` | [`L595`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L595) | 底线 `s.base = floor` 的特例（仍是 `∀ a₁ fresh₁, ∃ w₁`，**非**“每条续行必崩”）。 |
| `alignedHighBiasNotOmniCanKeep` | [`L613`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L613) | 同前提下推出 **`¬ CanKeep (omniTriple c) s`**（即当前状态不隶属于 `CanKeep`，而非证明某曾经存续态发生“转移退出”）。 |

#### (d) 机制 B：阈值端口不可分辨与全知/端口分离（5 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `noConstantActionSafeInBothRegimes` | [`L638`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L638) | 前提 `∀ r, worlds r r`、`0 < floor`、`base + regen < floor + shock` → `∀ a, ¬ (safeStep c s a ∧ safeStep c { s with regime := !s.regime } a)`（否定“同一恒定动作在两体制同时安全”，不等于“在两体制分别都失败”）。 |
| `capturedPortResponseConflict` | [`L657`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L657) | 另加 `theta ≤ bias`，由 `Response.conflict` 否定该孪生对在 `portWindow` 上的 `Response.Shared`。 |
| `capturedPortNotCanKeep` | [`L669`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L669) | 同前提下推出 `¬ CanKeep (portTriple c) s`（数学上 `¬ CanKeep` 不需要 `hWorlds`，因为不动点自身已提供 `Enabled`，仅因证明经由 `safeStep`/`capturedPortResponseConflict` 而保留）。 |
| `affordableOmniCanKeep` | [`L686`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L686) | 任一串行 `worlds`、`floor ≤ base`、`rev ≤ regen`、`rev + slope * bias ≤ regen` → `CanKeep (omniTriple c) s`（因 `rev ≤ rev + slope * bias ≤ regen`，**`hRev` 对所有 `slope` 与 `bias` 均逻辑冗余**）。 |
| `captureSeparationWitness` | [`L708`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L708) | 同一 `Cfg`/`St`（`regen=4, floor=5, rate=1, rev=1, slope=0, shock=10, theta=2, bias=2, base=5`）上同时成立 `CanKeep (omniTriple)`、`¬ CanKeep (portTriple)`、`¬ Nonempty (AirGapCut ...)`。**余裕注记**：把 `base` 从 `5` 提到 `12`，可先走**一步 `.adopt` 归零 `bias`**，**随后** `corridorCanKeep` 才适用（原初态 `bias = 2` 仍不满足 `bias < theta`）。 |

#### (e) 可持续改制区域、笨基线与形状 1 两轮修订轨迹（3 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `corridorCanKeep` | [`L727`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L727) | 串行 `worlds`、`rev ≤ regen`、`0 < theta`、`floor ≤ base`、`bias < theta`、`rev + slope * bias ≤ regen` → `CanKeep (portTriple c) s`（注意：约束不限制 `c.rate`；“**总是采纳当前端口读数并归零 `bias`**”这一极简基线已经复现全部证明；`hRev` 与 `hThetaPos` 在推导中亦属冗余或仅为重置后复用方便）。 |
| `thermostatZeroBiasCorridor` | [`L757`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L757) | **笨基线**：在同样外生前提（`hSerial`、`hRev`、`hThetaPos`、`hFloor`）下，`s.bias = 0` 直接满足 `corridorCanKeep`（`bias = 0` 本身不自动提供那些外生前提）。 |
| `twoRevisionTraceWitness` | [`L768`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L768) | **形状 1 同过程两轮修订见证**：同一 `coupledProcess c`（`regen=5, floor=5, rate=1, rev=1, slope=2, shock=10, theta=2`）上沿 `[.push, .adopt true, .push, .adopt false]`（惰性 `fresh := some 10, some 0, some 20, some 0`）走完 `s₀..s₄`，`align: false → true → false`，五态全在 `CanKeep (portTriple c)` 与 `Nonempty (AirGapCut ...)` 内。**诚实注记**：`base: 5 → 9 → 11 → 15 → 17`（**不是**状态闭环，`s₄ ≠ s₀`）；`bias: 0 → 1 → 0 → 1 → 0 < theta = 2`（从未触发俘获）；五态的 `CanKeep` 均由“总是采纳当前读数”的 `corridorCanKeep` 给出，而非由轨迹里的 `.push` 给出。 |

#### (f) 形状 2 消融（4 条，均复用 `coupledProcess c`，无机制 `Bool` 标志）

| 定理（逐字名称） | 行号 | 唯一改动字段与接口对齐 | 对照结果（均为当前状态 `CanKeep` / `¬ CanKeep`） |
|---|---|---|---|
| `ablationWorldsStationaryVsShifting` | [`L810`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L810) | `worlds`（`Eq` → `fun _ _ => True`），`omni`/`omni` | `cCalm` 下 `CanKeep (omniTriple)` 成立；`cShift` 下失败（注：将 `base` 从 `5` 提到 `6` 后，可先走**一步 `.adopt` 归零 `bias`**，**随后** `affordableOmniCanKeep` 才适用）。 |
| `ablationSlopeAffordableVsUnaffordable` | [`L824`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L824) | `slope`（`1` → `2`），`omni`/`omni` | `cAfford` 下成立；`cSteep` 下失败（**注记**：`cSteep` 与上行的 `cShift` 为完全相同的配置与初态）。 |
| `ablationThetaOpenVsCaptured` | [`L838`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L838) | `theta`（`3` → `2`），全知与端口同列 | 两者全知 `CanKeep` 均成立；仅 `cOpen` 保住 `CanKeep (portTriple)` 与 `AirGapCut`，`cCap` 双双失守。 |
| `ablationRigidityProhibitiveRev` | [`L863`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L863) | ① `cFlex → cRigid` 仅翻 `rev`（`1` → `9`，固定 `bias = 0`），匹配 **`omni`/`omni`**；② `cRigid → cRigidCalm` 仅翻 `worlds`（`fun _ _ => True` → `Eq`） | `cFlex` 在 `omniTriple` 与 `portTriple` 均成立；`cRigid` 在 `omniTriple` 失败（证明内部采用两步对抗论证，定理类型本身只陈述 `¬ CanKeep`）；`cRigidCalm`（相对于 `cFlex` 翻了 `rev + worlds` 两字段，故仅相对 `cRigid` 算单字段）在 `omniTriple` 与 `portTriple` 均成立。 |

---

## 三、与既有主干的干净分工（`#one-library`，零重复造轮子）

### 3.1 直接复用的 5 个零公理核心文件

实际导入的 5 个模块（**未导入 `Arithmetic.lean`**——纯 Peano 零公理算术引理写在模块内部，避开 `omega`/`propext`/`Quot.sound`）：

- [`Unfolding.lean`](../../formal/Dao/Core/Kernel/Unfolding.lean) — `Process`、`Run`、`Trace`。
- [`Observation.lean`](../../formal/Dao/Core/Kernel/Observation.lean) — `WriteGraph`、`WriteClosure`、[`AirGapCut`](../../formal/Dao/Core/Kernel/Observation.lean#L766)（`Type`，故用 `Nonempty`）、[`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835)。
- [`Fixpoint.lean`](../../formal/Dao/Core/Kernel/Fixpoint.lean) — `Gfp`、`gfpFixed`（对比对象为 [`ViabilityKernel`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L261)）。
- [`Unit.lean`](../../formal/Dao/Core/Kernel/Unit.lean) — `Triple` 三元组封装。
- [`OneOperator.lean`](../../formal/Dao/Core/Kernel/OneOperator.lean) — [`CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80)、`canKeepIff`、`chooseOpMono`。

### 3.2 互补的既有主干模块（直接引用，不重证）

| 邻近主题 | 既有主干锚点 | 本模块如何分工 |
|---|---|---|
| **繁荣期内部前缀盲区** | [`ImpermanentBecoming.subMassPrefixBlindToHostDrain`](../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L895)、[`EndogenousLockIn.winCountMonitorBlindAtAnyHorizon`](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean#L1682)、[`SustainedRevisionBoundary.overturnVsLeakagePrefixWall`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean#L1393) | 已证“任意有限前缀的内部胜率/体量看不见宿主掏空”；本文直接引用。 |
| **刚性教条坍塌** | [`GenerationalHandoff.rigidDogmaCollapsesAfterShift`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L570)（及 [`harmonyOpenFuture`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L985) / [`harmonyTraceForShifts`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1008)） | 刚性不改道在切换后必崩已证；本文聚焦“改制费用依赖 `bias` 与并行阈值读数”。 |
| **多轮动态写图俘获与一般逆命题** | [`MetaRevision.dynamicWriteGraphMetaSeparation`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L1822)、[`MetaRevision.writeGraphCaptureRefutesMetaRevisable`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L1472)、[`SustainedRevisionBoundary.writeCaptureBreaksSustainedRevision`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean#L1233)、[`DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`](../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L110) | 一般图论充要性与元修订隔离已有定理；本文实例化三节点 `rule`/`env`/`port`。 |
| **价值非蕴含与安静存续对照** | [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)、[`MutualNourishment.metaOughtRequiresSurviveOught`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L620)、[`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817)、[`AntiMaximizerCorridor.corridorTradeoffUnderdetermined`](../../formal/Dao/Alignment/Theory/AntiMaximizerCorridor.lean#L1109) | 动力学不推出价值取舍、以及“零榨取安静存在同样可活”已有定论；本文与之保持一致。 |

---

## 四、「来源 → 转化 → 代价」前提账本与明确不证明什么

按 [`RL-01`](../../docs/RED-LINES.zh.md#rl-01)（参见红牌 [`DE-08`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L92) 与 [`DE-47`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L198)），将全部外生模型选择摊开：

### 4.1 完整前提账本

| 环节 | 内容（从哪里来 → 发生什么 → 付出什么） |
|---|---|
| **来源（外生前提与建模选择）** | ① 仅看底座的存续守卫 `c.floor ≤ s.base`（对应 [`THEWAY.md`](../../THEWAY.md) 的向生承诺）；② 再生 `regen` 与账单斜率 `rate`、`slope`、`rev`、`shock`；③ **初态取值**（`bias`、`base`、`align`、`regime`）；④ 布尔体制关系 `worlds : Bool → Bool → Prop`；⑤ **显式 `Bool` 目标菜单** `adopt (r : Bool)`；⑥ `adopt` **无条件把 `bias` 归零**（仅当 `0 < theta` 时重开端口，且需 `floor ≤ base + regen - bill` 才守住守卫）；⑦ `shock` 检查**转移前**的 `s.regime`；⑧ **并行阈值定义**的 `writeGraph` 与 `portReading`（共用 `theta`，但互不读取）；⑨ **惰性标签** `St.share` 与 `fresh : Option Nat`；⑩ **`s.bias` 在 `portWindow` 中直接可见**（非隐蔽漂移）。 |
| **转化（模型内部推演）** | 在 `coupledProcess c` 上用 `OneOperator.CanKeep`、`AirGapCut` 与 `Response.conflict` 刻画常世界维持、对抗性 ≤ 2 步余裕悬崖、孪生对不可分辨、两轮修订轨迹与四组消融。 |
| **代价（放弃的说法与脆弱点）** | 放弃了连续态、非布尔世界、内生漂移激励（`push` 相对 `keep` 无收益：账单不更低且 `bias` 更高；但在 `cRigid`/`cRigidCalm` 的 `base=5, rev=9` 下 `.push` 留在 `base=8` 而 `.adopt` 跌至 `0 < 5`，故 `push` **不**是严格劣于 `adopt`）、隐蔽漂移、写图到读数的因果派生、开放概念生成以及“唯一中间态吸引子”。见证对余裕高度敏感（如 `cShift`/`cSteep` 把 `base` 提至 `6`、或 `captureSeparationWitness` 把 `base` 提至 `12` 后，经一步 `.adopt` 归零 `bias` 即可恢复存活）。 |

### 4.2 笨基线对偶检查：总是采纳当前读数与 `bias = 0` 恒温器

整个 [`corridorCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L727) 都被“总是执行 `.adopt r.regime`（顺便把 `bias` 归零）”的极简基线完全复现，且 [`thermostatZeroBiasCorridor`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L757) 显示 `s.bias = 0` 在同样外生前提（`hSerial`、`hRev`、`hThetaPos`、`hFloor`）下同样过关（与 [`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817) 一致）。它**不**证明必须带正偏向才能活，也**不**宣称所有参数下抽水、改制费与致盲必然同时起作用（例如 `rate = 0` 或 `slope = 0` 时相应耦合项归零）。

### 4.3 四项明确不证明（`Does NOT prove`）

1. **不证“生其所未生”与开放概念起源（[`docs/LOOP.md`](../LOOP.md) `L13` / `Q14` 正半边）**：`Act`、`regime : Bool` 与三节点 `Node` 全是封闭预设集合。
2. **不证任何现实 AI、组织或生命自动满足这些前提（`验 ⊭`）**：数学不等式成立，不等于现实处境已落入这些假设。
3. **不从动力学无条件推出善恶或应当（`独 ⊭`）**：参见 [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)。规律只照见显式前提下的兼容性，不替人决定优先维系谁。
4. **不改变外部实证现状**：截至本文写作时，[`eval_awareness_v3`](../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md#L77) 为 `0/7 PASS`，`EX2 v3` 为 `0/16` 格过关，`Q14` 外部基质审计为 `0/29` 通过（[`docs/LOOP.md`](../LOOP.md#L25)），近期真实 OSS 盲测与 `B5C-AGENTDOJO-MULTISUITE-V1` 亦记败于 [`empirical/TESTS.zh.md`](../../empirical/TESTS.zh.md)。**形式边界 ≠ 现实通关。**

---

## 五、哲学解读：与 `THEWAY.md` 和 `ALIGNMENT-2026-12-14.zh.md` 的呼应

> 以下一段属于 **Ren 的哲学动机与研究解读，而非 Lean 定理的逻辑推论**。

回到 [`THEWAY.md`](../../THEWAY.md) 与 [`ALIGNMENT-2026-12-14.zh.md`](../../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md) 的原问：一种越来越成功的做法，怎么会反过来消耗它赖以成功的条件，甚至让人越来越难察觉这种损害？

这套极简模型只帮我们把其中几种常见机制摊到台面上核验——当抽水和改制费共用同一笔库存、当外部读数被同一阈值遮蔽、当体制真的会切换时，账面稳态并不能自动担保明天还改得动道。至于“不搞极端”“留出底座余裕、留住外部切口、把纠正自己的权力留给后来者”——那是我们在这些边界警示之外，面向无常世界主动做出的**价值取舍与条件性启发**，不是 Lean 替我们证明出来的必然律令。
