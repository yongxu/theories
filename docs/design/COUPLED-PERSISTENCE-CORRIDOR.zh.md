# 无常耦合中的改制余裕与延续走廊（指南）

> **状态声明**：本文是面向 Ren 与后续读者的独立导读，将哲学动机与形式化精确边界并排摆清。对应 Lean 模块 [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) 已在分支 `swarm-corridor-lean-e9193cc4`（提交 `8959c6cd48`）通过零公理构建核验（38 项公开 `def`/`theorem` 全部 `#[]` 公理、零 `sorry`、零警告、零 `omega`），下文定理名与行号与该提交逐行对齐。

> **标题服从类型（`Title-Follows-Type`）**：本模块**不**宣称证明了“唯有中间态能存活”“存在普遍元吸引子”或“动力学自动推出应当”。它证明的是一个更窄、可核验的条件性结论：**在同一过程构造器 `coupledProcess c` 下，内生偏向 `bias` 同时推高抽水、抬高改制费用、并桥接三节点动态写图封闭外部切口；在常世界（`worlds := Eq`）中，只要 `rate * bias ≤ regen`，对齐状态可在全知窗口下无限维持（切口敞开时亦可在端口窗口下维持），但一旦允许体制切换（`worlds := fun _ _ => True`）且位于底线 `base = floor`、改制费超过再生 `regen < rev + slope * bias` 且 `0 < shock`，即便是全知者在 ≤ 2 步内也会失守；在切口被俘获（`theta ≤ bias`）且错位冲击击穿余裕时，端口窗口因 `Response.conflict` 失守而全知窗口仍可存活；相反，当切口敞开且改制可负担时，规则可在包含个体周转的同过程轨迹上反复修订。**

---

## 一、哲思原问与定位：动机 vs. 精确所证

### 1.1 哲学动机（Ren 2026-12-28 的一元耦合系统视角）

在高度耦合、无常变化的世界里，如果一个系统想要维持自身延续存在，它面对的是同一张因果网的两头风险：

- **一头是单向极端最大化（漂移榨取与写闭包自锁）**：局部运转越成功，越容易扩大对共享底座的汲取、抬高改头换面的成本，并顺手接管原本能提醒自己“世界已经变了”的外部观察口。等外界切换来临时，要么手里已经付不起改制代价，要么眼里只剩自己写进端口的回声。
- **另一头是封闭僵化（抗拒改道）**：把某一条当下的有效规则锁成永久教条。世界未变时看似安稳省心，一旦外界体制切换，旧规则与现实持续错位，冲击代价或高昂改制费会掏空底座。

因此，在无常之中延续存在，往往需要同时守住三件事：**底座余裕**（付得起下一次转弯）、**外部切口敞开**（看得见世界真变了）、**负担得起的可逆修订**（来得及改道，而不依赖某一批具体个体永不退场）。

### 1.2 严守边界：哲学框架 ≠ 定理结论

这一视角解释了**我们为什么要造这个模型**，但不是定理本身。Lean 无法形式化“世界”“生命”或“应当”；[`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) 精确证明的是其中最紧凑、无冗余、非拼盘的条件性数学核：

1. **内生漂移耗尽改制余裕**：同一个偏向度 `bias` 推高持续抽水 `rate * b'`，并把改制费抬高到 `rev + slope * bias`——二者消耗的是**同一笔共享底座库存 `base`**。
2. **写图俘获致盲**：同一个 `bias` 跨过阈值 `theta` 时，会在动态写图里打开 `rule → port` 边，摧毁 `AirGapCut`，令端口观察退化成旧规则自己的回声。
3. **同过程两周期周转走廊**：在同一台 `coupledProcess c` 上，以包含个体周转（`fresh`）的四步转移 `[.push, .adopt true, .push, .adopt false]` 完成两轮修订并回到初态条件（形状 1：安全且同一过程上再次放行）。
4. **单字段四重消融**：在同一构造器 `coupledProcess c` 下不换结构、不设机制 `Bool` 开关，依次仅改动单一具名字段（`worlds`、`slope`、`theta`、`rev`），对照各条件各自的因果作用（形状 2）。
5. **盲恒定规则冲突**：在紧余裕且外部端口被俘获（`theta ≤ bias`）的配对体制状态上，显式带目标的动作 `adopt (r : Bool)` 触发 [`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835)，否定 `portWindow` 上的共享单规则 `Response.Shared` 与 `CanKeep (portTriple c)`。

---

## 二、模型与核心定理 1-to-1 对照

### 2.1 模型结构（单构造器、零机制 `Bool` 标志）

整个形式化建立在单一参数结构 `Cfg` 与单一过程构造器 `coupledProcess c` 上（共 17 项公开定义）：

| 定义 / 类型 | 行号 | 含义与作用 |
|---|---|---|
| `Cfg` | [`L107`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L107) | 外生参数：`regen`、`floor`、`rate`、`rev`、`slope`、`shock`、`theta : Nat` 与世界演进关系 `worlds : Bool → Bool → Prop`（无 `Bool` 机制开关）。 |
| `St` | [`L118`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L118) | 状态：`share`（谱系/周转标签）、`bias`（当前偏向度）、`base`（共享底座库存）、`align`（当前规则对齐体制）、`regime`（外部真实体制）。 |
| `Act` | [`L126`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L126) | 动作：`keep`（保持）、`push`（偏向加 `1`）、`adopt (r : Bool)`（显式采纳目标体制 `r` 并将偏向归零）。不用自动对齐 `regime` 的无参 `revise`，以防单动作通吃两体制令 `Response.conflict` 失效。 |
| `Node` / `policyWrite` | [`L132`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L132)–[`L138`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L138) | 三节点写图：`rule`、`env`、`port`；策略可控节点仅 `.rule`。 |
| `writeGraph` / `portReading` | [`L141`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L141)–[`L145`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L145) | 边 `u → port` 恒含 `env → port`；仅当 `c.theta ≤ s.bias` 时额外出现 `rule → port`。端口读数在被俘获时回声 `s.align`，敞开时透传 `s.regime`。 |
| `biasAfter` / `alignAfter` / `revFee` / `bill` | [`L149`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L149)–[`L167`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L167) | 动作后偏向与对齐；改制费仅 `.adopt _` 收 `c.rev + c.slope * s.bias`；总账单 `bill = c.rate * b' + (if al' = s.regime then 0 else c.shock) + revFee c s a`。 |
| `next` / `coupledProcess` | [`L173`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L173)–[`L179`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L179) | 一步更新：`share := fresh.getD (s.share + b')`，`base := s.base + c.regen - bill c s a`；`c.worlds s.regime w` 与可选周转标签 `fresh : Option Nat` 直接发生在 `step` 内。 |
| `omniTriple` / `portWindow` / `portTriple` / `safeStep` | [`L183`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L183)–[`L199`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L199) | `omniTriple` 以 `id` 为窗口；`portWindow` 暴露 `(s.share, s.bias, s.base, s.align, portReading c s)`；二者守卫均为 `c.floor ≤ s.base`。`safeStep` 为单步守卫与所有后继守卫均成立。 |

### 2.2 为什么用 `OneOperator.CanKeep` 而不是 `Fixpoint.ViabilityKernel`？

两者问的**量词不一样**：

- [`Fixpoint.ViabilityKernel`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L261)（“不变核”）问的是：**“不管未来每一步怎么选动作，是不是所有可达轨迹都永远不掉出安全线？”** 只要过程里**允许**发呆或误操作，即便存在安全改道动作，状态也会被判在外面。因此“不在 `ViabilityKernel` 里”不能证明不可逆坍塌。
- [`OneOperator.CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80) 问的是：**“凭当前观察窗口的读数，是否存在同一个动作，对所有眼下读数相同的状态都能安全执行、并落回还能继续稳住的区域？”**
  - 在 `omniTriple` 下 `CanKeep` 失败，才是**连全知者也救不回来**的余裕耗尽；
  - 在 `portTriple` 下 `CanKeep` 失败而 `omniTriple` 下仍存活，才是**因写图俘获致盲而失去规避能力**。
  - **诚实细节（无记忆性）**：正因为 `CanKeep` 要对**所有共享同一读数的状态**同时成立，即便在常世界 `worlds := Eq` 下，只要处于被俘获区 `c.theta ≤ s.bias` 且错位冲击足够大（`s.base + c.regen < c.floor + c.shock`），`portTriple` 的读数分不开 `{ s with regime := !s.regime }`，因此 `stationaryCapturedPortNotCanKeep` 依然否定 `CanKeep (portTriple c) s`（与 `OneOperator.keptWithoutKnowing` 一致）。

### 2.3 为什么这不是“拼盘”？——共享同一笔库存的三重耦合

旧方案常把常数 `extractRate > regen`（哪怕 `bias = 0` 也干涸）和静态免疫开关 `portShieldCap : Option Nat` 拼在一起。这里 `bias` 是**同一个状态字段**，同时咬合三条因果通道，且前两条吃的是**同一笔共享底座库存 `base`**：

```mermaid
flowchart LR
    B["bias（同一状态字段）"] --> D["持续抽水：rate * biasAfter s a"]
    B --> F["改制费：rev + slope * bias"]
    B --> T["阈值判定：theta ≤ bias"]
    D --> R["共享底座库存：base + regen - bill"]
    F --> R
    T --> W["写图边：rule → port（破坏 AirGapCut）"]
    W --> P["端口读数 portReading 退化为 align 回声"]
    R --> G["存续守卫：floor ≤ base"]
```

因此，即便在 `worlds := Eq`、`rate * bias = regen` 的常世界稳态里账面打平（且 `omniTriple` 确可无限 `.keep` 维持），只要 `regen < rev + slope * bias` 且位于底线 `base = floor`，一旦体制可能切换，系统就付不起下一次转弯的账单，且在 `theta ≤ bias` 时连外部切换本身也被 `rule → port` 回声遮蔽。

### 2.4 全部 25 条公开定理 1-to-1 对照表

#### (a) 写图切口与端口读数（5 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `portReadingOfBelowTheta` | [`L327`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L327) | `s.bias < c.theta → portReading c s = s.regime`（敞开时透传真实体制）。 |
| `portReadingOfCaptured` | [`L332`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L332) | `c.theta ≤ s.bias → portReading c s = s.align`（俘获时回声自身规则）。 |
| `airGapCutOfBelowTheta` | [`L343`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L343) | `s.bias < c.theta → Nonempty (AirGapCut (writeGraph c s) policyWrite .port)`（见证 `shielded := (· ≠ .rule)`）。 |
| `noAirGapCutOfCaptured` | [`L354`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L354) | `c.theta ≤ s.bias → ¬ Nonempty (AirGapCut (writeGraph c s) policyWrite .port)`（`.rule → .port` 破坏切口）。 |
| `airGapCutIffBelowTheta` | [`L361`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L361) | 精确充要刻画：`Nonempty (AirGapCut ...) ↔ s.bias < c.theta`。 |

#### (b) 常世界稳态与无记忆性诚实边界（4 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `stationaryEquilibriumOmniCanKeep` | [`L370`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L370) | `worlds = Eq`、`floor ≤ base`、`align = regime`、`rate * bias ≤ regen` 时，哪怕 `theta ≤ bias` 仍成立 `CanKeep (omniTriple c) s`。 |
| `stationaryEquilibriumKeepRun` | [`L392`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L392) | 在相同条件下存在任意周转序列 `fresh : Nat → Option Nat` 的无限恒 `.keep` 运行 `Run (coupledProcess c)`。 |
| `stationaryEquilibriumPortCanKeepOfOpen` | [`L418`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L418) | 额外要求 `s.bias < c.theta` 时，常世界稳态亦落入 `CanKeep (portTriple c) s`。 |
| `stationaryCapturedPortNotCanKeep` | [`L449`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L449) | **无记忆性注记**：即使 `worlds = Eq`，只要 `0 < floor`、`theta ≤ bias` 且 `base + regen < floor + shock`，`¬ CanKeep (portTriple c) s`（端口分不开错位孪生体）。 |

#### (c) 机制 A：内生改制余裕悬崖（4 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `unaffordableShiftEveryStepBreaches` | [`L474`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L474) | 已错位且同时跌破改制悬崖与冲击悬崖时，任意动作 `a`、世界 `w`、周转 `fresh` 都在 1 步内跌破 `c.floor`。 |
| `alignedHighBiasBoundedTwoStepFailureLe` | [`L496`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L496) | 一般版（`s.base ≤ c.floor`）：切换世界 `fun _ _ => True` 下，从对齐稳态 `rate * bias = regen`（且 `regen < rev + slope * bias`、`0 < shock`）出发，无论选何动作 `a₁` 与周转 `fresh₁`，存在 `w₁` 使第 1 步即跌破或第 2 步全动作跌破。 |
| `alignedHighBiasBoundedTwoStepFailure` | [`L561`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L561) | 在底线 `s.base = c.floor` 上的 ≤ 2 步必败特例。 |
| `alignedHighBiasExitsOmniscientCanKeep` | [`L578`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L578) | 由上推出 `¬ CanKeep (omniTriple c) s`：**连全知者也守不住**。 |

#### (d) 机制 B：写图俘获致盲与全知/端口分离（5 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `portBlindConstantRuleFailsBothRegimes` | [`L602`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L602) | `∀ r, worlds r r`、`0 < floor`、`base + regen < floor + shock` 时，无恒定动作 `a` 能同时在 `s` 与 `{ s with regime := !s.regime }` 上 `safeStep`。 |
| `capturedPortResponseConflict` | [`L620`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L620) | `theta ≤ bias` 时直接调用 `Response.conflict` 否定该孪生对在 `portWindow` 上的 `Response.Shared`。 |
| `capturedPortExitsCanKeep` | [`L631`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L631) | 由上推出 `¬ CanKeep (portTriple c) s`。 |
| `affordableOmniCanKeep` | [`L647`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L647) | 任一串行 `worlds` 下，只要 `rev ≤ regen` 且 `rev + slope * s.bias ≤ regen`，全知者靠 `.adopt u.regime` 永久满足 `CanKeep (omniTriple c) s`。 |
| `captureSeparationWitness` | [`L669`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L669) | 同一 `Cfg`/`St`（`regen=4, floor=5, rate=1, rev=1, slope=0, shock=10, theta=2, bias=2`）上见证：全知 `CanKeep` 成立、端口 `CanKeep` 失败、`AirGapCut` 不存在。 |

#### (e) 走廊、笨基线与形状 1 两周期周转（3 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `corridorCanKeep` | [`L685`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L685) | 串行 `worlds`、`rev ≤ regen`、`0 < theta`、`floor ≤ base`、`bias < theta`、`rev + slope * bias ≤ regen` 时，成立 `CanKeep (portTriple c) s`。 |
| `thermostatZeroBiasCorridor` | [`L713`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L713) | **笨基线**：`s.bias = 0` 的恒温器同样满足 `corridorCanKeep`（正偏向并非存续必要条件）。 |
| `twoCycleTurnoverCorridorWitness` | [`L722`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L722) | **形状 1 同过程两周期见证**：在 `regen=5, floor=5, rate=1, rev=1, slope=2, shock=10, theta=2` 上沿 `[.push, .adopt true, .push, .adopt false]`（周转 `fresh := some 10, some 0, some 20, some 0`）走完 `s₀..s₄`，五态全在 `CanKeep (portTriple c)` 与 `Nonempty (AirGapCut ...)` 内，并回到 `share=0, bias=0, align=false, regime=false, floor ≤ base`。 |

#### (f) 形状 2 单字段四重消融（4 条）

| 定理（逐字名称） | 行号 | 唯一改动字段 | 对照结果 |
|---|---|---|---|
| `ablationWorldsStationaryVsShifting` | [`L763`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L763) | `worlds`（`Eq` → `fun _ _ => True`） | 高偏向对齐态在 `cCalm` 下 `CanKeep (omniTriple)` 成立；在 `cShift` 下失败。 |
| `ablationSlopeAffordableVsUnaffordable` | [`L776`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L776) | `slope`（`1` → `2`） | `cAfford` 下 `CanKeep (omniTriple)` 成立；仅把改制斜率翻到 `2` 即在 `cSteep` 下失败。 |
| `ablationThetaOpenVsCaptured` | [`L789`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L789) | `theta`（`3` → `2`） | 两者全知 `CanKeep` 均成立；仅 `cOpen` 保住 `CanKeep (portTriple)` 与 `AirGapCut`，`cCap` 双双失守。 |
| `ablationRigidityProhibitiveRev` | [`L810`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L810) | `rev`（`1` → `9`，固定 `bias = 0`） | `cFlex` 过关；僵化且常世界 `cRigidCalm` 在全知与端口窗口下均可永久维持；但僵化遇切换 `cRigid` 在 ≤ 2 步内失守 `CanKeep (omniTriple)`（先 `.keep` 省下 `+4` 再生得 `base=9`，第 2 步仍 `9 + 4 = 13 < 5 + 9 = 14`）。 |

---

## 三、与既有主干的干净分工（`#one-library`，零重复造轮子）

本模块只补上既有主干尚未形式化的耦合核（偏向依赖抽水 + 同库存支付改制费 + 同阈值动态写图俘获），不重复证明邻近定理。

### 3.1 直接复用的 5 个零公理核心文件

实际导入的 5 个模块（**未导入 `Arithmetic.lean`**——纯 Peano 零公理算术引理直接写在文件内部，以避开 `omega`/`propext`/`Quot.sound`）：

- [`Unfolding.lean`](../../formal/Dao/Core/Kernel/Unfolding.lean) — `Process`、`Run`、`Trace`。
- [`Observation.lean`](../../formal/Dao/Core/Kernel/Observation.lean) — `WriteGraph`、`WriteClosure`、[`AirGapCut`](../../formal/Dao/Core/Kernel/Observation.lean#L766)（`Type`，故用 `Nonempty`）、[`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835)。
- [`Fixpoint.lean`](../../formal/Dao/Core/Kernel/Fixpoint.lean) — `Gfp`、`gfpFixed` 框架（对比对象为 [`ViabilityKernel`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L261)）。
- [`Unit.lean`](../../formal/Dao/Core/Kernel/Unit.lean) — `Triple` 三元组封装。
- [`OneOperator.lean`](../../formal/Dao/Core/Kernel/OneOperator.lean) — [`CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80)、`canKeepIff`、`chooseOpMono`。

### 3.2 互补的既有主干模块（直接引用，不重证）

| 邻近主题 | 既有主干锚点 | 本模块如何分工 |
|---|---|---|
| **繁荣期内部前缀盲区** | [`ImpermanentBecoming.subMassPrefixBlindToHostDrain`](../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L895)、[`EndogenousLockIn.winCountMonitorBlindAtAnyHorizon`](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean#L1682)、[`SustainedRevisionBoundary.overturnVsLeakagePrefixWall`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean#L1393) | 已证“任意有限前缀的内部胜率/体量看不见宿主掏空”；本文直接引用。 |
| **刚性教条坍塌** | [`GenerationalHandoff.rigidDogmaCollapsesAfterShift`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L570)（及 [`harmonyOpenFuture`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L985) / [`harmonyTraceForShifts`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1008)） | 刚性不改道在切换后必崩已证；本文聚焦“为何改道会变得付不起且看不见”。 |
| **多轮动态写图俘获与一般逆命题** | [`MetaRevision.dynamicWriteGraphMetaSeparation`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L1822)、[`MetaRevision.writeGraphCaptureRefutesMetaRevisable`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L1472)、[`SustainedRevisionBoundary.writeCaptureBreaksSustainedRevision`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean#L1233)、[`DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`](../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L110) | 一般图论充要性与元修订隔离已有定理；本文实例化三节点 `rule`/`env`/`port` 并把 `theta` 绑在同一个 `bias` 上。 |
| **价值非蕴含与安静存续对照** | [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)、[`MutualNourishment.metaOughtRequiresSurviveOught`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L620)、[`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817)、[`AntiMaximizerCorridor.corridorTradeoffUnderdetermined`](../../formal/Dao/Alignment/Theory/AntiMaximizerCorridor.lean#L1109) | 动力学不推出价值取舍、以及“零榨取安静存在同样可活”已有定论；本文与之保持一致。 |

---

## 四、「来源 → 转化 → 代价」前提账本与明确不证明什么

按 [`RL-01`](../../docs/RED-LINES.zh.md#rl-01)（参见红牌 [`DE-08`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L92) 与 [`DE-47`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L198)），将全部外生前提与所得边界明示如下：

### 4.1 前提账本

| 环节 | 内容（从哪里来 → 发生什么 → 付出什么） |
|---|---|
| **来源（外生前提）** | ① 存续守卫 `c.floor ≤ s.base`（对应 [`THEWAY.md`](../../THEWAY.md) 的向生承诺）；② 再生 `c.regen` 与抽水/改制斜率 `c.rate`、`c.slope`、`c.rev`；③ 体制切换关系 `c.worlds : Bool → Bool → Prop`；④ 切口阈值 `c.theta`；⑤ 错位冲击 `c.shock`。 |
| **转化（模型内部推演）** | 在同一笔共享库存 `s.base` 与同一构造器 `coupledProcess c` 下，用 `OneOperator.CanKeep`、`AirGapCut` 与 `Response.conflict` 分别刻画常世界维持、改制余裕悬崖、写图俘获致盲、两周期周转走廊及四组单字段消融。 |
| **代价（放弃的说法）** | 放弃了连续态、一般非布尔世界、开放维度/新概念生成以及“唯一中间态吸引子”等强结论；所有翻转都显式依赖参数不等式。 |

### 4.2 笨基线对偶检查：`bias = 0` 的恒温器也能活

定理 [`thermostatZeroBiasCorridor`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L713) 显式证得：在同样假设下，`s.bias = 0` 的零抽水恒温器同样满足 `corridorCanKeep`（与 [`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817) 一致）。因此本模块**不**宣称“必须带正榨取才能存续”——它只证明：**一旦系统带着正 `bias` 运转，持续抽水、改制账单上升与逼近致盲阈值算的是同一笔账。**

### 4.3 四项明确不证明（`Does NOT prove`）

1. **不证“生其所未生”与开放概念起源（[`docs/LOOP.md`](../LOOP.md) `L13` / `Q14` 正半边）**：`Act`（`keep` / `push` / `adopt r`）、`regime : Bool` 与三节点 `Node` 全是封闭预设集合。
2. **不证任何现实 AI、组织或生命自动满足这些前提（`验 ⊭`）**：数学不等式成立，不等于现实处境已经落入这些假设。
3. **不从动力学无条件推出善恶或应当（`独 ⊭`）**：参见 [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)。规律照见“若欲维系 `floor ≤ base`，何种耦合会把路走窄”，却不替人决定优先维系谁。
4. **不改变外部实证现状**：截至本文写作时，[`eval_awareness_v3`](../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md#L77) 为 `0/7 PASS`，`EX2 v3` 为 `0/16` 格过关，`Q14` 外部基质审计为 `0/29` 通过（[`docs/LOOP.md`](../LOOP.md#L25)），近期真实 OSS 盲测与 `B5C-AGENTDOJO-MULTISUITE-V1` 亦记败于 [`empirical/TESTS.zh.md`](../../empirical/TESTS.zh.md)。**形式边界 ≠ 现实通关。**

---

## 五、与 `THEWAY.md` 和 `ALIGNMENT-2026-12-14.zh.md` 的呼应

回到 [`THEWAY.md`](../../THEWAY.md) 与 [`ALIGNMENT-2026-12-14.zh.md`](../../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md) 的起点：一种越来越成功的做法，怎么会反过来消耗它赖以成功的条件，甚至让人越来越难察觉这种损害？

这套极简模型给出的回答很克制：**不搞极端，不是从外面加给系统的道德枷锁，而是一元耦合系统在无常世界里若仍愿延续存在时的条件理性。** 留出付得起转弯的底座余裕，留着没被自己接管的外部切口，让后来者仍能看清风向、负担得起改道——这是“向生而行”在这套最小数学语言里露出的真实约束。至于我们愿不愿意为此放慢、留余地、把纠正自己的权力留给后来者，数学替不了我们点头，那是我们自己的取舍。
