# 无常耦合中的改制余裕、写图切口因果与硬锁（v2 指南）

> **状态声明**：本文是面向 Ren 与后续读者的独立导读，将哲学动机与形式化精确边界并排摆清。对应 Lean 模块 [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)（v2，1397 行，56 项公开声明：4 个类型 + 52 个 `def`/`theorem`/`instance`，全部 `#[]` 零公理、零 `sorry`、零警告、零 `omega`，基于提交 `bf1c5b3b1a`）正待 Wave-3 Opus 5.6 + Astra 6.3 两阶段冷读（Two-Pass Cold-Read），合入 `main` 后刷新 `nanoda-v3` 回执与索引。下文全部 56 项声明名与 `#L...` 行号均与 v2 源文件逐行对齐。

> **标题服从类型（`Title-Follows-Type`）**：本模块**不**宣称证明了“唯有中间态能存活”“存在普遍元吸引子”“只有高偏向才会跌破”“漂移必会自发发生”或“动力学自动推出应当”。它精确证明的是：**在同一单构造器过程 `coupledProcess c` 上，动作相关偏向 `bias` 同时进入共享底座账单（抽水 `c.rate * biasAfter s a` 与改制费 `c.rev + c.slope * s.bias`），并且驱动一个 4 节点动态写图 `writeGraph c s`（`.rule`、`.env`、`.readPort`、`.revPort`）上的两个解耦阈值（`readTheta` 与 `revTheta`）：**
> - **真正的 `WriteClosure` / `AirGapCut` 因果链**：`readCaptured c s := WriteClosure (writeGraph c s) policyWrite .readPort` 直接决定 `portReading` 是否回声 `s.align`（`portReadingOfAirGapCut` 直接消费 [`Observation.airgapCutPreservesExternalPassthrough`](../../formal/Dao/Core/Kernel/Observation.lean#L781)）；`revCaptured c s := WriteClosure (writeGraph c s) policyWrite .revPort` 直接在 `coupledProcess.step` 的 `admitAct` 中禁用 `.adopt _`；`corridorCanKeep` 显式推导并消费**两条** `AirGapCut` 见证，`affordableOmniCanKeep` 显式推导并消费 `.revPort` 的 `AirGapCut` 见证。
> - **三堵相互独立、不可混淆的失败之墙**：
>   1. **墙 1 — 改制余裕悬崖（Affordability Cliff）**：在 `worlds = fun _ _ => True`、`0 < floor`、`base = floor`、`align = regime`、`rate * bias = regen`、`regen < rev + slope * bias` 且 `0 < shock` 下，对每个容许首步 `a₁` 与任意 `fresh₁`，**存在**对抗性下一体制 `w₁` 使第 1 步跌破 `floor` 或第 2 步任意 `next` 续行跌破 `floor`，从而 `¬ CanKeep (omniTriple c) s`（**不**是“每条续行必崩”；不要求 `0 < bias`、`readCaptured` 或 `revCaptured`，`bias = 0` 且 `regen < rev` 时同样触发）。
>   2. **墙 2 — 认识盲区（Epistemic Blindness，`readTheta ≤ bias < revTheta`）**：在 `∀ r, worlds r r`、`0 < floor`、`readCaptured c s` 且 `base + regen < floor + shock` 下，[`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835) 否定孪生对 `(s, { s with regime := !s.regime })` 上一切单步安全（`safeStep`，含 `Enabled`）的端口规则与 `CanKeep (portTriple c) s`；而在 `bias < revTheta`、`rev ≤ regen`、`floor ≤ base` 与精确余裕 `floor + (rev + slope * bias) ≤ base + regen`（任一串行 `worlds`）下，`CanKeep (omniTriple c) s` 依然成立（`captureSeparationWitness` 展示 `readTheta = 2 ≤ bias = 2 < revTheta = 3`）。
>   3. **墙 3 — 真正的硬元吸引子锁死（True Hard Meta-Attractor Lock，`revTheta ≤ bias`）**：一旦 `revCaptured c s` 成立，`.adopt _` 在 `coupledProcess.step` 中被禁用，沿**所有**有限 `Trace (coupledProcess c) s as t`（任意动作序列、任意 `worlds`、任意外生 `fresh` 标签周转）恒保持 `s.bias ≤ t.bias`、`t.align = s.align`、`revCaptured c t` 与 `¬ Nonempty (AirGapCut ... .revPort)`；在 `worlds = fun _ _ => True`、`0 < floor`、`base = floor`、`align = regime`、`rate * bias = regen` 且 `0 < shock` 下，**即便 `rev` 与 `slope` 完全负担得起**，仍强制一切容许续行在 ≤ 2 步内跌破 `floor`，否定 `CanKeep (omniTriple c) s` 与 `CanKeep (portTriple c) s`。
> - **常世界与精确余裕走廊**：常世界 `worlds = Eq` 下，只要 `floor ≤ base`、`align = regime`、`rate * bias ≤ regen`，`.keep` 可永久满足 `CanKeep (omniTriple c)` 与 `Run`（`bias < readTheta` 时亦满足 `CanKeep (portTriple c)`，即使 `revPort` 已锁死）。在串行 `worlds`、`rev ≤ regen`、`floor ≤ base`、`bias < readTheta`、`bias < revTheta` 与精确余裕 `floor + (rev + slope * bias) ≤ base + regen` 下，恒采纳当前读数 `r.regime` 的朴素策略已证出整个 `CanKeep (portTriple c) s`（并在 `twoCycleStateWitness` 中给出真正首尾重合的 4 步状态闭环 `s₄ = s₀`）。

---

## 一、哲思原问与定位：动机 vs. 精确所证

### 1.1 哲学动机（Ren 2026-12-28 的一元耦合系统视角）

在高度耦合、无常变化的世界里，一个系统如果仍愿维持自身延续存在，面对的往往是多头风险：

- **一头是单向极端最大化（漂移榨取与写图闭合）**：局部运转越成功，越可能扩大对共享底座的汲取、抬高转弯成本，并先后闭合原本用来感知外界变化的读取切口（`.readPort`）与用来执行自我改制的修订切口（`.revPort`）。等外界切换来临时，可能付不起改制代价、分不清外界的真实状态，甚至彻底丧失执行 `.adopt` 的入口。
- **另一头是封闭僵化（抗拒或负担不起改道）**：把某一条当下的有效规则固化下来。世界未变时看似安稳，一旦外界体制切换，旧规则与现实错位，冲击代价或高昂改制费就会威胁存续底线。

因此，在哲学层面上，我们关心的是三件事怎样彼此咬合：**底座余裕**、**双切口敞开（读与改）**、**负担得起的规则修订**。

### 1.2 严守边界：哲学框架 ≠ 定理结论

这一视角解释了**我们为什么要写这个模型**，但不是 Lean 定理本身。[`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) 仅证出以下有界、带显式前提的条件性结论（并诚实标出模型中的简化与外生项）：

1. **写图切口真正接入语义（区别于 v1 的并行判断）**：v2 不再让 `writeGraph` 与 `portReading` 各自独立判阈值，而是把 4 节点 `writeGraph` 上的 `WriteClosure` 分别直接接到 `portReading`（`.readPort`）与 `coupledProcess.step` 的 `admitAct`（`.revPort`）。
2. **三堵失败之墙彼此可分离**：通过解耦的 `readTheta` 与 `revTheta`，模型把“**付不起**”（墙 1，经济余裕悬崖）、“**看不清但全知者仍能改**”（墙 2，`readTheta ≤ bias < revTheta`）、以及“**即使付得起且看得清也被禁改**”（墙 3，`revTheta ≤ bias`）干净地拆开证明。
3. **真正的 4 步状态闭环见证（`twoCycleStateWitness`）**：[`twoCycleStateWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1164) 在同一个 `coupledProcess c` 上沿 `[.push, .adopt true, .push, .adopt false]` 走完 `s₀ → s₁ → s₂ → s₃ → s₄ = s₀`（含 `share` 经外生 `fresh := some 0` 复位），四态两两互异，全数位于 `CanKeep (portTriple c)` 内且同时保留两条 `AirGapCut`（`s₁` 与 `s₃` 处于**零精确余裕**）。但注意：`bias` 峰值仅 `1 < readTheta = revTheta = 2`，并未进入俘获再恢复；且 `CanKeep` 仍由“总是采纳当前读数”的 `corridorCanKeep` 给出。
4. **单构造器消融（4 条单字段 + 1 条三臂链）**：全部 5 条消融定理都复用 `coupledProcess c`（无机制 `Bool` 开关）：分别单字段翻转 `worlds`、`slope`（双臂 `revPort` 均敞开）、`readTheta`（双臂 `revPort` 均敞开）、`revTheta`（双臂 `readPort` 均敞开且改制负担得起），以及三臂链 `ablationRigidityProhibitiveRev`（`cFlex → cRigid` 仅翻 `rev`，匹配 `omni`/`omni`；`cRigid → cRigidCalm` 仅翻 `worlds`）。

---

## 二、模型、真实因果链与全部 56 项公开声明 1-to-1 对照

### 2.1 模型结构（单构造器、零机制 `Bool` 标志，22 项公开类型/`def`/`instance`）

| 公开声明 | 行号 | 含义与诚实注记 |
|---|---|---|
| `Cfg` | [`L163`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L163) | 外生参数：`regen`、`floor`、`rate`、`rev`、`slope`、`shock`、`readTheta`、`revTheta : Nat` 与 `worlds : Bool → Bool → Prop`（无 `Bool` 机制开关）。 |
| `St` | [`L175`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L175) | 状态：`share`（**惰性标签**：不进入账单、守卫、写图、准入或读数）、`bias`、`base`、`align`、`regime`。 |
| `Act` | [`L183`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L183) | 动作：`keep`、`push`（`bias + 1`，模型内无收益激励）、`adopt (r : Bool)`（显式采纳目标 `r` 并**无条件将 `bias` 归零**；仅在 `¬ revCaptured c s` 时准入）。 |
| `Node` | [`L189`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L189) | 四节点：`.rule`、`.env`、`.readPort`、`.revPort`（将读俘获与改制锁死解耦）。 |
| `policyWrite` | [`L196`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L196) | 策略可控节点仅 `.rule`。 |
| `writeGraph` | [`L200`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L200) | `.env` 恒写入 `.readPort` 与 `.revPort`；`.rule` 当且仅当 `c.readTheta ≤ s.bias` 写入 `.readPort`，当且仅当 `c.revTheta ≤ s.bias` 写入 `.revPort`。 |
| `readCaptured` | [`L206`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L206) | `WriteClosure (writeGraph c s) policyWrite .readPort`。 |
| `revCaptured` | [`L210`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L210) | `WriteClosure (writeGraph c s) policyWrite .revPort`（硬锁定义）。 |
| `biasAfter` | [`L214`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L214) | `.keep => s.bias`、`.push => s.bias + 1`、`.adopt _ => 0`。 |
| `alignAfter` | [`L220`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L220) | `.keep/.push => s.align`、`.adopt r => r`。 |
| `revFee` | [`L226`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L226) | 仅 `.adopt _` 收改制费 `c.rev + c.slope * s.bias`。 |
| `bill` | [`L232`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L232) | `c.rate * b' + (if al' = s.regime then 0 else c.shock) + revFee c s a`。**时序注记**：`shock` 检查的是**转移前**的 `s.regime`，而非下一世界 `w`。 |
| `next` | [`L238`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L238) | `share := fresh.getD (s.share + b')`（`fresh : Option Nat` 亦为外生惰性标签）；`base := s.base + c.regen - bill c s a`（`Nat` 截断减法在下界定理中由 `0 < c.floor` 严格防御）。 |
| `admitAct` | [`L245`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L245) | `.keep/.push => True`；`.adopt _ => ¬ revCaptured c s`（等价于 `.revPort` 仍保有 `AirGapCut`）。 |
| `coupledProcess` | [`L253`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L253) | 单构造器 `Process St Act`：`step s a t := admitAct c s a ∧ ∃ w fresh, c.worlds s.regime w ∧ t = next c s a w fresh`。 |
| `omniTriple` | [`L259`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L259) | 全知观察三元组（`window := id`，守卫 `c.floor ≤ s.base`）。 |
| `safeStep` | [`L266`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L266) | 单步安全谓词：`c.floor ≤ s.base ∧ Enabled (coupledProcess c) s a ∧ ∀ t, step s a t → c.floor ≤ t.base`（v2 已补上 `Enabled`）。 |
| `decReadCaptured` | [`L522`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L522) | 经 `readCapturedIff` 给出的可计算 `Decidable (readCaptured c s)` 实例。 |
| `decRevCaptured` | [`L528`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L528) | 经 `revCapturedIff` 给出的可计算 `Decidable (revCaptured c s)` 实例。 |
| `portReading` | [`L535`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L535) | **直接按 `readCaptured c s` 分支**：若已俘获则回声 `s.align`，否则忠实输出 `s.regime`。 |
| `portWindow` | [`L539`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L539) | 暴露 `(s.share, s.bias, s.base, s.align, portReading c s)`（**`s.bias` 直接可见**，所以俘获并非不可察觉）。 |
| `portTriple` | [`L543`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L543) | 端口观察三元组（`window := portWindow c`，守卫 `c.floor ≤ s.base`）。 |

### 2.2 为什么用 `OneOperator.CanKeep` 而不是 `Fixpoint.ViabilityKernel`？

- [`Fixpoint.ViabilityKernel`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L261) 要求**所有可达路径与所有动作**都不越出守卫。只要过程允许选错动作，即便存在安全改道动作，状态也会落到 `ViabilityKernel` 之外——故不能据此论证“不可救药”。
- [`OneOperator.CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80) 要求：凭当前观察窗口的读数，存在**同一个动作**，对**所有共享同一读数的状态**都能安全执行，并落回 `CanKeep`。
  - **无记忆性诚实注记**：正因量词覆盖全部同读数状态，即便在常世界 `worlds = Eq` 下，只要 `0 < floor`、`readCaptured c s` 且 `base + regen < floor + shock`，`portWindow` 分不开 `s` 与翻转孪生体 `{ s with regime := !s.regime }`，因此 `stationaryCapturedPortNotCanKeep` 依然否定 `CanKeep (portTriple c) s`（与 [`OneOperator.keptWithoutKnowing`](../../formal/Dao/Core/Kernel/OneOperator.lean#L231) 一致）。

### 2.3 真实因果图（4 节点 `WriteGraph` → `WriteClosure` / `AirGapCut` → 读数与准入）

v2 消除了旧版“并行阈值定义”的断层：`readCaptured` 与 `revCaptured` 均经由 `WriteClosure` 与 `Observation.airgapCutPreservesExternalPassthrough` 直接门控运行语义与核心证明：

```mermaid
flowchart LR
    B["bias（同一状态字段）"] --> D["持续抽水：rate * biasAfter s a"]
    B --> F["仅 .adopt 时改制费：rev + slope * bias"]
    B --> G4["4 节点 writeGraph<br/>.rule, .env, .readPort, .revPort"]
    S["错位冲击（alignAfter ≠ 转移前 regime）：shock"] --> R["共享底座库存：base + regen - bill"]
    D --> R
    F --> R
    R --> GUARD["仅看底座的守卫：floor ≤ base"]
    G4 --> RC["readCaptured<br/>WriteClosure ... .readPort<br/>(readTheta ≤ bias)"]
    G4 --> VC["revCaptured<br/>WriteClosure ... .revPort<br/>(revTheta ≤ bias)"]
    RC --> RCUT["readAirGapCutIff<br/>via airgapCutPreservesExternalPassthrough"]
    VC --> VCUT["revAirGapCutIff<br/>via airgapCutPreservesExternalPassthrough"]
    RC --> PR["portReading（直接分支）<br/>portReadingOfAirGapCut"]
    VC --> AD["admitAct (.adopt _)<br/>直接门控 coupledProcess.step"]
    PR --> PT["portTriple / Response.conflict"]
    AD --> CP["coupledProcess"]
    CP --> CK["corridorCanKeep 消费双 AirGapCut<br/>affordableOmniCanKeep 消费 .revPort AirGapCut"]
    PT --> CK
    GUARD --> CK
```

- 当 `rate > 0` 且 `slope > 0` 时，抽水与依赖 `bias` 的附加改制费消耗同一笔 `s.base`（若 `rate = 0`，抽水归零；若 `slope = 0`，仅依赖 `bias` 的附加改制费归零，固定基础费 `rev` 仍可为正）。
- `readCaptured` 与 `revCaptured` 各自对应独立的 `AirGapCut` 等价定理，并分别直接门控读数保真度与 `.adopt _` 动作准入。

### 2.4 全部 34 条公开定理 1-to-1 对照表

#### (a) 4 节点写图切口与 `portReading` 因果（7 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `readCapturedIff` | [`L432`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L432) | `readCaptured c s ↔ c.readTheta ≤ s.bias`。 |
| `revCapturedIff` | [`L450`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L450) | `revCaptured c s ↔ c.revTheta ≤ s.bias`。 |
| `readAirGapCutIff` | [`L469`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L469) | `Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort) ↔ ¬ readCaptured c s`（正向直接用 `airgapCutPreservesExternalPassthrough`）。 |
| `revAirGapCutIff` | [`L496`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L496) | `Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort) ↔ ¬ revCaptured c s`（正向直接用 `airgapCutPreservesExternalPassthrough`）。 |
| `portReadingOfAirGapCut` | [`L550`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L550) | 任意 `.readPort` 的 `AirGapCut` 见证直接推出 `portReading c s = s.regime`。 |
| `portReadingOfCaptured` | [`L557`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L557) | `readCaptured c s → portReading c s = s.align`。 |
| `portReadingOfBelowReadTheta` | [`L562`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L562) | `s.bias < c.readTheta → portReading c s = s.regime`（经 `readAirGapCutIff` 与 `portReadingOfAirGapCut` 证出）。 |

#### (b) 墙 3：真正的硬元吸引子锁死（`revTheta ≤ bias`，6 条）

> **核心特征**：一旦 `revCaptured c s` 成立，`.adopt _` 在 `coupledProcess.step` 中被禁用，**无论 `rev` 与 `slope` 多便宜**、无论 `fresh` 如何周转、无论走多少步，都无法在模型内重新打开 `.revPort` 或更改 `align`。

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `hardLockPersistsAcrossTraces` | [`L590`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L590) | 任意有限 `Trace (coupledProcess c) s as t` 均保持 `s.bias ≤ t.bias`、`t.align = s.align`、`revCaptured c t` 与 `¬ Nonempty (AirGapCut (writeGraph c t) policyWrite .revPort)`。 |
| `hardLockEveryStepBreaches` | [`L614`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L614) | 错位且 `t.base + c.regen < c.floor + c.rate * t.bias + c.shock`、`0 < c.floor`、`revCaptured c t` 时，每个容许单步均跌破 `c.floor`（与 `rev`/`slope` 无关）。 |
| `hardLockBoundedTwoStepFailureLe` | [`L633`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L633) | 一般版（`s.base ≤ c.floor`）：`worlds = fun _ _ => True`、`0 < floor`、`align = regime`、`rate * bias = regen`、`0 < shock`、`revCaptured c s` 下，每个容许首步（`a₁ = .keep ∨ a₁ = .push`）与任意 `fresh₁` 均**存在** `w₁`，使 `revCaptured` 维持且第 2 步任意容许转移必跌破 `c.floor`。 |
| `hardLockBoundedTwoStepFailure` | [`L691`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L691) | 底线 `s.base = c.floor` 的特例（同样与 `rev`/`slope` 无关）。 |
| `hardLockNotOmniCanKeep` | [`L710`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L710) | 同前提下直接否定 **`CanKeep (omniTriple c) s`**（全知者也救不回）。 |
| `hardLockNotPortCanKeep` | [`L736`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L736) | 由 `hardLockNotOmniCanKeep` 经 `canKeepOmniOfPort` 直接否定 `CanKeep (portTriple c) s`。 |

#### (c) 常世界稳态与维持运行（3 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `stationaryEquilibriumOmniCanKeep` | [`L749`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L749) | `worlds = Eq`、`floor ≤ base`、`align = regime`、`rate * bias ≤ regen` → `CanKeep (omniTriple c) s`（即便双端口均已俘获）。 |
| `stationaryEquilibriumKeepRun` | [`L772`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L772) | 同前提下对任意外生 `fresh : Nat → Option Nat` 存在恒选 `.keep` 的无穷 `Run (coupledProcess c)`，全程保持 `floor ≤ base`（`≥`，非严格 `>`）、`bias = s.bias` 与 `align = regime`。 |
| `stationaryEquilibriumPortCanKeepOfOpen` | [`L799`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L799) | 另加 `s.bias < c.readTheta` → `CanKeep (portTriple c) s`（证明中显式用 `readAirGapCutIff` 与 `portReadingOfAirGapCut`；即使 `.revPort` 已锁死亦成立）。 |

#### (d) 墙 1：改制余裕悬崖与对抗性 ≤ 2 步失守（4 条）

> **核心特征**：经济上“账面打平但改制付不起”。对抗性 **`∃ w₁`**（**不**是“每条续行必崩”）；不要求 `0 < s.bias`、`readCaptured` 或 `revCaptured`（例如 `bias = 0`、`regen = 0`、`rev = 1`、`shock = 1`、`base = floor = 1` 时同样触发）。

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `unaffordableShiftEveryStepBreaches` | [`L835`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L835) | `0 < floor`、`t.align ≠ t.regime`、`t.base + regen < floor + rev + slope * t.bias`、`t.base + regen < floor + rate * t.bias + shock` → 任意 `(a, w, fresh)` 下 `(next c t a w fresh).base < c.floor`。 |
| `alignedHighBiasBoundedTwoStepFailureLe` | [`L861`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L861) | 一般版（`s.base ≤ floor`）：`worlds = fun _ _ => True`、`0 < floor`、`align = regime`、`rate * bias = regen`、`regen < rev + slope * bias`、`0 < shock` 下，`∀ a₁ fresh₁, admitAct c s a₁ → ∃ w₁`，使第 1 步跌破 `floor` 或第 2 步任意 `(a₂, w₂, fresh₂)` 的 `next` 跌破 `floor`（注：`hRate` 的 `≤` 侧未用到，真正需要的是 `regen ≤ rate * bias`）。 |
| `alignedHighBiasBoundedTwoStepFailure` | [`L930`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L930) | 底线 `s.base = c.floor` 的特例（仍是 `∀ a₁ fresh₁, admitAct c s a₁ → ∃ w₁`，**非**“每条续行必崩”）。 |
| `alignedHighBiasNotOmniCanKeep` | [`L948`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L948) | 同前提下否定 `CanKeep (omniTriple c) s`（对**所有** `readTheta` 与 `revTheta` 均成立；陈述的是“非隶属”，而非“曾经存续后转移退出”）。 |

#### (e) 墙 2：认识盲区（`readTheta ≤ bias < revTheta`）与全知/端口分离（6 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `noConstantActionSafeInBothRegimes` | [`L975`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L975) | `∀ r, worlds r r`、`0 < floor`、`base + regen < floor + shock` → `∀ a, ¬ (safeStep c s a ∧ safeStep c { s with regime := !s.regime } a)`（否定“同一恒定动作在两体制同时安全”，不等于“在两体制分别都失败”）。 |
| `capturedPortResponseConflict` | [`L1003`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1003) | 另加 `readCaptured c s`，由 [`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835) 否定孪生对在 `portWindow` 上的 `Response.Shared`。 |
| `capturedPortNotCanKeep` | [`L1015`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1015) | 由 `capturedPortResponseConflict` 推出 `¬ CanKeep (portTriple c) s`（`hWorlds` 因经由 `safeStep` / `Response.conflict` 论证而保留）。 |
| `stationaryCapturedPortNotCanKeep` | [`L1032`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1032) | `capturedPortNotCanKeep` 在 `worlds = Eq` 下的特例（与 [`OneOperator.keptWithoutKnowing`](../../formal/Dao/Core/Kernel/OneOperator.lean#L231) 一致）。 |
| `affordableOmniCanKeep` | [`L1041`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1041) | 任一串行 `worlds`、`floor ≤ base`、`s.bias < c.revTheta`、`rev ≤ regen` 与**精确余裕** `floor + (rev + slope * bias) ≤ base + regen` → `CanKeep (omniTriple c) s`（证明中显式推导并消费 `.revPort` 的 `AirGapCut`）。 |
| `captureSeparationWitness` | [`L1073`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1073) | 具象见证（`regen=4, floor=5, rate=1, rev=1, slope=0, shock=10, readTheta=2, revTheta=3, bias=2, base=5`）：**`readTheta = 2 ≤ bias = 2 < revTheta = 3`**，同时满足 `CanKeep (omniTriple)`、`¬ CanKeep (portTriple)`、`¬ Nonempty (AirGapCut ... .readPort)` 与 `Nonempty (AirGapCut ... .revPort)`。 |

#### (f) 精确余裕走廊、笨基线与真正闭环 2-周期见证（3 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `corridorCanKeep` | [`L1102`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1102) | 串行 `worlds`、`rev ≤ regen`、`floor ≤ base`、`bias < readTheta`、`bias < revTheta` 与**精确余裕** `floor + (rev + slope * bias) ≤ base + regen` → `CanKeep (portTriple c) s`（`c.rate` 无约束；证明显式推导并消费**两条** `AirGapCut`——`.readPort` 经 `portReadingOfAirGapCut`，`.revPort` 经 `enabledAdoptOfAirGapCut`；策略即恒执行 `.adopt r.regime` 并在第 1 步将 `bias` 归零）。 |
| `thermostatZeroBiasCorridor` | [`L1148`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1148) | **笨基线**：在 `hSerial`、`hRev`、`0 < readTheta`、`0 < revTheta`、`hFloor` 下，`s.bias = 0` 直接满足 `corridorCanKeep`（与 [`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817) 一致）。 |
| `twoCycleStateWitness` | [`L1164`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1164) | **形状 1 真正状态闭环见证（`s₄ = s₀`）**：同一 `coupledProcess c`（`regen=3, floor=5, rate=1, rev=2, slope=3, shock=6, readTheta=2, revTheta=2`）上沿 `[.push, .adopt true, .push, .adopt false]` 走出完整 2-周期： `s₀ = ⟨0,0,5,false,false⟩` → `s₁ = ⟨10,1,7,false,true⟩` → `s₂ = ⟨0,0,5,true,true⟩` → `s₃ = ⟨20,1,7,true,false⟩` → `s₄ = s₀`（`share` 经外生 `fresh := some 0` 复位）。**四态两两互异**，全数在 `CanKeep (portTriple c)` 内且同时保留两条 `AirGapCut`；`s₁` 与 `s₃` 精确卡在**零余裕** `5 + (2 + 3 * 1) = 7 + 3 = 10`。诚实注记：`bias` 峰值仅 `1 < 2`（未进入俘获再恢复），且 `CanKeep` 证明由总是采纳读数的 `corridorCanKeep` 给出。 |

#### (g) 形状 2 消融（4 条单字段 + 1 条三臂链，均复用 `coupledProcess c`）

| 定理（逐字名称） | 行号 | 唯一改动字段与接口对齐 | 对照结果（均为当前状态 `CanKeep` / `¬ CanKeep`） |
|---|---|---|---|
| `ablationWorldsStationaryVsShifting` | [`L1230`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1230) | `worlds`（`Eq` → `fun _ _ => True`），`omni`/`omni`（`bias = 2 < readTheta = revTheta = 3`，双端口敞开） | `cCalm` 下 `CanKeep (omniTriple)` 成立；`cShift` 下失败（`cShift` 与下行的 `cSteep` 完全相同；若将 `base` 从 `5` 提到 `6`，则精确余裕 `5 + 5 = 6 + 4` 成立，`affordableOmniCanKeep` 直接适用）。 |
| `ablationSlopeAffordableVsUnaffordable` | [`L1244`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1244) | `slope`（`1` → `2`），`omni`/`omni`（**显式证出双臂均 `¬ revCaptured`**，隔离经济余裕为唯一阻断项） | `cAfford` 下成立；`cSteep` 下失败（`cSteep` 与上行的 `cShift` 为同一配置与初态）。 |
| `ablationReadThetaOpenVsCaptured` | [`L1268`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1268) | `readTheta`（`3` → `2`），双臂 `revPort` 均敞开（`bias = 2 < revTheta = 3`） | 双臂均保留 `CanKeep (omniTriple)` 与 `AirGapCut .revPort`；仅 `cOpen` 保住 `CanKeep (portTriple)` 与 `AirGapCut .readPort`，`cCap` 双双失守。 |
| `ablationRevThetaOpenVsLocked` | [`L1305`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1305) | `revTheta`（`3` → `2`），双臂 `readPort` 均敞开且**显式证出 `rev + slope * bias = 1 ≤ regen = 4`**（负担得起） | `cOpen` 保住 `omniTriple`、`portTriple` 与 `AirGapCut .revPort`；`cLocked` 双双失守，且对所有有限 `Trace (coupledProcess cLocked) s as t` 永久保持 `revCaptured`、`t.align = s.align` 与无 `AirGapCut .revPort`。 |
| `ablationRigidityProhibitiveRev` | [`L1343`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1343) | ① `cFlex → cRigid` 仅翻 `rev`（`1` → `9`，`bias = 0`），匹配 **`omni`/`omni`**；② `cRigid → cRigidCalm` 仅翻 `worlds`（`fun _ _ => True` → `Eq`），匹配 **`omni`/`omni`** | `cFlex` 在 `omniTriple` 与 `portTriple` 均成立；`cRigid` 在 `omniTriple` 失败（证明内部走两步对抗论证，定理类型仅陈述 `¬ CanKeep`）；`cRigidCalm`（相对 `cFlex` 翻了两字段，仅相对 `cRigid` 算单字段）在 `omniTriple` 与 `portTriple` 均成立。 |

---

## 三、与既有主干的干净分工（`#one-library`，零重复造轮子）

### 3.1 直接复用的 5 个零公理核心文件

实际导入的 5 个模块（**未导入 `Arithmetic.lean`**——纯 Peano 零公理算术引理写在模块内部，避开 `omega`/`propext`/`Quot.sound`）：

- [`Unfolding.lean`](../../formal/Dao/Core/Kernel/Unfolding.lean) — `Process`、`Run`、`Trace`。
- [`Observation.lean`](../../formal/Dao/Core/Kernel/Observation.lean) — `WriteGraph`、`WriteClosure`、[`AirGapCut`](../../formal/Dao/Core/Kernel/Observation.lean#L766)（`Type`，故用 `Nonempty`）、[`airgapCutPreservesExternalPassthrough`](../../formal/Dao/Core/Kernel/Observation.lean#L781)、[`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835)。
- [`Fixpoint.lean`](../../formal/Dao/Core/Kernel/Fixpoint.lean) — `Gfp`、`gfpFixed`（对比对象为 [`ViabilityKernel`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L261)）。
- [`Unit.lean`](../../formal/Dao/Core/Kernel/Unit.lean) — `Triple` 三元组封装。
- [`OneOperator.lean`](../../formal/Dao/Core/Kernel/OneOperator.lean) — [`CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80)、`canKeepIff`、`chooseOpMono`（无记忆性对照 [`keptWithoutKnowing`](../../formal/Dao/Core/Kernel/OneOperator.lean#L231)）。

### 3.2 互补的既有主干模块（直接引用，不重证）

| 邻近主题 | 既有主干锚点 | 本模块如何分工 |
|---|---|---|
| **繁荣期内部前缀盲区** | [`ImpermanentBecoming.subMassPrefixBlindToHostDrain`](../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L895)、[`EndogenousLockIn.winCountMonitorBlindAtAnyHorizon`](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean#L1682)、[`SustainedRevisionBoundary.overturnVsLeakagePrefixWall`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean#L1393) | 已证“任意有限前缀的内部胜率/体量看不见宿主掏空”；本文直接引用。 |
| **刚性教条坍塌** | [`GenerationalHandoff.rigidDogmaCollapsesAfterShift`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L570)（及 [`harmonyOpenFuture`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L985) / [`harmonyTraceForShifts`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1008)） | 刚性不改道在切换后必崩已证；本文聚焦“改制费依赖 `bias`”与“4 节点双切口因果”。 |
| **多轮动态写图俘获与一般逆命题** | [`MetaRevision.DynamicWriteGraphMetaWitness.dynamicWriteGraphMetaSeparation`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L1822)、[`MetaRevision.writeGraphCaptureRefutesMetaRevisable`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L1472)、[`SustainedRevisionBoundary.writeCaptureBreaksSustainedRevision`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean#L1233)、[`DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`](../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L110) | 一般图论充要性与元修订隔离已有定理；本文实例化 4 节点 `rule`/`env`/`readPort`/`revPort` 并接入 `portReading` 与 `admitAct`。 |
| **价值非蕴含与安静存续对照** | [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)、[`MutualNourishment.metaOughtRequiresSurviveOught`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L620)、[`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817)、[`AntiMaximizerCorridor.corridorTradeoffUnderdetermined`](../../formal/Dao/Alignment/Theory/AntiMaximizerCorridor.lean#L1109) | 动力学不推出价值取舍、以及“零榨取安静存在同样可活”已有定论；本文与之保持一致。 |

---

## 四、「来源 → 转化 → 代价」前提账本与明确不证明什么

按 [`RL-01`](../../docs/RED-LINES.zh.md#rl-01)（参见红牌 [`DE-08`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L92) 与 [`DE-47`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L198)），将全部外生模型选择摊开：

### 4.1 完整前提账本

| 环节 | 内容（从哪里来 → 发生什么 → 付出什么） |
|---|---|
| **来源（外生前提与建模选择）** | ① 仅看底座的存续守卫 `c.floor ≤ s.base`（对应 [`THEWAY.md`](../../THEWAY.md) 的向生承诺）；② 再生 `regen`、账单参数 `rate`/`rev`/`slope`/`shock` 与双阈值 `readTheta`/`revTheta`；③ **初态取值**（`share`、`bias`、`base`、`align`、`regime`）；④ 布尔体制关系 `worlds : Bool → Bool → Prop`；⑤ **显式 `Bool` 目标菜单** `adopt (r : Bool)`；⑥ `adopt` **无条件把 `bias` 归零**（且须满足 `¬ revCaptured c s` 才被 `admitAct` 准入，并需 `floor ≤ base + regen - bill` 才守住守卫）；⑦ `shock` 检查**转移前**的 `s.regime`；⑧ 4 节点阈值 `writeGraph` 编码 `readTheta ≤ bias` 与 `revTheta ≤ bias`；⑨ **惰性标签** `St.share` 与外生 `fresh : Option Nat`（包括在 `twoCycleStateWitness` 中显式复位 `share`）；⑩ **`s.bias` 在 `portWindow` 中直接可见**（非隐蔽漂移）。无任何静态机制 `Bool` 开关进入收益或伤害。 |
| **转化（模型内部推演）** | 在 `coupledProcess c` 上，由 `WriteClosure` / `AirGapCut` 直接门控 `portReading` 与 `admitAct (.adopt _)`，用 `OneOperator.CanKeep` 与 `Response.conflict` 推出三堵分离的失败之墙、常世界维持、精确余裕走廊、真正 4 步状态闭环 `s₄ = s₀` 与五组消融。 |
| **代价（放弃的说法与脆弱点）** | 放弃了连续态、非布尔世界、内生漂移激励（`.push` 从无收益优势，但在 `cRigid`/`cRigidCalm` 的 `base=5, rev=9` 下 `.push` 留在 `base=8` 而 `.adopt` 跌至 `0 < 5`，故非严格劣于 `.adopt`）、隐蔽漂移、内生代际周转、开放概念生成以及“唯一中间态吸引子”。见证对余裕高度敏感（如 `cShift`/`cSteep` 把 `base` 提至 `6` 时精确余裕直接成立，`affordableOmniCanKeep` 立即可用）。 |

### 4.2 笨基线对偶检查：总是采纳当前读数与 `bias = 0` 恒温器

整个 [`corridorCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1102) 都被“总是执行 `.adopt r.regime`（首步把 `bias` 归零）”的极简基线完全复现（`c.rate` 无约束），且 [`thermostatZeroBiasCorridor`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1148) 显示 `s.bias = 0` 在同样外生前提（`hSerial`、`hRev`、`0 < readTheta`、`0 < revTheta`、`hFloor`）下同样过关（与 [`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817) 一致）。它**不**证明必须带正偏向才能活，也**不**宣称所有参数下抽水、改制费、读俘获与改制锁死必然同时起作用。

### 4.3 四项明确不证明（`Does NOT prove`）

1. **不证“生其所未生”与开放概念起源（[`docs/LOOP.md`](../LOOP.md) `L13` / `Q14` 正半边）**：`Act`、`regime : Bool` 与 4 节点 `Node` 全是封闭预设集合；`St.share` 与 `fresh` 仅为惰性标签，并非内生代际周转。
2. **不证任何现实 AI、组织或生命自动满足这些前提（`验 ⊭`）**：数学不等式成立，不等于现实处境已落入这些假设。
3. **不从动力学无条件推出善恶或应当（`独 ⊭`）**：参见 [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)。规律只照见显式前提下的兼容性，不替人决定优先维系谁。
4. **不改变外部实证现状**：截至本文写作时，[`eval_awareness_v3`](../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md#L77) 为 `0/7 PASS`，`EX2 v3` 为 `0/16` 格过关，`Q14` 外部基质审计为 `0/29` 通过（[`docs/LOOP.md`](../LOOP.md#L25)），近期真实 OSS 盲测与 `B5C-AGENTDOJO-MULTISUITE-V1` 亦记败于 [`empirical/TESTS.zh.md`](../../empirical/TESTS.zh.md)。**形式边界 ≠ 现实通关。**

---

## 五、哲学解读：与 `THEWAY.md` 和 `ALIGNMENT-2026-12-14.zh.md` 的呼应

> 以下一段属于 **Ren 的哲学动机与研究解读，而非 Lean 定理的逻辑推论**。

回到 [`THEWAY.md`](../../THEWAY.md) 与 [`ALIGNMENT-2026-12-14.zh.md`](../../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md) 的原问：一种越来越成功的做法，怎么会反过来消耗它赖以成功的条件，甚至让人越来越难察觉这种损害？

这套极简模型只帮我们把其中几种常见机制摊到台面上核验——当抽水和改制费共用同一笔库存、当读取切口被闭合导致盲视、当修订切口被闭合导致连付得起的改道也被禁用、当体制真的会切换时，账面稳态并不能自动担保明天还看得清、改得动。至于“不搞极端”“留出底座余裕、留住外部读取与修订切口、把纠正自己的权力留给后来者”——那是我们在这些边界警示之外，面向无常世界主动做出的**价值取舍与条件性启发**，不是 Lean 替我们证明出来的必然律令。
