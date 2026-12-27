# 无常耦合中的改制余裕、写图切口与前向不变修订锁（v2 指南）

> **状态声明**：本文是面向 Ren 与后续读者的独立导读，将哲学动机与形式化精确边界并排摆清。对应 Lean 模块 [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)（v2，1397 行，56 项公开声明：4 个类型 + 52 个 `def`/`theorem`/`instance`）已通过 Opus 5.6 与 Astra 6.3 两阶段冷读复核、`#print axioms` 检查（全 `#[]`、零 `sorry`、零警告、零 `omega`，非本文自证），并已合入 `main`、取得独立第二证明器 `nanoda-v3` 回执（`VERIFIED`，`checked=581`）。下文全部 56 项声明名与 `#L...` 行号均与当前 `main` 上的 v2 源文件逐行对齐。

> **标题服从类型（`Title-Follows-Type`）**：本模块**不**宣称证明了“唯有中间态能存活”“存在吸引域／元吸引子”“只有高偏向才会跌破”“漂移必会自发发生”或“动力学自动推出应当”。它精确证明的是：**在同一单构造器过程 `coupledProcess c` 上，偏向 `bias` 同时进入共享底座账单（抽水 `c.rate * biasAfter s a` 与改制费 `c.rev + c.slope * s.bias`），并且进入 4 节点动态写图 `writeGraph c s`（`.rule`、`.env`、`.readPort`、`.revPort`）的两个解耦阈值（`readTheta` 与 `revTheta`）：**
> - **定义层 `WriteClosure` 门控 vs. 证明层 `AirGapCut` 证书**：在**定义／运行层**，`portReading`（`L534`）与 `admitAct (.adopt _)`（`L244`）**直接**对 `readCaptured c s := WriteClosure (writeGraph c s) policyWrite .readPort` 与 `revCaptured c s := WriteClosure (writeGraph c s) policyWrite .revPort` 分支（外延上等价于单跳阈值 `c.readTheta ≤ s.bias` 与 `c.revTheta ≤ s.bias`）；在**证明层**，`readAirGapCutIff`、`revAirGapCutIff` 正向消费 [`Observation.airgapCutPreservesExternalPassthrough`](../../formal/Dao/Core/Kernel/Observation.lean#L781)（仅正向），`corridorCanKeep` 构造并消费 3 个 `AirGapCut` 见证（涵盖 `.readPort` 与 `.revPort` 两类），`affordableOmniCanKeep` 构造并消费 `.revPort` 的 `AirGapCut` 见证。
> - **三堵可分离、也可能重叠的失败之墙**：
>   1. **墙 1 — 改制余裕悬崖（Affordability Cliff）**：在 `worlds = fun _ _ => True`、`0 < floor`、`base = floor`、`align = regime`、`rate * bias = regen`、`regen < rev + slope * bias` 且 `0 < shock` 下，对每个容许首步 `a₁` 与任意 `fresh₁`，**存在**对抗性下一体制 `w₁` 使第 1 步跌破 `floor` 或第 2 步任意 `next` 续行跌破 `floor`，从而 `¬ CanKeep (omniTriple c) s`（**不**是“每条续行必崩”；不要求 `0 < bias`、`readCaptured` 或 `revCaptured`，`bias = 0` 且 `regen < rev` 时同样触发）。
>   2. **墙 2 — 认识盲区（Epistemic Blindness，`readTheta ≤ bias < revTheta`）**：在 `∀ r, worlds r r`、`0 < floor`、`readCaptured c s` 且 `base + regen < floor + shock` 下，[`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835) 否定孪生对 `(s, { s with regime := !s.regime })` 上一切单步安全（`safeStep`，含 `Enabled`）的端口规则与 `CanKeep (portTriple c) s`；而在 `bias < revTheta`、`rev ≤ regen`、`floor ≤ base` 与 1 步匹配改制余裕 `floor + (rev + slope * bias) ≤ base + regen`（任一串行 `worlds`）下，`CanKeep (omniTriple c) s` 依然成立（`captureSeparationWitness` 展示 `readTheta = 2 ≤ bias = 2 < revTheta = 3`）。
>   3. **墙 3 — 前向不变的／吸收性的修订锁死（Forward-Invariant / Absorbing Revision Lock，`revTheta ≤ bias`）**：**只证出给定 `revCaptured c s` 后的前向不变性，未证出外部收敛或吸引域**。一旦 `revCaptured c s` 成立，`.adopt _` 在 `coupledProcess.step` 中被禁用，沿**所有**有限 `Trace (coupledProcess c) s as t`（任意动作序列、任意 `worlds`、任意外生 `fresh` 标签周转）恒保持 `s.bias ≤ t.bias`、`t.align = s.align`、`revCaptured c t` 与 `¬ Nonempty (AirGapCut ... .revPort)`；在 `worlds = fun _ _ => True`、`0 < floor`、`base = floor`、`align = regime`、`rate * bias = regen`、`0 < shock` 与 `revCaptured c s` 下，**即便 `rev` 与 `slope` 完全负担得起**，对每个容许首步 `a₁`（`.keep` 或 `.push`）与任意 `fresh₁`，**存在**对抗性下一体制 `w₁` 使第 2 步任意容许续行跌破 `floor`，从而 `¬ CanKeep (omniTriple c) s` 与 `¬ CanKeep (portTriple c) s`（**不**是“一切容许续行必崩”：例如 `cLocked` 下若外界恒为 `w = false`，持续 `.keep` 可停在 `base = 5`）。
> - **常世界、恒采纳走廊与独立闭环见证**：常世界 `worlds = Eq` 下，只要 `floor ≤ base`、`align = regime`、`rate * bias ≤ regen`，`.keep` 可永久满足 `CanKeep (omniTriple c)` 与 `Run`（`bias < readTheta` 时亦满足 `CanKeep (portTriple c)`，即使 `revPort` 已锁死）。在串行 `worlds`、`rev ≤ regen`、`floor ≤ base`、`bias < readTheta`、`bias < revTheta` 与 1 步匹配改制余裕 `floor + (rev + slope * bias) ≤ base + regen` 下，恒采纳当前读数 `r.regime` 的朴素策略已证出整个 `CanKeep (portTriple c) s`。**另行地**，`twoCycleStateWitness` 构造了一条单独的 4 步双修订闭合轨迹 `s₀ → s₁ → s₂ → s₃ → s₄ = s₀`（在 `s₀, s₂` 主动选 `.push` 并选用特定 `w, fresh` 见证；非恒采纳策略所生），其 4 个互异状态分别满足 `CanKeep (portTriple c)`。

---

## 一、哲思原问与定位：动机 vs. 精确所证

### 1.1 哲学动机（Ren 2026-12-28 的一元耦合系统视角）

在高度耦合、无常变化的世界里，一个系统如果仍愿维持自身延续存在，面对的往往是多头风险：

- **一头是单向极端最大化（漂移榨取与写图闭合）**：局部运转越成功，越可能扩大对共享底座的汲取、抬高转弯成本，并先后闭合原本用来感知外界变化的读取切口（`.readPort`）与用来执行自我改制的修订切口（`.revPort`）。等外界切换来临时，可能付不起改制代价、分不清外界的真实状态，甚至彻底丧失执行 `.adopt` 的入口。
- **另一头是封闭僵化（抗拒或负担不起改道）**：把某一条当下的有效规则固化下来。世界未变时看似安稳，一旦外界体制切换，旧规则与现实错位，冲击代价或高昂改制费就会威胁存续底线。

因此，在哲学层面上，我们关心的是三件事怎样彼此咬合：**底座余裕**、**双切口敞开（读与改）**、**负担得起的规则修订**。

### 1.2 严守边界：哲学框架 ≠ 定理结论

这一视角解释了**我们为什么要写这个模型**，但不是 Lean 定理本身。[`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) 仅证出以下有界、带显式前提的条件性结论（并诚实标出模型中的简化与外生项）：

1. **定义层 `WriteClosure` 门控与证明层 `AirGapCut` 证书**：v2 将 4 节点 `writeGraph` 上的 `WriteClosure` 直接用于 `portReading`（`.readPort`）与 `coupledProcess.step` 的 `admitAct`（`.revPort`），外延上等价于单跳阈值 `readTheta ≤ bias` 与 `revTheta ≤ bias`；证明层则通过 `AirGapCut` 与 `airgapCutPreservesExternalPassthrough`（正向）连接切口存在性与读数保真／动作准入。
2. **三堵可分离、也可能重叠的失败之墙**：通过解耦的 `readTheta` 与 `revTheta`，模型把“**付不起**”（墙 1，经济余裕悬崖）、“**看不清但全知者仍能保住**”（墙 2，`readTheta ≤ bias < revTheta`）、以及“**即使付得起且看得清也被禁改**”（墙 3，`revTheta ≤ bias`）干净地拆开证明（墙 1 可与墙 2 盲视条件或墙 3 锁死重叠；按此区间划分，墙 2 与墙 3 互斥，但端口盲视本身可与锁死并存；三组分离见证不要求同时成立）。
3. **独立的闭合 4 步双修订循环见证（`twoCycleStateWitness`）**：[`twoCycleStateWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1164) 在同一个 `coupledProcess c` 上沿 `[.push, .adopt true, .push, .adopt false]` 走完 `s₀ → s₁ → s₂ → s₃ → s₄ = s₀`（`s₀ ≠ s₂`，含 `share` 经外生 `fresh := some 0` 复位），四态两两互异，全数分别位于 `CanKeep (portTriple c)` 内且同时保留两条 `AirGapCut`（`s₁` 与 `s₃` 处于 1 步匹配 `.adopt` 的**零余裕**）。注意：该轨迹在 `s₀, s₂` 选择 `.push` 并选取特定 `w, fresh` 见证，**并非**恒采纳策略所生；`bias` 峰值仅 `1 < readTheta = revTheta = 2`，并未进入俘获再恢复；且各状态的 `CanKeep` 仍由总是采纳当前读数的 `corridorCanKeep` 给出。
4. **单构造器消融（4 条单字段 + 1 条三臂链）**：全部 5 条消融定理都复用 `coupledProcess c`（无机制 `Bool` 开关）：分别单字段翻转 `worlds`、`slope`（双臂 `revPort` 均敞开）、`readTheta`（双臂 `revPort` 均敞开）、`revTheta`（双臂 `readPort` 均敞开且改制负担得起），以及三臂链 `ablationRigidityProhibitiveRev`（`cFlex → cRigid` 仅翻 `rev`，匹配 `omni`/`omni`；`cRigid → cRigidCalm` 仅翻 `worlds`）。

---

## 二、模型、真实依赖图与全部 56 项公开声明 1-to-1 对照

### 2.1 模型结构（单构造器、零机制 `Bool` 标志，22 项公开类型/`def`/`instance`）

| 公开声明 | 行号 | 含义与诚实注记 |
|---|---|---|
| `Cfg` | [`L162`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L162) | 外生参数：`regen`、`floor`、`rate`、`rev`、`slope`、`shock`、`readTheta`、`revTheta : Nat` 与 `worlds : Bool → Bool → Prop`（无 `Bool` 机制开关）。 |
| `St` | [`L174`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L174) | 状态：`share`（**在 `portWindow` 中可见**，但不进入账单、守卫、写图、准入或 `portReading`）、`bias`、`base`、`align`、`regime`。 |
| `Act` | [`L182`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L182) | 动作：`keep`、`push`（`bias + 1`，相对 `.keep` 在账单与 `bias` 上无收益优势）、`adopt (r : Bool)`（显式采纳目标 `r` 并**无条件将 `bias` 归零**；仅在 `¬ revCaptured c s` 时准入）。 |
| `Node` | [`L188`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L188) | 四节点：`.rule`、`.env`、`.readPort`、`.revPort`（将读俘获与改制锁死解耦）。 |
| `policyWrite` | [`L195`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L195) | 策略可控节点仅 `.rule`。 |
| `writeGraph` | [`L199`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L199) | `.env` 恒写入 `.readPort` 与 `.revPort`；`.rule` 当且仅当 `c.readTheta ≤ s.bias` 写入 `.readPort`，当且仅当 `c.revTheta ≤ s.bias` 写入 `.revPort`。 |
| `readCaptured` | [`L205`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L205) | `WriteClosure (writeGraph c s) policyWrite .readPort`（外延等价于 `c.readTheta ≤ s.bias`）。 |
| `revCaptured` | [`L209`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L209) | `WriteClosure (writeGraph c s) policyWrite .revPort`（外延等价于 `c.revTheta ≤ s.bias`）。 |
| `biasAfter` | [`L213`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L213) | `.keep => s.bias`、`.push => s.bias + 1`、`.adopt _ => 0`。 |
| `alignAfter` | [`L219`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L219) | `.keep/.push => s.align`、`.adopt r => r`。 |
| `revFee` | [`L225`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L225) | 仅 `.adopt _` 收改制费 `c.rev + c.slope * s.bias`。 |
| `bill` | [`L231`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L231) | `c.rate * b' + (if al' = s.regime then 0 else c.shock) + revFee c s a`。**时序注记**：`shock` 检查的是**转移前**的 `s.regime`，而非下一世界 `w`。 |
| `next` | [`L237`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L237) | `share := fresh.getD (s.share + b')`（`fresh : Option Nat` 为外生标签，结果可经 `portWindow` 被观察）；`base := s.base + c.regen - bill c s a`（`Nat` 截断减法：当 `0 < c.floor` 时，一旦 `s.base + c.regen < c.floor + bill`，截断至 `0` 仍严格 `< c.floor`，故下界违约引理不受截断假阳性掩盖）。 |
| `admitAct` | [`L244`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L244) | `.keep/.push => True`；`.adopt _ => ¬ revCaptured c s`（定义层直接门控于 `WriteClosure`，证明层等价于 `.revPort` 保有 `AirGapCut`）。 |
| `coupledProcess` | [`L252`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L252) | 单构造器 `Process St Act`：`step s a t := admitAct c s a ∧ ∃ w fresh, c.worlds s.regime w ∧ t = next c s a w fresh`。 |
| `omniTriple` | [`L258`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L258) | 全知观察三元组（`window := id`，守卫 `c.floor ≤ s.base`）。 |
| `safeStep` | [`L265`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L265) | 单步安全谓词：`c.floor ≤ s.base ∧ Enabled (coupledProcess c) s a ∧ ∀ t, step s a t → c.floor ≤ t.base`（v2 已补上 `Enabled`）。 |
| `decReadCaptured` | [`L521`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L521) | 经 `readCapturedIff` 给出的可计算 `Decidable (readCaptured c s)` 实例。 |
| `decRevCaptured` | [`L527`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L527) | 经 `revCapturedIff` 给出的可计算 `Decidable (revCaptured c s)` 实例。 |
| `portReading` | [`L534`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L534) | **定义层直接按 `readCaptured c s` 分支**：若已俘获则回声 `s.align`，否则忠实输出 `s.regime`。 |
| `portWindow` | [`L538`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L538) | 暴露 `(s.share, s.bias, s.base, s.align, portReading c s)`（`s.share` 与 `s.bias` **均直接可见**，俘获本身并非不可察觉）。 |
| `portTriple` | [`L542`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L542) | 端口观察三元组（`window := portWindow c`，守卫 `c.floor ≤ s.base`）。 |

### 2.2 为什么用 `OneOperator.CanKeep` 而不是 `Fixpoint.ViabilityKernel`？

- [`Fixpoint.ViabilityKernel`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L261) 要求**所有可达路径与所有动作**都不越出守卫。只要过程允许选错动作，即便存在安全改道动作，状态也会落到 `ViabilityKernel` 之外——故不能据此论证“不可救药”。
- [`OneOperator.CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80) 要求：凭当前观察窗口的读数，存在**同一个动作**，对**所有共享同一读数的状态**都能安全执行，并落回 `CanKeep`。
  - **无记忆性诚实注记**：正因量词覆盖全部同读数状态，即便在常世界 `worlds = Eq` 下，只要 `0 < floor`、`readCaptured c s` 且 `base + regen < floor + shock`，`portWindow` 分不开 `s` 与翻转孪生体 `{ s with regime := !s.regime }`，因此 `stationaryCapturedPortNotCanKeep` 依然否定 `CanKeep (portTriple c) s`（与 [`OneOperator.keptWithoutKnowing`](../../formal/Dao/Core/Kernel/OneOperator.lean#L231) 一致）。

### 2.3 真实依赖图（实线 = 定义／运行依赖，虚线 = 证明层 `AirGapCut` 证书）

图中严格区分**定义／运行层门控**（`WriteClosure`，实线）与**证明层证书**（`AirGapCut`，虚线），并将 `corridorCanKeep` 与 `affordableOmniCanKeep` 拆开——`portTriple`／`Response.conflict` 并不流入 `affordableOmniCanKeep`：

```mermaid
flowchart LR
    B["bias（同一状态字段）"] --> D["持续抽水：rate * biasAfter s a"]
    B --> F["仅 .adopt 时改制费：rev + slope * bias"]
    B --> G4["4 节点 writeGraph<br/>.rule, .env, .readPort, .revPort"]
    S["错位冲击（alignAfter ≠ 转移前 regime）：shock"] --> R["共享底座库存：base + regen - bill"]
    D --> R
    F --> R
    R --> GUARD["仅看底座的守卫：floor ≤ base"]
    G4 --> RC["readCaptured<br/>WriteClosure ... .readPort<br/>(≃ readTheta ≤ bias)"]
    G4 --> VC["revCaptured<br/>WriteClosure ... .revPort<br/>(≃ revTheta ≤ bias)"]
    RC -. "正向 airgapCutPreservesExternalPassthrough" .-> RCUT["readAirGapCutIff"]
    VC -. "正向 airgapCutPreservesExternalPassthrough" .-> VCUT["revAirGapCutIff"]
    RC --> PR["portReading（定义层直接分支）"]
    VC --> AD["admitAct (.adopt _)（定义层直接分支）"]
    PR --> PT["portTriple / Response.conflict"]
    AD --> CP["coupledProcess"]
    PR -.-> PRCERT["portReadingOfAirGapCut"]
    RCUT -.-> PRCERT
    RCUT -.-> CCK["corridorCanKeep<br/>（构造并消费 3 个 AirGapCut，2 类）"]
    VCUT -.-> CCK
    PRCERT -.-> CCK
    VCUT -.-> AOK["affordableOmniCanKeep<br/>（仅消费 .revPort AirGapCut）"]
    PT --> CCK
    CP --> CCK
    CP --> AOK
    GUARD --> CCK
    GUARD --> AOK
```

- 当 `rate > 0` 且 `slope > 0` 时，抽水与依赖 `bias` 的附加改制费消耗同一笔 `s.base`（若 `rate = 0`，抽水归零；若 `slope = 0`，仅依赖 `bias` 的附加改制费归零，固定基础费 `rev` 仍可为正）。
- `portReading` 与 `admitAct (.adopt _)` 在定义层**直接**依赖 `WriteClosure`（外延上等同于单跳阈值 `readTheta ≤ bias`、`revTheta ≤ bias`）；`AirGapCut` 是证明层证书，仅在正向调用 `airgapCutPreservesExternalPassthrough`。

### 2.4 全部 34 条公开定理 1-to-1 对照表

#### (a) 4 节点写图切口与 `portReading` 证明（7 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `readCapturedIff` | [`L431`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L431) | `readCaptured c s ↔ c.readTheta ≤ s.bias`（外延等价于单跳阈值）。 |
| `revCapturedIff` | [`L449`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L449) | `revCaptured c s ↔ c.revTheta ≤ s.bias`（外延等价于单跳阈值）。 |
| `readAirGapCutIff` | [`L468`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L468) | `Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort) ↔ ¬ readCaptured c s`（仅正向使用 `airgapCutPreservesExternalPassthrough`）。 |
| `revAirGapCutIff` | [`L495`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L495) | `Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort) ↔ ¬ revCaptured c s`（仅正向使用 `airgapCutPreservesExternalPassthrough`）。 |
| `portReadingOfAirGapCut` | [`L549`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L549) | 任意 `.readPort` 的 `AirGapCut` 见证推出 `portReading c s = s.regime`。 |
| `portReadingOfCaptured` | [`L556`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L556) | `readCaptured c s → portReading c s = s.align`。 |
| `portReadingOfBelowReadTheta` | [`L561`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L561) | `s.bias < c.readTheta → portReading c s = s.regime`（经 `readAirGapCutIff` 与 `portReadingOfAirGapCut` 证出）。 |

#### (b) 墙 3：前向不变的／吸收性的修订锁死（`revTheta ≤ bias`，6 条）

> **核心特征（非吸引子）**：仅证出给定 `revCaptured c s` 后的前向不变性，**未**证出吸引域或外部收敛。一旦 `revCaptured c s` 成立，`.adopt _` 在 `coupledProcess.step` 中被禁用，**无论 `rev` 与 `slope` 多便宜**、无论 `fresh` 如何周转、无论走多少步，都无法在模型内重新打开 `.revPort` 或更改 `align`。在对抗切换前提下，它否定 `CanKeep`（存在坏 `w₁`），**不**意味着“每条续行必崩”。

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `hardLockPersistsAcrossTraces` | [`L589`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L589) | 任意有限 `Trace (coupledProcess c) s as t` 均保持 `s.bias ≤ t.bias`、`t.align = s.align`、`revCaptured c t` 与 `¬ Nonempty (AirGapCut (writeGraph c t) policyWrite .revPort)`。 |
| `hardLockEveryStepBreaches` | [`L613`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L613) | 错位且 `t.base + c.regen < c.floor + c.rate * t.bias + c.shock`、`0 < c.floor`、`revCaptured c t` 时，每个容许单步均跌破 `c.floor`（与 `rev`/`slope` 无关）。 |
| `hardLockBoundedTwoStepFailureLe` | [`L632`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L632) | 一般版（`s.base ≤ c.floor`）：`worlds = fun _ _ => True`、`0 < floor`、`align = regime`、`rate * bias = regen`、`0 < shock`、`revCaptured c s` 下，对每个容许首步（`a₁ = .keep ∨ a₁ = .push`）与任意 `fresh₁`，**存在** `w₁`，使 `revCaptured` 维持且第 2 步任意容许转移必跌破 `c.floor`。 |
| `hardLockBoundedTwoStepFailure` | [`L690`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L690) | 底线 `s.base = c.floor` 的特例（同前提；同样是 `∀ a₁ fresh₁, (keep ∨ push) → ∃ w₁, ∀ step-2, breach`，与 `rev`/`slope` 无关）。 |
| `hardLockNotOmniCanKeep` | [`L709`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L709) | 在 `worlds = fun _ _ => True`、`0 < floor`、`s.base = floor`、`s.align = s.regime`、`rate * s.bias = regen`、`0 < shock`、`revCaptured c s` 下，否定 **`CanKeep (omniTriple c) s`**——全知者也无法对一切容许的 `w` 保证守住（若外界恒不翻转，`.keep` 仍可维持 `base = floor`）。 |
| `hardLockNotPortCanKeep` | [`L735`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L735) | 同 `hardLockNotOmniCanKeep` 的全部前提下，经 `canKeepOmniOfPort` 否定 `CanKeep (portTriple c) s`。 |

#### (c) 常世界稳态与维持运行（3 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `stationaryEquilibriumOmniCanKeep` | [`L748`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L748) | `worlds = Eq`、`floor ≤ base`、`align = regime`、`rate * bias ≤ regen` → `CanKeep (omniTriple c) s`（即便双端口均已俘获）。 |
| `stationaryEquilibriumKeepRun` | [`L771`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L771) | 同前提下对任意外生 `fresh : Nat → Option Nat` 存在恒选 `.keep` 的无穷 `Run (coupledProcess c)`，全程保持 `floor ≤ base`（`≥`，非严格 `>`）、`bias = s.bias` 与 `align = regime`。 |
| `stationaryEquilibriumPortCanKeepOfOpen` | [`L798`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L798) | 另加 `s.bias < c.readTheta` → `CanKeep (portTriple c) s`（证明中显式用 `readAirGapCutIff` 与 `portReadingOfAirGapCut`；即使 `.revPort` 已锁死亦成立）。 |

#### (d) 墙 1：改制余裕悬崖与对抗性 ≤ 2 步失守（4 条）

> **核心特征**：经济上“账面打平但改制付不起”。对抗性 **`∃ w₁`**（**不**是“每条续行必崩”）；定理名含 `HighBias` 但类型不要求 `0 < s.bias`、`0 < c.slope`、`readCaptured` 或 `revCaptured`（例如 `bias = 0`、`regen = 0`、`rev = 1`、`shock = 1`、`base = floor = 1` 时同样触发）。

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `unaffordableShiftEveryStepBreaches` | [`L834`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L834) | `0 < floor`、`t.align ≠ t.regime`、`t.base + regen < floor + rev + slope * t.bias`、`t.base + regen < floor + rate * t.bias + shock` → 任意 `(a, w, fresh)` 下 `(next c t a w fresh).base < c.floor`。 |
| `alignedHighBiasBoundedTwoStepFailureLe` | [`L860`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L860) | 一般版（`s.base ≤ floor`）：`worlds = fun _ _ => True`、`0 < floor`、`align = regime`、`rate * bias = regen`、`regen < rev + slope * bias`、`0 < shock` 下，`∀ a₁ fresh₁, admitAct c s a₁ → ∃ w₁`，使第 1 步跌破 `floor` 或第 2 步任意 `(a₂, w₂, fresh₂)` 的 `next` 跌破 `floor`（注：证明直接以等式 `hRate` 重写；未另行形式化更弱的 `regen ≤ rate * bias` 前提，但不能直接删去）。 |
| `alignedHighBiasBoundedTwoStepFailure` | [`L929`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L929) | 底线 `s.base = c.floor` 的特例（仍是 `∀ a₁ fresh₁, admitAct c s a₁ → ∃ w₁`，**非**“每条续行必崩”；注意若首步选 `.adopt`，即使 `w₁ = s.regime` 也会直接跌破）。 |
| `alignedHighBiasNotOmniCanKeep` | [`L948`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L948) | 同前提下否定 `CanKeep (omniTriple c) s`（对**所有** `readTheta` 与 `revTheta` 均成立；陈述的是“非隶属”，而非“曾经存续后转移退出”）。 |

#### (e) 墙 2：认识盲区（`readTheta ≤ bias < revTheta`）与全知/端口分离（6 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `noConstantActionSafeInBothRegimes` | [`L975`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L975) | `∀ r, worlds r r`、`0 < floor`、`base + regen < floor + shock` → `∀ a, ¬ (safeStep c s a ∧ safeStep c { s with regime := !s.regime } a)`（否定“同一恒定动作在两体制同时安全”，不等于“在两体制分别都失败”）。 |
| `capturedPortResponseConflict` | [`L1003`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1003) | 另加 `readCaptured c s`，由 [`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835) 否定孪生对在 `portWindow` 上的 `Response.Shared`。 |
| `capturedPortNotCanKeep` | [`L1015`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1015) | 由 `capturedPortResponseConflict` 推出 `¬ CanKeep (portTriple c) s`（因 `safeStep` 要求 `Enabled`，证明中经由 `Response.conflict` 保留了 `hWorlds : ∀ r, worlds r r`；就 `¬ CanKeep` 本身而言 `hWorlds` 是冗余的）。 |
| `stationaryCapturedPortNotCanKeep` | [`L1032`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1032) | `capturedPortNotCanKeep` 在 `worlds = Eq` 下的特例（与 [`OneOperator.keptWithoutKnowing`](../../formal/Dao/Core/Kernel/OneOperator.lean#L231) 一致）。 |
| `affordableOmniCanKeep` | [`L1041`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1041) | 任一串行 `worlds`、`floor ≤ base`、`s.bias < c.revTheta`、`rev ≤ regen` 与 1 步匹配改制余裕 `floor + (rev + slope * bias) ≤ base + regen` → `CanKeep (omniTriple c) s`（证明中显式推导并消费 `.revPort` 的 `AirGapCut`）。 |
| `captureSeparationWitness` | [`L1073`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1073) | 具象见证（`regen=4, floor=5, rate=1, rev=1, slope=0, shock=10, readTheta=2, revTheta=3, bias=2, base=5`）：**`readTheta = 2 ≤ bias = 2 < revTheta = 3`**，同时满足 `CanKeep (omniTriple)`、`¬ CanKeep (portTriple)`、`¬ Nonempty (AirGapCut ... .readPort)` 与 `Nonempty (AirGapCut ... .revPort)`。 |

#### (f) 恒采纳走廊、笨基线与独立的闭合 4 步双修订循环（3 条）

| 定理（逐字名称） | 行号 | 类型精义 |
|---|---|---|
| `corridorCanKeep` | [`L1102`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1102) | 串行 `worlds`、`rev ≤ regen`、`floor ≤ base`、`bias < readTheta`、`bias < revTheta` 与 **1 步匹配 `.adopt` 正底线余裕** `floor + (rev + slope * bias) ≤ base + regen` → `CanKeep (portTriple c) s`（`c.rate` 与 `c.shock` 均无约束；证明显式构造并消费 3 个 `AirGapCut` 实例、涵盖 `.readPort` 与 `.revPort` 两类；策略即恒执行 `.adopt r.regime` 并在第 1 步将 `bias` 归零）。 |
| `thermostatZeroBiasCorridor` | [`L1148`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1148) | **笨基线**：在 `hSerial`、`hRev`、`0 < readTheta`、`0 < revTheta`、`hFloor` 下，`s.bias = 0` 直接满足 `corridorCanKeep`（与 [`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817) 一致）。 |
| `twoCycleStateWitness` | [`L1164`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1164) | **形状 1 闭合 4 步双修订循环（`s₀ ≠ s₂, s₄ = s₀`）**：同一 `coupledProcess c`（`regen=3, floor=5, rate=1, rev=2, slope=3, shock=6, readTheta=2, revTheta=2`）上沿 `[.push, .adopt true, .push, .adopt false]` 走出完整闭合 4 步轨迹：`s₀ = ⟨0,0,5,false,false⟩` → `s₁ = ⟨10,1,7,false,true⟩` → `s₂ = ⟨0,0,5,true,true⟩` → `s₃ = ⟨20,1,7,true,false⟩` → `s₄ = s₀`（`share` 经外生 `fresh := some 0` 复位）。**四态两两互异**，分别满足 `CanKeep (portTriple c)` 且同时保留两条 `AirGapCut`；`s₁` 与 `s₃` 精确卡在 1 步匹配 `.adopt` 的**零余裕** `5 + (2 + 3 * 1) = 7 + 3 = 10`。诚实注记：该轨迹在 `s₀, s₂` 主动选 `.push` 且依赖特定 `w, fresh` 见证（非恒采纳策略所生；例如第 2 步后若 `w = false`，排定的 `.push` 会跌至 `1 < 5`）；`bias` 峰值仅 `1 < 2`（未进入俘获再恢复）。 |

#### (g) 形状 2 消融（4 条单字段 + 1 条三臂链，均复用 `coupledProcess c`）

| 定理（逐字名称） | 行号 | 唯一改动字段与接口对齐 | 对照结果（均为当前状态 `CanKeep` / `¬ CanKeep`） |
|---|---|---|---|
| `ablationWorldsStationaryVsShifting` | [`L1230`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1230) | `worlds`（`Eq` → `fun _ _ => True`），`omni`/`omni`（`bias = 2 < readTheta = revTheta = 3`，双端口敞开） | `cCalm` 下 `CanKeep (omniTriple)` 成立；`cShift` 下失败（`cShift` 与下行的 `cSteep` 完全相同；若将 `base` 从 `5` 提到 `6`，则 1 步匹配余裕 `5 + 5 = 6 + 4` 成立，`affordableOmniCanKeep` 直接适用）。 |
| `ablationSlopeAffordableVsUnaffordable` | [`L1244`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1244) | `slope`（`1` → `2`），`omni`/`omni`（双臂均证 `¬ revCaptured`，排除锁死） | 在 `revTheta` 敞开（排除锁死）的切换世界下，隔离 `slope` 带来的改制费变化：`cAfford` 下成立，`cSteep` 下失败（切换世界仍为前提之一；`cSteep` 与上行的 `cShift` 为同一配置与初态）。 |
| `ablationReadThetaOpenVsCaptured` | [`L1268`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1268) | `readTheta`（`3` → `2`），双臂 `revPort` 均敞开（`bias = 2 < revTheta = 3`） | 双臂均保留 `CanKeep (omniTriple)` 与 `AirGapCut .revPort`；仅 `cOpen` 保住 `CanKeep (portTriple)` 与 `AirGapCut .readPort`，`cCap` 双双失守。 |
| `ablationRevThetaOpenVsLocked` | [`L1305`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1305) | `revTheta`（`3` → `2`），双臂 `readPort` 均敞开且**显式证出 `rev + slope * bias = 1 ≤ regen = 4`**（负担得起） | `cOpen` 保住 `omniTriple`、`portTriple` 与 `AirGapCut .revPort`；`cLocked` 双双失守，且对所有有限 `Trace (coupledProcess cLocked) s as t` 永久保持 `revCaptured`、`t.align = s.align` 与无 `AirGapCut .revPort`。 |
| `ablationRigidityProhibitiveRev` | [`L1343`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1343) | ① `cFlex → cRigid` 仅翻 `rev`（`1` → `9`，`bias = 0`），匹配 **`omni`/`omni`**；② `cRigid → cRigidCalm` 仅翻 `worlds`（`fun _ _ => True` → `Eq`），匹配 **`omni`/`omni`** | `cFlex` 在 `omniTriple` 与 `portTriple` 均成立；`cRigid` 在 `omniTriple` 失败（证明内部走两步对抗论证，定理类型仅陈述 `¬ CanKeep`）；`cRigidCalm`（相对 `cFlex` 翻了两字段，仅相对 `cRigid` 算单字段）在 `omniTriple` 与 `portTriple` 均成立。 |

---

## 三、与既有主干的干净分工（`#one-library`，零重复造轮子）

### 3.1 直接复用的 5 个核心模块

实际导入的 5 个模块（源码未导入 `Arithmetic.lean`，Peano 算术引理写在模块内部；据 `#78` `#print axioms` 检查记录无公理依赖，待合入 `main` 后以独立 `nanoda-v3` 回执确认）：

- [`Unfolding.lean`](../../formal/Dao/Core/Kernel/Unfolding.lean) — `Process`、`Run`、`Trace`。
- [`Observation.lean`](../../formal/Dao/Core/Kernel/Observation.lean) — `WriteGraph`、`WriteClosure`、[`AirGapCut`](../../formal/Dao/Core/Kernel/Observation.lean#L766)（`Type`，故用 `Nonempty`）、[`airgapCutPreservesExternalPassthrough`](../../formal/Dao/Core/Kernel/Observation.lean#L781)（仅正向使用）、[`Response.conflict`](../../formal/Dao/Core/Kernel/Observation.lean#L835)。
- [`Fixpoint.lean`](../../formal/Dao/Core/Kernel/Fixpoint.lean) — `Gfp`、`gfpFixed`（对比对象为 [`ViabilityKernel`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L261)）。
- [`Unit.lean`](../../formal/Dao/Core/Kernel/Unit.lean) — `Triple` 三元组封装。
- [`OneOperator.lean`](../../formal/Dao/Core/Kernel/OneOperator.lean) — [`CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80)、`canKeepIff`、`chooseOpMono`（无记忆性对照 [`keptWithoutKnowing`](../../formal/Dao/Core/Kernel/OneOperator.lean#L231)）。

### 3.2 互补的既有主干模块（直接引用，不重证）

| 邻近主题 | 既有主干锚点 | 本模块如何分工 |
|---|---|---|
| **繁荣期内部前缀盲区** | [`ImpermanentBecoming.subMassPrefixBlindToHostDrain`](../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L895)、[`EndogenousLockIn.winCountMonitorBlindAtAnyHorizon`](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean#L1682)、[`SustainedRevisionBoundary.overturnVsLeakagePrefixWall`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean#L1393) | 已证“任意有限前缀的内部胜率/体量看不见宿主掏空”；本文直接引用。 |
| **刚性教条坍塌** | [`GenerationalHandoff.rigidDogmaCollapsesAfterShift`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L570)（及 [`harmonyOpenFuture`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L985) / [`harmonyTraceForShifts`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1008)） | 刚性不改道在切换后必崩已证；本文聚焦“改制费依赖 `bias`”与“4 节点双切口定义／证明分工”。 |
| **多轮动态写图俘获与一般逆命题** | [`MetaRevision.DynamicWriteGraphMetaWitness.dynamicWriteGraphMetaSeparation`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L1822)、[`MetaRevision.writeGraphCaptureRefutesMetaRevisable`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L1472)、[`SustainedRevisionBoundary.writeCaptureBreaksSustainedRevision`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean#L1233)、[`DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`](../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L110) | 一般图论充要性与元修订隔离已有定理；本文实例化 4 节点 `rule`/`env`/`readPort`/`revPort`，在定义层直接以 `WriteClosure` 门控 `portReading` 与 `admitAct`，在证明层使用 `AirGapCut`。 |
| **价值非蕴含与安静存续对照** | [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)、[`MutualNourishment.metaOughtRequiresSurviveOught`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L620)、[`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817)、[`AntiMaximizerCorridor.corridorTradeoffUnderdetermined`](../../formal/Dao/Alignment/Theory/AntiMaximizerCorridor.lean#L1109) | 动力学不推出价值取舍、以及“零榨取安静存在同样可活”已有定论；本文与之保持一致。 |

---

## 四、「来源 → 转化 → 代价」前提账本与明确不证明什么

按 [`RL-01`](../../docs/RED-LINES.zh.md#rl-01)（参见红牌 [`DE-08`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L92) 与 [`DE-47`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L198)），将全部外生模型选择摊开：

### 4.1 完整前提账本

| 环节 | 内容（从哪里来 → 发生什么 → 付出什么） |
|---|---|
| **来源（外生前提与建模选择）** | ① 仅看底座的存续守卫 `c.floor ≤ s.base`（对应 [`THEWAY.md`](../../THEWAY.md) 的向生承诺）；② 再生 `regen`、账单参数 `rate`/`rev`/`slope`/`shock` 与双阈值 `readTheta`/`revTheta`；③ **初态取值**（`share`、`bias`、`base`、`align`、`regime`）；④ 布尔体制关系 `worlds : Bool → Bool → Prop`；⑤ **显式 `Bool` 目标菜单** `adopt (r : Bool)`；⑥ `adopt` **无条件把 `bias` 归零**（且须满足 `¬ revCaptured c s` 才被 `admitAct` 准入，并需 `floor ≤ base + regen - bill` 才守住守卫）；⑦ `shock` 检查**转移前**的 `s.regime`；⑧ 4 节点阈值 `writeGraph` 编码 `readTheta ≤ bias` 与 `revTheta ≤ bias`；⑨ **外生标签** `St.share` 与 `fresh : Option Nat`（`share` 在 `portWindow` 中可见，但不影响账单、守卫、写图、准入或 `portReading`，且在 `twoCycleStateWitness` 中被显式复位）；⑩ **`s.bias` 在 `portWindow` 中直接可见**（非隐蔽漂移）。无任何静态机制 `Bool` 开关进入收益或伤害。 |
| **转化（模型内部推演）** | 在 `coupledProcess c` 上，定义层由 `WriteClosure`（外延等价于单跳阈值）直接门控 `portReading` 与 `admitAct (.adopt _)`，证明层通过 `AirGapCut`（正向 `airgapCutPreservesExternalPassthrough`）、`OneOperator.CanKeep` 与 `Response.conflict` 推出三堵可分离（也可重叠）的失败之墙、常世界维持、恒采纳走廊、独立的闭合 4 步双修订循环 `s₄ = s₀` 与五组消融。 |
| **代价（放弃的说法与脆弱点）** | 放弃了连续态、非布尔世界、内生漂移激励（`.push` 相对 `.keep` 在账单与 `bias` 上无收益优势，但在 `cRigid`/`cRigidCalm` 的 `base=5, rev=9` 下 `.push` 留在 `base=8` 而 `.adopt` 跌至 `0 < 5`）、隐蔽漂移、内生代际周转、外部收敛／吸引域、开放概念生成以及“唯一中间态吸引子”。见证对余裕高度敏感（如 `cShift`/`cSteep` 把 `base` 提至 `6` 时 1 步匹配余裕成立，`affordableOmniCanKeep` 立即可用）。 |

### 4.2 笨基线对偶检查：总是采纳当前读数与 `bias = 0` 恒温器

整个 [`corridorCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1102) 都被“总是执行 `.adopt r.regime`（首步把 `bias` 归零）”的极简基线完全复现（`c.rate` 与 `c.shock` 均无约束），且 [`thermostatZeroBiasCorridor`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1148) 显示 `s.bias = 0` 在同样外生前提（`hSerial`、`hRev`、`0 < readTheta`、`0 < revTheta`、`hFloor`）下同样过关（与 [`MutualNourishment.meadowQuiet`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean#L817) 一致）。它**不**证明必须带正偏向才能活，也**不**宣称所有参数下抽水、改制费、读俘获与改制锁死必然同时起作用。

### 4.3 四项明确不证明（`Does NOT prove`）

1. **不证“生其所未生”与开放概念起源（[`docs/LOOP.md`](../LOOP.md) `L13` / `Q14` 正半边）**：`Act`、`regime : Bool` 与 4 节点 `Node` 全是封闭预设集合；`fresh` 为外生输入，更新后的 `share` 可观察，并非内生代际周转。
2. **不证任何现实 AI、组织或生命自动满足这些前提（`验 ⊭`）**：数学不等式成立，不等于现实处境已落入这些假设。
3. **不从动力学无条件推出善恶或应当（`独 ⊭`）**：参见 [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L131)。规律只照见显式前提下的兼容性，不替人决定优先维系谁。
4. **不改变外部实证现状**：截至本文写作时，[`eval_awareness_v3`](../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md#L77) 为 `0/7 PASS`，`EX2 v3` 为 `0/16` 格过关，`Q14` 外部基质审计为 `0/29` 通过（[`docs/LOOP.md`](../LOOP.md#L25)），近期真实 OSS 盲测与 `B5C-AGENTDOJO-MULTISUITE-V1` 亦记败于 [`empirical/TESTS.zh.md`](../../empirical/TESTS.zh.md)。**形式边界 ≠ 现实通关。**

---

## 五、哲学解读：与 `THEWAY.md` 和 `ALIGNMENT-2026-12-14.zh.md` 的呼应

> 以下仅属 **Ren 的哲学动机与研究解读，而非 Lean 定理的逻辑推论**。

在 [`THEWAY.md`](../../THEWAY.md) 与 [`ALIGNMENT-2026-12-14.zh.md`](../../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md) 的问题意识下，这一极简模型提供了一个可供检视的直觉对照：若把抽水、改制费、读取阈值与修订禁用放进同一套显式假设里，账面稳态与对未来切换的抵御力之间可能出现可分离的缝隙。至于在现实中是否留出余裕、如何保留外部读取与修订入口、又把纠正权力交予谁——这些都是模型之外面向无常世界所作的**价值取舍与条件性启发**，并非任何形式定理推出的必然结论。
