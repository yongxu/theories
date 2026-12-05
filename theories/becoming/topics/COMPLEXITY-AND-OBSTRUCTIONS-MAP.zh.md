# 复杂性壁垒、光锥深度与局部—全局障碍总图

[首页](../../../README.md) · [English Map](COMPLEXITY-AND-OBSTRUCTIONS-MAP.md) · [边界宪章](COMPLEXITY-BOUNDARY-CHARTER.md) · [形式化核心](../KERNEL.md) · [规范总览](CANONICAL-MAP.md)

*3 分钟速览全库五个已验证 Lean 4 包（`ProjectionAudit`、`ComplexityBarriers` / `CB1–CB3`、`CompositionalDepth` / `CB4`、`KRWComposition` / `KRW1 #111`、`QuantumShallowAdvantage` / `BGK1 #112`）与在途前沿分支。严格遵守 [`COMPLEXITY-BOUNDARY-CHARTER.md`](COMPLEXITY-BOUNDARY-CHARTER.md) 与见道双不推边界（`验 ⊭`、`独 ⊭`）。*

> **诚实边界声明（什么没有被证明）：**
> 当前 `main` 上**没有任何定理证明 `P ≠ NP`、`P ≠ BQP`、`P ⊈ NC^1`**，也未在 `P` 内构造出超三次 De Morgan 公式下界。下文全部结论要么是受限模型下的严格分离（如常数深度 `NC^0`、特定归结/多态性类、组合 `KW` 博弈），要么是专门用来阻断非法外推的非蕴含防火墙。

---

## 1. 五层结构总览（从投影盲区到无条件浅层量子优势）

```mermaid
flowchart LR
    L0["第 0–1 层：信息盲区 vs 计算代价<br/>Becoming.Kernel + ProjectionAudit<br/>(Ker ≠ 0 vs. Ker = 0)"]
    L2["第 2 层：受限计算与经典障碍<br/>CB1–CB3 ComplexityBarriers<br/>(相对化, PHP, 1-in-3 SAT ≠ Mal'tsev, VP≠VNP ⊭ P≠NP)"]
    L3["第 3 层：组合公式深度与 KRW 前沿<br/>CB4 CompositionalDepth + KRW1 #111<br/>(U_m ⋄ U_k, M_compat α=1/2, SC1–SC8, O1–O6 N^2 障碍)"]
    L4["第 4 层：无条件浅层量子优势<br/>BGK1 QuantumShallowAdvantage #112<br/>(QNC^0 5层必胜=1 vs. 0公理 NC^0 Ω(log L))"]
    L5["在途前沿分支（尚未合流 main）<br/>OGP1 OverlapGapGluing + O1-ST 单轨迹游走 + AC^0 切换引理"]
    L0 --> L2 --> L3 --> L4 --> L5
```

| 层级 | 看板与 Lean 包（已合流 `main`） | 已严格证明的核心机制 | 精确失效点 / 不外推边界 | 详述入口 |
|---|---|---|---|---|
| **0–1. 盲区与代价分离** | `Becoming.Kernel.*` + [`ProjectionAudit.Core`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/ProjectionAudit/Core.lean) | 区分**有损观测导致的无法分辨**（`Ker ≠ 0`，`C_6` 与 `K_4 + 2K_1` 纤维分裂）与**无损输入下的计算难解性**（`Ker = 0`）。 | 与图灵机最坏时间分离（`BPP`/`NP`/`BQP`）正交。 | [边界宪章](COMPLEXITY-BOUNDARY-CHARTER.md) |
| **2. 经典壁垒与物理限制** | `CB1–CB3` · [`ComplexityBarriers`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers.lean) | 时间分层 `P ⊊ EXP`、BGS 相对化、CSP 多态性（`3-SAT ≤_p 3-Coloring`；仿射 Mal'tsev 严格限于 `FieldElimination`）、Haken 归结下界、`P=NP ⇒ ¬∃ OWF`、`VP≠VNP ⊭ P≠NP`。 | 被相对化、自然证明与代数消去三道障碍锁死在 `P ≠ NP` 之外。 | [COMPLEXITY-BARRIERS](COMPLEXITY-BARRIERS.zh.md) |
| **3. 组合深度与 KRW 前沿** | `CB4` [`CompositionalDepth`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/CompositionalDepth.lean) + `KRW1 #111` [`KRWComposition`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/krw-composition/KRWComposition.lean) | `Parity ≥ n^2`、真两阶段 $U_m \diamond U_k$、`M_compat` $\alpha=1/2$ 提升（$L(\mathrm{IP}_{2r}) \ge 2r^2$、$L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16$）、强组合 `SC1–SC8`（$L(\mathrm{XOR}_2 \circledast \mathrm{MAJ}_3) \ge 19$）、单步 peeling（$L(\mathrm{Parity}_3 \diamond \mathrm{Parity}_3) \ge 82$）、`O1–O6` 精准解释为何单阶段方法卡在 $N^2$，以及 Razborov–Rudich 自然证明墙与 `≤ 20 n^4` 扩展归结。 | `O1–O6` 证明所有静/浅层叶子加和界都会撞上 $N^2$ 天花板；突破必须走动态单轨迹游走（`O1-ST`），且距 `P ⊈ NC^1` 仍遥远。 | [COMPOSITIONAL-DEPTH](COMPOSITIONAL-DEPTH.zh.md) · [KRW 综合报告](../../../drafts/2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md) |
| **4. 无条件 `QNC^0` vs `NC^0`** | `BGK1 #112` · [`QuantumShallowAdvantage`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean) | 5 层二维最近邻量子电路精确 Born 胜率 **`1`**（单比特边缘态严格 `(1/2)•1`），任意随机化经典 `NC^0` 电路受 `0` 公理光锥隔离限制至多赢 `3/4 + O(K^d/L)`，迫使经典深度必须 `Ω(log L)`。 | 一旦经典深度达到 `O(log L)`（`NC^1 ⊆ P`）光锥覆盖全图即失效；形式化 `QNC^0 ≠ NC^0 ⊭ P ≠ BQP`。 | [QUANTUM-SHALLOW-ADVANTAGE](QUANTUM-SHALLOW-ADVANTAGE.zh.md) |

---

## 2. 这些复杂度障碍如何回扣「见道」主线

1. **同一根跨尺度问题：** 这些模块从计算视角刻画了「局域描述何时无法捕捉全局结构约束」——无论是 `ProjectionAudit` 的投影核、量子态单比特边缘盲区、还是 `BGK1` 中有界扇入光锥造成的局域孤立与 `KRW1` 中组合退化（`TC`、`e^{-B}` KL 衰减）。
2. **四道防线纪律：** 任何进一步的复杂度推进，必须先通过 [`COMPLEXITY-BOUNDARY-CHARTER.md`](COMPLEXITY-BOUNDARY-CHARTER.md#4-route-b--the-four-wall-rejection-filter) 的四重过滤（相对化、可解特例对照 `3-XOR`、自然证明、代数化），并严格维持 `有限检验 ⊭ 永恒` 与 `动力规律 ⊭ 规范取向`。

---

## 3. 在途协作分支（尚未合流 `main`，统一以代码文本标记）

- **`OGP1`（`OverlapGapGluing`，分支 `antigravity/ogp1-overlap-gap-gluing-20261206`）：** 连接静态局部-全局粘合（`Becoming.Gluing` + `ComplexityBarriers`）、物理二维曼哈顿光锥（`dist₁(u, v) ≤ T ⇒ Ω(L)`）与重叠间隙性质（`OGP` ↔ 自盲吸锁），并构造 `GF(2)` `XOR-SAT` 跳变反例显式证明 `OGP ⊭ P ≠ NP`。路径：``theories/becoming/topics/OVERLAP-GAP-GLUING.zh.md``、``experiments/overlap-gap-gluing-lab/``。
- **`KRW2 / O1-ST`（`swarm-o1st-attack`）：** 先在 ``experiments/krw2-o1st-lab/`` 用纯 Python 精确求解器验证单轨迹对抗游走能否突破 `O5/O6` 的 $N^2$ 障碍（例如 `XOR_2 ⋄ MAJ_3` `16 → 20`、`Parity_3 ⋄ Parity_3` `82 → 88`），实证过关后再形式化。
- **`AC^0` 切换引理墙（`swarm-wkst-quantum`）：** 由 `3bd24e8d` 定向重构为可复用的 Håstad 切换引理 / `Parity ∉ AC^0` 经典下界底层模块（``AC0SwitchingWall.lean``），为后续复杂性证明提供通用基础。
