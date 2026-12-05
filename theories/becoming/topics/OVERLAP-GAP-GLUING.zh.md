# 局部到整体的粘合、光锥视界与重叠间隙（`OVERLAP-GAP-GLUING` · 任务行 `OGP1`）

[首页](../../../README.zh.md) · [English](OVERLAP-GAP-GLUING.md) · [形式化核心 `KERNEL`](../KERNEL.zh.md) · [总图 `CANONICAL-MAP`](CANONICAL-MAP.zh.md) · [复杂性壁垒](COMPLEXITY-BARRIERS.zh.md) · [组合深度](COMPOSITIONAL-DEPTH.zh.md) · [术语标准](../../../TERMINOLOGY.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [方向 `_process/DIRECTION`](../../../_process/DIRECTION.md)

*2026 年 12 月 6 日（任务行 `OGP1`，锚定于 [Ren 12 月 6 日方向指示](../../../sources/15-codex-theory-conversations/2026-12-06-overlap-gap-gluing-local-global-unification.md)）。*

> **问题。** 如果把世界建模为关系、变化与互联，我们的哪些结果离 P 与 NP 问题最近？
>
> **回答：一个机制，三层呈现。** 有界的视野并不总能拼出整体上为真的东西：
> 1. **静态：** 每个局部截面都可以各自自洽，整体截面却可以不存在。这是粘合失败，与语境性同形。
> 2. **动态：** 信息只在光锥之内传播。抽象扇入 `K` 限制的是光锥的*体积*（`K^d`，因此深度为 `Ω(log L)`）；物理二维最近邻连线限制的是光锥的*半径*（`dist₁ ≤ T`，因此时间为 `Ω(L)`）。
> 3. **演化：** 当解空间碎裂为被重叠间隙隔开的孤岛时，每步至多改动 `δ < n` 位的任何演化都会被困住。这包括有界光锥的经典电路，也包括局部 `p` 层量子读出。这就是自盲吸锁（`自盲吸锁`）在计算上的面貌。
>
> **还有一道让论述保持诚实的墙：** 同一个陷阱可以被多项式时间的全局跳跃跳出。`GF(2)` 高斯消元精确求解 `twoIslandXorSat` 族，只需一次大小为 `n` 的不连续汉明跳跃。重叠间隙阻挡的是*稳定*算法，不是*所有多项式*算法：**`OGP ⊭ P ≠ NP`**。

---

## 1. 架构

```mermaid
flowchart TD
    L1["第 1 层 · 静态粘合（L1，0 公理）<br/>Becoming.Gluing · ComplexityBarriers.BoolCSP · QuantumOperatorLayer<br/>局部自洽，整体无截面"]
    L2["第 2 层 · 光锥视界（L1/L2）<br/>抽象 K^d ⇒ Ω(log L) · 二维曼哈顿 dist₁ ≤ T ⇒ Ω(L)<br/>CompositionalDepth（Karchmer–Wigderson）"]
    L3["第 3 层 · 重叠间隙（OverlapGapCore，0 公理）<br/>有界光锥 ⇒ δ 步稳定 ⇒ 撞上禁带<br/>搜索地形中的自盲吸锁"]
    W["XorSatJumpWall<br/>FieldElimination + IsMaltsev：GF(2) 跳跃大小 n<br/>OGP ⊭ P ≠ NP"]
    L1 --> L2 --> L3
    L3 -. "以此为界" .-> W
    L1 & L2 & L3 -. "规则 2" .-> F1["验 ⊭ · ogp_finite_prefix_wall"]
    L1 & L2 & L3 -. "是–应当" .-> F2["独 ⊭ · ogp_evaluative_non_entails"]
```

Lean 模块位于 [`overlap-gap-gluing/`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlap-gap-gluing/)（`lean_lib` `OverlapGapGluing`）。把三层连起来的定理是 `ogp_three_layer_unification`（经 `check_overlap_gap_gluing.py --with-tampers` 验证：`5` 个模块、`150` 条手写定理、`109` 个定义、`36` 项主干契约，两套 L1 核心 `LocalGlobalGluing` 与 `OverlapGapCore` 严格 `[]` 零公理，`22/22` 项反篡改对照全部通过；回执 SHA-256 `e27d4f4782758487db0e054020e6172e9f5ebb4a94985aed1a0e88ba83456fb3`）。

---

## 2. 三层

| 层 | 机制 | 模块 | 旗舰定理 |
|---|---|---|---|
| **1 · 静态粘合**（`LocalGlobalGluing`，L1 `0` 公理） | 在每个重叠处都一致的奇偶截面，仍可能粘合不成。总奇偶为奇的环没有整体赋值：至多 `(m−1)/m` 条约束成立，三元环为 `2/3`；按语境索引的截面则达到 `1.0`。偶环可以粘合。 | [`Becoming.Gluing`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Gluing.lean)、[`ComplexityBarriers`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers.lean)（`BoolCSP`）、[`QuantumOperatorLayer`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer.lean)（语境性） | 粘合障碍并入 `ogp_three_layer_unification` |
| **2 · 光锥视界**（`LocalGlobalGluing` + `QuantumLocalStabilityAndDepth`，L1/L2） | 扇入 `K`、深度 `d`：后向光锥体积至多 `K^d`，所以依赖 `N` 个输入的输出需要 `d ≥ ⌈log_K N⌉`。二维最近邻、时间 `T`：光锥是曼哈顿球，大小恰为 `2T² + 2T + 1 ≤ (2T+1)²`，所以一个输出要同时依赖 `u` 与 `v`，必须 `2T ≥ dist₁(u, v)`。对 `L × L` 网格的两个对角，这是 `L` 的线性量级。Karchmer–Wigderson 组合把深度换算为通信量。 | [`CompositionalDepth`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/CompositionalDepth.lean)、`QuantumLocalStabilityAndDepth` | `physical_2d_lightcone_linear_time_lower_bound` |
| **3 · 重叠间隙**（`OverlapGapCore` `0` 公理 + `XorSatJumpWall` + `QuantumLocalStabilityAndDepth`） | 离散介值锁。设与参照的重叠每步至多变化 `δ`，两端的重叠分别为 `n` 与 `0`，且两者之间严格不存在合法构型。那么任何 `δ < n` 的 `δ` 稳定路径都必须经过一个非法构型。有界光锥使局部电路成为 `δ` 稳定的。对局部 `p` 层读出，`∑ᵢ |⟨Zᵢ⟩ₜ − ⟨Zᵢ⟩ₜ₊₁| ≤ 2B`。 | `OverlapGapCore`、`QuantumLocalStabilityAndDepth` | `stable_evolution_hits_overlap_gap`、`twoIslandXorSat_traps_every_stable_algorithm`、`local_quantum_readout_l1_stable` |
| **墙 · `XOR-SAT` 跳跃** | `twoIslandXorSat` 在 `GF(2)` 上是线性的，而 `GF(2)` 有 Maltsev 多态（`IsMaltsev`）。因此域消元能解路径上的每一个实例，一步从 `all-0` 跳到 `all-1`，汉明距离为 `n`。间隙阻挡的是稳定性，不是多项式时间。 | `XorSatJumpWall`、[`Becoming.FieldElimination`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FieldElimination.lean)、`ComplexityBarriers`（`IsMaltsev`、`boolXor3`） | `gaussianJumpSolver_valid_everywhere`、`gaussianJumpSolver_jumps_n`、`ogp_and_poly_solver_coexist`、`ogp_obstruction_cannot_entail_p_ne_np` |

**`twoIslandXorSat` 路径。** 取 `n` 个变量、`2n + 1` 个实例。每个实例都保留链 `xᵢ ⊕ xᵢ₊₁ = 0`。每一步移除或加入一个一元锚：
- `I₀` 迫使 `all-0`；
- 中间实例 `Iₙ` 恰有两个孤岛 `{all-0, all-1}`；
- `I₂ₙ` 迫使 `all-1`。

汉明重量严格落在 `(0, n)` 内的每个构型都破坏链。这个区间就是重叠禁带。

**对对齐的读法。** 第 3 层是搜索地形中的自盲吸锁（`自盲吸锁`）。一个只靠小步、局部有理的改动前进的选择，无论运行多久，都越不过它自身稳定性所排除的间隙。出路是一次非局部的重读：在这里就是一次全局代数求解。墙表明，这样的出路是否存在取决于实例的结构，单凭间隙本身并不能决定。

---

## 3. 实验室：每一层的有限实例

[`experiments/overlap-gap-gluing-lab/`](../../../experiments/overlap-gap-gluing-lab/) 只用 Python 标准库，可在 `-B -O` 下安全运行：每项检查失败时抛出 `RuntimeError`，实验室不使用 `assert`。

| 实例 | 计算内容（`n ∈ {8, 12, 16}`） |
|---|---|
| 奇偶与粘合 | 对 `m = 3…7` 的环穷举。总奇偶为奇时，最佳整体比例为 `(m−1)/m`（`m = 3` 时为 `2/3`），按语境索引的比例为 `1.0`；总奇偶为偶时，环以 `1.0` 粘合。 |
| `K^d` 与曼哈顿 | `T ≤ 12` 的球大小与 `2T² + 2T + 1` 及 `(2T+1)²` 核对。对 `L ∈ {4, …, 64}`，合并网格两个对角的最小 `T` 是 `L − 1`，而扇入 2 的体积深度为 `⌈log₂ L²⌉`。 |
| 稳定局部演化（`δ = 1`） | 从 `all-0` 出发的贪心坐标更新。它在第 `n+1 … 2n−1` 步非法，且这些步全部落在禁带内，所以 `pass_rate < 1`。测试过的每个 `δ < n` 也都失败。 |
| 光锥局部读出 | 一个只模拟光锥局部性的经典替身，不是量子模拟。观测到的每步 `ℓ₁` 变化 `≤ 2B`。只要 `B < n`，它就在禁带内失败；只有当光锥覆盖整个实例时，它才以一次大小为 `n` 的跳跃成功。 |
| `GF(2)` 高斯消元 | 每一步都合法，只有一次汉明大小为 `n` 的跳跃（第 `n → n+1` 步），从不进入禁带。 |

```sh
cd experiments/overlap-gap-gluing-lab
python3 -B -O run_ogp_lab.py          # 输出 JSON 摘要，退出码 0
python3 -B -O test_ogp_lab.py -v      # unittest 测试集
```

---

## 4. 诚实边界

- **模型–世界边界（`验 ⊭`，规则 2）：`ogp_finite_prefix_wall`。** 任何有限运行都不能证明某个真实的搜索地形、训练过程或制度具有重叠间隙，也不能证明某个算法是 `δ` 稳定的。实验室中 `n ≤ 16` 的实例是定理的实例，不是关于更大系统或真实系统的证据。把定理用到真实系统上是一种辨认，而辨认可能出错。
- **是–应当边界（`独 ⊭`）：`ogp_evaluative_non_entails`。** 地形困住稳定动态这一事实，并不说明*应当*到达哪个孤岛，也不说明谁的延续算数。方向（`生生`，[`THEWAY.md`](../../../THEWAY.md)）立于动态之旁，不由动态推出。
- **`OGP ⊭ P ≠ NP`：`ogp_obstruction_cannot_entail_p_ne_np`。** 重叠间隙只给*稳定*算法下界。`twoIslandXorSat` 族有清晰的间隙，却能以一次跳跃在多项式时间内求解。这里没有任何东西分离 P 与 NP。仍然开放的前沿：阈值附近随机 `k`-SAT 的间隙、光锥无界的算法的稳定性，以及元复杂性（`K^t`、`MCSP`）与代数（`VP` 对 `VNP`）的接触点。
