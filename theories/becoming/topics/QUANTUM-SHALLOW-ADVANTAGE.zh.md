# 无条件浅层量子优势（`QNC^0` 严格超越随机 `NC^0`）

**看板条目 `BGK1`** · Bravyi–Gosset–König（*Science* 2018）二维 Hidden Linear Function / Mermin–GHZ 关系 · `Seeing the Way（见道：理 ⊢ · 用 ▷ · 验 ⊭ · 独 ⊭）`

## 1. 核心问题与主要成果

**不用任何预言机、不用任何未证明假设（无需 `P ≠ NP` 或 `BQP ≠ PH`）**，一个仅有**常数深度（`depth = 5`）且只允许二维网格最近邻两比特门**的量子电路（`QNC^0`），能否无条件解决某个计算关系任务，使**所有有界扇入的经典电路族（`NC^0`，允许随机性及任意无界扇出 unbounded fan-out）**除非深度按网格边长呈对数增长（`Ω(log L)`），否则平均成功概率严格被压在 `3/4 + o(1)` 以下？

我们在 Lean 4 中完成并机器验证了这一完整无条件分离定理（入口文件 [`QuantumShallowAdvantage.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean)）：

- **量子常深度必胜上界（`depth = 5`，精确 Born 概率 `= 1`）：** 显式构造 5 层互斥且严格局域于二维晶格的量子电路 [`bgkGridCircuit`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/QNC0GridProtocol.lean)，对任意网格尺寸 `L`、合法路径实例 `spec : ValidGridSpec L` 以及承诺输入 `GHZPromise x₁ x₂ x₃`（`x₁ ⊕ x₂ ⊕ x₃ = false`），精确胜率恒为 **`1`**（[`bgkGridCircuit_win_prob_one`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/QNC0GridProtocol.lean)）；单比特约化密度矩阵严格等于完全混合态 `(1/2) • 1`（[`bgk_ghz_marginal_blindness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean)），向下直接衔接 [`QuantumOperatorLayer.PartialTrace`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PartialTrace.lean)。
- **零公理经典光锥下界（严格 `[]` 零公理，纯 `Init` 层）：** 任意深度 `d`、扇入 `K`、无界扇出的确定性经典电路，在全部 `4 * |ValidGridSpec L|` 个合法承诺输入上至多赢 `3 * |ValidGridSpec L| + 27 * K^d * L^6` 次，其中 `|ValidGridSpec L| = L^2 (L - 1)^2 (L - 2)^2 (L - 3)`（[`bgk_classical_win_count_le`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/ClassicalLightCone.lean)）。
- **随机化 `NC^0` 上限与 `Ω(log L)` 深度壁垒：** 推广到任意概率混合后，平均经典胜率满足 `avgClassicalWinProb R ≤ 3/4 + 27 * K^d * L^4 / (4 * (L - 1)^2 * (L - 2)^2 * (L - 3))`（[`bgk_randomized_nc0_upper_bound`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/RandomizedSeparation.lean)）；当 `L ≥ 1728 * K^d + 6` 时严格 `< 7/8`，从而欲达到 `≥ 7/8` 平均胜率必须满足对数深度下界 `Real.log ((L : ℝ) / 1728) / Real.log (K : ℝ) ≤ d`（[`bgk_classical_depth_log_lower_bound`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/RandomizedSeparation.lean)）。

---

## 2. 核心机制：为何量子 `5` 层即可，而经典必须 `Ω(log L)`

### A. 量子 `depth = 5` 协议（`QNC^0`）

在每个节点含 4 个端口（`north, south, east, west`）的 `L × L` 二维网格上：

1. **第 1–2 层（晶格 Bell 对制备）：** 在所有东向/南向源端口并行施加 `H`（`bgkLayer1`），再跨每条水平 `(east → west)` 与垂直 `(south → north)` 邻边并行施加 `CNOT`（`bgkLayer2`），两层内在全网生成相互独立的 Bell 对 `|Φ⁺⟩`。
2. **第 3–5 层（沿线 Bell 交换 + 枢纽 GHZ 融合 + 端点测量）：** 对任意合法规格 `spec`，[`routeGridSpec`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/ClassicalLightCone.lean) 构造三条互不相交的网格路径，将 `p₁, p₂, p₃` 引至不同端口汇聚于枢纽 `h = (hubRow, qMid.2)`。
   - **路径内部节点**：第 3 层做 `CNOT(in → out)`、第 4 层做 `H(in)`。对任意长度 `k` 归纳（[`path_swapping_exact_frame`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/GHZQuantumPrimitives.lean)）证明每条交换轨迹概率精确为 `(1/4)^k`，并在两端生成仅带路径测量异或 Pauli 框架 `(S_ℓ, T_ℓ)` 的等效 Bell 对。
   - **枢纽节点**：第 3–5 层依次施加 `CNOT(h₁ → h₂)`、`CNOT(h₁ → h₃)`、`H(h₁)`。定理 [`hub_ghz_fusion_six_qubit_exact`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/GHZQuantumPrimitives.lean) 证明 8 个枢纽结果 `(m₀, m₂, m₃)` 各以精确概率 `1/8` 出现，并将三个端点融合成 Pauli 框架下的 3 比特 GHZ 态。
   - **端点节点**：第 3 层施加 `S†^{x_ℓ}`、第 4 层施加 `H` 并测量 `(y₁, y₂, y₃)`。对全部 `64 × 8` 种 Pauli/枢纽框架与全部承诺输入，[`pauliFramed_ghz_born_prob_win_one`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/GHZQuantumPrimitives.lean) 证明合法结果总 Born 概率恒为 **`1`**。

### B. 经典浅层电路光锥障碍（`NC^0`）

任意深度 `d`、扇入 `K` 的经典电路（即便允许无界扇出），每个输出比特的反推光锥 `siteBackwardCone` 至多触及 `K^d` 个输入格点。通过对全部 `L^2 (L - 1)^2 (L - 2)^2 (L - 3)` 个合法路径实例做双计数，发生光锥串扰（两个端点或枢纽-端点光锥重叠）的实例数至多 `27 * K^d * L^6`。一旦处于光锥隔离态（`IsIsolated C spec`），含 Pauli 修正的 BGK 关系等价于三方局域 GHZ 策略，在 4 组承诺输入中至多赢 `3` 组（[`isolated_spec_wins_at_most_three`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/ClassicalLightCone.lean)）。

---

## 3. 五模块分层结构

| 模块 | 层级与公理等级 | 核心内容 |
| :--- | :--- | :--- |
| [`ClassicalLightCone.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/ClassicalLightCone.lean) | **L1**（纯 `Init` + `Becoming.Kernel.*`，`0` 公理） | 局域 GHZ `≤ 3/4` 壁垒、分层 `ClassicalCircuit`、`K^d` 光锥边界、三条不相交 L 形路由、双计数总上界 |
| [`GHZQuantumPrimitives.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/GHZQuantumPrimitives.lean) | **L2**（`Mathlib` + `QuantumOperatorLayer` + `QuantumMultiBody`） | Clifford 酉性、单比特最大混合边缘态、4 比特 Bell 交换、6 比特枢纽 GHZ 融合、任意长度 `k` 交换归纳 |
| [`QNC0GridProtocol.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/QNC0GridProtocol.lean) | **L2**（`Mathlib`） | 二维格点电路模型、网格边互斥性、5 层可验证局部电路 `bgkGridCircuit`、精确 Born 胜率 `1` |
| [`RandomizedSeparation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/RandomizedSeparation.lean) | **L2**（`Mathlib`） | 随机化 `NC^0` 概率混合、`3/4 + O(K^d/L)` 上界、渐近 `3/4` 极限、`L ≥ 1728*K^d + 6` 严格分离、`Ω(log L)` 深度下界 |
| [`QuantumShallowAdvantage.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean) | **根模块** + 双防火墙 | 统合定理 `bgk_headline_separation`、边界一（有限基准 `⊭` 永恒保真）、边界二（动力规律 `⊭` 规范目标）、边界三（`QNC^0 ≠ NC^0 ⊭ P ≠ BQP`） |

---

## 4. 诚实边界与数值检验

- **边界 1 — 有限检验 `⊭` 永恒保真（`Finite ⊭ Eternal`）：** 通过有限步硬件基准测试（`prefixTrace T`）永不蕴含渐近或永恒硬件保真（`bgk_finite_grid_prefix_wall`）；任何不误报理想硬件的有限监测器必定放过在 `T` 步后崩溃的轨迹（`bgk_sound_monitor_passes_hardware_collapse`）。
- **边界 2 — 是 `⊭` 应当（`Dynamics ⊭ Orientation`）：** 纯电路复杂度分离定理（`BGKLaw`）不蕴含任意规范性结论或 `Becoming.Unrestricted`（`bgk_evaluative_non_entails`、`bgk_cannot_entail_target`）。
- **复杂度边界（`QNC^0 ≠ NC^0 ⊭ P ≠ BQP`）：** 在 [`bgk_separation_cannot_entail_p_ne_bqp`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean) 中直接通过 `ParamIndep.cannot_entail` 证伪“由常深度量子分离推出 `P ≠ BQP`”。

### 形式化与实验校验工具

- Lean 独立审计、合约固定点与反篡改测试：
  - [`check_quantum_shallow_advantage.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/check_quantum_shallow_advantage.py)
  - [`test_quantum_shallow_advantage_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/test_quantum_shallow_advantage_tampers.py)
  - [`HeadlineContracts.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/HeadlineContracts.lean)
- 纯标准库数值态矢量实验与对照试验（Boundary Trials）：
  - [`run_bgk_lab.py`](../../../experiments/quantum-shallow-advantage-lab/run_bgk_lab.py) 与 [`test_bgk_lab.py`](../../../experiments/quantum-shallow-advantage-lab/test_bgk_lab.py)：逐一数值验证全 256 组 Pauli 框架 GHZ 概率分布、全 64 组 4 比特交换、全 512 组 6 比特枢纽融合、`L = 4` 全穷举（`2304/2304`）、`L ∈ {5,6,8}` 抽样验证（`400/400`），以及局域经典 `0.75` 天花板与非隔离 Y 图经典作弊对照（`4/4`）。
