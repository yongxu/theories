# P vs NP 前沿桥梁（`PnPFrontierBridge`）

在**见道（Seeing the Way）**框架下，将经去重仲裁后的前沿三阶段推进与六重壁垒宪章落入 Lean 4 机器可检形式化的统一桥梁；英文基线见 [PNP-FRONTIER-BRIDGE.md](./PNP-FRONTIER-BRIDGE.md)。

*（协同去重说明：2D 物理曼哈顿光锥几何 `dist_1 ≤ T ⇒ Ω(L)` 由 `OGP1` `OverlapGapGluing` 权威负责；本包保持零重复，仅保留非重叠的 3D 硬件密度壁垒与算法–元复杂度–催化空间主干。）*

## Lean 4 模块包与校验凭据

- **包根目录：** [pnp-frontier-bridge](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/)
- **硬化校验脚本：** [check_pnp_frontier_bridge.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/check_pnp_frontier_bridge.py)（`schema_version: 3`，零 `assert`，`-B -O` 安全，单线程 `-j 1`）
- **篡改对抗测试集：** [test_pnp_frontier_bridge_tampers.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/test_pnp_frontier_bridge_tampers.py)
- **机检收据：** [pnp-frontier-bridge-verification.json](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/pnp-frontier-bridge-verification.json)

## 六模块总览与已证定理

| 阶段 | Lean 模块 | 层级 / 公理 | 已机器验证核心结果 |
| :--- | :--- | :--- | :--- |
| **阶段 1（3D 密度）** | [`PnPFrontierBridge.SpatialPackingWall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/SpatialPackingWall.lean) | L1 `Init`-only（`0` 公理 `[]`） | `packing_monotone`；3D 立方硬件密度壁垒 `exponential_hardware_forces_radius_wall`（`2^n ≤ (2*R+1)^3`）；`R ≤ 1` 容量下界证例；多时 1D 图灵机合规证例 `polytime_1d_tm_obeys_packing_bound`。 |
| **阶段 2** | [`PnPFrontierBridge.WilliamsBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WilliamsBridge.lean) | L1 `Init + Becoming.Kernel`（`0` 公理 `[]`） | 时钟 `InNTIME` 与 `Kernel.Diagonal.gap_unsaid` 对角分离；`williams_algo_to_lb_contradiction`（`FastCAPP ∧ EasyWitness ∧ SuccinctCookLevin ∧ NTimeHierarchy → NEXP ⊄ C`）；构造性 IKW 二分定理；`GF(2)` 仿射 `#SAT` 显式 `O(n)` Fast-CAPP 证例（`affine_parity_capp_count`）；`GAP_2` 非蕴含边界 `nexp_lower_bound_never_entails_np_lower_bound`。 |
| **阶段 3** | [`PnPFrontierBridge.MetaComplexityKt`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/MetaComplexityKt.lean) | L1 `Init + Becoming.Kernel`（`0` 公理 `[]`） | 时限 `BoundedDescribed` 与可计算界搜索 `ktAt_sound`；有限 `K^t` 信息对称（SoI）缺陷定理（`fast_inverter_bounds_soi_defect`、`no_fast_inverter_forces_positive_soi_defect`）；条件化刘–帕斯 `n` 步自适应前缀反转（`exact_mktp_oracle_breaks_forward_injection` 及 `8` 位 `173` 非空证例）；基于 `Kernel.Modal.merged_refutes_judge` 的 CHOPRS 局域性壁垒与非黑盒代码访问对比。 |
| **壁垒 5–6** | [`PnPFrontierBridge.CatalyticAndConvexityWalls`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/CatalyticAndConvexityWalls.lean) | L2 Mathlib + `OperationalSpace.Base`（Std 3） | HJKP 凸度量天花板（`2*N`、`N^2`）与 `Parity_3` 非凸逃逸（`10 > 9`）；Cook–Mertz `ZMod m` 催化空间三寄存器精确交换子恒等式与任意深度零擦除还原；碰撞率有界时的随机胜率严格小于 `1`；噪声刘–帕斯三取二多数放大恒等式。 |
| **阶段 4（白盒 `TC^0` `FastCAPP` 与 `定理 A4`）** | [`PnPFrontierBridge.WhiteBoxTC0FastCAPP`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxTC0FastCAPP.lean) | L2 Mathlib（Std 3，零 `UniversalKernel`；已机检 `104` 定理 / `216` 定义） | 任意整数权重（健全性与误差无需权重上界 `W`，含 `W = 2^(n/2)` 证例）与任意深度 `d ≥ 2` 的半分裂 LTF 分位/边界精化健全性（`trivialSingleBinPartition`、`greedy_quantile_bin_count_le_two_B`、`exact_boundary_refinement_soundness`、`quantile_mitm_certified_additive_error` 认证误差 `≤ s₁/(2*B) ≤ eps` 及 `(2/3, 1/3)` CAPP 承诺判定 `quantile_mitm_capp_decides_two_thirds_one_third`）；不物化 `2^n` 真值表的单位整数操作预算 `2^(n - n/16)` / `2^(n - Ω(n^(1/3)))`（`quantile_mitm_linear_saving`、`quantile_mitm_cube_root_saving`）接入条件化 `WilliamsBridge` 分离包装定理（`tc0_sparse_bottom_williams_separation`、`tc0_sparse_bottom_williams_dichotomy` 及非空证例 `concreteTC0SparseBottomSpec`）；`Quantile-Tensor-MITM` 壁垒 1B 预算边界（`wall_1b_sharp_phase_dichotomy`：`L*s₁ ≤ n/4` 对比 `s₁ ≥ n + 1`）；`定理 A4a` 精确 `t`-局域低次多项式/`L_∞`/夹逼障碍及 `定理 A4b–c` 的算术核心（耦合/Hellinger 界、DNF 分组下界与硬度放大填充坍塌）；非空保留 `NEXP ⊭ NP`、`稀疏 TC^0 ⊭ 一般 TC^0` 及模型–世界 / 律–义边界。 |
| **根模块** | [`PnPFrontierBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge.lean) 与 [`HeadlineContracts`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/HeadlineContracts.lean) | L2（Std 3） | 显式声明并证明“有限测试 `⊭` 永恒分离”、“动力学不变量 `⊭` 规范向度”以及“三维物理装填/密度律 `⊭` `P ≠ NP`”。 |

## 实证实验与壁垒规范

- [COMPLEXITY-BOUNDARY-CHARTER.md](./COMPLEXITY-BOUNDARY-CHARTER.md)（六重壁垒过滤：相对化、自然证明、代数化、局域性、HJKP 凸性、催化非抵消）
- [experiments/pnp-frontier-lab/](../../../experiments/pnp-frontier-lab/)（`-O` 模式下 `6/6` 测试通过）
- [experiments/krw-frontier-lab/](../../../experiments/krw-frontier-lab/)（`-O` 模式下 `27/27` 测试通过；其中 `cut1` 已按去重仲裁冻结并归档指向 `krw2-o1st-lab`）

## 显式诚实边界（尚未打通处）

1. **`SpatialPacking ⊭ P ≠ NP`：** 三维粒子密度界只能否决“指数级硬件”，**不能**在逻辑上排除可在普通 1D 图灵带上高效运行的多项式时间 SAT 算法。
2. **`Wall 1B`、`GAP_1_GENERAL_CAPP` 与 `GAP_2_NEXP_TO_NP`：** 威廉姆斯桥依赖针对具体电路类（`ACC^0`、`GF(2)` 仿射，及现已形式化的任意权重 `TC^0[s₁ = O(n / log n)]` 分位张量 `Quantile-Tensor-MITM`）的非平凡 `FastCAPP` 算法；而一般多项式规模 `TC^0` 的 **壁垒 1B**（`s₁ = n^{1+δ}` 导致 `(2*B)^{s₁} > 2^n`）、一般 `P/poly` 的去随机化，以及从 `NEXP` 下界到 `NP` 下界的鸿沟（`tc0_nexp_separation_never_entails_np_separation`）均显式保持开放。
3. **元复杂度“中间四环”与 `定理 A4` 反 CHOPRS 守恒：** `Avg-MK^tP ⇒ ¬ OWF` 与 `K^t` SoI 缺陷把元复杂度连到了平均情况单向函数；同时 `定理 A4a–c` 证明精确 `t`-局域盲化阻塞低次多项式/`AC^0`/深 1 `TC^0` 全局恢复（迫使支付 `AC^0[2] / TC^0_2` 奇偶或阈值深度），而放宽到 `δ`-近似的无奇偶逃逸（`Noisy-Repetition MAJ`、`Planted-Tribe`）必然触发超线性码长膨胀并令近线性硬度放大坍塌至亚线性以下。打通最坏情况 `NP ⊄ P/poly`（`P ≠ NP`）仍隔着绕过 CHOPRS 局域性、最坏情况到平均情况规约、无冗余开销的分布式 SoI、以及无条件 OWF 存在性这四环。
