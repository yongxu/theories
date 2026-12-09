# 未占领物理前沿第四波：非阿贝尔规范边缘模、自旋子激波 QNEC、洛伦兹路径积分符号壁垒与 Lean `B04`/`C01` 去前提化剥离（`PF4`）

**前沿综合报告（`PF4`，`order: 367`）** · [English Version](paper-en.md) · [论文索引](README.md) · [第三波论文（`PF3`）](../unclaimed-physics-frontiers-wave3/paper-zh.md) · [机检引用清单](citations.json) · [论文总目录](../README.md)

**认知地位分层纪律。** 全文严格区分每条陈述的认知地位：
- **`[理 ⊢]` 形式化理论：** 全部经 Lean `v4.30.0-rc2` 机器核验（`0` `sorryAx`、`-DwarningAsError=true`），区分为 **`0` 公理构造性 `Init`-only（`[]`）** 核心（`DiscreteCausalSpacetime`）与 **Mathlib 解析（`Std 3`）** 定理（`TypeIIIQNEC`、`LorentzianSpacetimeGravity`）。
- **`[用 ▷]` 实证与数值接触：** 预注册、确定性的 C99 + 纯标准库 Python 实验室（`-B -O -W error` 下 `14/14` 单元测试全部通过，零裸 `assert`，`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）。`PGA5` 全部败北预言（`Track 1`：`1 SUPPORTED / 5 DEFEATED`；`Track 2`：`2 SUPPORTED / 5 DEFEATED`；合计 `3 SUPPORTED / 10 DEFEATED`）均原样保留。
- **`[验 ⊭]` 模实边界与 `[独 ⊭]` 律义边界：** 由机器校验的 `FinitePrefixFirewall` 与 `ParamIndep` 定理锁死，禁止仅凭有限日志或纯动力学推演出连续流形证书或规范立场（[`THEWAY.md`](../../THEWAY.md)）。

---

## 摘要

物理前沿第四波（`PF4`）正面推进 `PF3` 留下的三项开放物理与形式化缺口：（1）**非阿贝尔规范禁闭、拓扑边缘模纠缠、交错钉扎 XXZ 度规恢复、紫外 QNEC 跨界与相向手征自旋子激波碰撞**（`PGA5 Track 1`，C99 双格点 DMRG / TEBD2 / 稀疏 Krylov ED）；（2）跨精确 `N in {4..8}` 与采样 `N in {8..32}` 系综的**洛伦兹复相位因果集路径积分** $\sum \exp(i S_{\mathrm{BD}} / \hbar)$（`PGA5 Track 2`，C99 128 位比特掩码 `double complex` 内核）；以及（3）**三项 Lean 4 形式化深化**（`Track 3`）：零公理非阿贝尔边缘能隙与振荡 KR 相位抵消（`DiscreteCausalSpacetime`）、**`B04` KMS 带模流去前提剥离**与精确三项 Mathlib `Real.log` Donnelly–Wall / Soni–Trivedi 定理（`TypeIIIQNEC`），以及 **`C01` Alexandrov/Busemann 雷达坐标卡剥离**（`LorentzianSpacetimeGravity`）。在 `13` 项预注册 `PGA5` 预测中，`3` 项获证支持（`SUPPORTED`）、`10` 项按冻结判据原样证伪（`DEFEATED`），如实暴露真实的物理天花板与数值边界。

---

## 1. 非阿贝尔规范边缘模、钉扎度规与自旋子激波（`PGA5 Track 1` · `用 ▷`）

预注册 SHA-256 `b339cca54770bef8a0678219c288778144c30934316ff38707edef2d3e5747ab`（[`experiments/pga5-nonabelian-gauge-and-shockwave-qnec/RESULTS.md`](../../experiments/pga5-nonabelian-gauge-and-shockwave-qnec/RESULTS.md)；`8/8` 单元测试通过；`1 SUPPORTED / 5 DEFEATED` 原样保留）：

1. **2+1D $S_3$ Kitaev 量子双模型与 $Z_2$ 对照（`2x2` 环面，`P_NA_S3_QUANTUM_DOUBLE` SUPPORTED）：**
   在 `1,393` 维高斯律约化物理希尔伯特空间中，$S_3$ 在 $h=0$ 展现精确 8 重拓扑简并（`E7 - E0 = 1.8e-15`，激发能隙 `E8 - E0 = 1.0000`，对比 $Z_2$ 为 4 重），在 $h=0.3$ 轻微分裂（`E1 - E0 = 0.01921`，`<B_p> = 0.9630`），并在 $h=1.0$ 进入有能隙禁闭相（`E1 - E0 = 1.7707`，`<B_p> = 0.2610`）。跨 4 顶点柱面割，三项分解 `S_ext = H_center + sum_R p_R ln(dim R) + S_distill` 精确成立至 `<= 6.16e-15`，二维不可约表示不可约非阿贝尔边缘模熵 `S_na` 随禁闭单调衰减（`1.8484 -> 1.6091 -> 0.0575`，而 $Z_2$ 恒为 `0.0`），同时可蒸馏纠缠 `S_distill` 从 `1.1675 -> 1.1044 -> 0.0409` 崩塌。
2. **1+1D $SU(2)$ Kogut–Susskind 禁闭与边缘纠缠（`L in {4, 6, 8}`，`P_NA_SU2_CONFINEMENT` 与 `P_NA_SU2_ENTANGLEMENT` 原样 DEFEATED）：**
   约化精确对角化在 `L=4` 与显式未约化 Fock+链路全空间精确吻合至 `4.44e-16`（`|dE0| = 8.88e-16`）。在 `L=8`（`dim=1702`，$m_q/J=0.5$）上，增大耦合 $g^2 a/J \in \{0.0, 0.5, 1.5, 3.0\}$ 单调拉开介子能隙（`1.21835 -> 1.46692 -> 1.70067 -> 1.91640`）、压制电通密度 `<E^2>`（`0.20400 -> 0.12559`）并给出严格为正且随禁闭递减的 `S_na`（`0.16148 -> 0.14758 -> 0.12825 -> 0.10605`）；轻夸克（$m_q/J=0.1$）也如预期屏蔽能隙（`0.72727`）。但 `P_NA_SU2_CONFINEMENT` 在 `L=8` 静态弦断裂判据败北，因交错费米子奇偶振荡令 `V_l(5) - V_l(3) = 0.2692 > 0.5*(V_l(2) - V_l(1)) = 0.0454`；`P_NA_SU2_ENTANGLEMENT` 败北仅因 `dim=1702` 下 SVD/Krylov 三项分解残差（`1.65e-12`）大于冻结的 `1e-14` 容差。
3. **以交错钉扎场破解 `PF3` $\Delta=2.0$ Néel 猫态（`L=32`，`P_NA_XXZ_PINNED_METRIC` 原样 DEFEATED）：**
   DMRG 与 `L=10` ED 偏差仅 `|dE| = 1.60e-14`。在 `h_stag = 0` 处的 $Z_2$ GHZ 猫态平台（`MI(10) = 0.110`、`S_half = 0.8894`、`corr_1d = 0.7896`）在微弱 `h_stag = 1e-4` 下仍未破缺（`MI(10) = 0.108`、`corr_1d = 0.7900 < corr_log1d = 0.8650`），因此触发 `>= 1e-4` 全满足判据的证伪。较强钉扎彻底坍缩猫态（`1e-2` 处 `MI(10) = 7.59e-5`）并在 `h_stag = 1e-1` 完整恢复一维欧氏线性度规（`MI(10) = 4.89e-7`、`S_half = 0.2043`、`corr_1d = 0.99771 > corr_log1d = 0.94238`）。
4. **紫外 QNEC 跨界与相向手征自旋子激波碰撞（`L=64` XXZ、`L=32` MFI，`P_NA_QNEC_UV_CROSSOVER` 与 `P_NA_COLLIDING_SPINONS` 原样 DEFEATED）：**
   在 `L=64` XXZ（$\Delta \in \{0.0, 0.5, 1.0\}$）上，收窄波包宽度 $\sigma \in \{2.5, 1.2, 0.8\}$ 如期拉出单调紫外 `h=1` 违背跨界（$\Delta=0.5$：`+0.00017 -> +0.00130 -> +0.02536`），同时同子格 `h=2` 空间（`<= +0.00068`）与 Bethe 零射线 `du=4` QNEC（$\sigma=0.8$ 时 `<= +0.00172`、$\sigma=1.2$ 时 `<= +0.00056`）依然成立；`P_NA_QNEC_UV_CROSSOVER` 判负源于混沌 MFI（`L=32`）在 $\sigma=0.8$ 下未出现 `h=1` 违背（`-0.00003 < +0.00002`）。对撞手征波包（`+k0` 对 `-k0`）中，纠缠前锋保持亚音速因果传播（`v_E_front = 0.8997 < 0.9720 < 0.9910 < v_s`），中链纠缠剧烈抬升（`dS_mid` `0.003 -> 1.405..1.518`），且全轨迹 `h=2` 总 QNEC 严格成立（`<= +0.00012`，余量 `1.6512..2.0973`），仅因碰撞峰值处 `chi=48` TEBD2 截断误差（`3.62e-6..7.09e-6`）略超 `1e-6` 阈值而判负。

---

## 2. 洛伦兹因果集路径积分与符号问题指数壁垒（`PGA5 Track 2` · `用 ▷`）

预注册 SHA-256 `f9cdfdaed660a9f42242454be6f01ab2b23bed0873622403baa04fed7ca26de2`（[`experiments/pga5-lorentzian-causalset-path-integral/RESULTS.md`](../../experiments/pga5-lorentzian-causalset-path-integral/RESULTS.md)；`6/6` 单元测试通过；`2 SUPPORTED / 5 DEFEATED` 原样保留）：

| 编号 | 裁决 | 实测定量证据与精确胜负机制 |
|---|---|---|
| `P_LOR_1` | **DEFEATED** | `N=4..8` 精确复现 OEIS A000112（`16..16999`）与 A001035（`219..431723379`）；Neumaier 求和每偏序精度达 `0.5 ULP`（`N=5` 为 `1.07e-16`、`N=7` 为 `1.52e-16`），但未归一化绝对差 `4.547e-13`（`N=5`）与 `9.313e-10`（`N=7`）超出 `1e-13`/`1e-12` 冻结阈值。 |
| `P_LOR_2A` | **DEFEATED** | 在 $\beta = 1/\hbar = 2.0$ 下，`N=8` 欧氏 4D BDG 塌缩至 KR（`Euc KR = 1.0000` 对比洛伦兹 `0.3016`），但 `N=6,7` 时 `-16 N_2` 项把欧氏权重推向 `h>=4` 瓶颈集（`0.3333, 0.2500 < 0.4719, 0.2980`）。 |
| `P_LOR_2B` | **SUPPORTED** | 跨 `N=6,7,8`，裸作用量满足 `|Z_manifold| > |Z_KR_h23|`（`2D_bare` `k=0.5`：`4.95x, 52.77x, 20.78x`；`4D_bare` `k=pi/2`：`1.60x, 4.46x, 6.31x`），但须注明有限 $N$ 前提：`N=8` 时 `manifold_like`（`2.701亿`）在组合基数上已多于 `kr_h23`（`1.485亿`）。 |
| `P_LOR_3A` | **DEFEATED** | 跨 `N in {8..32}`，$\Omega_{2D}$ `4D_bare` 的作用量方差（`N=32` 达 `11,535.65`）反而略高于无约束 `P_N`（`9,345.69`），因该尺度下无约束 `kr_fraction` 仅 `0.002`，而 $\Omega_{2D}$ 跨越链到反链。 |
| `P_LOR_3B` | **DEFEATED** | 两种系综均遭遇超二次符号问题壁垒（`alpha = 1.81..2.47`、`gamma = 1.75..2.41`），在 `N=12..16`（`4D_bare`）与 `N=24..32`（`2D_bare`）即触及 `3 * sigma_MC` 噪底，但 `4D_bare` 中 `alpha_unconstrained`（`2.174`）未超越 `alpha_omega2d`（`2.186`）。 |
| `P_LOR_4A` | **SUPPORTED** | 严格保持 $S \to -S$ 幅值对称性（`< 1e-13`），且 $\epsilon$-涂抹（`eps in {0.1, 0.25}`）在 2D 与 4D 全部 `N in {6..24}` 均大幅抬高有效采样率 `|<exp(i S_BD / hbar)>_pq|^2`（如 `N=24` `4D` $\Omega_{2D}$ 从 `4.18e-3` 升至 `0.986`）。 |
| `P_LOR_4B` | **DEFEATED** | 离散 Hasse 最速下降相位阻尼（`alpha=0.25`）保持 $S \to -S$ 对称性（`< 1e-13`）并在 `N=12..24` 指数压制 KR2/KR3（`N=24` `4D_eps_0.25`：`<w_SD>(d4) = 0.899` 对比 `kr2 = 0.119`），但在 `N=6,7,8` 菱形局域差分 `<dS^2>` 大于 `h=2` 而判负。 |

---

## 3. Lean 4 形式化：非阿贝尔边缘/相位核心、`B04` KMS 剥离与 `C01` 雷达坐标卡剥离（`Track 3` · `理 ⊢`）

### 3.1 零公理边缘模与振荡相位核心（`DiscreteCausalSpacetime`）

在 [`NonAbelianEdgeAndPhaseCancellation.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean) 与根文件 [`DiscreteCausalSpacetime.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime.lean)（回执 `57e44835c643`，`338` 定理 / `771` 声明，`0` 公理 `[]`，`tampers_checked: true`）中，我们提炼出 `PGA5` Tracks 1–2 的纯组合零公理骨干（`U1`–`U10`）：
- **阿贝尔与非阿贝尔规范中心分裂（`U1`–`U4`）：** `nonabelian_edge_center_fiber_split` 在相同经典概率权重下构造 `FiberSplit`；`abelian_edge_gaps_vanish` 证明纯阿贝尔中心边缘希尔伯特维数恒为 `1`，而 `dyadic_hilbert_dim_lower_bound` 与 `nonabelian_casimir_gap_pos` 证明 `2 ^ dyadicEdgeWeightSum <= totalEdgeHilbertDim` 且边缘维数严格 `>= 2`。
- **构造性 `Int` KR 振荡相消（`U5`–`U10`）：** `oscKRBlock_cancels` 与 `osc_kr_cancellation_manifold_survives` 证明对称振荡 KR 相位块精确归零而正流形部门权重严格存活，配以 `FinitePrefixFirewall`（`U7`）、`ParamIndep`（`U8`、`U9`）与根综合定理 `discreteCausalSpacetime_edge_phase_law_holds`（`U10`）。

### 3.2 `B04` KMS 带模流剥离与三项边缘模熵（`TypeIIIQNEC`）

在 [`B04KMSStripAndNonAbelianQNEC.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean)（回执 `05496e923565`，`114` 定理 / `62` 定义 / `14` 类型 = `190` 声明，`Std 3`，`61/61` `HeadlineContracts`，`26/26` 反篡改通过）中：
- **`B04` 去前提剥离与 Powers $R_{1/2}$ 非平凡见证（`U11`–`U13`）：** `b04_qnec_from_kms_modular` 通过 Mathlib 中值定理（`exists_hasDerivAt_eq_slope`）从 `KMSModularGeneratorData` 推出 `NullCutArakiSystem` 的 `nonneg_at`、`hStripPos` 与 `hSumRule`，直接调用 `TypeIIIQNEC.typeIII_qnec_from_hsmi_and_anec`；`kmsModular_local_window_sum_rule` 给出有限窗口能量密度求和律 `E_0 (b - a) <= f'(b) - f'(a)`；`expNullCut_second_deriv_pos` 构造出 `f(x) = exp(-x)`、`f''(x) > 0` 的非平凡 Powers $R_{1/2}$ 柱面见证。
- **精确三项非阿贝尔边缘模熵分解（`U14`–`U18`）：** `donnelly_wall_soni_trivedi_three_term_entropy` 在 Mathlib `Real.log` 中精确证明 `S_ext = H_center(p) + sum_r p_r log(d_r) + S_distill`；`nonabelian_edge_entropy_pos_iff` 给出严格正性充要刻画；`center_choice_fiber_split_distillable_invariant` 构造固定 `(p, S_distill)` 的规范中心 `FiberSplit`；`U17`–`U18` 锁定有限截断与规范独立边界。

### 3.3 `C01` Alexandrov/Busemann 雷达坐标卡剥离（`LorentzianSpacetimeGravity`）

在 [`C01AlexandrovRadarChartPeel.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean) 与根文件 [`LorentzianSpacetimeGravity.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity.lean)（回执 `059b9f17b850`，`180` 定理 / `123` 定义 / `26` 类型 = `329` 声明，`Std 3`，`142/142` `HeadlineContracts`，`33/33` 反篡改通过）中：
- **`C01` 剥离与 1+1D 闵氏非空见证（`U19`–`U22`、`U27`）：** `radarSplitting_derives_tangentConeUnique` 与 `c01_radar_splitting_gives_local_chart` 直接从 Alexandrov/Busemann `RadarFrameSplittingData` 导出 `tangentConeUnique` 双 Lipschitz 雷达坐标卡并接入 `tcd_tangent_cone_gives_local_chart`；`realRadarDist_minkowski2D_eq` 精确算得 1+1D 闵氏雷达距等于 `max(|dt|, |dx|)`；`minkowski2D_radar_witness_gives_local_chart` 给出经由 `C01` 剥离的非空 Busemann 锚定见证（根综合 `c01_radar_synthesis_holds`，`U27`）。
- **分支盈余 `FiberSplit` 与边界锁（`U23`–`U26`）：** `branching_excess_fiber_split` 与 `nonzero_branching_excess_obstruction` 证明有限尺度窗口雷达一致对测地线分支盈余（`>= 1/2`）失明，并由 `FinitePrefixFirewall`（`U25`）与 `ParamIndep`（`U26`）封锁。

---

## 4. 诚实认知边界（`验 ⊭`、`独 ⊭`）与开放前沿

1. **有限实验日志与截断边界（`验 ⊭`，`U7`、`U17`、`U25`）：** `NEVER_CERTIFIED_BY_FINITE_LOGS = True` 与 `PGA5` `10/13` 原样证伪表明，有限扫参、有限表示截断与有限尺度雷达窗口永不能替连续极限或全局光滑性签发永恒证书。
2. **事实与规范不可跨越（`独 ⊭`，`U8`、`U9`、`U18`、`U26`）：** 非阿贝尔边缘模谱、KMS QNEC、洛伦兹相位干涉与雷达坐标卡分裂永不蕴涵 `Becoming.Unrestricted` 或任何规范价值选择（[`THEWAY.md`](../../THEWAY.md)）。
3. **尚未证明的开放前沿（`Not proved`）：** 连续极限 3+1D 非阿贝尔 QCD 禁闭、突破 `N ~ 16` 以上的 `4D_bare` 指数符号墙、一般相互作用 4D QFT 无界 Tomita–Takesaki `Delta^{it}` 构造（`B04`），以及不预设 `RadarFrameSplittingData` 的动态弯曲洛伦兹 `C01` 分裂构造仍保持开放。

---

## 5. 机检定理总账本（`U1`–`U27`）

| 形式化包 | 收据路径（`experiments/integrated-correction/general-framework/generative-basis/lean/...`） | SHA-256 前缀 | 自撰定理 / 声明 |
|---|---|---|---|
| `DiscreteCausalSpacetime`（`PF4` 轻量级） | `discrete-causal-spacetime/discrete-causal-spacetime-verification.json` | `57e44835c643` | `338` / `771`（`[]` ax） |
| `TypeIIIQNEC`（`PF4` 重量级 1） | `typeiii-qnec/typeiii-qnec-verification.json` | `05496e923565` | `114` / `190`（`Std 3`） |
| `LorentzianSpacetimeGravity`（`PF4` 重量级 2） | `lorentzian-spacetime-gravity/lorentzian-spacetime-gravity-verification.json` | `059b9f17b850` | `180` / `329`（`Std 3`） |

| ID | Package | Axiom Tier | Lean Theorem (`#L`) | Verified Claim |
|---|---|---|---|---|
| `U1` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`nonabelian_edge_center_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L191) | 0公理规范中心阿贝尔 vs 非阿贝尔 `FiberSplit` |
| `U2` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`abelian_edge_gaps_vanish`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L208) | 0公理定理：纯阿贝尔中心 Casimir 盈余归零 |
| `U3` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`dyadic_hilbert_dim_lower_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L244) | 0公理边缘希尔伯特维数二进指数下界 |
| `U4` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`nonabelian_casimir_gap_pos`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L306) | 0公理非阿贝尔 Casimir 盈余与维数 `>= 2` 严格正性 |
| `U5` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`oscKRBlock_cancels`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L356) | 0公理对称振荡 KR 相位块精确抵消归零 |
| `U6` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`osc_kr_cancellation_manifold_survives`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L376) | 0公理 KR 抵消下正流形部门联合存活 |
| `U7` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`lorentzian_phase_prefix_cannot_certify`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L543) | 0公理 `FinitePrefixFirewall` 振荡相位前缀墙 |
| `U8` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`lorentzian_phase_cancel_not_entails_normative`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L574) | 0公理洛伦兹相位抵消律义独立性（`独 ⊭`） |
| `U9` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`nonabelian_edge_not_entails_target`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean#L589) | 0公理非阿贝尔规范扇区存在律义独立性（`独 ⊭`） |
| `U10` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`discreteCausalSpacetime_edge_phase_law_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime.lean#L331) | 0公理边缘模与相位抵消根包统一综合 |
| `U11` | `TypeIIIQNEC` | `Std 3` | [`b04_qnec_from_kms_modular`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean#L138) | `B04` 剥离：由 KMS 模数据导出 `NullCutArakiSystem` 与 QNEC |
| `U12` | `TypeIIIQNEC` | `Std 3` | [`kmsModular_local_window_sum_rule`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean#L160) | 有限区间正能量密度求和律 `E0*(b-a) <= f'(b)-f'(a)` |
| `U13` | `TypeIIIQNEC` | `Std 3` | [`expNullCut_second_deriv_pos`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean#L1345) | 非平凡（`f'' > 0`）Powers $R_{1/2}$ 解析柱面见证 |
| `U14` | `TypeIIIQNEC` | `Std 3` | [`donnelly_wall_soni_trivedi_three_term_entropy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean#L1623) | Mathlib `Real.log` 精确三项非阿贝尔边缘模熵分解 |
| `U15` | `TypeIIIQNEC` | `Std 3` | [`nonabelian_edge_entropy_pos_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean#L1714) | 充要条件：`sum p_r log(d_r) > 0 <-> exists r, p_r > 0 and d_r >= 2` |
| `U16` | `TypeIIIQNEC` | `Std 3` | [`center_choice_fiber_split_distillable_invariant`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean#L1772) | 保持 `(p, S_distill)` 不变的规范中心 `FiberSplit` |
| `U17` | `TypeIIIQNEC` | `Std 3` | [`edge_mode_cutoff_prefix_cannot_certify`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean#L1810) | `FinitePrefixFirewall` 证伪有限表示截断边缘模证书 |
| `U18` | `TypeIIIQNEC` | `Std 3` | [`b04_kms_nonabelian_not_entails_normative`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/B04KMSStripAndNonAbelianQNEC.lean#L1838) | `ParamIndep` 锁（`独 ⊭`）：KMS 模 QNEC 与边缘模律不推规范 |
| `U19` | `LorentzianSpacetimeGravity` | `Std 3` | [`radarSplitting_derives_tangentConeUnique`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean#L70) | `C01` 剥离：由雷达分裂导出 `tangentConeUnique` |
| `U20` | `LorentzianSpacetimeGravity` | `Std 3` | [`c01_radar_splitting_gives_local_chart`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean#L122) | `C01` 剥离直通 `tcd_tangent_cone_gives_local_chart` |
| `U21` | `LorentzianSpacetimeGravity` | `Std 3` | [`realRadarDist_minkowski2D_eq`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean#L195) | 精确证明 1+1D 闵氏雷达距等于 `max(|dt|, |dx|)` |
| `U22` | `LorentzianSpacetimeGravity` | `Std 3` | [`minkowski2D_radar_witness_gives_local_chart`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean#L330) | 非空 1+1D 闵氏 Busemann 锚定 `C01` 雷达图卡见证 |
| `U23` | `LorentzianSpacetimeGravity` | `Std 3` | [`branching_excess_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean#L354) | 有限尺度测地线分支盈余 `FiberSplit` 构造 |
| `U24` | `LorentzianSpacetimeGravity` | `Std 3` | [`nonzero_branching_excess_obstruction`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean#L381) | 分支盈余 `>= 1/2` 证伪 `eps = 1/4` 双 Lipschitz 坐标卡 |
| `U25` | `LorentzianSpacetimeGravity` | `Std 3` | [`finite_scale_window_radar_cannot_certify`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean#L402) | `FinitePrefixFirewall` 锁：有限雷达窗口不证全局图卡 |
| `U26` | `LorentzianSpacetimeGravity` | `Std 3` | [`c01_radar_chart_not_entails_normative`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/C01AlexandrovRadarChartPeel.lean#L415) | `ParamIndep` 锁（`独 ⊭`）：Alexandrov 雷达图卡不推规范 |
| `U27` | `LorentzianSpacetimeGravity` | `Std 3` | [`c01_radar_synthesis_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity.lean#L643) | `C01` 见证、`FiberSplit` 与认知边界根包统一综合 |
