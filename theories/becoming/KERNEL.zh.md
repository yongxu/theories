# 形式数学核

<a id="形式数学最小核最小双核与建设性综合层"></a>

[English](KERNEL.md) · [首页](../../README.zh.md) · **形式数学核** · [规范地图](CANONICAL-MAP.zh.md) · [对齐基础](ALIGNMENT-FOUNDATION.zh.md) · [人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [检验](../../TESTS.zh.md)

*2026 年 11 月 29 日版，通读约需 44–57 分钟。*

把几个过程接起来，或换一个尺度看，哪些性质还能保留？假设一个信号经过两步处理。如果每一步都不会拉大两个可能输入之间的距离，那么把两步接起来，也不会拉大这个距离。这条结构规律只用到了大小关系的传递性。数学核的操作部分进一步证明哪些信道满足这个前提。保正且保持归一化的线性信道不会增大两个态之间的基距离。在有限概率分布上，得到的是总变差距离不增。对有限维量子态，若信道由一组有限的 Kraus 算子给出，则经过信道后迹距离不增。[组合律证明](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean) · [信道定理证明](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean)

换尺度时也可以问，哪些目标仍然可达？若微观路径都能投影，且每条商空间路径都能从每个代表元提升，则每段历史之后哪些宏观目标仍然可达（AG EF），在两个尺度上完全一致。在四状态模型 W3 中，预算内的观测可精确回答这些查询。五个构造性包在同一条经过核验的周期表行中汇合，另用一对 Bell 态与双通道储备装置（ConePlant）作独立见证。[五个构造性包共用的周期表行](#五个构造性包共用的周期表行)

| 部分或构造 | Lean 包／入口 | 模块数 | 声明 / 定理 | 公理配置 | 数学职能 |
|---|---|---:|---:|---|---|
| **结构规律**（Core Kernel I） | [`Becoming.Kernel.*`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) | `5` 锚定文件（位于 `16` 模块 `L0-kernel` 层内） | `206` / `140` | **`0` 公理**（仅 `Init`） | 10 原子关系模态、耗散、富化度量、对角化与有限计数内核（`L0`/`L1`） |
| **操作数学**（Core Kernel II） | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean) | `13` | `450` / `294` | 标准 `3` 公理（`Classical.choice`、`Quot.sound`、`propext`） | 无矩阵基范空间、`θ ∈ (0, ∞]` Donsker–Varadhan、Willems 环路网络、`L2`/`L3` 姊妹模型与四象限周期表 |
| **构造层 #25** | [`ConstructiveSynthesis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean) | `11`（`7` 支柱、`3` 个连接模块、根模块） | `645` / `435` | 支柱 3：**`0` 公理** `[]`；其余：标准 `3` 公理 | 部分观测综合、APS 重复博弈、反思时钟与 `AG EF`、Ville、指数型越障概率上界、Wald–Chernoff 下界、非平稳 SGD |
| **构造层 #21** | [GenerativeViability](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/generative-viability-verification.json) | `8` | `637` / `329` | L1 手写证明 `[]` | 观测纤维内最坏支出与接口维持成本 |
| **构造层 #22** | [ScaleIrreducibility](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/scale-irreducibility-verification.json) | `6` | `165` / `116` | L1 手写证明 `[]` | 精确摘要与有界误差解码 |
| **构造层 #23** | [OpenOntology](../../experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/open-ontology-verification.json) | `6` | `339` / `176` | L1 手写证明 `[]` | 有类型的交接、凝聚与轨迹提升 |
| **构造层 #26** | [ConcernEmergence](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/concern-emergence-verification.json) | `7` | `389` / `178` | L1 手写证明 `[]` | 保留伤害差异的商与五个构造性包共用的周期表行 |

---

<a id="1-最小双核架构"></a>

## 1. 数学核的构成

<a id="11-core-kernel-i--十原子-0-公理关系与组合基底becomingkernel"></a>

### 1.1 关系与组合的结构规律

以下十项基本构造分布在 `Becoming.Kernel.*`（Core Kernel I）的五个锚点文件中。它们所在的闭合层共 16 个模块，只用 Lean 自带的基础库 `Init` 和仓库内的定义。读者因此可以独立于 Mathlib 检查这些关系规律。公理依赖另行核验，各项证明的公理清单均为空。五个文件除相互引用外，还用到 `Becoming.Prelude`、`Becoming.CoreHelpers`、`Becoming.GrammarLaws` 和 `GenerativeCore`。

在核心包中，证明调用打印列出内核文件的 171 个定理与证明字段，其中 81 个在 `Becoming/Kernel/` 之外 31 个模块的证明中被直接调用。这些调用涉及：闭包与分解定律（第 1–2 项）、参数独立性（第 3 项）、不动点（第 4 项：`gfp_step_viability` 与 `gfp_fixed` 给出 `Viability.kernel_iff_gfp` 与 `kernel_step_iff`，`gfp_guardBoxOp_iff_within_closure` 给出 `held_iff_iter`）、轨迹律与网络律（第 5 项：`Stock.trace_balance` 与 `trace_falls` 是 `DiscreteDissipative.trace_paired_le` 的特例）、非扩张映射、`iterMap` 与 `ScaleTube`（第 6 项）、秩的稳定（第 8 项）、对角化（第 9 项：`Becoming.Diagonal` 的展开就是内核的展开），以及存量、鸽笼与 `(2, 3)` 冲突引理（第 10 项）。在核心包里，内核之外没有任何证明调用 `BoundaryCone`、`VSimulation`、交叉语境诸定理（第 7 项）、互素相位引理、`Network.pooled_le` 或双组件诸定律。其他包的情况按源码读出：`ScaleIrreducibility` 调用交叉语境诸定理，§1.2 的 Willems 定律中有五条是对 `Network.pooled_le` 与单组件定律的调用；第 3 节的信念博弈不动点建立在 Mathlib 的 `OrderHom.gfp` 上，并与内核的 `Gfp` 等同（`mem_winningBelief_iff_gfp`）；该包的回执在 Mathlib 的三条标准公理下核验了这一连接。

1. **关系模态方框与闭包（`Modal.lean`）：**
   $$\mathrm{Box}_R(P)(x) :\equiv \forall y,\; R(x, y) \to P(y), \qquad \mathrm{Closed}_R(P) :\equiv \forall x,\; P(x) \to \mathrm{Box}_R(P)(x).$$
   统一单步过程不变性（`closed_iff_process_invariant`）及关系单调性（`box_mono`、`box_antitone_rel`、`closed_antitone_rel`）。
2. **不可分辨总线与语境摘要分解（`Modal.lean`）：** 类型化映射 `AdmissibleMap`、闭证书精确等价（`factorizing_cert_iff_closed`）、分裂反驳（`agree_refutes_closed_cert`）、严格拓宽分离（`widening_refines_separates`）以及 `0` 公理语境摘要分解（`exactSummary_iff_fibers`、`exactSummary_iff_closed_fibers`）。
3. **参数独立性防火墙（`Modal.lean`）：** 将 `ParamIndep law`（`∀ d v v', law d v → law d v'`）等同于同动力学对上的模态闭包（`paramIndep_iff_closed`），推出 `Closed.not_entails`、`ParamIndep.cannot_entail`、`ParamIndep.cannot_entail_dep`、紧全局充要刻画（`entails_iff_universal`、`entails_iff_universal_at_dep`）及辅助前提无关性（`not_strictly_weaker`）。
4. **非直谓 Knaster–Tarski 最大不动点 `Gfp`（`Modal.lean`）：** `Gfp F x := ∃ K, PostFixed F K ∧ K x`、`gfp_fixed`（对任意单调算子 `F`）及单步存续特化 `gfp_step_viability`：
   $$\mathrm{Gfp}(\mathrm{guardBoxOp}(\mathrm{procStepRel}\;P, \mathrm{guard}))(s) \iff \forall t,\; (\exists \mathit{as},\; \mathrm{Trace}\;P\;s\;\mathit{as}\;t) \to \mathrm{guard}(t).$$
   > *量词精确注记：* `Modal.Gfp (guardBoxOp ...)` 刻画一切有限可达迹上的全称安全性，因而空真地包含**满足守卫的死锁态**（无出边的 `guard` 状态）。无死锁进展性由第 3 节 `PartialObs.AdmissibleAct` 另行强制。
5. **预序加法耗散与环路耦合（`DissipativeOpen.lean`）：** 在具备右消去律 `RightCancellative M` 的 `OrderedScale V`（预序含单位单调加法标度，无需减法、负数或结合律）上，定义关系耗散组件 `DiscreteDissipative`（`storage x' + supply u (out x u) ≤ storage x + draw u (out x u)`）。在成对中性（`draw ≤ supply`）下证得子水平闭集（`neutral_pair_invariant`）、永恒 `Gfp` 证书（`neutral_pair_gfp_viability`）、区间平衡（`nat_stretch_balance`）及 `Nat` 值二组件环路反馈不变性（`coupledPair`、`weightedCoupledPair`、`cyclic_pair_dissipative_invariant`（在允许输入上联合 `draw ≤ supply`）与非空真证人 `cyclic_pair_nonvacuous_witness`）。
6. **`V`-富化拟度量、DPI、`BoundaryCone` 与 `VSimulation`（`Enriched.lean`）：** 有向拟度量 `QuasiDist M S`、非扩张 `IsScaleDPI`（`dpi_scale_id`、`dpi_scale_comp`、`dpi_scale_iter`）、认证 `Modal.Gfp` 的关系边界锥 `BoundaryCone` 与确定性管道 `ScaleTube`，以及带多步迹模拟 `trace_sim` 与吸收半径迁移 `absorbing_radius_transfer` 的松弛模拟 `VSimulation`。
7. **交叉语境反排序母定理（`Enriched.lean`）：** 四行母定理 `total_refutes_crossed_relations`（任何全关系均不能跨一对交叉语境一致保活）、精确嵌套刻画 `total_safe_iff_nested`、单调标量坍缩 `monotone_scalar_collapse` 与克隆支配 `monotone_aggregator_clone_dominates`。
8. **有界秩链稳定化（`Enriched.lean`）：** 余裕归纳稳定化 `monotone_chain_stabilizes_within`、`BoundedRankChain.stabilizes_within_slack`、`BoundedRankChain.stabilizes`、`BoundedRankChain.stabilizes_pred`（`1 ≤ rank 0`）、严格上升长度上界 `strict_ascent_length_le` 与降链对偶 `antitone_chain_stabilizes`。
   > *量词精确注记：* `BoundedRankChain.stabilizes_within_slack` 仅保证在 `N - rank 0` 步内出现**至少一次相邻相等** `∃ k ≤ N - rank 0, rank k = rank (k + 1)`（当 `1 ≤ rank 0` 时 `≤ N - 1`）；若无额外的持久性／闭包假设，并不蕴涵对一切 `m ≥ k` 恒定不变。
9. **Lawvere 笛卡尔对角化与开放展开（`Diagonal.lean`）：** `Says`、`gap`、`Moves`、`gap_unsaid`、`fixed_of_complete`、`claims_incomplete`、`complete_iff_alike`（需显式见证 `a₀ : A`、`b₀ : B` 与 `[DecidableEq B]`）以及永不闭合的展开序列 `Unfolds`（`Unfolds.gap_new`、`Unfolds.gaps_differ`、`Unfolds.never_returns` 及构造性证人 `unfolding_unfolds`）。
10. **有限鸽笼与模相位排布算术（`FiniteCounting.lean`）：** 无可判定性假设的奇偶折半存量耗竭（`stock_unheld`、`indexed_stock_unheld`）、`card_lower_bound_of_pairwise_sep`、`nat_pigeonhole_bounded`、风车 `(2, 3, M)` 冲突障碍（`no_two_three_collision`）及任意窗内模碰撞（`coprime_phase_hits_overlap_from`、`no_disjoint_periodic_two_three`）。

<a id="12-core-kernel-ii--操作基范空间与统一周期表operationalspace"></a>

### 1.2 态、测量与信道的操作数学

`OperationalSpace`（Core Kernel II）为态、测量与信道提供共同的数学描述。它从结构层导入 `Becoming.Frame` 与 `Becoming.Viability`；`WillemsDissipative` 在本项目内只导入这两个模块。`Base` 为陈述防火墙还导入 `Becoming.Significance`，`DonskerVaradhan` 导入 `GenerativeViability.Core`，`ClassicalL2` 导入 `ObservationalFidelity` 与 `Becoming.HandoffOptionEntry`（用于把选择权价值损失与基范数精确接合），`QuantumL3` 导入 `QuantumOperatorLayer`。其他包用到它的 Donsker–Varadhan 模块、Willems 网络、收缩管和周期表行接口；基范几何与四项经典性谓词，目前只在 `OperationalSpace` 和 `UniversalKernel` 内部使用。导入检查保证 `OperationalSpace.Base` 和 `OperationalSpace.Classicality` 独立于 `QuantumOperatorLayer` 与 `UniversalKernel`。

- **内蕴基范数与五行通用 DPI（`Base.lean`）：** `BaseNormSpace V` 将凸生成正锥 `Pos` 与正锥非负线性单位泛函 `unit : V →ₗ[ℝ] ℝ` 配对，定义
  $$\|x\|_{\mathrm{base}} := \inf\{\,\mathrm{unit}(p) + \mathrm{unit}(q) \mid p, q \in \mathrm{Pos},\; x = p - q\,\}, \qquad d_{\mathrm{base}}(x, y) := \tfrac{1}{2}\|x - y\|_{\mathrm{base}},$$
  直接嵌入 `0` 公理 `Becoming.Viability.QuasiDist`。任一保正保单位线性映射 `Φ : OperationalChannel B₁ B₂` 均在五行内满足 `baseNorm (Φ.map x) ≤ baseNorm x`（`OperationalChannel.baseNorm_dpi`）与 `baseDist (Φ ρ) (Φ σ) ≤ baseDist ρ σ`（`baseDist_dpi`），无需谱分解或 Cholesky 绕道即直接推出 `L2` 马尔可夫核全变差 DPI（`l2_kernel_tv_dpi_via_baseNorm`）与 `L3` CPTP 迹距离 DPI（`l3_kraus_traceDist_dpi_via_baseNorm`）。与同一参考态的凸混合（`0 ≤ lam ≤ 1`）按 `(1 - lam)` 压缩 `baseDist`（`baseDist_mixState_le`）。基范数分离性（`baseNorm x = 0 → x = 0`）严格强于正锥严格正性：`strict_pos_not_implies_separated` 在 `ℝ × ℝ` 上构造反例 `nonSeparatedCounterexample`，其 `unit` 在 `Pos \ {0}` 上严格为正却满足 `baseNorm (1, 0) = 0`。
- **单参数 `θ ∈ (0, ∞)` Donsker–Varadhan 变分对偶与 `θ → +∞` 极限（`DonskerVaradhan.lean`）：** 在有限支集 `S : Finset U`、满支集先验 `IsFullSupportPrior S π`、实值损失 `ℓ : U → ℝ` 与有限 `θ > 0` 上，令 $\Lambda_\theta(\ell) := \frac{1}{\theta}\log\sum_{u \in S} \pi(u) e^{\theta \ell(u)}$ 且 $\mathrm{DV}_\theta(q) := \sum_{u \in S} q(u)\ell(u) - \frac{1}{\theta} D_{\mathrm{KL}}(q \mathbin{\|} \pi)$。对整个单纯形 `IsSimplexDist S q`（明确包含边界零权重 `q u = 0`），`dv_gap_eq_kl` 证得精确恒等式与夹逼界（下界假设存在取最大点 `u* ∈ S`）：
  $$\Lambda_\theta(\ell) - \mathrm{DV}_\theta(q) = \tfrac{1}{\theta} D_{\mathrm{KL}}(q \mathbin{\|} \pi_\theta), \qquad \max_{u \in S}\ell(u) + \frac{\log \pi(u^*)}{\theta} \le \Lambda_\theta(\ell) \le \max_{u \in S}\ell(u).$$
  单调插值（`riskSensitiveValue_mono_theta`、在 `S` 上偏离 `tiltedLaw` 呈严格缺口 `dvObjective_eq_riskSensitiveValue_iff`、具体严格分离证人 `interpolation_strict_witness`）统一三个端点：
  - `θ → 0⁺`：先验期望 `∑ u ∈ S, π u * ℓ u`（`tendsto_riskSensitiveValue_zero_right`）；
  - `θ = 1`：在正似然与 `ℓ = log lik` 下，经 `-dvObjective` 精确还原贝叶斯变分自由能、经 `-riskSensitiveValue` 精确还原惊奇度（`dv_at_one_recovers_freeEnergy`）；
  - `θ → +∞`：精确收敛至最坏情形上确界 `S.sup' hNe ℓ`（`tendsto_riskSensitiveValue_atTop`），并在非空有限动作列表、非空纤维、有限自然数消耗与接口代价下精确还原 `L1` 极小极大负荷 `GenerativeViability.totalBurden`（`dv_atTop_min_act_recovers_totalBurden`）。
- **Willems 耗散环路网络与紧小增益阈值（`WillemsDissipative.lean`）：** 关系耗散组件 `RelDissipative`（`storage x' - storage x ≤ supplyRate u (out x u)`）可经 `CyclicNetwork.toRelDissipative` 在有限反馈网络上组合。以实数作为内核有序标度（`realScale`），组件即内核组件，网络即内核网络，其中五条定律是对内核定律的调用：三条单组件定律分别调用 `DiscreteDissipative.storage_step_le`、`neutral_pair_invariant` 与 `DiscreteDissipative.storage_trace_le`，网络的加权单步不等式调用 `Network.pooled_le`，网络的单步定律则是单组件定律用于合成后的网络。取非负组件权重。若所有接线允许的状态与输入的加权总供给均 ≤ 0，每个允许步就保持加权储能上界。若初态属于某个子水平集，且该集包含于守卫范围，`sublevel_certifies_kernel` 保证所有有限步可达状态（含初态）满足守卫。给定始于该初态的无穷轨线，`run_stays_viable` 将此结论用于每一时刻。对二组件二次交叉反馈（`0 ≤ γ₁, γ₂`，`supplyRate ≤ γᵢ² u² - y²`），严格正权重 $\lambda_2(\gamma_1, \gamma_2) := (1 + \gamma_1^2)/(1 + \gamma_2^2)$（其分母在 $\gamma_2 = 0$ 处仍严格为正）给出精确代数消去恒等式
  $$(\gamma_1^2 y_2^2 - y_1^2) + \lambda_2(\gamma_1, \gamma_2)(\gamma_2^2 y_1^2 - y_2^2) = -\frac{1 - (\gamma_1\gamma_2)^2}{1 + \gamma_2^2}(y_1^2 + y_2^2),$$
  在 `γ₁ * γ₂ ≤ 1` 时认证永恒 `Viability.Kernel`（`quadratic_small_gain_certifies_kernel`）；并配对具体 `gainComp` 环路在**任意** `γ₁, γ₂ > 0, γ₁ * γ₂ > 1`、非零初态与正储能权重下的参数化逃逸证人（`small_gain_gt_one_escapes_parametric`，具体 `(2, 1)` 证人 `small_gain_gt_one_escapes`）与离散 `Nat` 储备桥（`reserve_headroom_is_willems`，在 `draw ≤ res + renewal` 下 `V(res) = -(res : ℝ)`）。
- **统一四象限周期表（`PeriodicTable.lean`、`Classicality.lean`、`PureMarginalFactorization.lean`、`Models/{ClassicalL2,QuantumL3}.lean`）：** `four_quadrants_hold` 是四组各自已证命题的合取（`core_kernel_ii_master_synthesis` 另加已登记的周期表行、两个模型的基范数分离性和两个证人）：基底无关定律（**第 I 象限**：基范数 DPI、`ContractiveTube`、Willems 环路网络与小增益、通用 Helstrom 界 `abs_effect_diff_le_baseDist`、通用信息—扰动联系 `incompatible_implies_instrument_disturbs`、第 4 节所述的防火墙 2）、分离**第 II 象限**（`ClassicalL2`）与**第 III 象限**（`QuantumL3`）的四项无矩阵 **Tier +1** 经典性谓词，以及精确向下还原（**第 IV 象限**）：

| Tier +1 谓词 | 模型 A：经典 `L2`（`ClassicalL2.lean`） | 模型 B：量子 `L3`（`QuantumL3.lean`） | 精确适用范围与边界说明 |
|---|---|---|---|
| **1. 效应联合相容性**（`JointEffectCompatible`） | **普遍成立**（`l2_all_effects_joint_compatible`） | **在 Pauli `Z, X` 上破裂**（`l3_pauli_not_joint_effect_compatible`，归约至 `pauli_xz_no_joint_povm`） | `Effect B` 上的无矩阵四结果正边缘表 |
| **2. 非扰动仪器**（`InstrumentNonDisturbing`） | **对经典投影读出成立**（`l2_projective_instrument_nondisturbing`，即 `classicalReadoutInstrument obs`） | **在 `pauliZLudersInstrument` 上破裂**（`l3_pauliZ_instrument_disturbs`；`plusState` 的 `X` 效应由 `1` 降至 `1/2`） | 仅针对*投影读出*仪器，**不涵盖**任意改写状态的经典仪器 |
| **3. Bell–CHSH 局域性**（`CHSHBounded`，`\|CHSH\| ≤ 2`） | **对一切态成立**（`l2_bipartite_chsh_bounded`，Dirac 乘积态凸组合） | **在 `QuantumSeparable` 上成立；全局破裂**（`l3_chsh_separable_vs_entangled`） | 取一组固定的可观测量时，`bellPhiPlus` 的 CHSH 值为 **`2√2`**，大于 `2`（`bell_chsh_eq_two_sqrt_two`）；对一切模型已证的上界是 `≤ 4`（`chsh_le_four`），量子上界 `2√2` 未证 |
| **4. 态广播性**（`StateBroadcastable`） | 对角复制可广播任意经典态 | 对每一对对易密度矩阵，都可在其共同本征基中构造同时广播两者的 Kraus 信道 | 对调非正交纯态的两种混合权重（1/3 与 2/3）得到一对不可共同广播的忠实量子比特态。两者的行列式均为 1/9。对于任意混合态对，广播是否必然要求对易，仍待形式证明。 |
| **向下还原与局域暗耗** | 精确 `ℓ¹` 范数与 `tvDist`（`classical_baseNorm_eq_l1`、`classical_baseDist_eq_tvDist`） | 换位子暗耗盲区与子代数拓宽修复（`commutant_drain_blind_to_local`、`widening_subalgebra_heals_blindness`） | 对角嵌入 `diagEmbedChannel` 等距还原 `L2`（`l3_commutative_recovers_l2`：`baseNorm` 与 `traceDist = tvDist`） |

<a id="13-跨尺度的组合"></a>

### 1.3 跨尺度的组合

仅依赖 `Init` 的核心中有四项结果，分别把 `Viability.Kernel` 从粗尺度带到细尺度、带过各部分的组合、带过升级。它们都由 `Becoming.Viability` 的证书推出。

- **从粗到细（`lax_kernel_of_certificate`）。** 设有从细过程到粗过程的松弛模拟 `LaxSim`（投影 `π`、严格递增的采样 `σ`、边界余裕 `(α, ε)`、采样间偏移余裕 `(β, η)`），粗过程有证书，半径 `Δ` 满足 `α Δ + ε ≤ Δ`，并且凡与某个满足粗守卫的粗状态相距不超过 `β Δ + η` 的细状态都满足细守卫。那么，只要起点处于第一个采样时段且其投影在证书集合内，由它可达的每个状态都满足细守卫。`LaxSim.comp` 把两个模拟合成一个，边界余裕为 `ε₂ + μ₂(Δ₁)`，前提是两者的时段相容、`π₂` 有单调模 `μ₂`，且 `α₁ Δ₁ + ε₁ ≤ Δ₁`。[记录（英文）](results/records/lax-multi-scale-viability.md)
- **共用基底的各部分（`composeContract`、`composeList_viable`）。** 接口契约可以组合：对外取用上限与静默预算相加，响应滞后取最大值。按这些和与最大值写出的余裕条件，对任意有限个组件给出闭环的存续核。[记录（英文）](results/records/open-interface-composition-and-replacement.md)
- **两个相互耦合的部分（`PolyComposition.coupled_closed_lax_kernel`）。** 给定基底以及两个取用它的组件各自的松弛模拟（采样步长有界）、耦合粗过程的证书、合成增益的小增益吸收条件 `α Δ + ε ≤ Δ`，以及底线余裕，即得耦合闭环系统的存续核。[记录（英文）](results/records/polynomial-dynamic-interfaces-and-coupled-laxity.md)
- **升级（`epochChain_viability_kernel`）。** 只要第一个时期有证书和余裕，无论经过多少次由闸门把关的升级，系统都守住第一个时期的底线和当前时期的守卫。升级可以更换状态空间、接口、传感器和包络；每道闸门要求新时期有证书、底线不降，并在当前储备下留有余裕；基底规律保持不变。[记录（英文）](results/records/open-ended-epoch-handoff.md)

另有两条定理推广了上述结果。沿一族细化、由任意多个收缩型松弛环节组成的链，其累积的边界余裕与偏移余裕可由各环节的数据写成闭式；只要有一个半径在最粗一层的增益下吸收这份累积余裕，并且守卫在累积偏移余裕之内仍然成立，第 0 层的证书就在任意深度给出存续核（`LaxSim.chain_eps`、`LaxSim.chain_eta`、`lax_kernel_of_chain_certificate`）。这一条件是充分而非必要的，所给余量也不声称可达。在一个有两个环节的模为 `d ↦ 2 d` 的加倍实例中，模的复合改变了累积余裕；若把每个复合模都当作恒等映射，所认证的余量会被一个可达状态越出，因此恒等映射在那里不是模（`WitnessChain.identity_not_modulus`）；该实例的证书给出 `206`，高于塔自身的存续核按同样读法给出的 `160`（`WitnessChain.fours_kernel`、`WitnessChain.fours_direct`）。[记录（英文）](results/records/lax-multi-scale-viability.md) 共用一个基底的两个开放松弛模拟，其乘积仍是开放松弛模拟（`OpenSubLaxSim.compose`）。因此，上面的两部分定理就是同一条开放组件封闭定理（`closed_lax_kernel`）作用于这个乘积；共用一个基底的 N 个部分，在由各部分模的和与最大值写成的同一个条件下封闭（`composeList_closed_lax_kernel`）。它的三部分实例只说明定理适用，并不说明定理必需；所有实例的块步长都是 1，因此偏移余裕的累积没有被检验。[记录（英文）](results/records/polynomial-dynamic-interfaces-and-coupled-laxity.md)

一个连同自身隐藏基底被封闭起来的集群，仍是外层基底上的一个开放组件；对由乘积与封闭组成的任意有限树，只要满足一个吸收条件、一个外层偏移界，并且每次封闭各有一个偏移界，一条定理就给出闭合（`SealTree.gain_le`、`sealTree_closed_lax_kernel`），深度 2 的闭合是它的特例（`hide_closed_lax_kernel`）；一个嵌套实例对每个 `n` 都让 `n + 1` 层单元的每一层保持在 `162` 及以上（`NestedCellsWitness.nest_lax_kernel`）。所有层共用一个采样时程。步长上界为 2 或更大时，按现有的偏移定义，每个闭合的余量里都含有一个被完全取用的基底步（`StridedLaxComposition`），那里也还没有构造任何耦合实例。在单位步长下，松弛定理所认证的集合本身就是一份细层证书（`unit_stride_certificate`），因此对单个实例而言，该定理给出的底线就是一个可由搜索直接找到的不变集的底线；对一族依参数变化的系统，它是否必需仍未解决。[记录（英文）](results/records/polynomial-dynamic-interfaces-and-coupled-laxity.md) · [记录（英文）](results/records/lax-multi-scale-viability.md) 尚未证明的有：上述任何条件的必要性。

---

<a id="2-最小双核模块速查表"></a>

## 2. 数学核模块速查表

| 模块 | 声明 / 定理 | 公理 | 核心定理与精确前提 | 紧边界壁／范围注记 |
|---|---:|---:|---|---|
| [`Becoming/Kernel/Modal.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) | `62` / `47` | `0` | `agree_refutes_closed_cert`、`widening_refines_separates`、`exactSummary_iff_fibers`、`Closed.not_entails`、`ParamIndep.cannot_entail_dep`、`gfp_fixed`、`gfp_step_viability` | `Gfp` 刻画有限迹安全性，包含满足守卫的死锁态（不含活性） |
| [`Becoming/Kernel/DissipativeOpen.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean) | `55` / `27` | `0` | `neutral_pair_invariant`、`neutral_pair_gfp_viability`、`nat_stretch_balance`、`cyclic_pair_dissipative_invariant`（`draw₁+draw₂ ≤ supply₁+supply₂`） | 需 `RightCancellative M`（在 `Nat` 上消去）；非空真证人 `cyclic_pair_nonvacuous_witness` |
| [`Becoming/Kernel/Enriched.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean) | `48` / `31` | `0` | `dpi_scale_comp`、`BoundaryCone.certifies_gfp`、`VSimulation.absorbing_radius_transfer`、`total_refutes_crossed_relations`、`monotone_scalar_collapse`、`BoundedRankChain.stabilizes_within_slack`、`antitone_chain_stabilizes` | `stabilizes_within_slack` 仅保证 `≤ N - rank 0` 步内出现一次相邻相等，无持久性前提时不保证永久恒定 |
| [`Becoming/Kernel/Diagonal.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean) | `23` / `18` | `0` | `gap_unsaid`、`fixed_of_complete`、`claims_incomplete`、`complete_iff_alike`、`Unfolds.gaps_differ`、`Unfolds.never_returns`、`unfolding_unfolds` | 与有限计数严格解耦；`complete_iff_alike` 需 `[DecidableEq B]` |
| [`Becoming/Kernel/FiniteCounting.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/FiniteCounting.lean) | `18` / `17` | `0` | `stock_unheld`、`card_lower_bound_of_pairwise_sep`、`nat_pigeonhole_bounded`、`no_two_three_collision`、`coprime_phase_hits_overlap_from`、`no_disjoint_periodic_two_three` | `stock_unheld` 采用无可判定性奇偶折半；`(2, 3)` 周期在任意 `[T, T+6)` 窗内必碰撞 |
| [`OperationalSpace/Base.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean) | `66` / `38` | 标准 `3` | `OperationalChannel.baseNorm_dpi`、`baseDist_dpi`、`baseDist_mixState_le`、`ContractiveTube.certifies_kernel`、`metaethical_firewall_universal` | `strict_pos_not_implies_separated`（`ℝ × ℝ` 反例 `nonSeparatedCounterexample`）；保正保单位信道满足 DPI |
| [`OperationalSpace/Classicality.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean) | `50` / `31` | 标准 `3` | `abs_effect_diff_le_baseDist`、`jointEffectCompatible_of_nonDisturbing_binary`、`incompatible_implies_instrument_disturbs`、`chsh_le_two_of_separable`、`no_broadcasting_of_dist_expansion` | 全无矩阵；通用界 `chsh_le_four`；`no_broadcasting_of_dist_expansion` 需 `UniqueProductMarginal` |
| [`OperationalSpace/DonskerVaradhan.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/DonskerVaradhan.lean) | `38` / `32` | 标准 `3` | `dv_gap_eq_kl`、`donsker_varadhan_sSup`、`riskSensitiveValue_mono_theta`、`tendsto_riskSensitiveValue_zero_right`、`dv_at_one_recovers_freeEnergy`、`tendsto_riskSensitiveValue_atTop`、`dv_atTop_min_act_recovers_totalBurden` | 有限支集 `Finset U` 与 `IsFullSupportPrior S π`；`θ ∈ (0, ∞]`；偏离 `tiltedLaw` 呈严格缺口（`interpolation_strict_witness`） |
| [`OperationalSpace/WillemsDissipative.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/WillemsDissipative.lean) | `69` / `40` | 标准 `3` | `CyclicNetwork.sublevel_certifies_kernel`、`CyclicNetwork.toRelDissipative`、`quadratic_small_gain_certifies_kernel`（`γ₁*γ₂ ≤ 1`）、`reserve_headroom_is_willems` | `small_gain_gt_one_escapes_parametric` 对一切 `γ₁, γ₂ > 0, γ₁*γ₂ > 1` 逃逸任意有限正权子水平集 |
| [`OperationalSpace/PureMarginalFactorization.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/PureMarginalFactorization.lean) | `70` / `54` | 标准 `3` | `pure_both_marginals_eq_prod`, `l3_no_faithful_qubit_pair_broadcasting` | 交换权重所得的满秩态若经广播后保留两个边缘态，线性就迫使零态与加态也能同时广播。 |
| [OperationalSpace/CommutingBroadcast.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/CommutingBroadcast.lean) | `8` / `6` | 标准 `3` | `commuting_density_joint_basis`, `commuting_density_broadcastable` | 对每个共同特征空间取正交基，测量后制备同一基矢的两个副本。 |
| [`OperationalSpace/Models/ClassicalL2.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Models/ClassicalL2.lean) | `40` / `23` | 标准 `3` | `classical_baseNorm_eq_l1`、`classical_isSeparated`、`l2_kernel_tv_dpi_via_baseNorm` 及全部四项 `l2_*` Tier +1 定理 | `l2_projective_instrument_nondisturbing` 专指经典投影读出 `classicalReadoutInstrument obs` |
| [`OperationalSpace/Models/QuantumL3.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Models/QuantumL3.lean) | `62` / `41` | 标准 `3` | `quantum_baseNorm_eq_traceNormSplit`、`quantum_isSeparated`、`l3_kraus_traceDist_dpi_via_baseNorm`、全部四项 `l3_*` Tier +1 破裂、`l3_commutative_recovers_l2` | 初等厄米 Riesz 对偶 `rieszHerm`；`bellPhiPlus` 达到 `2√2`；`diagEmbedChannel` 等距 |
| [`OperationalSpace/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/PeriodicTable.lean) 与 [`OperationalSpace.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean) | `14` / `7` | 标准 `3` | `PeriodicDomainRow`、`four_quadrants_hold`、`coreKernelRow_holds`、`core_kernel_ii_master_synthesis` | 一行由五个命题组成，`Holds` 是它们的合取，所以登记一行，记录的是所选的五个命题均已证明；对 `UniversalKernel` 零向上导入 |

---

## 3. 七支柱建设性与随机综合层（`ConstructiveSynthesis`）

由总定理 [`ConstructiveSynthesis.constructive_synthesis_master_theorem`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean)汇合，七大支柱给出建设性策略综合、博弈均衡提取、反思时序阈值与定量随机保证，每一支柱均配对紧性证人或不可行壁：

| # | 支柱模块 | 声明 / 定理 | 公理 | 核心建设性定理与精确前提 | 紧阈值／不可行壁与范围注记 |
|---|---|---:|---:|---|---|
| 1 | [`PartialObsSynthesis.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesis.lean) | `117` / `63` | 标准 `3` | `winningBelief_iff_exists_safe_obs_policy`（`B₀ ∈ WinningBelief G ↔ ∃ π : ObsPolicy Obs Act, SafeFrom G B₀ π`）、`≤ 2^\|X\|` 步可计算有限综合 `finite_exec_synthesis`、组合无阻塞 `coupled_partial_obs_nonblocking_viability` | 无死锁条件 `AdmissibleAct` 排除死锁（`deadlock_state_not_winning`）；探测余裕充要条件 `probe_resolution_reserve_iff`（`floor + probeDraw ≤ res`）；共享母线耦合壁 `coupledBus_ignoring_coupling_fails`（底线为 3，己方探测耗 2，另一方也耗 2，储备 5 足以单独探测，两方同时取用须有 7） |
| 2 | [`APSSelfGeneration.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/APSSelfGeneration.lean) | `85` / `51` | 标准 `3` | 单步偏离原理 `one_shot_deviation_principle`（对抗任意多期单边偏离）、`mem_selfGenSet_iff_ppe`（`SelfGenSet G 1 ↔` PPE）、`mem_selfGenSet_iff_coalition_ppe`、三人 `k=2` `GuardedCommons3Spec` | 紧二人 `(δ, γ)` 阈值 `coop_in_selfGenSet_iff`（`(1-δ)*g ≤ δ*(1-γ)` 即 `δ ≥ g/(g + 1 - γ)`，阈值下一切 PPE 均满足 `v₀+v₁ < 2`）；全背叛在任意容许 `δ` 下恒属二人 `k=1` 自生集（`always_defect_in_selfGenSet`），并在达阈及以上**与全面合作并存**（`coexistence_preserves_not_entails`）。仅限纯阶段策略、公开信号与单期联盟 IC |
| 3 | [`ReflectiveCaptureAndOpenFuture.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean) | `141` / `86` | **`0`（`[]`）** | 规则有记忆单调锁定 `StatefulReadsShare`（`stateful_locked_stays`，修复 `ReadsShare` 的无记忆退化）、可撤回交接保持 `AG EF` 开放可达性 `openFuture_preserved_under_revocable_handoff` | 主动自致盲改写 `active_self_blinding_rewrite_witness`、Lawvere 反思盲点 `lawvere_reflective_blind_spot`、紧竞争时钟充要条件 `reflective_competing_clocks_iff`（`τ_detect + τ_switch < min τ_deplete (min τ_lockout τ_self_blind)`，等号平局壁 `reflective_clocks_boundary_sharpness`）、不可逆耦合破坏 `openFuture_lost_under_irreversible_coupling`；`OpenFuture` 严格强于允许死陷阱的静态安全（`openFuture_strictly_stronger_than_safety`），但不强于任意安全（`openFuture_not_stronger_than_arbitrary_safety`）；防火墙 2 `openFuture_firewall_concrete_witness` |
| 4 | [`VilleSupermartingale.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean) | `58` / `46` | 标准 `3` | `ville_inequality_live`（`treeProb K (crossed M thresh) [] T ≤ M [] / thresh`，即 `P(∃ t ≤ T, M_t ≥ thresh) ≤ E[M_0]/thresh`）、`anytime_ville_inequality`（`M [] ≤ 1` 时对任意 `T : ℕ` 在 `1/α` 处 `≤ α`）、`kt_jeffreys_eprocess_anytime_valid` | 精确紧性 `anytime_ville_inequality_sharp`（对一切 `α ∈ (0, 1)` 在 `T = 1` 取等）；复合原假设 KT/Jeffreys e-过程认证 `(K h).w true ≤ p₀` 下的**二元 `{false, true}` 观测分支** |
| 5 | [`ExponentialBarrierCrossing.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean) | `31` / `26` | 标准 `3` | Cramér–Lundberg 型的指数上鞅越障概率上界 `crossing_le_exp`：在 `ExpSupermartingaleBarrier` 且 `β > 0` 下，`V` 在任意视界 `T` 内到达 `U` 的概率 `≤ exp(-β*(U - V []))`；`crossing_le_exp_of_dvObjective`（经 `DonskerVaradhan`：满支集，且在每段未越界历史上，DV 目标对单纯形上的一切分布均非正）；`crossing_le_of_additive_slack`（单步泄漏 `ε ≥ 0` 时为 `(1 + T*ε*exp(-β*V []))*exp(-β*(U - V []))`） | Cramér 倾斜下的 ±1 游走实例 `biasedWalk_crossing_le_ratio_pow`（`0 < p < 1/2` 时 `≤ (p/(1-p))^k`），这一游走的漂移背离势垒。上界对一切视界成立，且在 `U > V []` 时 `< 1`，所以以概率 1 越过 `U` 的常返势阱不满足这一前提。加性余裕界尚无 `ε > 0` 的实例（`ε = 0` 时它由势垒前提推出，见 `exp_additive_slack_from_exp_barrier`），也没有证明任何关于逃逸时间的命题 |
| 6 | [`WaldChernoffDetection.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetection.lean) | `83` / `60` | 标准 `3` | `adaptive_kl_chain_rule`、`binary_kl_dpi`；`passive_blindness_vs_active_probe_separation` 中的单步主动探测（`Bern(1/4)` 对 `Bern(3/4)`，两类错误率均为 `1/4`，`expectedStop = 1`）使下界取等；在原假设 `(K h).w true ≤ e` 下，KT/Jeffreys e-过程在任意视界内误报的概率 `≤ α`（`calibrated_private_probe_wald_ville_bridge`，`0 < e < 1/2`，`α > 0`） | 逆定理 `wald_chernoff_lower_bound`：任何自适应序贯检验都满足 `binaryKL (1-βBar) αBar / maxActionKL P₁ P₀ ≤ expectedStop P₁ test [] T`（有限观测、非空有限动作集、`ActionAbsCont`、实际错误率上限满足 `αBar+βBar ≤ 1`、`0 < maxActionKL`）；零最大 KL 致盲 `zero_maxActionKL_forces_blindness`（`α_T + β_T = 1`）；随机竞争时钟壁 `stochastic_competing_clocks_impossibility` 约束的是 `expectedStop P₁ test [] T + τ_switch`（这是期望意义上的界，个别轨迹仍可能更早停止）。尚未证明：除上述单步探测外，构造出的检验的期望停时上界；备择假设下 e-过程的检测延迟界 |
| 7 | [`NonStationarySGDTracking.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTracking.lean) | `72` / `59` | 标准 `3` | 星形（单点）`μ`-`L` 共强制性 `IsMuLCocoercive`（`0 < μ ≤ L`，弱于全局光滑强凸性）、全区间 `0 < η < 2/L` 紧压缩 `contractRate μ L η < 1`、永恒 `Viability.Kernel` `moving_target_asymptotic_radius_certifies_kernel`（`(η*b_noise + δ_drift)/(1-q) ≤ R`，初值位于球内）、单步零均值 RMS 球不变性 `stochastic_rms_ball_invariant` | 紧 `η > 2/L` 几何发散壁 `sgd_overshoot_diverges_wall`（在 `quad1DGrad L wStar` 上对任意 `w₀ ≠ wStar` 发散）；漂移上限单步逃逸壁 `drift_exceeds_tracking_ball_wall`（只要 `R < q*R + η*b_noise + δ_drift`）。需星形共强制与有限支集噪声 |

### 定量阈值汇总

- **信念博弈稳定化与探测余裕（`PartialObs`）：** 在有限类型、可判定守卫与步进、完备动作列表及保底动作下，可计算有限状态不动点至多 $2^{|X|}$ 步收敛；在 `probeGame` 从 `probeInitBelief` 出发时，存续成立当且仅当 $\mathrm{floor} + \mathrm{probeDraw} \le \mathrm{res}$。
- **重复博弈合作阈值（`APS`）：** 在 $0 < g \le l$、信号相关泄漏 $\gamma \in [0, 1)$ 的二人受护公共资源博弈中，完全合作属于 `SelfGenSet G 1` 当且仅当 $(1 - \delta) g \le \delta (1 - \gamma)$（取等即足），而全背叛 $(0, 0)$ 始终留在 `SelfGenSet G 1` 中。
- **反思与随机竞争时钟（`ReflectiveCapture`、`WaldChernoff`）：** 存在单一可靠因果策略对全体容许耗竭环境成功当且仅当 $\tau_{\mathrm{detect}} + \tau_{\mathrm{switch}} < \min(\tau_{\mathrm{deplete}}, \tau_{\mathrm{lockout}}, \tau_{\mathrm{self\_blind}})$；在满足实际误差上限 $\bar\alpha + \bar\beta \le 1$ 与 $0 < \max_a D_{\mathrm{KL}}$ 的动作依赖随机信道下，使**期望**检出加切换时间低于耗竭死线（$\mathbb{E}_{P_1}[\tau_{\mathrm{stop}}] + \tau_{\mathrm{switch}} < \tau_{\mathrm{deplete}}$）必然要求
  $$\frac{d_{\mathrm{KL}}(1 - \bar\beta \mathbin{\|} \bar\alpha)}{\max_{a} D_{\mathrm{KL}}(P_1(\cdot \mid a) \mathbin{\|} P_0(\cdot \mid a))} + \tau_{\mathrm{switch}} < \tau_{\mathrm{deplete}}.$$
- **任意时刻有效上鞅与指数型越障概率（`Ville`、`BarrierCrossing`）：** 对任意有限观测树 $K$、视界 $T \in \mathbb{N}$、阈值 $\tau > 0$ 与非负上鞅 $M$，有 $\mathbb{P}(\exists t \le T,\; M_t \ge \tau) \le M_0 / \tau$（`ville_inequality_live`）；若所有未越界历史满足 $\sum_o K(h)(o) e^{\beta(V(o::h) - V(h))} \le 1$（$\beta > 0$），则 $\mathbb{P}(\exists t \le T,\; V_t \ge U) \le e^{-\beta(U - V_0)}$。
- **非平稳星形共强制追踪（`SGDTracking`）：** 在星形 $\mu$-$L$ 共强制条件（$0 < \mu \le L$，$\|g(w) - \frac{L+\mu}{2}(w - w^*)\|_2 \le \frac{L-\mu}{2}\|w - w^*\|_2$）下，压缩率 $q(\mu, L, \eta) := \max(|1 - \eta\mu|, |1 - \eta L|) < 1$ 对全部 $0 < \eta < 2/L$ 成立（一维二次函数 `quad1DGrad L wStar` 在 $\eta > 2/L$ 且 $w_0 \ne w^*$ 时几何发散），给出逐轨追踪球 $R \ge (\eta b_{\mathrm{noise}} + \delta_{\mathrm{drift}})/(1 - q)$ 及单步零均值 RMS 递推 $\sqrt{\mathbb{E}\|e_{t+1}\|_2^2} \le \sqrt{q^2 \|e_t\|_2^2 + \eta^2 \sigma^2} + \delta_{\mathrm{drift}}$。

---

### 五个构造性包共用的周期表行

#26 的 `ConcernEmergence.PeriodicTable` 模块为这一行单列了证明，与总定理 `concern_emergence_periodic_table` 并列。`UniversalKernel.Base` 导入 `OperationalSpace.Base`。`OperationalSpace` 的 Donsker–Varadhan 模块使用 `GenerativeViability.Core`，而 #21 的连续桥接模块又使用该 Donsker–Varadhan 模块。在这些模块之上组装周期表行，便能保持导入顺序。

`ConcernEmergence.PeriodicTable.openFuture_condensation_iff` 在 `MicroConstant` 条件下逐动作提升与投影路径。对沿凝聚映射拉回的宏观目标族，第三支柱的 AG EF 在两个方向上都成立。在 W3 中，底线为 1、储备为 5 时，联合支出与接口维持成本迫使每种可负担的观测恰好区分三个伤害块。保留伤害差异的分划达到此预算。储备约束迫使观测区分 FF 与 FT。直接查看这两态构成的闭轨道可见，两者的可达状态相同，故开放未来查询的答案相同。例如，闭环转移保持第一位不变，所以“第一位为真”这一目标恰好从第一位为真的状态始终可达。模态纤维分解与零容差指示函数定理，进而为每个这样的开放未来查询给出精确的实值解码器。

`ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds` 验证了`OperationalSpace.PeriodicTable.PeriodicDomainRow` 的五个字段。W3 给出开放未来等价性和预算内的解码器。其转移行经投影和对角嵌入后，迹距离等于宏观全变差距离。评价防火墙以 W3 中一个成立的开放未来为前提。另一对 Bell 态的局部与基底读数相同，仅凭这些读数解码 XX 裕量，误差无法低于 1。给定有限时域，储备装置的两条轨迹在时域内相同，对永恒前提的取值不同。[Lean 证明](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/PeriodicTable.lean)

### 协同交接、测量误差与连续流

- 分量交接将状态按坐标回投，并保留每个实体的分量标记。将各分量的拉回组合起来的一个充分条件是，每个局部伤害动作都能延伸为目标接线允许的联合端口取值。每项切换支出计一次。增益从 (1/2, 2) 同步换到 (2, 1/2) 时，两种模式各有自己的不变子水平集。若先改第一项，混合模式 (2, 2) 一步就能使原储能从 1 升至 16。 [CompositionalOpen.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/CompositionalOpen.lean)
- 各实体的补给份额由外部给定且非负。仪表误差至多为 ε 时，支出 + 读数 ≤ 源储备 + 补给份额 + ε。误差为零，读数才保证等于实际储备。此时补给为零可还原精确拉回，若支出也为零，两种类型等价。每一步的误差只乘以后续各步的放大系数，所得乘积界可取等。读数高出底线至少一个误差界，即可认证真实底线。连续时间中，若各储能导数不超过其供给率，且非负权重下的总供给非正，则加权总储能在该区间不增。仿射比较优势的复制子方程有局部解。若群体比例始于 [0,1]，则在解存在的时间段内始终留在该区间，双稳态阈值两侧分别单调下降和上升。 [ContinuousPhase.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/ContinuousPhase.lean)
- 对 W3 的每个微观初态，以 3/4 概率按策略更新、以 1/4 概率停留。三个伤害块的分布等于 Kraus 演化后的测量分布，也等于二阶塔中三个中心投影的迹，第四扇区概率为零。FT 投影的迹给出抵达 FT 态的概率。在那里若选 A 会伤及少数方，实际策略选 C。从 FF 与 FT 出发，该概率分别为 3/4 与 1/4，合并两者便无法精确解码。 [PeriodicTable.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/PeriodicTable.lean)
- 在方法篇 §12 的有限模型中，W3 的闭环路径可返回起点，两个动作的伤害读数唯一确定后继宏观块。全称比较与 Hoare 比较在单一结果上相同，在结果集合 {0,4} 与 {3} 上给出不同判断。 [ScaleConcern.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/ScaleConcern.lean) · [L2 阶段定理索引](../../_process/LEAN-ELEGANT-L2-RESULT.md)

## 4. 两道形式防火墙

形式数学核及其构造性包中的定理，在各自列明的前提下成立。下面两项结果界定了这些证明可以推出什么。

1. **防火墙 1 — 经验对应边界（规则 2：有限通过迹永不证成永恒前提）：**
   - [`Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseRecognition.lean)：对任意有限视界 `T`、`drainMax` 与上游流参数，存在两条在 `0..T` 上完全重合的受控对象轨迹 `trGood` 与 `trBad`（因而一切可靠的上游或端口监视器在 `0..T` 上均返回相同的未决裁断 `.u`），其中 `trGood` 永恒满足 `conePlantPremise`，而 `trBad` 在 `T` 之后违反该前提；并伴随对全部上游监视器不可见的空间纤维分裂。
   - *数学后果：* 可靠的确定性证伪（`.f`）否定观测轨迹上的目标前提，而 Ville e-过程在原假设成立的条件下将误报率限制于 `≤ α`（在原假设下仍可能误报）；二者皆不从有限通过前缀证明现实系统永恒满足平稳转移律、星形共强制性、满支集先验或小增益不等式（经验模型对应位于防火墙 1 之外的第 2 层）。
2. **防火墙 2 — 参数／评价独立性（`not_entails`）：**
   - [`Becoming.Kernel.Modal.Closed.not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)、`ParamIndep.cannot_entail`、`ParamIndep.cannot_entail_dep`、[`Becoming.EvaluativeIndependence.Independent.cannot_entail_dep`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EvaluativeIndependence.lean)、[`OperationalSpace.metaethical_firewall_universal`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean)、[`ConstructiveSynthesis.APS.coexistence_preserves_not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/APSSelfGeneration.lean) 及 [`ConstructiveSynthesis.ReflectiveCapture.openFuture_firewall_concrete_witness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean)。以上是同一条定律。后三项把它用于不带评价参数的定律，证明中只用到该定律在某一处成立（重复博弈一项中，这一处就是两个均衡都属于自生集；开放未来一项中，是 `OpenFuture` 在某一状态成立，关于保护义务的一支还用到目标族非空），不再用到模型的其他性质。`metaethical_firewall_universal` 的第二个合取支，原样交还其证人结构中的字段 `¬ Unrestricted adverseEval`。
   - *形式陈述：* 对任意满足 `ParamIndep law`（`∀ d v v', law d v → law d v'`）的 `law : D → V → Prop`、任意可满足证人 `law d v` 及**同一动力学 `d`** 下的反参数 `v₀`（满足 `¬ Target d v₀`）：
     $$\neg\,(\forall d'\, v',\; \mathrm{law}(d', v') \to \mathrm{Target}(d', v')).$$
     三项前提——参数独立性、可满足性与同 `d` 反参数存在性——均由显式反模型证明缺一不可（`independent_necessary_countermodel`、`counterparameter_necessary_countermodel`、`witness_necessary_countermodel`）。纯动力学不变性、均衡共存或 `AG EF` 可达性定理绝不蕴涵在满足该定律之同动力学 `d` 上存在反参数 `v₀` 的评价谓词。

---

## 5. 独立核验、篡改测试与分离的非数学分层

核验使用 `leanprover/lean4:v4.30.0-rc2`。操作数学包与 `ConstructiveSynthesis` 中用到 Mathlib 的各支柱固定使用修订版 `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`。结构部分与第三支柱只用 `Init` 和仓库内的模块，公理依赖清单为空。

Core Kernel I 核验器（`becoming/check_becoming.py`）采用显式检查，在 Python 优化模式下仍会执行（裸 `assert` 数为零）。Core Kernel II、ConstructiveSynthesis 及其篡改套件也在 `-O` 下运行。以下命令从仓库根目录核查定理签名、公理、导入边界与证明依赖。

```bash
# 1. 核验 Core Kernel II 及其规则 9 和篡改测试
python3 -B tools/research/gate.py hold -- \
  python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/check_operational_space.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest \
  experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/test_operational_space_tampers.py -v

# 2. 核验 ConstructiveSynthesis 及其篡改测试
python3 -B tools/research/gate.py hold -- \
  python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/check_constructive_synthesis.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest \
  experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/test_constructive_synthesis_tampers.py -v

# 3. Core Kernel I（Becoming.Kernel.*：5 文件，206 声明 / 140 定理，纯 Init 0 公理）与 0 公理核心脊柱
(cd experiments/integrated-correction/general-framework/generative-basis/lean && \
  for f in Modal DissipativeOpen Enriched Diagonal FiniteCounting; do \
    lake env lean becoming/Becoming/Kernel/$f.lean; \
  done)
python3 -B tools/research/gate.py hold -- \
  env BECOMING_FRESH=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py
```

机器可读核验回执：[`operational-space-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) 与 [`constructive-synthesis-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/constructive-synthesis-verification.json)。

**分离的非数学分层与仓库登记册：**
- **应用对齐工程与可执行运行时审计：** [ALIGNMENT-FOUNDATION.zh.md](ALIGNMENT-FOUNDATION.zh.md) 与 60 分钟外部审计路径 [HUMAN-AUDIT-GUIDE.zh.md](HUMAN-AUDIT-GUIDE.zh.md)。
- **经验检验与证伪壁垒账簿：** [TESTS.zh.md](../../TESTS.zh.md)（与通过检验并列保留全部失败的经验预测与压力测试极限）。
- **全仓权威总账与扩展模块图谱：** [CANONICAL-MAP.zh.md](CANONICAL-MAP.zh.md)。
- **跨过防火墙 2 的独立评价／规范分层（英文）：** [THEWAY.md](../../THEWAY.md)。
