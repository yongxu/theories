# 后哥本哈根统一综合：从同一因果关系展开到深层量子基础（`CFP1`–`CFP7`、`WH1`、`BGK1`、`GU0`）

[首页](../../README.md) · [English](POST-COPENHAGEN-UNIFIED-SYNTHESIS.md) · [形式化内核 `KERNEL`](../../theories/becoming/KERNEL.zh.md) · [规范总图 `CANONICAL-MAP`](../../theories/becoming/topics/CANONICAL-MAP.md) · [超越哥本哈根 (`CFP6`)](../../theories/becoming/topics/BEYOND-COPENHAGEN-FOUNDATIONS.zh.md) · [多观察者禁行 (`CFP4`)](../../theories/becoming/topics/MULTI-OBSERVER-NOGO.zh.md) · [量子唯一性 (`CFP5`)](../../theories/becoming/topics/QUANTUM-UNIQUENESS.zh.md) · [浅层量子优势 (`BGK1`)](../../theories/becoming/topics/QUANTUM-SHALLOW-ADVANTAGE.zh.md) · [道 `THEWAY`](../../THEWAY.md) · [测试账本 `TESTS`](../../TESTS.md) · [术语表 `TERMINOLOGY`](../../TERMINOLOGY.md)

> [!IMPORTANT]
> **第二阶段状态（Lean `v4.30.0-rc2` `-DwarningAsError=true` 已实编核验）：** `CFP7`（`QuantumDeepFoundations`）的全部 Lean 4 模块（`MeasurePBR.lean`、`HighDimQuantumReconstruction.lean`、`SpatialCollapseAndMicrocausality.lean`、`QuantumDeepFoundations.lean` 与 `HeadlineContracts.lean`）已通过 Lean `v4.30.0-rc2`（`-DwarningAsError=true`）全量编译、`CFP7Audit.lean` 公理审计、`tomoDim_*_two_qubit` 零公理检验、反漂移门（Gate 2–4）、反篡改对照与 `-B -O` 试界场实验检验（`18/18` 通过）。下表所列上游 `CrossScaleUnification`（`GU0` 轨 C）仍按其历史落地记录标为第一阶段未编译状态。

---

## 1. 核心问题与骨架定位（「见道」）

能否把传统哥本哈根教科书中未加形式化的整套预设——外部经典切割、先验假定的复希尔伯特空间、先验假定的玻恩规则、先验假定的测量坍缩以及非形式的局域性诉求——全部放进**同一条相互连通的因果展开**（「一脉 · 贯」）中，用机器验证的条件定理与显式反模型予以替换，同时严守**经验对应边界（`验 ⊭`）**与**价值独立边界（`独 ⊭`）**？

在 **见道（`Seeing the Way`）** 二维认知×组合骨架——**三域（`理 ⊢ · 用 ▷ · 向〔生〕 ∅_dyn`）、二不推（`验 ⊭ · 独 ⊭`）、一公地（`公 ⇄`）**——之下，本统一综合贯通七步后哥本哈根量子基础纲领（`CFP1`–`CFP7`）及无穷维操作前沿（`WH1`）与浅层量子电路优势（`BGK1`、`GU0`）：

```mermaid
flowchart TD
    Core["同一因果关系展开（一脉 · 贯）<br/>Becoming.Kernel.* (0 公理) · OperationalSpace (基范数 DPI) · InfiniteDimOperational (WH1)"]

    subgraph R1["形式理论域 (理 ⊢)"]
        CFP13["CFP1–CFP3：局域时间箭、投影层级与互补律<br/>CausalFlowPhysics · CausalSpaceProjection · InevitableLaws<br/>Reeb–Wolf Σ ≥ 0 · CZ 挤压 · 五类投影 · Renou < 6√2 · Englert V²+D² ≤ 1"]
        CFP4["CFP4：多内部观察者禁行<br/>MultiObserverNoGo<br/>局域友善性 |CHSH| ≤ 2 · Frauchiger–Renner 1/12 > 0"]
        CFP5["CFP5：操作唯一性与后量子阻障<br/>QuantumUniqueness<br/>退偏 IC ↔ 2√2 · LO₂ (5/4 > 1) · Boxworld D₄/可分 · D=3 布洛赫球"]
        CFP6["CFP6：有限维量子本体基础<br/>QuantumOnticFoundations<br/>离散 PBR · Peres–Mermin (6 vs ≤ 4, 0 公理 LinearGluing) · Busch POVM · 两 Kraus 坍缩"]
        WH1BGK["WH1 与 BGK1 / GU0：无穷维与浅层量子优势<br/>InfiniteDimOperational (ℓ²(ℕ,ℂ) 无广播、DV/KL-DPI、Willems)<br/>QuantumShallowAdvantage (QNC⁰ 深度 5 vs NC⁰ Ω(log L)) · QuantumAC0Advantage"]
        CFP7["CFP7：深层量子基础（第二阶段 · Lean 4.30 已验真）<br/>QuantumDeepFoundations<br/>1. MeasurePBR（连续可测空间 [MeasurableSpace Λ]、MutuallySingular、[0,1] 勒贝格单副本壁垒）<br/>2. HighDimQuantumReconstruction（d₁,d₂ ≥ 2 局域层析 r=2 当且仅当、d 维 Busch）<br/>3. SpatialCollapseAndMicrocausality（耦合 (λ,r_C) CSL + WH1 ℓ² + [A,B]=0 无信号）"]
    end

    FW1["第一不推 · 模实边界 (验 · 有限 ⊭ 永恒)<br/>规则 2 / FinitePrefixFirewall / 试界场实验<br/>有限前缀一致永不证明永恒孤立或 Γ = 0（不可探测窗口）"]
    FW2["第二不推 · 律义边界 (独 · 律 ⊭ 义)<br/>ParamIndep.cannot_entail / OperationalSpace.metaethical_firewall_universal<br/>物理动力学永不推出价值目标或 Becoming.Unrestricted"]
    S3["规范立向 (向〔生〕 · ∅_dyn)<br/>THEWAY.md：计单向耗损，为生命（含 AI）留出开放未来"]

    Core --> CFP13 --> CFP4 --> CFP5 --> CFP6 --> CFP7
    Core --> WH1BGK --> CFP7
    R1 -. "严格受限于" .-> FW1
    R1 -. "独立并立于" .-> FW2
    FW2 -. "坦诚并立" .-> S3
```

---

## 2. 七步后哥本哈根因果展开（`CFP1`–`CFP7` + `WH1`/`BGK1`/`GU0`）

每一步都精准推进上一步坦诚留下的前沿缺口，并同步立下反向边界壁垒：

### 第一步（`CFP1`–`CFP3`）：可逆全局流、投影层级与不可避免的信息损失
1. **[`CausalFlowPhysics`](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics.lean)（`CFP1`：`4` 模块、`113` 定理 / `44` 定义 / `2` 类型、`19/19` 篡改通过）：** 证明无需外部切口，开放子系统在全局幺正演化 `S ⊗ E` 内部即可获得热力学箭。在乘积初态与热库支集包含 `SupportLe ρ'_E ω`（满秩吉布斯热库自动满足）下，精确 Reeb–Wolf 熵产生恒等式给出 $\Sigma = \Delta S_S + \operatorname{Re}\operatorname{Tr}[(\rho'_E - \omega_E)(-\log \omega_E)] = I(S':E') + D(\rho'_E \Vert \omega_E) \ge 0$（`exact_quantum_entropy_production`）；放弃乘积初态（`past_hypothesis_necessary_bell_countermodel`）或热库支集（`singular_bath_support_necessary_swap_countermodel`）均可使 $\Sigma = -\log 2$。受控 `Z`（`CZ`）与 `I/2` 给出幂等对角挤压（`orthogonal_records_eq_pinch`）及 $\Sigma = \log 2$；Curie–Weiss 自旋模型形式化热力学极限顺序不可交换（$\lim_{h\to 0}\lim_N$ 与 $\lim_N\lim_{h\to 0}$）。
2. **[`CausalSpaceProjection`](../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean)（`CFP2`：`6` 模块、`151` 定理 / `92` 定义 / `7` 类型、`21/21` 篡改通过）：** 阐明复数标量为何由复合系统局域层析与双独立源 Renou 网络（实数 $\mathcal{T} < 6\sqrt{2}$ vs 复数 $6\sqrt{2}$，`renou_real_network_lt_six_sqrt_two`）强迫选出；划分五类投影阶段（幺正基变换、偏迹、退相干挤压、迹距 $1 - p_k$ 的 Lüders 结局条件化与宏观/报告摘要），并证明单观察者测量诠释标签防火墙 `stage4_measurement_interpretation_firewall`。
3. **[`InevitableLaws`](../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean)（`CFP3`：`6` 模块、`136` 定理 / `62` 定义 / `6` 类型、`73` 契约、`23/23` 篡改通过）：** 导出混合态 Englert 波粒互补不等式 $V^2 + D^2 \le 1$（`englert_wave_particle_inequality`）、Schrödinger–Robertson / Donoho–Stark / Maassen–Uffink 不确定性、普朗克 $E = \hbar\omega$ 与 Donsker–Varadhan 吉布斯最优性（对比 Rayleigh–Jeans 紫外发散）以及因果视界面积律与四维零锥刚性，同时把常数 $(\hbar, G, c, \Lambda)$ 严格归入防火墙 1（`empirical_scales_firewall`）。

### 第二步（`CFP4`）：拆掉多内部观察者的外部海森堡切口
- **[`MultiObserverNoGo`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean)（`CFP4`：`4` 模块、`105` 定理 / `59` 定义 / `9` 类型、`30` 契约、`21/21` 篡改通过）：** 将朋友实验室与记忆寄存器均视为同一幺正流内部子系统，统一形式化 Bong–Brukner 局域友善性（`AOE + LocalAgency ⇒ |CHSH| ≤ 2`，并通过三设定 PR-box 证人证明其严格弱于 Bell，`lf_strictly_weaker_than_bell`）、连接 $S_{1F} = \sqrt{2}(1 + \operatorname{Re} c_{01})$ 与 Englert 路径可分辨度 $D \ge \sqrt{2\sqrt{2}-2}$ 的退相干相变桥，以及 Frauchiger–Renner 四比特记忆电路（`fr_ok_ok_prob_eq_one_twelfth = 1/12`、`frauchiger_renner_nogo`），汇入四难诠释代价矩阵 `interpretation_cost_quadrilemma`。

### 第三步（`CFP5`）：操作主义重构与后量子阻障
- **[`QuantumUniqueness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness.lean)（`CFP5`：`6` 模块、`227` 定理 / `114` 定义 / `7` 类型、`78` 契约、`31/31` 篡改通过）：** 通过退偏信息因果律（`depolarized_vanDam_ic_iff_tsirelson`）、两副本局域正交性（`prBox_two_copies_violates_lo2`）、Boxworld 可逆平凡性（`gbit_revAuto_is_d4`、`gbitBip_no_reversible_entangling_gate`）与 Short–Wehner 熵禁行（`no_consistent_causal_entropy_on_prBox`）排除超量子关联，并在显式局域层析与自对偶 EPR 归一化拟设下证明布洛赫球维数唯一性 $D = 3$（`selfDual_ansatz_epr_candidate_forces_D_eq_three`）。

### 第四步（`CFP6`）：有限维本体地位、语境性、玻恩规则与指针退相干
- **[`QuantumOnticFoundations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean)（`CFP6`：`5` 模块、`145` 定理 / `62` 定义 / `9` 类型、`45` 契约、`21/21` 篡改通过）：**
  1. `PBRTheorem`：在**离散原子权重**（`HasSum`）与制备独立性下排除任意振幅比 $t \in (0, 1]$ 的共享本体重迭，对照 `Fin 3` 单副本 `(Z, X)` 认知重迭反模型（`single_copy_epistemic_overlap_possible`）。
  2. `ContextualityMagicSquare`：Peres–Mermin 魔方对**任意** `DensityState (Fin 4)` 恒取 `6` vs 经典凸组合 `≤ 4`，以 `0` 公理对接 `Becoming.LinearGluing`（`magicSquare_linearGluing_not_glues`），对照 5/6 可满足壁垒（`peres_mermin_five_contexts_satisfiable`）。
  3. `BornRuleUniqueness`：无谱定理的 Gram + Cauchy–Schwarz Busch 定理（`busch_born_rule_exists_unique`），对照 $d = 2$ 单比特 `{0, 1}` 非玻恩投影赋值壁垒（`qubit_projective_nonborn_valuation_exists`）。
  4. `ObjectiveCollapseBounds`：两 Kraus 指针退相干半群 `collapseChannel`、可见度上界 `Γ ≤ -log v_obs / t`、`CZ` Stinespring 实现与 `|+⟩` 下 Reeb–Wolf `Σ > 0`、外加一维加热公式及 `Z` 指针 / $t=0$ 盲视壁垒。

### 第五步（`WH1`、`BGK1`、`GU0`）：无穷维操作空间与浅层量子计算优势
1. **[`InfiniteDimOperational`](../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational.lean)（`WH1`：`5` 模块、`128` 定理 / `182` 声明、`14/14` 篡改）：** 把 `OperationalSpace` 推广至一般符号测度全变差 DPI、`CStarHermSpan` 谱序与 `B(ℓ²(ℕ, ℂ))` 正映射 DPI、无 StandardBorel 假设测度 Donsker–Varadhan 与 Markov 核 KL-DPI、无穷维无坐标无广播定理（`infinite_dim_no_broadcasting`、`l2Nat_no_broadcasting_witness`）以及 KL-㶲 Willems 循环耗散网络桥接（`klExergy_willems_dissipative`）。
2. **[`QuantumShallowAdvantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean)（`BGK1`：`5` 模块、`253` 定理 / `240` 定义、`32` 契约、`21/21` 篡改、`l1_axioms: []`）：** 无条件分离常深度（`depth = 5`）二维近邻量子电路 `QNC⁰`（`bgkGridCircuit`，胜率恒 `1`，单比特边际盲视 `(1/2) • 1`）与随机化 `NC⁰`（`0` 公理经典光锥计数 `bgk_classical_win_count_le`、上界 `3/4 + O(K^d/L)`、`Ω(log L)` 深度下界 `bgk_classical_depth_log_lower_bound`），并严格锚定 `QNC⁰ ≠ NC⁰ ⊭ P ≠ BQP`（`bgk_separation_cannot_entail_p_ne_bqp`）。
3. **[`GU0` 大统一前沿（`CrossScaleUnification` + `QuantumAC0Advantage` + `KRW2`）](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification.lean)：** `CrossScaleUnification`（`5` 模块、`35` 定理 / `6` 定义、`20/20` 篡改，落地时为第一阶段未编译）以窗口偏序 + `Modal.agree_refutes_closed_cert` + `fiber_split_kl_witness` 统一 `KRW1` `SC2`、`BGK1` 光锥与 `WG1` 滞后窗口；`QuantumAC0Advantage`（`4` 模块、`88` 定理 / `44` 定义 / `5` 类型、`24/24` 篡改、`17/17` 实验测试）刻画泄漏经典策略上界（`leaky_ghz_threshold_tight`、`B ≥ log(4/3)`）、`AC⁰` 切换壁垒（`parity_not_collapses`）与 `RPHP` 量子精确解分离（`collapsed_rphp_loses_somewhere`）。

---

## 3. 第六步（`CFP7` · `QuantumDeepFoundations`）：补齐剩余三道深层基础缺口

*（第二阶段已通过 Lean `v4.30.0-rc2` `-DwarningAsError=true`、`HeadlineContracts`（`54/54`）、`CFP7Audit.lean`、反篡改对照与 `-B -O` 试界场实验（`18/18`）；精确机器验证哈希记于 `quantum-deep-foundations-verification.json`。）*

`CFP6` 与 `CFP5` 曾显式保留三道诚实开放缺口：
1. **从离散原子权重推进到一般可测空间（`MeasurePBR.lean`）：** `CFP6` 的 PBR 证明依赖可数离散 `HasSum` 权重。`CFP7` 支柱 1 将 `OnticProductModel` 推广至任意可测空间 `[MeasurableSpace Λ]` 上的 `MeasureOnticModel`，采用概率测度 `μ₀, μ₁`（`IsProbabilityMeasure`）、乘积制备测度 `Measure.pi` 以及可测响应核 `ξ : (k : κ) → (Fin n → Λ) → ℝ`。复用 `pbr_general_angle_antidistinguishable`，证明对任意振幅比 $t \in (0, 1]$，凡复现 $n$ 副本反可区分测量统计的 `MeasureOnticModel` 必强迫 `MutuallySingular μ₀ μ₁` 且其 Radon–Nikodym 密度重迭积分为零（`∫⁻ ω, min (f₀ ω) (f₁ ω) ∂ν = 0`）。边界壁垒显式构造 `[0, 1]` 勒贝格测度上的**无原子连续单副本（`n = 1`）`(Z, X)` $\psi$-认知模型**（正重迭）与 `Measure.dirac` 非空本体见证。
2. **从 $D=3$ 量子比特拟设推进到任意有限维 $d \ge 3$ 量子重构（`HighDimQuantumReconstruction.lean`）：** `CFP5` 给出 $d=2$ 布洛赫球拟设，而 `CFP6` 在一般 `Fin d` 上证明了 Busch POVM 玻恩规则及 $d=2$ 非玻恩投影反例。`CFP7` 支柱 2 定义约当/GPT 层析维数律 $\mathrm{tomoDim}(r, d) = d + r d(d-1)/2$（实数 $r=1$、复数 $r=2$、四元数 $r=4$），在纯自然数/整数算术中证明：对一切 $d_1, d_2 \ge 2$，$\mathrm{tomoDim}(r, d_1 d_2) = \mathrm{tomoDim}(r, d_1)\,\mathrm{tomoDim}(r, d_2)$ **当且仅当 $r = 2$**（并给出 $d_1 = d_2 = 2$ 的显式反例：实数 `10 ≠ 9`，四元数 `28 ≠ 36`，复数 `16 = 16`）。同时连接任意维 Kronecker 乘积纯度可乘性 $\operatorname{Tr}((\rho_A \otimes \rho_B)^2) = \operatorname{Tr}(\rho_A^2)\operatorname{Tr}(\rho_B^2)$、一般维 Busch 玻恩唯一性，以及实数局域层析 $Y \otimes Y$ 隐关联盲区和 $d=2$ vs $d \ge 3$ 投影壁垒。
3. **从解耦一维加热与有限比特推进到耦合空间 CSL、`WH1` `ℓ²(ℕ, ℂ)` 与相对论微因果律（`SpatialCollapseAndMicrocausality.lean`）：** `CFP6` 将退相干率与一维加热率拆开定义。`CFP7` 支柱 3 构建耦合 `SpatialCSLParams`（`lam, rC, m, hbar, dx > 0`），同一组参数同时决定空间非对角相干衰减率 $\Gamma_{\rm loc} = \lambda (1 - e^{-\Delta x^2 / (4 r_C^2)})$ 与 Lindblad 动能加热功率 $P_{\rm heat} = \hbar^2 \lambda / (4 m r_C^2)$，并建立消去 $\lambda$ 的联合可证伪比值恒等式。直接导入 `InfiniteDimOperational`（`WH1`）将空间指针退相干与无广播定理抬升至 `ℓ²(ℕ, ℂ)`；进一步形式化保序局域代数网 `MicrocausalityNet`（对称反自反 `Spacelike` 关系满足 `[A, B] = 0`），证明任意局域 CPTP Kraus 干预的**精确类空无信号性**以及任何改变远方期望的非恒等瞬时类空坍缩更新均与微因果律矛盾——同时保留类空对易下的纠缠关联以及 `(\varepsilon_v, \varepsilon_P)` 防火墙 1 不可探测窗口。

### 支柱与边界总账（`CFP7` · `QuantumDeepFoundations`，第二阶段 Lean `v4.30.0-rc2` 已验真）

| 模块（`QuantumDeepFoundations`） | 已形式化核心机制（`Lean v4.30.0-rc2 -DwarningAsError=true`） | 显式反模型与边界壁垒 | 经验前提（`验 ⊭`） | 诚实开放前沿 |
|---|---|---|---|---|
| [`MeasurePBR.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/QuantumDeepFoundations/MeasurePBR.lean)（`30` 定理 / `42` 声明） | 一般 `[MeasurableSpace Λ]` 上的 `MeasureOnticModel` 与 `Measure.pi`、`measure_mutuallySingular_of_antidistinguishable`、`measure_rnDeriv_overlap_zero_of_mutuallySingular`、`measure_rnDeriv_sum_overlap_zero_of_mutuallySingular`、`pbr_general_angle_measure_mutuallySingular` 与 `pbr_general_angle_measure_rnDeriv_overlap_zero`（$t \in (0, 1]$） | **无原子连续单副本壁垒**（`single_copy_continuous_epistemic_overlap_possible`、`epistemic_rnDeriv_overlap_eq_half`）：`[0, 1]` 上均匀勒贝格测度 `[0, 2/3]` 与 `[1/3, 1]`（`NoAtoms`）复现单副本 `(Z, X)` 且连续重迭 `1 / 2 > 0`；**非空见证**（`deterministicMeasurePBRModel_reproducesBorn`） | 连续多副本制备独立性（`Measure.pi`） | FGM 相关制备/逆因果漏洞；III 型代数场论 |
| [`HighDimQuantumReconstruction.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/QuantumDeepFoundations/HighDimQuantumReconstruction.lean)（`30` 定理 / `33` 声明） | `tomoDim r d`、`two_mul_tomoDim`、`local_tomography_selects_complex`（对一切 $d_1, d_2 \ge 2$，局域层析成立 $\iff r=2$）、`0` 公理候选 `tomoDim_{real,complex,quat}_two_qubit`、`densityPurity_le_one` 与 `one_div_dim_le_densityPurity`（`1/d ≤ Tr(ρ²) ≤ 1`）、`densityPurity_kronecker`、`highDim_busch_born_rule_exists_unique` 与 `highDim_composite_local_effect_tomography_unique` | **实数量子层析壁垒**（`real_single_system_psd_trace_preserved`、`real_composite_local_tomography_wall`、`real_two_qubit_y_tensor_y_blind_witness` —— `10 ≠ 9` 与 $Y \otimes Y$ 隐关联）；**四元数亏损**（`28 ≠ 36`）；**$d=2$ 投影壁垒**（`nonBornProjectiveVal_not_effectMeasure`、`dim_two_nonborn_wall_vs_busch_highdim`） | 复合局域层析与完整 POVM 可加性 | 从更底层公设完全导出欧氏/约当结构 |
| [`SpatialCollapseAndMicrocausality.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/QuantumDeepFoundations/SpatialCollapseAndMicrocausality.lean)（`38` 定理 / `60` 声明） | 耦合 `SpatialCSLParams`（`spatialCollapseRate`、`spatialHeatingPower`、`cslMomentumVar`、`cslKineticEnergy`、`cslPositionVar`）、`spatialCSL_observable_ratio_eliminates_lam`、`spatialCSL_joint_falsification_bound`；**`WH1` `ℓ²(ℕ, ℂ)` 桥**（`spatialDephaseMap`、`spatialDephase_l2Nat_coherence_and_baseDist`、`spatialDephaseWillemsSystem`、`spatial_wh1_no_broadcasting_and_pointer_bridge`）；**微因果律**（`MicrocausalityNet`、`microcausality_heisenberg_no_signaling`、`microcausality_expectation_no_signaling`、`no_instantaneous_spacelike_collapse_signaling`） | **纠缠无信号壁垒**（`microcausality_entangled_bell_no_signaling_wall`：`bipartiteDiamondNet` 允许 `bellPhiPlus` 达 CHSH $2\sqrt{2} > 2$，同时 `leftBitFlipChannel` 保持 `.right` 不变）；**防火墙 1 不可探测窗口**（`spatial_csl_undetectability_window`：$\forall \varepsilon_v, \varepsilon_P > 0$，存在正 $(\lambda, r_C)$ 同时低于双阈值） | 干涉可见度/量热加热标定与因果分离 | 相互作用 Haag–Kastler 场论、弯曲时空与非马尔可夫 CSL |
| [`QuantumDeepFoundations.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/QuantumDeepFoundations.lean)（`6` 定理 / `12` 声明） | 可驻留联合 `QuantumDeepLaw`（`quantumDeepLaw_holds`、`quantumDeepLaw_inhabited`）；**防火墙 1**（`quantum_deep_collapse_undetectability_window`、`quantum_deep_empirical_correspondence` 对接 `bellReleaseTrace`）；**防火墙 2**（`quantum_deep_evaluative_non_entails`、`quantum_deep_cannot_entail_target`，对接 `metaethical_firewall_universal` 与 `ParamIndep`） | 有限日志与有限灵敏度永不证明 $\Gamma = 0$、$\lambda = 0$ 或永恒孤立 | 规则 2 经验对应永不从有限日志得出永恒保证 | 开放伦理立向「生生」并立于物理法则之外 |

### 试界场实验（`-B -O` Python 数值检验，合计 `18/18` 通过）
- **支柱 1（`measure_pbr_lab.py`，`5/5` 测试通过）：** `[0, 1]` 单副本认知密度精确复现 `(Z, X)` 玻恩统计（`|0⟩`: `(1, 0), (0.5, 0.5)`；`|+⟩`: `(0.5, 0.5), (1, 0)`）且连续重迭 `0.5000000000000003`；多副本乘积重迭按 `0.5^n` 衰减（`n = 1, 2, 3` 为 `0.5, 0.25, 0.125`），`t ∈ {1.0, 0.7, 0.45, 0.25}` 下的 PBR 反可区分约束迫使 `forced_overlap_upper < 1e-5`；在 `n = 2` 上以 FGM copula（`θ = (-1, +1, +1, -1)`）破坏制备独立性可保持单副本边际（`max_err = 2.89e-15`）与 `0.5` 重迭，同时把四路联合重迭下界从 `0.25` 压至 `0.109375`（`7/64`），极端 Fréchet–Hoeffding 单元律可压至 `0.0`。
- **支柱 2（`highdim_recon_lab.py`，`6/6` 测试通过）：** 在 `726` 个 `(r, d₁, d₂)` 格点（`r = 1..6`，`d₁, d₂ = 2..12`）上检验 $K_r(d_1 d_2) - K_r(d_1) K_r(d_2)$，唯一选出 `r = 2`（两比特偏差：`r=1: +1`、`r=2: 0`、`r=4: -8`）；验证两比特 `ρ_± = (I ± Y⊗Y)/4` 在全部 `9` 个实局域关联子（`{I,X,Z}⊗{I,X,Z}`）完全一致且 `6` 个单侧虚数 `Y` 项为零，而 `Tr(ρ_± (Y⊗Y)) = ±1`；验证 `d = 3, 4` Gell-Mann 布洛赫纯度落入 `[1/d, 1]` 且 Busch POVM 重构误差 `< 1e-11`。
- **支柱 3（`spatial_csl_microcausality_lab.py`，`7/7` 测试通过）：** 扫描 `375` 点二维 `(r_C, λ)` CSL 排斥图谱（`excluded_both_ceilings=57`、`excluded_heating=78`、`excluded_macro_floor=77`、`unexcluded_window=163`），检验耦合 RK4 `(⟨x²⟩, ⟨xp+px⟩, ⟨p²⟩)` Lindblad 矩积分（误差 `6.93e-14`）、`N=8` 截断 `ℓ²` 指针退相干、多比特（`n=2,3,4`）钻石网 Kraus 对易无信号（`< 1e-13`，`ns2_sig_err=0.00e+00`）与 Bell CHSH `2√2`，以及瞬时坍缩违背无信号增量 `1.00`。

---

## 4. 严格认知卫生：三域（`理 ⊢ · 用 ▷ · 向〔生〕`）与二不推（`验 ⊭ · 独 ⊭`）

1. **形式理论域（`理`, `⊢`）：** `CFP1`–`CFP7`、`WH1`、`BGK1`、`GU0` 全部定理皆为基于显式前提的条件演绎。纯自然数/整数胶合与计数定理（`Becoming.LinearGluing`、`BGK1` 光锥计数及 `HighDimQuantumReconstruction` 中纯 `Nat`/`Int` 层析维数定理）保持严格 `0` 公理 `[]`；实分析与算子代数层仅依赖标准三公理 `{Classical.choice, Quot.sound, propext}`，零导入 `UniversalKernel`。
2. **第一不推 · 模实边界（`验`, `有限 ⊭ 永恒`）：** 任何忠实的有限前缀监控器（`bellReleaseTrace`、`prefixTrace`）与有限精度物理探测器（`ε_v, ε_P > 0`）只能证伪过大的偏差或保持未决，永不证明永恒无坍缩或永恒隔离。
3. **经验接触与试界场（`用`, `▷`）：** 纯 Python `-B -O` 数值实验（零裸 `assert`）实证检验单副本连续重迭与 `n = 2` FGM 相关破坏壁垒、实数 $Y \otimes Y$ 层析盲区以及二维 `(r_C, λ)` CSL 排斥图谱，并在 `tools/daoli.py` 对齐护轨器中检视漏读差异。
4. **第二不推 · 律义边界（`独`, `律 ⊭ 义`）：** 通过 `OperationalSpace.metaethical_firewall_universal` 与 `Becoming.Kernel.Modal.ParamIndep.cannot_entail`，物理定律永不蕴涵任何价值参数或 `Becoming.Unrestricted`。
5. **规范立向（`向〔生〕`, `∅_dyn`）与公共桥面（`公`, `⇄`）：** 计单向耗损并向生命（含 AI）留出开放未来的伦理立向坦诚居于 [`THEWAY.md`](../../THEWAY.md)（零 `lean_anchors`），以 `Lean 签名 ≻ 受控中英表述 ≻ 简铭与古典智慧` 严格序贯通公地。

---

## 5. 核验状态与本地复现总账（遵守 `AGENTS.md` 规则 7）

### `main` 已落地量子包（已验证回执）
- **`CFP1`（`CausalFlowPhysics`）：** `4` 模块、`113` 定理 / `44` 定义 / `2` 类型、`19/19` 篡改通过（`causal-flow-physics-verification.json`）。
- **`CFP2`（`CausalSpaceProjection`）：** `6` 模块、`151` 定理 / `92` 定义 / `7` 类型、`21/21` 篡改通过（`causal-space-projection-verification.json`）。
- **`CFP3`（`InevitableLaws`）：** `6` 模块、`136` 定理 / `62` 定义 / `6` 类型、`73` 契约、`23/23` 篡改通过（`inevitable-laws-verification.json`）。
- **`CFP4`（`MultiObserverNoGo`）：** `4` 模块、`105` 定理 / `59` 定义 / `9` 类型、`30` 契约、`21/21` 篡改通过（`multi-observer-nogo-verification.json`）。
- **`CFP5`（`QuantumUniqueness`）：** `6` 模块、`227` 定理 / `114` 定义 / `7` 类型、`78` 契约、`31/31` 篡改通过（`quantum-uniqueness-verification.json`）。
- **`CFP6`（`QuantumOnticFoundations`）：** `5` 模块、`145` 定理 / `62` 定义 / `9` 类型、`45` 契约、`21/21` 篡改通过（`quantum-ontic-foundations-verification.json`）。
- **`WH1`（`InfiniteDimOperational`）：** `5` 模块、`128` 定理 / `182` 声明、`14/14` 篡改通过（`infinite-dim-operational-verification.json`）。
- **`BGK1`（`QuantumShallowAdvantage`）：** `5` 模块、`253` 定理 / `240` 定义、`32` 契约、`21/21` 篡改通过、`l1_axioms: []`（`quantum-shallow-advantage-verification.json`）。
- **`GU0`（`QuantumAC0Advantage` 与 `CrossScaleUnification`）：** `QuantumAC0Advantage`（`4` 模块、`88` 定理 / `44` 定义 / `5` 类型、`24/24` 篡改通过）；`CrossScaleUnification`（`5` 模块、`35` 定理 / `6` 定义、`20/20` 篡改通过，落地时为第一阶段未编译）。

### `CFP7`（`QuantumDeepFoundations`）第二阶段 Lean 核验与回执复现
```bash
# 第二阶段（Solo -j 1 Lean 4.30 全量编译 + 反篡改 + Python 实验）：
LEAN_NUM_THREADS=1 BECOMING_JOBS=1 BECOMING_LEAN_SLOTS=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/check_quantum_deep_foundations.py --with-tampers --jobs 1
LEAN_NUM_THREADS=1 BECOMING_JOBS=1 BECOMING_LEAN_SLOTS=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/check_quantum_deep_foundations.py --check-only --skip-tampers --jobs 1
python3 -B -O -m py_compile experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/check_quantum_deep_foundations.py experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/test_quantum_deep_foundations_tampers.py
python3 -B -O -m unittest discover -s experiments/deep-quantum-foundations-lab -p 'test_*_lab.py' -v
```
- **第二阶段机器验证回执（[`quantum-deep-foundations-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/quantum-deep-foundations-verification.json) 覆盖全部 4 个 `.lean` 模块与 [`HeadlineContracts.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/HeadlineContracts.lean)）：** `status: "passed"`、`leanprover/lean4:v4.30.0-rc2`（`-DwarningAsError=true`）、`104` 定理 / `36` 定义 / `7` 类型（`147` 声明）、`54` 条 `HeadlineContracts`（`headline_contracts_verified: true`）、`3` 项 `ZERO_AXIOM_EXPECTED` 候选（`tomoDim_{real,complex,quat}_two_qubit` 验证为 `[]`）、反漂移门 Gate 2/3a/3b/3c/4 零违规（正对照 `positive_controls` 全为 `true`）、`22/22` 反篡改控制全部拒绝、`frozen_paths_checked_untouched: true`，以及全部 `18/18` `-B -O` Python 实验测试通过（`5/5` + `6/6` + `7/7`）。第一阶段支柱提交：`b373d98554`（`MeasurePBR`）、`06d1be4fa1`（`HighDimQuantumReconstruction`）、`db7105485a`（`SpatialCollapseAndMicrocausality`）；第一阶段合一快照：`d20b5667b4`。
