# 作为介观信息窗口的涌现时空：从因果偏序与相对熵单调性到引力、非线性广义相对论与量子引力不可行壁垒的机检 Lean 4 架构

**姊妹论文 A（`PP8`）** · [English Version](paper-en.md) · [论文 A 导览](README.md) · [姊妹论文 B（有限容量、非标量表征与可执行关系信息流语言）](../finite-capacity-information-flow-and-relational-language/paper-zh.md) · [引证清单](citations.json) · [论文总目](../README.md)  
**仓库文档轨道（Track C）：** 本文作为仓库内部技术研究文档原位保留（`AGENTS.md` 规则 7，仅存本地工作区），明确披露模型边界与 Lean 表征前提债务。

**认知层级纪律：** 本文每项论断均严格标明其认知地位：
- **`[理 ⊢]` 形式理论：** 于 `Lean v4.30.0-rc2` 机检通过（`0` `sorryAx`，`-DwarningAsError=true`），区分为 **`0` 公理构造性 `Init`-only 层**（`[]`）与 **Mathlib 解析层（`Std 2/3`：`Classical.choice`、`Quot.sound`、`propext`）**。
- **`[用 ▷]` 实证/数值接触：** 确定性纯标准库 Python 边界试界场（5 个实验室共 `41/41` 单元测试通过，`-B -O -W error`，`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）。
- **`[验 ⊭]` 模实边界与 `[独 ⊭]` 律义边界：** 机检非蕴涵防火墙，将形式推演与物理经验标定（`G, c, ℏ, Λ, d`）及规范立场（[`THEWAY.md`](../../THEWAY.md)）严格分隔。

---

## 摘要

本文提出一套经过 Lean 4（`v4.30.0-rc2`）机器校验的数学架构，将主线 `main` 上五个已验真物理学包（`DiscreteCausalSpacetime`、`GravityAttractionBridge`、`LorentzianSpacetimeGravity`、`TypeIIIQNEC` 与 `Wall2QuantumGravityNoGo`——由原 `CausalMetricEquivalence`、`CausalContinuumPreGeometry`、`DiscreteLorentzianSplitting`、`LorentzianContinuumEmergence`、`NonlinearNullConeGravity` 与 `LorentzianSplittingTheorem` 经 `PGS1` 净减法折叠合并而成）共计 **606** 条自撰定理（**1,200** 条自撰声明）连成统一链条，并配套 **41/41** 项确定性数值试界场检验。该架构不再将 3+1 维光滑洛伦兹时空视为无条件的先验舞台，而是证明：经典几何与吸引引力生存于由有限边界信息容量 $\eta_S$（$G = 1/(4\hbar\eta_S)$）所掌控的**双边介观可存续窗口** $\ell_P \ll \Delta x \ll L_{\mathrm{curv}}$ 之内。

在**构造性前几何一侧**（统一收束于 `DiscreteCausalSpacetime` 内 `296` 条 `Init`-only `0` 公理定理），仅凭有限因果偏序的传递性即可导出满足逆三角不等式的离散洛伦兹固有时、载体盲性的弱等效原理（WEP）普适性、Malament 共形-体积商分裂、Myrheim–Meyer 维数分离、Kleitman–Rothschild（KR）作用量间隙排除、Sormani–Vega 零距度量公理以及离散 Busemann 等距分裂。在**信息到引力的解析一侧**，量子相对熵数据处理不等式（`UmegakiDPI`）直接推出三方强次可加性、量子聚焦/量子零能量条件（QFC/QNEC）的零锥吸引符号（$R_{kk} \ge 0$）、基于 Mathlib `HasDerivAt` 的 Raychaudhuri $\sqrt{A}$ 严格凹性与有限仿射焦散界 $\lambda < 2/|\theta_0|$、固定正 $G$ 与吸引号的 Jacobson–爱因斯坦方程、静态尘埃泊松方程与 3D 牛顿平方反比吸引（由束缚轨道稳定性与 $D \ge 4$ 外尔自由度交集唯一锁定 $d=3$）、Type III 代数量子场论的半边模包含（`HSMI`）QNEC 与 Chandrasekaran–Longo–Penington–Witten（`CLPW`）观察者交叉积正则化，以及一阶 Palatini/Deser 非线性爱因斯坦自举和精确 Schwarzschild / pp-wave 强场解。最后，**Wall 2 三重不可行定理**（`CFP14`）证明：当零剪切 $\sigma^2 > 0$、牛顿耦合 $G > 0$ 与面积-膨胀非对易性 $\hbar G > 0$ 同时打开时，平直精确 `HSMI`、严格类空微因果与尖锐标量面积轨迹结构性互斥——同时严格给出经典退化恢复极限（$\sigma^2 \to 0, G \to 0, \hbar G \to 0$）、近似 `HSMI` / `CLPW` 替代出路以及 `ParamIndep` 不越界防火墙。

**关键词：** 涌现时空、量子零能量条件（QNEC）、Jacobson 视界热力学、因果集、Sormani–Vega 零距、Type III 冯诺依曼代数、Lean 4 形式验证、不可行定理。

---

## 1. 引言：核心问题、前人基础与本文新贡献

现代理论物理从多个相互独立的侧面揭示了引力与光滑四维时空的起源：Jacobson 从局部 Rindler 视界克劳修斯平衡导出爱因斯坦状态方程 [1]，Bousso 提出量子聚焦猜想（QFC）与量子零能量条件（QNEC）[2, 3]，Borchers–Wiesbrock 半边模包含（`HSMI`）与 Araki 相对熵在 Type III 代数量子场论中建立无紫外发散的 QNEC [4, 5]，Malament 证明因果序唯一决定共形度规类 [6]，Sorkin 因果集纲领与 Loomis–Carlip 的 Kleitman–Rothschild（KR）相变压制 [7, 8]，Sormani–Vega 构造洛伦兹零距 [9]，Deser 的自旋-2 一阶自举 [10]，以及 `CLPW` 观察者交叉积正则化 [11]。

然而，这些工作通常停留在各自封闭的形式语境中（微分几何、算子代数、组合偏序或微扰场论），彼此的隐含前提并不互通，更缺乏跨层机器校验。立足本仓库上游已落地的基础包（`InevitableLaws` [`CFP3`] [12]、`CausalSpaceProjection` [`CFP2`]、`QuantumFrontierFoundations` [`CFP8`] 与 `CFP9` 系列），本文在同一张无环依赖图谱内回答四个基本问题：

1. **为什么引力普遍表现为吸引，而非排斥或退耦消失？**（`CFP10B` + `CFP11C`）
2. **洛伦兹固有时、弱等效原理、潮汐曲率与 3+1 维连续几何如何从纯因果序中长出？**（`DiscreteCausalSpacetime` + `LorentzianSpacetimeGravity`）
3. **热力学弱场桥如何跨入非线性强场广义相对论？**（`LorentzianSpacetimeGravity`）
4. **为什么平直/半经典 QFT–引力桥在跨越 Wall 2 时必然断裂，而可行替代通道在何处？**（`CFP14`）

### 1.1 明确边界：前人工作与本文机器校验新贡献对照

| 支柱方向 | 物理与数学前人基础 | 本机检架构的新贡献（`理 ⊢`） |
|---|---|---|
| **零公理因果前几何** | Malament [6]、Sorkin [7]、Sormani–Vega [9]、Galloway 分裂 [13] | **首次给出纯 `0` 公理 `Init`-only 构造证明**：证明逆三角不等式（`A1`）、Malament 共形-体积 `FiberSplit`（`A2`–`A3`）、载体盲 WEP（`A4`–`A5`）、潮汐曲率分离（`A6`）、KR 作用量间隙排除（`A26`–`A30`）与 2D 离散闵氏分裂（`A54`–`A57`）均不依赖实数分析与选择公理（统一收束于 `DiscreteCausalSpacetime` 共 `296` 条 `0` 公理定理）。 |
| **信息驱动的引力吸引** | Jacobson [1]、Bousso 等 [2, 3]、Umegaki DPI、`CLPW` [11] | **打通端到端类型链**：从 `UmegakiDPI` 直推三方 SSA（`A9`）、最小割 SSA（`A10`）、QFC/QNEC 聚焦（`A11`–`A12`）、Mathlib `HasDerivAt` Raychaudhuri 凹性与焦散界（`A16`–`A17`）、正 $G$ 爱因斯坦吸引号（`A18`）及 3D 牛顿 $1/r^2$（`A19`–`A23`），衔接 Type III `HSMI`/Araki/`CLPW`（`A40`–`A43`）与斥力/退耦尖锐反模型（`A13`–`A15`）。 |
| **连续窗口与非线性 GR** | Loomis–Carlip [8]、合成 TCD、Deser [10]、外尔/轨道维数论证 | **在同一 Lean 有向无环图（`LorentzianSpacetimeGravity`）中收束**：$\beta > \beta_c$ KR 压制（`A31`–`A32`）、GH 极限（`A33`）、合成 `TCD(K,N)` ↔ Raychaudhuri 等价（`A34`–`A35`）、条件 $D=3+1$ 选择（`A36`–`A39`）、Palatini/Deser 自举（`A46`–`A47`）、Schwarzschild/pp-wave 精确解（`A48`–`A49`）与有限 $G_N$ 紫外阻尼 / Mogni 三壁垒（`A50`–`A53`）。 |
| **Wall 2 三重不可行与不越界** | Wiesbrock `HSMI`、Donnelly–Giddings 缀饰 [14]、分支熵 | **单架构 Wall 2 三重 No-Go（`CFP14`）**：将剪切破坏（`A58`–`A59`）、Gauss 缀饰破坏微因果（`A60`–`A61`）、面积-膨胀不确定性（`A62`）与**对齐研究同款零公理反标量核心定理（`Becoming.Kernel.Enriched.total_refutes_crossed_relations`, `A63`）**统一；附精确恢复极限（`A65`–`A66`）与 `ParamIndep` 不越界证明（`A67`）。 |

---

## 2. 构造性零公理因果前几何（`DiscreteCausalSpacetime`）

形式化过程揭示了一个出人意料的数学事实：大量洛伦兹相对论核心结构在引入实数、光滑流形或选择公理**之前**便已成型。在统一包 `DiscreteCausalSpacetime`（`PGS1A`，`296` 定理 / `661` 声明，`[]` 公理，整合 `CausalOrderAndProperTime`、`ContinuumPreGeometry`、`BusemannSplittingAndRadar` 与 `CausalSetSuppressionAndFiberSplit`）中，**296 条纯 `Init` 定理**筑起五根前几何支柱：

1. **固有时与逆三角不等式（`A1`、`A7`）：** 在任意有限反自反传递 `CausalPoset` 上，可计算最长因果链长度 `properTime C x y : Nat` 在 $x \prec y \prec z$ 时满足 `properTime C x y + properTime C y z ≤ properTime C x z`（`A1`: `properTime_reverse_triangle`）；类空不可比较事件既无因果链相连，在局部更新下也严格交换（`A7`: `spacelike_cannot_influence`）。
2. **离散 Malament 共形–体积分裂（`A2`、`A3`）：** 仅靠边界因果序会把不同共形因子折叠到同一商纤维（`A2`: `order_alone_misses_conformal_volume`，经 `Becoming.Kernel.Modal.agree_refutes_closed_cert` 证伪一切仅读序的体积判别器）；加入 Alexandrov 区间计数后则严格细分商空间并分离共形纤维（`A3`: `order_plus_volume_separates_conformal_fibers`）。
3. **由载体盲性导出的弱等效原理（`A4`、`A5`、`A6`）：** 任意内部结构不同的物种若仅通过共同因果关系 `R` 演化，则最大化同一 `properTime` 泛函，从而惯性延续与引力自由落体测地线类完全重合（`A4`: `weak_equivalence_principle_from_carrier_blindness`）；引入物种耦合荷 `q : Species → Int` 即诱发 `FiberSplit` 破坏 WEP（`A5`: `species_coupled_force_breaks_wep`）；单世界线局域观测不可分辨零曲率与非零曲率，唯有双测地线潮汐偏离可加区分（`A6`: `local_flatness_vs_global_tidal_deviation`）。
4. **Kleitman–Rothschild 排除与离散零距（`A26`–`A30`）：** 三层 KR 偏序集链高被锁死在 $\le 3$（`A30`: `coarse_graining_kr_height_obstruction`）且链接数呈二次增长 $4m^2$、突破线性面积律预算（`A27`: `kr_vs_manifold_action_gap`），被严格排除出面积律可维续核（`A26`: `kr_excluded_from_area_law_viability_kernel`）；离散 Sormani–Vega 零距满足三角不等式（`A29`: `nullDist_triangle`）并在因果对上精确还原时间函数差（`A28`: `nullDist_causal_eq_time_diff`）。
5. **离散洛伦兹分裂与维数分离（`A8`、`A54`–`A57`）：** 等基数 1D/2D/3D 因果集通过自然数交叉相乘实现无实数维数分裂（`A8`: `dimension_split_1d_2d_3d`）；离散 Busemann 函数具有陡峭性（`A54`: `causalPoset_busemann_steep_from_properTime`），co-ray 间隙区分平坦与弯曲光锥（`A56`: `flat_vs_curved_busemann_gaps`），2D 离散闵氏网格通过纯因果雷达度规实现等距分裂（`A55`: `minkowskiGrid2D_splits_isometrically`），平行类时线持久驻留于 `Becoming.Viability.Kernel`（`A57`: `parallel_lines_persist_in_viability_kernel`）。

---

## 3. 从相对熵单调性到引力吸引、爱因斯坦方程与 Type III QNEC（`CFP10B`、`CFP11C`）

### 3.1 有限维吸引链条（`CFP10B`）

为补足 Jacobson 原推导 [1] 与本仓库早期 `InevitableLaws`（`CFP3`）中把光锥聚焦当作前提输入的缺口，`GravityAttractionBridge`（`CFP10B`，`49` 定理，`32/32` `HeadlineContracts`）直接从量子信息单调性推至牛顿万有引力：

- **信息单调性 $\to$ QNEC：** 在部分迹 Kraus 信道上调用 `UmegakiDPI.umegakiRelEnt_dpi_kraus`，导出三方强次可加性（`A9`: `tripartite_ssa_from_umegaki_dpi`），并由有限图割次模性给出全息最小割对应（`A10`: `mincut_submodular_ssa`）。配合稳态切口 Raychaudhuri 运动学与正视界熵密度 $\eta_S > 0$（$G = 1/(4\hbar\eta_S)$），量子聚焦条件（QFC：$S_{\text{gen}}'' \le 0$）蕴涵 QNEC（`A11`: `qfc_and_raychaudhuri_entail_qnec`）并迫使零锥里奇收缩非负 $R_{kk} \ge 0$（`A12`: `dpi_qnec_forces_null_focusing`）。
- **三条尖锐反模型（`A13`–`A15`）：** 引力的存在与吸引方向锐利地依赖有限正容量：翻转 $\eta_S < 0$ 直接翻出散焦斥力（`A13`: `negative_entropy_density_flips_to_repulsion`）；令边界信息容量 $\eta_S \to \infty$ 则 $G \to 0$、引力彻底退耦消失（`A14`: `infinite_entropy_capacity_decouples_gravity`）；量子卡西米尔负能量 $T_{kk} < 0$ 在足够负的熵二阶导补偿下仍为 QNEC 所容许（`A15`: `quantum_casimir_negative_energy_allowed_by_qnec`）。
- **Raychaudhuri 凹性、爱因斯坦吸引号与 3D $1/r^2$（`A16`–`A23`）：** 经由 Mathlib `HasDerivAt` 证明 $(\sqrt{A})'' = -\frac{1}{2}\sqrt{A}(\sigma^2 + R_{kk})$（`A16`: `sqrt_area_second_deriv_raychaudhuri`），由此锁定 $\sqrt{A}$ 严格凹性与有限仿射焦散上界 $\lambda < 2/|\theta_0|$（`A17`: `raychaudhuri_caustic_bound`）；接入 Jacobson 克劳修斯与 Bianchi 定理即锁定正 $G$ 与吸引号爱因斯坦方程（`A18`: `qnec_focusing_fixes_einstein_attraction_sign`）。对静态尘埃 $T = \mathrm{diag}(\rho,0,0,0)$ 做 4D 迹反转给出 $R_{00} = 4\pi G\rho$（`A19`: `einstein_dust_implies_ricci00_eq_4piG_rho`），进而导出 3D 调和势（`A20`: `newton_potential_harmonic_3d`）、半径无关高斯通量 $-4\pi GM$（`A21`: `newton_gauss_flux_radius_invariant`）、严格向心 $1/r^2$ 吸引（`A22`: `newton_radial_attraction_inverse_square`）及仅在 $d = 3$ 呈现平方反比的 $d$ 维力律 $1/r^{d-1}$（`A23`: `harmonic_potential_d_dim_force_law`）。

### 3.2 超越有限维矩阵：Type III 代数量子场论 QNEC（`CFP11C`）

真实局部量子场论的区域代数是缺乏有限迹的 Type III 冯诺依曼因子。`TypeIIIQNEC`（`CFP11C`，`56` 定理，`45/45` `HeadlineContracts`）把上述信息吸引链推进至无穷维代数框架：

- **Borchers–Wiesbrock `HSMI` 与 Araki 相对熵：** 在 $L^2(\mathbb{R})$ 上利用 Connes 上循环流与 KMS 带凸性，由半边模包含（`HSMI`）+ ANEC 推出 Type III QNEC（`A40`: `typeIII_qnec_from_hsmi_and_anec`）；当朴素切片冯诺依曼熵线性发散时，Araki 相对熵 QNEC 仍保持严格有限（`A41`: `araki_qnec_finite_while_vn_diverges`）。
- **`CLPW` 观察者交叉积提升与剪切边界：** 引入内部观察者时钟（`Type III → Type II`）将 Araki QNEC 桥接至广义熵 QFC（`A42`: `clpw_crossed_product_qnec_to_qfc`），聚焦符号与 `GravityAttractionBridge` 严格对齐（`A43`: `araki_qnec_focusing_sign_matches_raychaudhuri`），同时明确证明非零零剪切会破坏精确平直 `HSMI`（`A44`: `curved_shear_breaks_exact_hsmi`）。

---

## 4. 连续体涌现、四维条件选择与非线性广义相对论（`LorentzianSpacetimeGravity`）

1. **Loomis–Carlip 相变与 GH 连续极限（`A31`–`A35`）：** 在 `LorentzianSpacetimeGravity`（`PGS1B` + `PF1` Palatini 剥壳 + `PF3` `B03`/BMS 桥，`170` 定理 / `309` 声明，`132/132` `HeadlineContracts`）中，`FourDimAndSyntheticTCD` 与 `LorentzianLengthAndRadar` 刻画了临界逆温度 $\beta_c$：$\beta < \beta_c$ 时 KR 三层偏序主导配分函数（`A31`: `kr_dominates_below_critical_beta`），$\beta > \beta_c$ 时 KR 病理被指数压制（`A32`: `kr_exponential_suppression_above_critical_beta`）；离散因果撒点收敛至洛伦兹度量极限（`A33`: `discrete_sprinkling_converges_to_lorentzian_limit`）；合成类时曲率-维数条件 $\mathrm{TCD}(K,N)$ 的熵凸性等价于 Raychaudhuri $\sqrt{A}$ 凹性（`A34`: `tcd_entropic_convexity_iff_raychaudhuri_concavity`）并导出类时 Bonnet–Myers 直径界（`A35`: `tcd_positive_implies_timelike_bonnet_myers_bound`）。
2. **条件性 $D = 3+1$ 维可存续选择（`A36`–`A39`）：** 传播外尔曲率自由度存在当且仅当 $D \ge 4$（`A38`: `weylComponents_pos_iff_ge_four`），稳定圆轨道存在当且仅当空间维数 $d = 3$（`A37`: `stable_bound_orbit_iff_spatial_dim_three`），二者交集唯一选出 $D = 3 + 1$（`A36`: `spacetime_4d_unique_viable_gravity_dimension`），但经 `ParamIndep` 严明该选择以观测条件为前提而非无条件绝对推导（`A39`: `dimension_selection_conditional_not_absolute`）。
3. **非线性广义相对论与强场精确解（`A46`–`A53`）：** `NonlinearStrongFieldAndNullCone` 通过一阶 Palatini/Deser 三次自举导出完整非线性爱因斯坦方程（`A46`: `deser_palatini_bootstrap_eq_nonlinear_einstein`），弱场下无损闭回 `CFP10B` 泊松方程（`A47`: `nonlinear_weak_field_closes_cfp10b_poisson`），并给出精确 Schwarzschild 真空解（`A48`: `schwarzschild_vacuum_einstein_exact`）与非线性四极矩 pp-wave 辐射真空解（`A49`: `pp_wave_quadrupole_exact_vacuum`）。*前提与表征债务披露（`NonlinearStrongFieldAndNullCone.lean#L638-671`、`#L741`）：* `A48` 由预编码代数对角公式（`schwarzschildRicciTT`、`schwarzschildRicciRR`、`schwarzschildRicciThetaTheta`）构造 `R_mat`，而非从度规张量出发经 Christoffel 联络与黎曼曲率张量求导所得；同时 `gInv_mat` 将 `(3,3)` 分量 `φφ` 设为 `1`（而非 `1 / (r^2 sin^2 θ)`），且仅显式验证了 `(0,0)` 与 `(1,1)` 逆元恒等式；同样，`A49` 以 `HasDerivAt` 核验精确二阶导数后直接代入预编码 Brinkmann 公式 `ppWaveRicciUU`。该模块同时刻画了有限 $G_N > 0$ 的零锥紫外阻尼（`A50`: `finite_GN_null_focusing_damps_uv`）及对应 Mogni 量子引力三道开放壁垒的结构障碍（`A51`–`A53`）。

---

## 5. Wall 2 三重不可行定理与介观涌现窗口（`CFP14`）

平直视界 QFT 与半经典引力桥在跨越 **Wall 2**（一般动态弯曲量子引力）时究竟卡在哪里？`Wall2QuantumGravityNoGo`（`CFP14`，`27` 定理，`27/27` `HeadlineContracts`）证明了**三重结构不可行定理**：

1. **不可行 1 — 零剪切与精确 `HSMI` 互斥（`A58`、`A59`）：** 只要存在非零零剪切 $\sigma^2 > 0$，Raychaudhuri 运动学即禁止稳态真空视界（`A58`: `shear_forbids_stationary_vacuum_horizon`），并使 `HSMI`–QNEC 平衡偏移 $-\sigma^2 A_0/(4G) < 0$（`A59`: `shear_breaks_flat_hsmi_qnec_cancellation`），彻底打破平直精确标度。
2. **不可行 2 — 引力 Gauss 律与类空微因果互斥（`A60`、`A61`）：** 对任意 $G \neq 0$，微分同胚规范不变性迫使内部可观测量携带引力边界缀饰尾，导致 $[H_{\mathrm{bdry}}, O_{\mathrm{dressed}}] \neq 0$（`A60`: `gauss_law_forbids_strict_spacelike_microcausality`），该对易子为零**当且仅当** $G = 0$（`A61`: `dressed_commutator_vanishes_iff_G_zero`）。
3. **不可行 3 — 几何量子不确定性与因果序反标量化（`A62`–`A64`）：** 面积–膨胀率正则非对易关系 $[\hat{A}, \hat{\theta}] \sim i\hbar G$ 禁止同时尖锐的经典 $(A,\theta)$ 轨迹（`A62`: `area_expansion_uncertainty_no_go`）；叠加因果序分支直接通过本仓库零公理核心定理 `Becoming.Kernel.Enriched.total_refutes_crossed_relations` 证伪一切全序标量面积排列（`A63`: `crossed_branch_geometries_refute_scalar_area_order`）；混合几何分支还会注入纯态 $\langle\hat{A}\rangle/(4G)$ 所丢失的 $\ln 2$ 香农分支熵（`A64`: `branch_mixture_shannon_entropy_excess`）。

**双边介观存活窗口与不越界锁（`A65`–`A67`）：** 综合 `CFP11`、`CFP12` 与 `CFP14`，光滑 3+1 维经典时空只能存活于 $\ell_P \ll \Delta x \ll L_{\mathrm{curv}}$ 这一双边介观窗口内：下穿 $\ell_P$（或 $\beta < \beta_c$），边界容量饱和或退回 KR 乱麻；上越 $L_{\mathrm{curv}}$，剪切与弯曲引力缀饰摧毁精确 `HSMI` 与类空微因果。每条 No-Go 定理均配齐经典恢复极限（$\sigma^2 \to 0, G \to 0, \hbar G \to 0$）、有效替代出路——近似 `HSMI` 误差包络 $\varepsilon(\sigma^2, R)$（`A65`: `approx_hsmi_shear_error_envelope`）与 `CLPW` 观察者关系缀饰（`A66`: `observer_dressed_clpw_escape_route`），并经 `ParamIndep` 严格证死“旧平直公理失效永不蕴涵替代非微扰量子引力定律不存在”（`A67`: `wall2_nogo_cannot_refute_nonperturbative_qg_law`）。

---

## 6. 确定性数值边界试界场（`用 ▷`，`41/41` 全部通过）

全部形式支柱均配齐纯标准库 Python 数值边界试界场（`-B -O -W error`、零裸 `assert`、`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）：

| 实验室套件 | 通过数 | 核验定量现象与显式反模型 |
|---|---|---|
| [`cfp10-gravity-emergence-lab`](../../experiments/cfp10-gravity-emergence-lab/test_gravity_emergence_lab.py) | `11/11`（`0.500s`） | 三量子比特 Jacobi SSA（Markov/Bell `0.0`、GHZ $\ln 2$、W 态 `0.6365`、24 个随机 Ginibre 态）与 `2×2` Umegaki DPI；Dinic 最小割 SSA 对比非最小割代理反例（`-1/3 < 0`）；RK4 Raychaudhuri 焦散（$\lambda_c \approx 0.925 < 2.0$）对比 $\eta_S < 0$ 斥力与 $\eta_S \to \infty$ 退耦；3D 高斯通量 + $d \in \{2,3,4\}$ Verlet 轨道稳定性（$d=4$ 失稳）；汤川力（$\lambda_Y = 5000$）在 $[1,10]$ 内与 $1/r^2$ 偏差 $< 2\times 10^{-6}$ 却在 $r=25000$ 跌至 $< 0.041$；2D/3D/4D 撒点逆三角、Weyl 共形-体积分裂、WEP 对比荷电分裂（`Δr = 1.097`）、$dS_2$ 潮汐偏离及 Myrheim–Meyer 维数回收（`1.000, 1.976, 3.043, 4.088`）。 |
| [`cfp11-continuum-emergence-lab`](../../experiments/cfp11-continuum-emergence-lab/test_continuum_emergence_lab.py) | `9/9`（`1.001s`） | $\beta / \beta_c$ 两侧 KR 对比流形相变交叉；离散 Sormani–Vega `nullDist` 收敛；合成 `TCD` 凸性对比圆锥亏损奇点（$1/\tau^2$ 发散）与 $H < 1$ 分形反例；$D=4$ 唯一窗口（$W(D)>0 \cap d=3$）。 |
| [`cfp11-typeiii-qnec-lab`](../../experiments/cfp11-typeiii-qnec-lab/test_typeiii_qnec_lab.py) | `8/8`（`0.174s`） | $L^2(\mathbb{R})$ `HSMI` 幺正标度与 KMS 带凸性；Powers $R_\lambda$ Araki 相对熵 QNEC 有限性对比切片冯诺依曼熵线性发散；`CLPW` `cShift` 不变性与弯曲剪切破坏验证。 |
| [`cfp12-nonlinear-nullcone-lab`](../../experiments/cfp12-nonlinear-nullcone-lab/test_cfp12_lab.py) | `8/8`（`0.055s`） | Palatini/Deser 三次余项收敛；Schwarzschild $r=3GM$ 光子球与 Kretschmann 标量；四极矩 pp-wave 精确里奇为零；有限 $G_N$ 零锥紫外截断对比 $G_N=0$ 发散；Mogni 三壁垒数值诊断。 |
| [`cfp14-wall2-nogo-lab`](../../experiments/cfp14-wall2-nogo-lab/test_wall2_nogo_lab.py) | `5/5`（`0.009s`） | 真空剪切解析焦散 $A(\lambda)=A_0\cos^2(\sigma\lambda/\sqrt{2})$ 于 $\lambda=\pi/(\sqrt{2}\sigma)$；Gauss 缀饰对易子范数 $\propto |G|$；Robertson 不确定性 $\sqrt{\mathrm{Var}(\hat{A})}\sqrt{\mathrm{Var}(\hat{\theta})} = \hbar G$ 与 $\ln 2$ 混合分支熵余项。 |

---

## 7. 诚实认知边界（`验 ⊭`、`独 ⊭` 与未证明开放前沿）

1. **模实边界（`验 ⊭`，`A24`、`A53`）：** 形式定理永不证明物理宇宙自动满足其前提，永不推导出经验常数 $(G, c, \hbar, \Lambda, d)$ 的数值，也永不能凭有限尺度窗口的拟合宣称宇宙全尺度遵守同一力律（`A24`: `finite_radial_window_cannot_certify_inverse_square`）。
2. **律义边界（`独 ⊭`，`A25`、`A45`、`A68`）：** 经 `ParamIndep` 与 `OperationalSpace.metaethical_firewall_universal` 机检锁定，引力物理规律永不蕴涵任何评价性应当（`Becoming.Unrestricted`），也不取代 [`THEWAY.md`](../../THEWAY.md) 中公开持守的「生生」立场。
3. **尚未证明的数学物理前沿（`Not proved`）与表征前提债务：** 完整 4D 非微扰相互作用构造量子场论的存在性、4D 量子引力路径积分测度、以及一般动态 4D 黑洞在强非线性 PDE 下的全局稳定性仍属于开放前沿；在已校验的强场模块（`NonlinearStrongFieldAndNullCone.lean`）内部，`A48`（`#L638-671`）存在明确表征债务——`R_mat` 采用预编码 `schwarzschildRicci*` 公式而非由 $g_{\mu\nu}$ 计算 Christoffel/黎曼张量，`gInv_mat` 将 `(3,3)` 设为 `1` 且仅验证 `(0,0)` 与 `(1,1)` 逆元——而 `A49`（`#L741`）则将 `HasDerivAt` 二阶导数核验接入预编码 Brinkmann 公式 `ppWaveRicciUU`（未由一般度规推导里奇分量）。连续洛伦兹分裂（`BusemannAndEllipticSplitting`，原 `CFP13B`）已并入 `LorentzianSpacetimeGravity`，而后续弱弯曲近似 `HSMI` / `MotherSystem` 扩展（`ApproxHSMIAndEffectiveQNEC`）独立置于本篇所锚定的 5 包核心窗口收据之外。

---

## 8. 机检定理总账本与本地复核命令

以下全部 **68** 条定理锚点（`A1`–`A68`）均已绑定至 `main` 上经 SHA-256 密封的 **5** 份 Lean `v4.30.0-rc2` 收据（零 `sorryAx`，共 `606` 条自撰定理 / `1,200` 条自撰声明）：

| 形式化包 | 收据路径（`experiments/integrated-correction/general-framework/generative-basis/lean/...`） | 收据 SHA-256（前 12 位） | 自撰定理 / 声明 |
|---|---|---|---|
| `DiscreteCausalSpacetime` (`PGS1A`+`PF3`) | `discrete-causal-spacetime/discrete-causal-spacetime-verification.json` | `0cfd45c085bc` | `296` / `661`（`[]` ax） |
| `CFP10B` (`#144`) | `gravity-attraction-bridge/gravity-attraction-bridge-verification.json` | `01d6df6ed610` | `49` / `74`（`Std 3`） |
| `LorentzianSpacetimeGravity` (`PGS1B`+`PF1`+`PF3`) | `lorentzian-spacetime-gravity/lorentzian-spacetime-gravity-verification.json` | `153fe6302706` | `170` / `309`（`Std 3`） |
| `CFP11C` (`#148`+`PF2`) | `typeiii-qnec/typeiii-qnec-verification.json` | `7b2460ec8fb2` | `64` / `108`（`Std 3`） |
| `CFP14` (`#152`) | `wall2-qg-nogo/wall2-qg-nogo-verification.json` | `60b86a9d1dc6` | `27` / `48`（`Std 3`） |

| ID | Package | Axiom Tier | Lean Theorem (`#L`) | Verified Claim |
|---|---|---|---|---|
| `A1` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`properTime_reverse_triangle`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L405) | 有限因果序传递性导出的洛伦兹逆三角不等式（0 公理） |
| `A2` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`order_alone_misses_conformal_volume`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L621) | 离散 Malament 共形–体积盲区：仅靠序关系诱发 `FiberSplit` |
| `A3` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`order_plus_volume_separates_conformal_fibers`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L644) | 补入 Alexandrov 区间体积严格分离共形纤维 |
| `A4` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`weak_equivalence_principle_from_carrier_blindness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L726) | 弱等效原理：载体盲性使不同物种自由落体测地线完全重合 |
| `A5` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`species_coupled_force_breaks_wep`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L855) | 物种耦合非引力外力分裂最优轨迹（WEP 锐度反例） |
| `A6` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`local_flatness_vs_global_tidal_deviation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L1007) | 单世界线局域平坦与双测地线潮汐曲率分离 |
| `A7` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`spacelike_cannot_influence`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L1089) | 类空不可比较事件无因果路径且局部更新严格交换 |
| `A8` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`dimension_split_1d_2d_3d`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L1366) | 1D/2D/3D 因果集 Myrheim–Meyer 序分数构造性分离 |
| `A9` | `CFP10B` | `Std 3` | [`tripartite_ssa_from_umegaki_dpi`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L140) | 由 `UmegakiDPI.umegakiRelEnt_dpi_kraus` 直接导出三方强次可加性 |
| `A10` | `CFP10B` | `Std 3` | [`mincut_submodular_ssa`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L391) | 离散全息最小割次模强次可加性 |
| `A11` | `CFP10B` | `Std 3` | [`qfc_and_raychaudhuri_entail_qnec`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L439) | 量子聚焦条件（QFC）+ Raychaudhuri 方程蕴涵 QNEC |
| `A12` | `CFP10B` | `Std 3` | [`dpi_qnec_forces_null_focusing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L471) | 正视界容量与 QNEC 迫使零锥吸引聚焦（$R_{kk} \ge 0$） |
| `A13` | `CFP10B` | `Std 3` | [`negative_entropy_density_flips_to_repulsion`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L493) | 锐利反模型：负熵密度 $\eta_S < 0$ 使聚焦翻转为斥力 |
| `A14` | `CFP10B` | `Std 3` | [`infinite_entropy_capacity_decouples_gravity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L514) | 无穷边界信息容量（$\eta_S \to \infty$）令 $G \to 0$、引力消失 |
| `A15` | `CFP10B` | `Std 3` | [`quantum_casimir_negative_energy_allowed_by_qnec`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L538) | QNEC 仍容许量子卡西米尔负能量 $T_{kk} < 0$ |
| `A16` | `CFP10B` | `Std 3` | [`sqrt_area_second_deriv_raychaudhuri`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/RaychaudhuriToEinstein.lean#L51) | 基于 `HasDerivAt` 的 $(\sqrt{A})''$ 精确 Raychaudhuri 微分恒等式 |
| `A17` | `CFP10B` | `Std 3` | [`raychaudhuri_caustic_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/RaychaudhuriToEinstein.lean#L152) | $\sqrt{A}$ 严格凹性与有限仿射焦散上界 $\lambda < 2/|\theta_0|$ |
| `A18` | `CFP10B` | `Std 3` | [`qnec_focusing_fixes_einstein_attraction_sign`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/RaychaudhuriToEinstein.lean#L293) | Jacobson + Bianchi + QNEC 固定正 $G$ 与吸引号爱因斯坦方程 |
| `A19` | `CFP10B` | `Std 3` | [`einstein_dust_implies_ricci00_eq_4piG_rho`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/WeakFieldPoissonNewton.lean#L70) | 静态尘埃爱因斯坦方程导出 $R_{00} = 4\pi G\rho$ |
| `A20` | `CFP10B` | `Std 3` | [`newton_potential_harmonic_3d`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/WeakFieldPoissonNewton.lean#L290) | 3D 点质量牛顿势满足径向调和方程 |
| `A21` | `CFP10B` | `Std 3` | [`newton_gauss_flux_radius_invariant`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/WeakFieldPoissonNewton.lean#L299) | 3D 高斯引力通量 $4\pi r^2(-\Phi'(r)) = -4\pi G M$ 半径不变 |
| `A22` | `CFP10B` | `Std 3` | [`newton_radial_attraction_inverse_square`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/WeakFieldPoissonNewton.lean#L308) | 3D 牛顿径向加速度为严格向心 $1/r^2$ 吸引 |
| `A23` | `CFP10B` | `Std 3` | [`harmonic_potential_d_dim_force_law`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/WeakFieldPoissonNewton.lean#L330) | $d$ 维调和力按 $1/r^{d-1}$ 标度，将平方反比锁定于 $d=3$ |
| `A24` | `CFP10B` | `Std 3` | [`finite_radial_window_cannot_certify_inverse_square`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean#L237) | 模实边界：有限径向窗口永不能认证永恒 $1/r^2$ |
| `A25` | `CFP10B` | `Std 3` | [`gravity_attraction_evaluative_non_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean#L268) | 律义边界：引力规律永不蕴涵 `Becoming.Unrestricted` |
| `A26` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`kr_excluded_from_area_law_viability_kernel`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/ContinuumPreGeometry.lean#L883) | KR 三层偏序被排除出面积律可维续核（0 公理） |
| `A27` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`kr_vs_manifold_action_gap`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/ContinuumPreGeometry.lean#L840) | KR 二次链接增长 $4m^2$ 超出流形面积律作用量预算 |
| `A28` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`nullDist_causal_eq_time_diff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/ContinuumPreGeometry.lean#L1468) | 离散 Sormani–Vega 零距在因果对上等于时间函数差 |
| `A29` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`nullDist_triangle`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/ContinuumPreGeometry.lean#L1445) | 离散 Sormani–Vega 零距三角不等式（0 公理） |
| `A30` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`coarse_graining_kr_height_obstruction`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/ContinuumPreGeometry.lean#L1663) | 因果重整化下的 KR 链高 $\le 3$ 障碍 |
| `A31` | `LorentzianSpacetimeGravity` | `Std 3` | [`kr_dominates_below_critical_beta`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean#L255) | 低于临界 $\beta_c$ 时 KR 病理主导配分和 |
| `A32` | `LorentzianSpacetimeGravity` | `Std 3` | [`kr_exponential_suppression_above_critical_beta`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean#L207) | 高于 $\beta_c$ 的 Loomis–Carlip KR 指数压制 |
| `A33` | `LorentzianSpacetimeGravity` | `Std 3` | [`discrete_sprinkling_converges_to_lorentzian_limit`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/LorentzianLengthAndRadar.lean#L692) | 离散因果撒点收敛至洛伦兹度量极限 |
| `A34` | `LorentzianSpacetimeGravity` | `Std 3` | [`tcd_entropic_convexity_iff_raychaudhuri_concavity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean#L356) | 合成 `TCD(K,N)` 熵凸性等价于 Raychaudhuri $\sqrt{A}$ 凹性 |
| `A35` | `LorentzianSpacetimeGravity` | `Std 3` | [`tcd_positive_implies_timelike_bonnet_myers_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean#L514) | 正合成 `TCD(K,N)` 强制给出类时 Bonnet–Myers 直径上界 |
| `A36` | `LorentzianSpacetimeGravity` | `Std 3` | [`spacetime_4d_unique_viable_gravity_dimension`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean#L963) | 外尔传播与束缚轨道稳定性共同锁定条件 $D=3+1$ 唯一性 |
| `A37` | `LorentzianSpacetimeGravity` | `Std 3` | [`stable_bound_orbit_iff_spatial_dim_three`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean#L913) | 稳定圆轨道存在当且仅当空间维数 $d=3$ |
| `A38` | `LorentzianSpacetimeGravity` | `Std 2` | [`weylComponents_pos_iff_ge_four`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean#L775) | 传播外尔曲率自由度存在当且仅当 $D \ge 4$ |
| `A39` | `LorentzianSpacetimeGravity` | `Std 3` | [`dimension_selection_conditional_not_absolute`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean#L1008) | $D=3+1$ 维数选择属条件性（`ParamIndep`）而非绝对必然 |
| `A40` | `CFP11C` | `Std 3` | [`typeIII_qnec_from_hsmi_and_anec`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L133) | 由半边模包含（`HSMI`）与 ANEC 导出 Type III QNEC |
| `A41` | `CFP11C` | `Std 3` | [`araki_qnec_finite_while_vn_diverges`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L186) | 朴素切片冯诺依曼熵发散而 Araki 相对熵 QNEC 保持有限 |
| `A42` | `CFP11C` | `Std 3` | [`clpw_crossed_product_qnec_to_qfc`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L258) | `CLPW` 观察者交叉积将 Type III QNEC 提升至 Type II 广义熵 QFC |
| `A43` | `CFP11C` | `Std 3` | [`araki_qnec_focusing_sign_matches_raychaudhuri`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L313) | Araki QNEC 聚焦符号与 Raychaudhuri 吸引号一致 |
| `A44` | `CFP11C` | `Std 3` | [`curved_shear_breaks_exact_hsmi`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L405) | 非零零剪切打破平直视界精确 `HSMI` |
| `A45` | `CFP11C` | `Std 3` | [`typeIII_qnec_evaluative_non_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L239) | Type III QNEC 动力学的律义边界 |
| `A46` | `LorentzianSpacetimeGravity` | `Std 3` | [`deser_palatini_bootstrap_eq_nonlinear_einstein`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/NonlinearStrongFieldAndNullCone.lean#L232) | 一阶 Palatini/Deser 自举导出非线性爱因斯坦方程 |
| `A47` | `LorentzianSpacetimeGravity` | `Std 3` | [`nonlinear_weak_field_closes_cfp10b_poisson`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/NonlinearStrongFieldAndNullCone.lean#L537) | 非线性自举弱场极限无缝闭回 `CFP10B` 泊松方程 |
| `A48` | `LorentzianSpacetimeGravity` | `Std 3` | [`schwarzschild_vacuum_einstein_exact`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/NonlinearStrongFieldAndNullCone.lean#L638) | 精确 Schwarzschild 外部真空解（表征债务：`R_mat` 使用预编码 `schwarzschildRicci*` 公式，非由 $g_{\mu\nu}$ 求 Christoffel/黎曼张量；`gInv_mat` `(3,3)=1` 且仅验 `(0,0)` 与 `(1,1)` 逆元） |
| `A49` | `LorentzianSpacetimeGravity` | `Std 3` | [`pp_wave_quadrupole_exact_vacuum`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/NonlinearStrongFieldAndNullCone.lean#L741) | 精确非线性四极矩 pp-wave 真空辐射解（表征债务：`HasDerivAt` 核验二阶导数后代入预编码 Brinkmann `ppWaveRicciUU`） |
| `A50` | `LorentzianSpacetimeGravity` | `Std 3` | [`finite_GN_null_focusing_damps_uv`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/NonlinearStrongFieldAndNullCone.lean#L864) | 有限 $G_N > 0$ 零锥聚焦提供 $G_N=0$ 缺失的紫外阻尼 |
| `A51` | `LorentzianSpacetimeGravity` | `Std 3` | [`mogni_wall1_refinement_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/NonlinearStrongFieldAndNullCone.lean#L920) | Mogni 壁垒 1：观察者时钟细化 `FiberSplit` |
| `A52` | `LorentzianSpacetimeGravity` | `Std 3` | [`mogni_wall2_shear_commutator_breaks_focusing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/NonlinearStrongFieldAndNullCone.lean#L949) | Mogni 壁垒 2：剪切与对易子破坏朴素标量聚焦 |
| `A53` | `LorentzianSpacetimeGravity` | `Std 2` | [`mogni_wall3_finite_rank_prefix_wall`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/NonlinearStrongFieldAndNullCone.lean#L1016) | Mogni 壁垒 3：有限秩前缀壁垒（不可认证永恒连续 QG） |
| `A54` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`causalPoset_busemann_steep_from_properTime`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/BusemannSplittingAndRadar.lean#L1550) | 由因果 `properTime` 构造陡峭离散 Busemann 函数（0 公理） |
| `A55` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`minkowskiGrid2D_splits_isometrically`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/BusemannSplittingAndRadar.lean#L1203) | 2D 离散闵氏网格经纯因果雷达度规实现等距分裂 |
| `A56` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`flat_vs_curved_busemann_gaps`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/BusemannSplittingAndRadar.lean#L1339) | 平坦与弯曲光锥的 Busemann co-ray 间隙分离 |
| `A57` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`parallel_lines_persist_in_viability_kernel`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/BusemannSplittingAndRadar.lean#L1404) | 平行类时测地线驻留于 `Becoming.Viability.Kernel`（`Gfp`） |
| `A58` | `CFP14` | `Std 3` | [`shear_forbids_stationary_vacuum_horizon`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/ShearHSMINoGo.lean#L51) | Wall 2 支柱 1：非零剪切 $\sigma^2 > 0$ 禁止稳态真空视界 |
| `A59` | `CFP14` | `Std 3` | [`shear_breaks_flat_hsmi_qnec_cancellation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/ShearHSMINoGo.lean#L110) | Wall 2 支柱 1：剪切破坏平直视界 `HSMI`–QNEC 抵消 |
| `A60` | `CFP14` | `Std 3` | [`gauss_law_forbids_strict_spacelike_microcausality`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/GravitationalDressingMicrocausalityNoGo.lean#L48) | Wall 2 支柱 2：引力 Gauss 缀饰禁止严格类空微因果 |
| `A61` | `CFP14` | `Std 3` | [`dressed_commutator_vanishes_iff_G_zero`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/GravitationalDressingMicrocausalityNoGo.lean#L150) | 缀饰边界–内部对易子为零当且仅当 $G = 0$ |
| `A62` | `CFP14` | `Std 3` | [`area_expansion_uncertainty_no_go`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/AreaExpansionUncertaintyNoGo.lean#L45) | Wall 2 支柱 3：$[\hat{A}, \hat{\theta}] \sim i\hbar G$ 禁止尖锐经典轨道 |
| `A63` | `CFP14` | `[]` (`0` ax) | [`crossed_branch_geometries_refute_scalar_area_order`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/AreaExpansionUncertaintyNoGo.lean#L219) | Wall 2 支柱 3：叠加因果序以零公理定理否决标量面积全序（`P3`） |
| `A64` | `CFP14` | `Std 3` | [`branch_mixture_shannon_entropy_excess`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/AreaExpansionUncertaintyNoGo.lean#L243) | 混合几何分支注入 $\langle\hat{A}\rangle/(4G)$ 缺失的 $\ln 2$ 香农分支熵 |
| `A65` | `CFP14` | `Std 3` | [`approx_hsmi_shear_error_envelope`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/ShearHSMINoGo.lean#L199) | 替代出路：近似 `HSMI` 误差包络 $\varepsilon(\sigma^2, R)$ |
| `A66` | `CFP14` | `Std 3` | [`observer_dressed_clpw_escape_route`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/GravitationalDressingMicrocausalityNoGo.lean#L188) | 替代出路：`CLPW` 观察者交叉积关系缀饰 |
| `A67` | `CFP14` | `Std 3` | [`wall2_nogo_cannot_refute_nonperturbative_qg_law`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo.lean#L172) | 不越界锁（`ParamIndep`）：平直 No-Go 永不否定替代非微扰 QG |
| `A68` | `CFP14` | `Std 3` | [`wall2_nogo_evaluative_non_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo.lean#L230) | Wall 2 No-Go 定理的律义边界 |

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error papers/emergent-spacetime-and-gravity-window/verify_citations.py --strict-lines
for lab in cfp10-gravity-emergence-lab cfp11-continuum-emergence-lab cfp11-typeiii-qnec-lab cfp12-nonlinear-nullcone-lab cfp14-wall2-nogo-lab; do
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/$lab
done
```

## 参考文献

1. T. Jacobson, *Thermodynamics of Spacetime: The Einstein Equation of State*, Phys. Rev. Lett. **75** (1995), 1260–1263.
2. R. Bousso, Z. Fisher, S. Leichenauer, and A. C. Wall, *Quantum Focusing Conjecture*, Phys. Rev. D **93** (2016), 064044.
3. R. Bousso, Z. Fisher, J. Koeller, S. Leichenauer, and A. C. Wall, *Proof of the Quantum Null Energy Condition*, Phys. Rev. D **93** (2016), 024017.
4. H.-J. Borchers, Commun. Math. Phys. **143** (1992), 315–332; H.-W. Wiesbrock, Commun. Math. Phys. **157** (1993), 83–92.
5. F. Ceyhan and T. Faulkner, *Recovering the QNEC from the ANEC*, Commun. Math. Phys. **377** (2020), 999–1045.
6. D. B. Malament, *The Class of Continuous Timelike Curves Determines the Topology of Spacetime*, J. Math. Phys. **18** (1977), 1399–1404.
7. L. Bombelli, J. Lee, D. Meyer, and R. D. Sorkin, *Space-Time as a Causal Set*, Phys. Rev. Lett. **59** (1987), 521–524.
8. G. Brightwell et al., Phys. Rev. D **67** (2003); S. Loomis and S. Carlip, Class. Quant. Grav. **35** (2018), 024002.
9. C. Sormani and C. Vega, *Null Distance on a Spacetime*, Class. Quant. Grav. **33** (2016), 085001.
10. S. Deser, *Self-Interaction and Gauge Invariance*, Gen. Relativ. Gravit. **1** (1970), 9–18.
11. V. Chandrasekaran, R. Longo, G. Penington, and E. Witten, *An Algebra of Observables for de Sitter Space*, JHEP **02** (2023), 082.
12. 仓库关联论文：*Inevitable Laws and Unavoidable Information Loss*（[Paper 12](../inevitable-laws-and-information-loss/paper-en.md)）；跨领域与信息流语言姊妹篇 [Paper B](../finite-capacity-information-flow-and-relational-language/paper-zh.md)。
13. G. J. Galloway, *The Lorentzian Splitting Theorem Without the Completeness Assumption*, J. Differential Geom. **29** (1989), 373–387.
14. W. Donnelly and S. B. Giddings, *Diffeomorphism-Invariant Observables and Their Nonlocal Algebra*, Phys. Rev. D **93** (2016), 024030.
