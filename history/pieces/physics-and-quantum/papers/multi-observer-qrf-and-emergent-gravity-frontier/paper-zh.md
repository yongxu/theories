# 多观察者量子参考系粘合、去前提化涌现引力与诚实微观物理试界曲线（`PF1`–`PF2`）

**前沿综合论文（`PF1`–`PF2`）** · [English Version](paper-en.md) · [论文导览](README.md) · [姊妹论文 A（`PP8`，核心时空窗口）](../emergent-spacetime-and-gravity-window/paper-zh.md) · [引证清单](citations.json) · [论文总目](../README.md)

> **仓库状态（Track C — 仓库内部技术文档）：** 本文按 `AGENTS.md` 规则 7 仅作为本地仓库内部技术文档留存与核验，未推送、未投稿、未公开发表。

**认知层级纪律：** 本文每项论断均严格标明其认知地位：
- **`[理 ⊢]` 形式理论：** 于 `Lean v4.30.0-rc2` 机检通过（`0` `sorryAx`，`-DwarningAsError=true`），严格区分为 **`0` 公理构造性 `Init`-only 层**（`[]`）与 **Mathlib 解析层（`Std 3`：`Classical.choice`、`Quot.sound`、`propext`）**。
- **`[用 ▷]` 实证/数值接触：** 预注册、确定性、纯标准库 Python 边界试界场（`-B -O -W error`，零裸 `assert`，`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）。**`PGA1`–`PGA3` 全部预注册败绩（DEFEATED）均逐条原样保留**，不作任何事后修饰。
- **`[验 ⊭]` 模实边界与 `[独 ⊭]` 律义边界：** 由 `ParamIndep` 与 `FinitePrefixFirewall` 机检锁定的非蕴涵防火墙，将形式定理与有限观测日志与物理经验标定（`G, c, ℏ, Λ, d`）及规范立场（[`THEWAY.md`](../../THEWAY.md)）严格分隔。

---

## 摘要

姊妹论文 A（[`PP8`](../emergent-spacetime-and-gravity-window/paper-zh.md)）已通过 Lean 4 机检将 3+1 维经典引力定位于双边介观信息窗口之内：下界由离散普朗克容量（`DiscreteCausalSpacetime`）封锁，上界由 Wall 2 三重不可行壁垒（`Wall2QuantumGravityNoGo`）界定。然而，随后开展的前提剥离审计（`PGA1`）暴露出两项关键科学债务：（1）若干核心解析桥梁仍带有前提装载假设（`C01`–`C04`、`B05`），尚未从第一性原理变分或幺正流推演中直接导出；（2）越过 Wall 2 的单观察者 Chandrasekaran–Longo–Penington–Witten（`CLPW`）交叉积出路尚未在**多观察者**共享重叠区域的条件下接受检验。

横跨**物理前沿第一波与第二波（`PF1`–`PF2`）**，我们同时补齐这两大缺口，并将整套涌现叙事置于诚实的预注册微观压测之下（`PGA1` → `PGA2` → `PGA3`）。在形式理论一侧（`理 ⊢`），我们建立 **`MultiObserverQRFGluing`**，将 `0` 公理 `Init`-only 的 Čech 1-上循环 / `Becoming.LinearGluing` / `Enriched` 反标量核心，与具体 `L2Real` 引力 Gauss 缀饰完整和乐（`gluingDefect >= |G * Phi_ABC|`）、折叠进 `MotherSystem` 的近似 $\varepsilon_{\mathrm{QRF}}$ 关系走廊，以及非阿贝尔 $SU(2)$ 和乐与阿贝尔化 `FiberSplit`（`PF2` 波次）统一起来；同时，我们利用 Mathlib `HasDerivAt` 与 Duhamel / 分部积分第一性原理推演**剥离了三项核心形式前提**：**`C04` 剥离**（`ApproxHSMIAndEffectiveQNEC` 中的 `PerturbativeBogoliubovDerivation` 与 `CFP16` → `CFP15` Rule-4 折叠）、**`B05` 剥离**（`LorentzianSpacetimeGravity` 中的 `PalatiniVariation`）、以及 **`C03` 剥离**（`TypeIIIQNEC` 中的 Raychaudhuri–CLPW 反作用，`PF2` 波次）——同时坦诚标注 `C01` 与 `C02` 仍属开放数学前沿。在实证接触一侧（`用 ▷`），`PGA1` → `PGA2` → `PGA3` 微观物理曲线完整记录了无约束与 2D 序因果集 MCMC、自由费米子互信息度规及空间零面 QNEC 中的真实成功与**连环预注册败绩**，精确划定朴素微观启发式失效之处与介观结构真正涌现之所在。

**关键词：** 量子参考系（QRF）、Čech 和乐障碍、非阿贝尔 $SU(2)$ Gauss 缀饰、Palatini 变分、Bogoliubov `ApproxHSMI`、Raychaudhuri–CLPW 反作用、因果集 MCMC、自由费米子 QNEC、Lean 4 形式验证。

---

## 1. 引言：从单观察者窗口到多观察者粘合与前提剥离

姊妹论文 A（`PP8`）在形式证明与微观物理之间留下了三个核心结构性问题：

1. **多观察者与非阿贝尔 QRF 粘合（`MultiObserverQRFGluing`）：** `Wall2QuantumGravityNoGo` 证明对*单个*观察者而言，`CLPW` 交叉积时钟缀饰可绕开朴素平直时空微因果断裂（`observer_dressed_clpw_escape_route`）。但当*三个*观察者 $(A, B, C)$ 各自对内部可观测量做局域缀饰并试图绕闭合回路粘合参考系时，会发生什么？当边上的 Gauss 律生成元彼此不对易时，净标量通量归零 $\phi_{AB} + \phi_{BC} + \phi_{CA} = 0$ 是否还能保证可粘合性？
2. **剥离 Tier B/C 解析债务（`C04`、`B05`、`C03`）：** `PGA1` 自动前提审计（[`premise_audit_ledger.json`](../../experiments/pga1-gravity-premise-audit-and-micro-labs/premise_audit_ledger.json)）标出了 `17` 条 Tier A 推导、`5` 条 Tier B 桥梁与 `4` 条 Tier C 前提装载模型（`C01`–`C04`）。我们能否不再把它们当作抽象假设输入，而是从具体幺正 Bogoliubov 流直接推出 `ApproxHSMI` 与 $-\varepsilon_{\mathrm{IR}}$ 半凸性（`C04`），从 4D Palatini `HasDerivAt` 变分推出 `hVar` 与度规相容性（`B05`），并从零锥 Raychaudhuri 运动学推出 CLPW 面积反作用（`C03`）？
3. **诚实的微观物理曲线（`PGA1` → `PGA2` → `PGA3`）：** 当我们在零几何有限量子链与无约束因果集系综中以冻结预注册检验这些形式命题时，朴素猜想接连折戟（`PGA1`：`4/8` 败绩；`PGA2` 路线 2A：`3/6` 败绩；`PGA2` 路线 2B：`4/4` 败绩；`PGA2` 路线 3B：`2/6` 败绩）。原样追踪而非遮掩这些败绩，才揭示了有限尺寸重现、二分 Kleitman–Rothschild（`K_{N/2,N/2}`）塌缩、互信息截断捷径与空间零面 vs. 固定淬火 QNEC 的真实物理。

### 1.1 前提剥离审计总表（`PGA1` → `PF1` → `PF2`）

| 审计编号 | 目标定理 / 形式包 | `PGA1` 基线地位 | `PF1`–`PF2` 剥离进展与当前地位 |
|---|---|---|---|
| `C04` | `approx_hsmi_shear_error_envelope`（`Wall2` / `CFP15`） | **Tier C**（直接假设标量包络 `hEnv`） | **已剥离（`PF1`，`ApproxHSMIAndEffectiveQNEC`）：** 于 `L2Real` 上经 `HasDerivAt`/MVT + Duhamel 与两次 `HasDerivAt.inner` 直接推出 `ApproxHSMI` 算子缺陷 `4*\|delta\|*M` 与 `-eps_curv <= S_rel''` 半凸性（`F16`–`F20`），并完成 `CFP16` → `CFP15` Rule-4 折叠（`F22`）。 |
| `B05` | `deser_palatini_bootstrap_eq_nonlinear_einstein`（`LorentzianSpacetimeGravity`） | **Tier B**（直接假设爱因斯坦平衡 `hVar`） | **已剥离（`PF1`，`PalatiniVariation.lean`）：** 经 4D Jacobi 行列式、`√(-det g)` 与无挠联络坐标分部积分 `HasDerivAt` 直接导出 `hVar` 与 `palatiniMetricityResidual = 0`（`christoffel4`）（`F26`–`F30`）。 |
| `C03` | `clpw_crossed_product_qnec_to_qfc`（`TypeIIIQNEC`） | **Tier C**（直接假设 `(area/(4G))'' = -2π T_kk`） | **已剥离（`PF2`，`RaychaudhuriCLPWBackreaction.lean`）：** 由零锥 Raychaudhuri `HasDerivAt` 与半经典零爱因斯坦平衡直接导出 `(area/(4G))'' = (area/(4G))*(θ^2/2 - σSq) - 2π area T_kk`（`F44`）、稳态 `θ = 0` 下 `cShift` 不变 QFC 与桥接消解（`F45`、`F46`），以及 `(1+x)^2` 膨胀反例（`F47`、`F48`）。 |
| `C01` | `tcd_plus_tangent_cone_uniqueness_gives_local_chart`（`LorentzianSpacetimeGravity`） | **Tier C**（`tangentConeUnique` 直接假设坐标卡） | **诚实开放：** 无条件洛伦兹 Cheeger–Colding 局部坐标卡构造仍属未证明数学前沿（`Not proved`）。 |
| `C02` | `unified_spacetime_gravity_chain`（`LorentzianSpacetimeGravity`） | **Tier C**（分阶段打包界面假设） | **诚实开放：** 从无假设因果集路径积分动力学无条件推出 4D 连续流形仍属开放前沿（`Wall 2` / `Not proved`）。 |

---

## 2. 多观察者 QRF 粘合与非阿贝尔 $SU(2)$ 和乐（`MultiObserverQRFGluing` · `理 ⊢`）

### 2.1 零公理关系 Čech 核心（`RelationalGluingCore`，`0` 公理）

将单观察者 `CLPW` 出路推广到三观察者 $(A, B, C)$ 始于 `0` 公理 `Init`-only 层（`RelationalGluingCore.lean`，在经 `SW2` 折叠后的 `MultiObserverQRFGluing` 全部 `20` 条 `0` 公理定理与 `168` 条总定理中占 `11` 条旗舰定理）：

- **Čech 1-上循环等价性（`F1`、`F2`）：** 在任意群值 QRF 覆盖 `QRFPatchCover` 上，全局观察者标架截面存在**当且仅当**全部闭合三角形 Čech 1-上循环归零（`F1`: `qrf_gluing_iff_triangle_cocycle`，`F2`: `qrf_cech_cocycle_gluing_iff`）。
- **受挫与 `Becoming.LinearGluing` 障碍（`F3`、`F4`）：** 只要闭合回路和乐非零，`Becoming.LinearGluing` 即排除一切全局线性标架赋值（`F3`: `qrf_triangle_nonzero_holonomy_contradicts_linear_gluing`），并把可同时满足的成对重叠边锐利地锁死在**至多 3 条中的 2 条**（`F4`: `qrf_triangle_nonzero_holonomy_met_le_two`）。
- **P3 因果序反标量化、单观察者 `FiberSplit` 与 `验 ⊭`（`F5`–`F7`）：** 叠加因果序分支（`A < B < C` 对比 `B < A < C`）通过 `Becoming.Kernel.Enriched` 证伪一切全序标量面积/标架预序（`F5`: `superposed_causal_branches_anti_scalarity`）；单观察者重叠记录诱发对全局三角形和乐失明的 `FiberSplit`（`F6`: `single_observer_blind_to_holonomy`）；`FinitePrefixFirewall` 锁定有限和乐前缀日志永不核发永恒全局粘合证书（`F7`: `finite_holonomy_log_cannot_certify_global_gluing`）。

### 2.2 具体 `L2Real` 引力缀饰与 $\varepsilon_{\mathrm{QRF}}$ 走廊（`CLPWMultiObserverBridge`）

在 `L2Real`（`Std 3`）上，`CLPWMultiObserverBridge.lean` 构造了带缀饰的多观察者参考系变换（`MultiObserverQRFGluing`，收据 `5bac8fa155ed`）：

- **平直恢复与微扰和乐下界（`F8`–`F10`）：** 当 $G = 0$ 或三角形通量 $\Phi_{ABC} = 0$ 时，缀饰三角形回路精确退回恒等算子（`F8`: `flat_holonomy_recovers_exact_clpw_gluing`）。一旦 $G \neq 0$ 通过引力 Gauss 律缀饰耦合内部可观测量，仿射助推与空间平移生成元的非对易性（`F10`: `affineBoost_trans_commutator_ne_zero`）迫使粘合缺陷严格满足下界 $|G \cdot \Phi_{ABC}|$（`F9`: `curved_gravitational_dressing_gluing_nogo`）。
- **近似 $\varepsilon_{\mathrm{QRF}}$ 走廊与认知边界锁（`F11`–`F14`）：** 将精确相等放松为有限时钟容差走廊 $D_{\mathrm{hol}} + \delta_{\mathrm{clock}}(d) \le \varepsilon_{\mathrm{QRF}}$ 后，关系粘合得以恢复并直接折叠入 `CFP9AnalyticFrontiers.MotherSystem`（`F11`: `qrf_mother_system_corridor_and_fiber_split`），在根包统一（`F12`: `multiObserverQRFGluingLaw_holds`）并配齐 Strong Wall 2（`F13`: `multi_observer_qrf_cannot_entail_nonperturbative_strong_qg`）与律义 `ParamIndep` 锁（`F14`: `multi_observer_qrf_evaluative_non_entails`）。

### 2.3 非阿贝尔 $SU(2)$ 和乐与阿贝尔化 `FiberSplit`（`PF2` 深化）

`MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean` 把路线 3A 从阿贝尔平移覆盖深化到非阿贝尔规范协变和乐与具体 $SU(2)$ / Pauli Gauss 律引力缀饰（`94/94` `HeadlineContracts`、`27/27` 反篡改通过）：

- **`0` 公理非阿贝尔上循环与阿贝尔化 `FiberSplit`（`F32`–`F35`）：** 在任意 `NonAbelianQRFGroup` 上，局域观察者规范变换对闭环和乐作协变共轭（`F32`: `nonabelian_qrf_gauge_covariance`），全局粘合依然等价于非阿贝尔 Čech 1-上循环归零（`F33`: `nonabelian_qrf_cech_cocycle_gluing_iff`）。任何映入阿贝尔 `QRFGroup` 的同态必然消去对易子，诱发 `FiberSplit`（`F34`: `nonabelian_commutator_abelianization_fiber_split`）并在 6 元二面体群 `D₃` 上具体化（`F35`: `d3_abelianization_blind_to_commutator_holonomy`），证伪一切仅凭标量通量闭合的粘合证书。
- **精确 $SU(2)$ 指数公式与强耦合上限（`F36`–`F38`）：** 经 `HasDerivAt` 对 $t \mapsto \exp(-i t Q)(\cos t\,I + i\sin t\,Q)$ 求导证得 `su2_exp_formula`（`F36`）与酉性 `su2Exp_isUnitary`；参考系规范协变严格保持 $\|U_{\mathrm{loop}} - I\|_{\mathrm{op}}$ 不变（`F38`: `su2_dressed_loop_gauge_covariance`），而酉性强制给出天花板 $\|U - I\|_{\mathrm{op}} \le 2$，在 $|G\Phi| > 20/9$ 时必然压低比值 $\|U - I\|_{\mathrm{op}} / |G\Phi| < 0.90$（`F37`: `su2_unitary_saturation_ceiling`，正式解释 `P_QRF_2`）。
- **二次 $O(G^2)$ BCH 曲率、`P_QRF_6` 障碍与 `MotherSystem` 折叠（`F39`–`F43`）：** 即使标量通量和归零（$\sum \phi_e = 0$）且 $G=0$ 处一阶导数为零，两次对 `tr(σ_z (U_comm - I))` 使用 `HasDerivAt` 仍给出不可约 $(8/\pi^2) G^2 |\phi_1\phi_2|$ BCH 曲率下界（`F39`: `su2_bch_quadratic_curvature_hasDerivAt`）。在三边 $(\sigma_x, \sigma_y, \sigma_z)$ Pauli 回路上，`HasDerivAt` 导出二阶 BCH 曲率 $2i(\phi_2\phi_3\sigma_x - \phi_1\phi_3\sigma_y + \phi_1\phi_2\sigma_z)$ 并保证主窗口内和乐非平凡（`F40`: `pauli_triangle_zero_flux_nonabelian_obstruction`，并在 `(4/5, 3/5, -7/5)` 给出具体证伪见证 `F41`: `pqrf6_concrete_balanced_flux_defeat`，正式解释 `P_QRF_6`），进一步折叠进带零通量 `FiberSplit` 的 `nonAbelianQRFMotherSystem`（`F42`: `nonabelian_qrf_mother_system_fiber_split`）与 Strong Wall 2 `ParamIndep` 锁（`F43`: `nonabelian_qrf_cannot_entail_nonperturbative_strong_qg`）。

---

## 3. 跨越 `C04`、`B05` 与 `C03` 的前提剥离突破（`理 ⊢`）

### 3.1 `C04` 剥离与 `CFP16` → `CFP15` 折叠：幺正 Bogoliubov 推导（`ApproxHSMIAndEffectiveQNEC`）

在 `ApproxHSMIAndEffectiveQNEC`（收据 `2d216597b784`，`80` 定理 / `126` 声明，`58/58` `HeadlineContracts`）中，`PerturbativeBogoliubovDerivation.lean` 直接从具体幺正流微积分剥离了 Tier C 债务 `C04`：

- **由 Duhamel / 中值定理导出算子范数 `ApproxHSMI`（`F15`–`F17`）：** 在 $\varepsilon_{\mathrm{IR}} = 0$ 时精确还原 `HSMI`（`F15`: `approxHSMI_zero_defect_eq_exact`）。对有界对角生成元 `diagRealOp`（$|\varphi(x)| \le M$）驱动的 $L^2(\mathbb{R})$ 幺正 Bogoliubov 相位微扰 `bogPhaseOp`，`HasDerivAt` 与 Duhamel 界直接推出 $\|U(t) V(\lambda) U(-t) - V(e^{-2\pi t}\lambda)\| \le (4|\delta|M)(1 + |\lambda|e^{-2\pi t})$（`F16`: `duhamel_approx_hsmi_defect_bound`，`F17`: `bogoliubov_derives_l2_approx_hsmi`）。
- **二阶导数 $-\varepsilon_{\mathrm{IR}}$ 下界与半凸性（`F18`、`F19`）：** 对 $\lambda \mapsto \langle\psi_{\mathrm{bog}}(\lambda) | K_{\mathrm{obs}} | \psi_{\mathrm{bog}}(\lambda)\rangle$ 连续两次应用 `HasDerivAt.inner`，推出 $S_{\mathrm{rel}}''(\lambda) \ge -\varepsilon_{\mathrm{curv}}$（其中 $\varepsilon_{\mathrm{curv}} = 4(|\delta|M)^2\|K_{\mathrm{obs}}\|\|\psi\|^2$）及 $S_{\mathrm{rel}}(\lambda) + \frac{1}{2}\varepsilon_{\mathrm{curv}}\lambda^2$ 的全局凸性（`F18`: `bogoliubov_derives_approx_qnec_lower_bound`，`F19`: `l2_bogoliubov_derives_hsmi_and_qnec_bound`）。
- **Rule-4 `CFP16` → `CFP15` 统一（`F20`–`F25`）：** `PerturbativeCurvedQFC.lean` 将 `PerturbativeNullCut` 直接锚定在 Bogoliubov 流之上（`F20`: `bogoliubov_flow_instantiates_perturbative_null_cut`）；`FiniteCapacityCoarseGrainedQNEC.lean` 与折叠进来的 `FiniteCapacityCoarseGraining.lean` 控制普朗克尺度之上的离散中心二阶差分 QNEC 紫外误差（`F21`: `finite_capacity_coarse_qnec_uv_bound`，`F22`: `discrete_second_diff_qnec_error_bound`），并在 `MotherSystem` 中于 U 形介观最优尺度 $\Delta x_*$ 处闭合（`F23`: `two_sided_effective_window_optimal_scale`，`F24`: `effectiveWindowMotherSystem_holds`，`F25`: `approxHSMIEffectiveQNECLaw_holds`）。

### 3.2 `B05` 剥离：第一性原理 4D Palatini 变分（`LorentzianSpacetimeGravity`）

在 `LorentzianSpacetimeGravity`（收据 `153fe6302706`，`170` 定理 / `309` 声明，`132/132` `HeadlineContracts`）中，新增的 `PalatiniVariation.lean` 贡献 `20` 条机检定理（同时保持 `NonlinearStrongFieldAndNullCone.lean` 原有行号锚点零漂移），把 Tier B 假设 `hVar` 与度规相容性 `hMet` 从 `deser_palatini_bootstrap_eq_nonlinear_einstein` 中彻底剥离：

- **4×4 度规行列式与 $\sqrt{-\det g}$ 变分（`F26`–`F28`）：** 经 `HasDerivAt` 证明 4D Jacobi 行列式方向导数（`F26`: `jacobi_det4_directional_deriv`）与 $\sqrt{-\det(g + \varepsilon\,\delta g)}$ 变分（`F27`: `sqrt_neg_det_directional_hasDerivAt`），直接从度规驻定性推出含 `-(1/2) R g_{μν}` 迹项的非线性爱因斯坦方程 `hVar`（`F28`: `palatini_metric_stationarity_derives_hVar`）。
- **无挠联络分部积分与完整自举（`F29`、`F30`）：** 证明 Palatini 里奇变分恒等式 $\delta R_{\mu\nu} = \nabla_\rho \delta\Gamma^\rho_{\nu\mu} - \nabla_\nu \delta\Gamma^\rho_{\rho\mu}$ 并执行精确 4D 坐标分部积分，直接推出 `palatiniMetricityResidual = 0` 与 $\Gamma = \mathrm{christoffel4}$（`F29`: `palatini_conn_stationarity_derives_metricity`），将度规与联络两支驻定性汇成完整非线性爱因斯坦变分自举（`F30`: `palatini_variational_bootstrap_derives_nonlinear_einstein`）。

### 3.3 `C03` 剥离：零锥 Raychaudhuri–CLPW 反作用（`TypeIIIQNEC` · `PF2` 深化）

在 `TypeIIIQNEC`（刷新后收据 `7b2460ec8fb2`，`64` 定理 / `108` 声明，`53/53` `HeadlineContracts`，`24/24` 反篡改通过；`ArakiQNECAndCLPWBridge.lean` 与 `TypeIIIQNEC.lean#L239` 原封不动）中，`RaychaudhuriCLPWBackreaction.lean` 把 Tier C 债务 `C03` 从 `clpw_crossed_product_qnec_to_qfc`（`F31`）中彻底剥离：

- **Raychaudhuri–爱因斯坦二阶导数推导（`F44`）：** 由零膨胀运动学 `HasDerivAt area (θ * area)`、Raychaudhuri 方程 `HasDerivAt θ (-(1/2) θ² - σSq - R_kk)` 及半经典零爱因斯坦平衡 `R_kk = 8π G T_kk`，经 Mathlib `HasDerivAt` 导出 `(area / (4G))'' = (area / (4G)) * (θ² / 2 - σSq) - 2π * area * T_kk`（`F44`: `raychaudhuri_einstein_area_second_deriv`）。
- **稳态聚焦与 `CLPW` 桥接消解（`F45`、`F46`）：** 在稳态切口（$\theta = 0, A > 0, \sigma^2 \ge 0$）上，导出严格 `cShift` 不变的 `S_gen_II''(λ, cShift) ≤ -S_rel''(λ) - (A * σSq)/(4G) ≤ 0`（`F45`: `raychaudhuri_clpw_stationary_focusing`）；当 $\theta^2/2 = \sigma^2$ 时，由所导出的 `HasDerivAt` 见证直接消解 `clpw_crossed_product_qnec_to_qfc` 的 `hArea1`/`hArea2` 前提（以面积加权能流 `T_kk_eff = area * T_kk` 精确衔接，`F46`: `raychaudhuri_feeds_clpw_bridge`）。
- **非稳态膨胀反模型与 Wall 2 锁（`F47`–`F49`）：** 只要 $\theta^2/2 > \sigma^2$ 超出物质能流，`(area/(4G))'' > 0` 即打破朴素面积凹性，除非 QNEC 余量吸收该膨胀盈余（`F47`: `out_of_stationarity_expansion_breaks_area_concavity`），并由光滑真空线汇 `area(x) = (1+x)^2`、`θ(x) = 2/(1+x)` 给出显式反例见证（`F48`: `out_of_stationarity_expansion_witness`），同时以 `ParamIndep` 锁定半经典 Raychaudhuri + CLPW 永不蕴涵非微扰量子应力张量反作用（`F49`: `semiclassical_raychaudhuri_cannot_entail_nonperturbative_backreaction`）。

---

## 4. 诚实的微观物理试界曲线（`PGA1` → `PGA2` → `PGA3` · `用 ▷`）

我们不在扫参后删改假说，而是在每次测试前冻结 `preregistered_predictions.json`（锁定 SHA-256 哈希），并在全部报告中逐条保留所有被证伪（`DEFEATED`）的预注册预测。

### 4.1 `PGA1` 基线：前提审计、裸 BD 塌缩与 5 量子比特败绩（`4/8` SUPPORTED，`4/8` DEFEATED）

预注册 SHA-256 `4d8bddfea1e267f2ecba6d3ad247023f0c11185a15d205d56816d3e2800c80f0`（[`experiments/pga1-gravity-premise-audit-and-micro-labs/RESULTS.md`](../../experiments/pga1-gravity-premise-audit-and-micro-labs/RESULTS.md)）：
- **SUPPORTED（`4`）：** `P_AUDIT_1`（审计 `534` 定理 / `1076` 声明，分布 `17A/5B/4C`）；`P_BD_2`（裸 BD `d_MM` 留在 `[1.6, 2.4]`，暴露出 `FiberSplit`）；`P_QM_2`（面积律 1D TFIM `delta_S = 0.0113` 对比混沌态 `0.4381`）；`P_OBS_1`（Fermi-LAT GRB 090510 证伪 `c1=1` 线性紫外色散 `1.163 s > 0.859 s`）。
- **DEFEATED（`4`，原样保留）：**
  - `P_BD_1`（**DEFEATED**）：无约束 $N=10,12$ 因果偏序在裸 2D Benincasa–Dowker 作用量 $\beta \ge 1.0$ 下完全塌缩至双层二分晶格 `K_{N/2,N/2}`（`kr_fraction -> 1.0`），而 `d_MM ~ 1.91–1.94` 欺骗了单一维数判据。
  - `P_QM_1`（**DEFEATED**）：$N=5$ 1D TFIM 基态的原始互信息距离 `-ln(I(i:j)/I_max)` 以 `33.3%` 的比例违反三角不等式。
  - `P_QM_3`（**DEFEATED**）：有限 $N=5$ 自旋链精确幺正淬火 `S_rel(t)` 因有限尺寸重现呈现明显凹段（`min d2 = -11.54`，`6` 个负区间）。
  - `P_OBS_2`（**DEFEATED**）：日面边缘（1 AU 处）曲率比 `4.62e-7` 超出预注册 `1e-8` 阈值，实证标明现实天体物理曲率横跨 `4.14e-12`（地球 1 米）至 `0.707`（GW150914 进入 Wall 2）。

### 4.2 `PGA2` 第一波：涂抹 BD、$N=256$ 淬火与多观察者 QRF（`7/16` SUPPORTED，`9/16` DEFEATED）

1. **路线 2A — [`pga2-smeared-bd-mcmc`](../../experiments/pga2-smeared-bd-mcmc/RESULTS.md)（`3` SUPPORTED / `3` DEFEATED；预注册 `bf473fb3f921...`，`6/6` 测试通过）：**
   - **SUPPORTED：** `P_FS_1`（`d_MM` 无法区分 `K_{N/2,N/2}` `1.883–1.931` 与 2D 因果菱形 `2.023–2.059`，而 `(h/sqrt(N), link/comp, Var(k))` 彻底分开二者）；`P_SM_1` 与 `P_SM_4`（重度涂抹 `eps=0.25` 在 `beta=1.5` 压住 `kr_fraction <= 0.120`，且 `antichain` 与 `diamond_2d` 初态收敛一致）。
   - **DEFEATED（原样保留）：** `P_SM_2`（`N=20, beta=3.0, eps=0.25` 下 `kr_fraction = 0.050` 未超 `+0.15` 阈值，但 `h/sqrt(N)` 已下滑 `1.138 -> 0.968`）；`P_SM_3`（`N=12, eps=0.50, beta=2.0` 混合三层 KR 与 `K_{6,6}` 使 `Var(k)=0.720 >= 0.25`）；**`P_SM_5`**（最关键的负结果：在无约束偏序上，`eps=0.25` 涂抹 BD 反而把 `h/sqrt(N)` 往下拉、把 `link/comp` 往上推，背离真实 2D 闵氏撒点——证明涂抹仅是推迟 KR 塌缩，而不能在无维数/链接约束下动态长出 2D 流形）。
2. **路线 2B — [`pga2-gaussian-emergence-qnec`](../../experiments/pga2-gaussian-emergence-qnec/RESULTS.md)（`0` SUPPORTED / `4` DEFEATED；预注册 `669b96e8be1e...`，`5/5` 测试通过）：**
   - **DEFEATED（原样保留）：** `P_QM_1A` 与 `P_QM_1B`（全连接图上的 `1e-12` 互信息截断下限在 `|i-j| > 25` 时短路 `gapped_1d` 远距离对，导致 `corr(Geo, 1D)` 从 $N=32$ 的 `0.9949` 跌至 $N=256$ 的 `0.5470`，尽管 `gapless_1d` 呈现清晰的反双曲弦标度 `corr(Geo, ln 1D) = 0.9350` 且测地线三角违例率为 `0.0000`）；`P_QM_3A` 与 `P_QM_3B`（`|A|=4` 时 `dx=4` 仍小于 `t=0` 淬火拱顶 `min_d2 = -0.6313`，需跨过穿行时间 `t_exit = 2.0` 到 `dx=16` 方在 $N \ge 64$ 达成 `0.0000` 负区间；而 `t in [3.0, 20.0]` 在 `|A|=4` 处于穿出后平缓尾段已在 `dx=1` 呈凸性，但在 `|A|=8,16` 仍因波包穿行呈凹性）。
3. **路线 3B — [`pga2-multi-observer-qrf-lab`](../../experiments/pga2-multi-observer-qrf-lab/RESULTS.md)（`4` SUPPORTED / `2` DEFEATED；预注册 `06a69fca66d0...`，`5/5` 测试通过）：**
   - **SUPPORTED：** `P_QRF_1`（微扰比值 `D_hol/|G*Phi| in [0.998334, 1.000000]`，平直极限 `<= 6.68e-16`）；`P_QRF_3`（奇扭 `(1,1,1)` 满足全部 `3/3` 成对重叠却只有 `0/8` 全局截面，回路迹距在 $\pi/2$ 达 `0.932416`）；`P_QRF_4`（$\Delta S_{\mathrm{branch}} = \ln 2$ 误差 `0.00e+00`，`0/3` 全序存活，存在 Condorcet 环）；`P_QRF_5`（精确粘合存活 `0.000` 对比 $\varepsilon_{\mathrm{QRF}}$ 存活 `0.5000` 且随时钟维数单调增长 `d=3: 0.0000 -> d=12: 0.9167`）。
   - **DEFEATED（原样保留）：** `P_QRF_2`（强耦合触及幺正算子范数天花板 $\|U-I\|_{\mathrm{op}} \le 2$，最小比值 `0.239389 < 0.90`）；`P_QRF_6`（非对易 Pauli 生成元 $(\sigma_x,\sigma_y,\sigma_z)$ 下，即使标量通量代数和为零 $\phi_{AB}+\phi_{BC}+\phi_{CA}=0$，仍出现 `max D_hol = 0.711141`）。

### 4.3 `PGA3` 第二波：破解 2D 序流形相区与空间零面 QNEC（`7/11` SUPPORTED，`4/11` DEFEATED）

1. **Surya–Glaser $\Omega_{2D}$ 因果集系综（[`pga3-2d-order-causal-set-mcmc`](../../experiments/pga3-2d-order-causal-set-mcmc/RESULTS.md)，`4` SUPPORTED / `2` DEFEATED；预注册 `f34f519f8b60...`，`6/6` 测试通过）：**
   - **SUPPORTED（`P_2D_2`–`P_2D_5`）：** 将相空间限制在 Surya–Glaser 2D 序系综 $\Omega_{2D}$ 并施加重度涂抹（$\epsilon = 0.25$）于 $\beta = 1.0$ **成功破解 `P_SM_5`**：跨越全部 $N \in \{16, 24, 32\}$，$\Omega_{2D}$ 稳定维持真实 2D 液相/流形相（`d_MM = 2.004 / 2.066 / 1.972`、`h/sqrt(N) = 1.378 / 1.340 / 1.335`、`link/comp = 0.468 / 0.402 / 0.358`、`kr_fraction <= 0.013`）且从 `antichain`、`chain`、`diamond_2d` 三种初态遍历收敛；而在 $(\epsilon=0.25, \beta=1.5)$ 下 $N=32$ 出现晶化软化（`h/sqrt(N) = 0.829`）并于 $\beta=2.5$ 塌回 KR（`0.763`，`P_2D_3`），裸作用量与 $\epsilon \ge 0.50$ 在双初态间严重滞后冻结（`P_2D_4`），$\beta = -2.0$ 则进入偏 1D 链拉伸相（`P_2D_5`）。
   - **DEFEATED（`P_2D_1`、`P_2D_6` 原样保留）：** 在 $(N=16, \beta=0.0)$ 下，`2/80` 有限样本涨落触及 $h \le 3$（`kr_fraction = 0.025 > 0.02`，`P_2D_1`）；在无约束偏序上仅加围绕精确 $E_{2D}[N_0]$ 的强链接预算正则项（`lambda_link = 10.0`）**未能**（`P_2D_6`）阻止裸作用量 KR 塌缩（`kr_fraction = 1.000`、`d_MM = 3.010–3.519`）或 $\epsilon=0.25$ 下的高维漂移（`d_MM -> 2.539`、`h/sqrt(N) -> 1.001`）。
2. **稀疏阈值互信息度规与空间零面 QNEC（[`pga3-null-sheet-qnec-and-sparse-metric`](../../experiments/pga3-null-sheet-qnec-and-sparse-metric/RESULTS.md)，`3` SUPPORTED / `2` DEFEATED；预注册 `d85acda2631c...`，`7/7` 测试通过）：**
   - **SUPPORTED（`P_MG_1`、`P_MG_2`、`P_NS_2`）：** 以 $I_{\mathrm{cut}} = 10^{-6}$ 阈值剪除微弱长程互信息边彻底消除 $10^{-12}$ 截断捷径（跨 $N \in \{32..256\}$ 与 $I_{\mathrm{cut}} \in \{10^{-5}, 10^{-6}, 10^{-8}\}$ 均实现 `0` 断连、`0.0000` 三角违例率）：`gapped_1d` 欧氏线性相关在 $N=256$ 从 `0.5470` 跃升至 `1.0000`，`gapless_1d` 保持 $\mathrm{AdS}_2$/对数弦标度（`corr_log1d = 0.9350`、`corr_chord = 0.9473 > corr_1d = 0.7514`），`nonlocal_scrambled` 保持塌缩（`|corr_1d| <= 0.0161`）。在滑动半环空间切口 $A(x) = [x, x+N//2)$ 与键对齐手征能流 $2\pi\langle T_{++}\rangle$ 下，紫外 $h=1$ 违背 QNEC（$N=256$ 达 `10/39`），而经 Fejér 匹配涂抹后 $N \in \{128, 256\}$ 在 $h \in \{4, 8\}$（$\mu \in \{0.0, -0.35\}$）均降至 `0` 违例；对比控制显示未涂抹点态右端项与反手征 $T_{--}$ 均违背 QNEC（`P_NS_2`）。
   - **DEFEATED（`P_NS_1`、`P_NS_3` 原样保留）：** `P_NS_1` 仅因 $N=64, h=4$ 下的有限尺寸环绕渗漏（`3/33`、`+0.000043`）而败北，并在 $h=8$ 清零（`0/25`）；沿真实时空零射线 $v = x + v_F t = \mathrm{const}$（$N=256$），`P_NS_3` 在 $h=4$（`du=8`：`2/33`、`+0.000113`）因紧束缚非线性色散 $\epsilon(k) = -2J\cos k$ 偏离线性 $v_F$ 而败北，随后在 $h=8$（`du=16`）清零（`0/25`、`-0.032527`）。

---

## 5. 诚实认知边界（`验 ⊭`、`独 ⊭`、`向〔生〕` 与未证明开放前沿）

1. **模实边界（`验 ⊭`，`F7`）：** 有限参数扫描（`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）与有限和乐/缺陷前缀日志能够证伪朴素猜想（`P_BD_1`、`P_SM_5`、`P_QM_1A`、`P_QRF_2`、`P_QRF_6`），却永不能替物理世界签发永恒有效证书（`finite_holonomy_log_cannot_certify_global_gluing`、`finite_window_defect_logs_never_certify_eternal_effective_law`）。
2. **律义边界（`独 ⊭`，`F14`）：** 多观察者 QRF 粘合界与涌现引力变分恒等式永不蕴涵观察者之间的任何规范优先级（`multi_observer_qrf_evaluative_non_entails`、`approx_hsmi_evaluative_non_entails`）；让关系性未来保持敞开的无胁迫立场仅存于 [`THEWAY.md`](../../THEWAY.md)。
3. **尚未证明的开放前沿（`Not proved`，`F13`）：** 仍未剥离的 Tier C 债务（`C01` 洛伦兹 Cheeger–Colding 局部坐标卡构造与 `C02` 无假设动态因果集连续极限）、4D 相互作用 Haag–Kastler QFT 存在性（Wall 1）、以及超越微扰的强非微扰量子引力与量子反作用（Strong Wall 2，`multi_observer_qrf_cannot_entail_nonperturbative_strong_qg`）严格保持开放。

---

## 6. 机检定理总账本与本地复核命令

以下全部 **49** 条锚点（`F1`–`F49`）均绑定至经 SHA-256 密封的 Lean `v4.30.0-rc2` 收据（零 `sorryAx`）：

| 形式包 | 收据路径（`experiments/integrated-correction/general-framework/generative-basis/lean/...`） | 收据 SHA-256 前缀 | 自撰定理 / 声明数 |
|---|---|---|---|
| `MultiObserverQRFGluing` | `multi-observer-qrf-gluing/multi-observer-qrf-gluing-verification.json` | `5bac8fa155ed` | `168` / `341`（`20` `0`公理 / `Std 3`） |
| `ApproxHSMIAndEffectiveQNEC` | `approx-hsmi-effective-qnec/approx-hsmi-effective-qnec-verification.json` | `2d216597b784` | `80` / `126`（`Std 3`） |
| `LorentzianSpacetimeGravity` | `lorentzian-spacetime-gravity/lorentzian-spacetime-gravity-verification.json` | `153fe6302706` | `170` / `309`（`Std 3`） |
| `TypeIIIQNEC` | `typeiii-qnec/typeiii-qnec-verification.json` | `7b2460ec8fb2` | `64` / `108`（`Std 3`） |

| 编号 | 形式包 | 公理层 | Lean 定理（`#L`） | 机检命题 |
|---|---|---|---|---|
| `F1` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`qrf_gluing_iff_triangle_cocycle`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L232) | 0公理等价：全局 QRF 粘合当且仅当 Čech 1-上循环归零 |
| `F2` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`qrf_cech_cocycle_gluing_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L282) | 0公理跨观察者闭合回路 Čech 1-上循环粘合等价定理 |
| `F3` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`qrf_triangle_nonzero_holonomy_contradicts_linear_gluing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L412) | 0公理 `Becoming.LinearGluing` 障碍：非零和乐无全局线性截面 |
| `F4` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`qrf_triangle_nonzero_holonomy_met_le_two`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L498) | 0公理受挫上限：非零和乐至多满足三条重叠边中的两条 |
| `F5` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`superposed_causal_branches_anti_scalarity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L541) | 0公理 P3 `Enriched` 反标量化：证伪跨因果序分支的全序标量排列 |
| `F6` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`single_observer_blind_to_holonomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L582) | 0公理 `FiberSplit`：单观察者重叠记录对闭合三角形和乐失明 |
| `F7` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`finite_holonomy_log_cannot_certify_global_gluing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L633) | 0公理 `FinitePrefixFirewall`：有限和乐日志永不认证全局粘合 |
| `F8` | `MultiObserverQRFGluing` | `Std 3` | [`flat_holonomy_recovers_exact_clpw_gluing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/CLPWMultiObserverBridge.lean#L243) | $G=0$ 或通量为零时精确恢复 CLPW 多观察者粘合 |
| `F9` | `MultiObserverQRFGluing` | `Std 3` | [`curved_gravitational_dressing_gluing_nogo`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/CLPWMultiObserverBridge.lean#L278) | `L2Real` 引力缀饰粘合缺陷下界 >= \|G * Phi_ABC\| |
| `F10` | `MultiObserverQRFGluing` | `Std 3` | [`affineBoost_trans_commutator_ne_zero`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/CLPWMultiObserverBridge.lean#L156) | 仿射助推与空间平移缀饰生成元在 `L2Real` 上的非零对易子 |
| `F11` | `MultiObserverQRFGluing` | `Std 3` | [`qrf_mother_system_corridor_and_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/CLPWMultiObserverBridge.lean#L368) | 折叠进 `MotherSystem` 的近似 `eps_QRF` 走廊与 `FiberSplit` |
| `F12` | `MultiObserverQRFGluing` | `Std 3` | [`multiObserverQRFGluingLaw_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing.lean#L116) | `MultiObserverQRFGluing` 根包统一定理 |
| `F13` | `MultiObserverQRFGluing` | `Std 3` | [`multi_observer_qrf_cannot_entail_nonperturbative_strong_qg`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing.lean#L206) | Strong Wall 2 `ParamIndep` 不越界锁 |
| `F14` | `MultiObserverQRFGluing` | `Std 3` | [`multi_observer_qrf_evaluative_non_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing.lean#L266) | 律义边界 `ParamIndep` 锁 |
| `F15` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`approxHSMI_zero_defect_eq_exact`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/WeaklyCurvedApproxHSMI.lean#L146) | 零红外缺陷（`eps_IR = 0`）下的精确 `HSMI` 恢复 |
| `F16` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`duhamel_approx_hsmi_defect_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeBogoliubovDerivation.lean#L399) | `C04` 剥离：Duhamel/MVT 幺正流 `ApproxHSMI` 对易缺陷界 |
| `F17` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`bogoliubov_derives_l2_approx_hsmi`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeBogoliubovDerivation.lean#L672) | `C04` 剥离：`L2Real` Bogoliubov 相位流实例化 `ApproxHSMI` |
| `F18` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`bogoliubov_derives_approx_qnec_lower_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeBogoliubovDerivation.lean#L882) | `C04` 剥离：两次 `HasDerivAt.inner` 导出 `S_rel'' >= -eps_curv` |
| `F19` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`l2_bogoliubov_derives_hsmi_and_qnec_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeBogoliubovDerivation.lean#L963) | `C04` 剥离联合定理：由单一 `L2Real` 流同时导出 `ApproxHSMI` 与半凸性 |
| `F20` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`bogoliubov_flow_instantiates_perturbative_null_cut`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeCurvedQFC.lean#L138) | `CFP16`->`CFP15` 折叠：Bogoliubov 流直接实例化 `PerturbativeNullCut` |
| `F21` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`finite_capacity_coarse_qnec_uv_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/FiniteCapacityCoarseGrainedQNEC.lean#L278) | 有限容量粗粒化中心二阶差分 QNEC 紫外余项界 |
| `F22` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`discrete_second_diff_qnec_error_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/FiniteCapacityCoarseGraining.lean#L208) | `CFP16`->`CFP15` 折叠：普朗克尺度之上的 $O(a)$ Lipschitz 离散 QNEC 误差界 |
| `F23` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`two_sided_effective_window_optimal_scale`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/TwoSidedWindowAndMotherFold.lean#L88) | 平衡紫外离散与红外曲率壁垒的唯一介观最优尺度 `dx_*` |
| `F24` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`effectiveWindowMotherSystem_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/TwoSidedWindowAndMotherFold.lean#L354) | 双边介观窗口向 `MotherSystem` 的 Rule-4 折叠 |
| `F25` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`approxHSMIEffectiveQNECLaw_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean#L168) | `ApproxHSMI` 与粗粒化 QNEC 的根包统一定理 |
| `F26` | `LorentzianSpacetimeGravity` | `Std 3` | [`jacobi_det4_directional_deriv`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L192) | `B05` 剥离：4×4 Jacobi 行列式方向 `HasDerivAt` 导数 |
| `F27` | `LorentzianSpacetimeGravity` | `Std 3` | [`sqrt_neg_det_directional_hasDerivAt`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L320) | `B05` 剥离：`sqrt(-det g)` 变分生成 `-(1/2) R g_{mu nu}` 迹项 |
| `F28` | `LorentzianSpacetimeGravity` | `Std 3` | [`palatini_metric_stationarity_derives_hVar`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L642) | `B05` 剥离：任意对称变分下度规驻定性推出 `hVar` |
| `F29` | `LorentzianSpacetimeGravity` | `Std 3` | [`palatini_conn_stationarity_derives_metricity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L1308) | `B05` 剥离：坐标分部积分联络驻定性推出度规相容余项为零 |
| `F30` | `LorentzianSpacetimeGravity` | `Std 3` | [`palatini_variational_bootstrap_derives_nonlinear_einstein`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L1868) | `B05` 剥离：完整 Palatini 变分自举推出 Levi-Civita 与非线性爱因斯坦方程 |
| `F31` | `TypeIIIQNEC` | `Std 3` | [`clpw_crossed_product_qnec_to_qfc`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L258) | 基线 CLPW Type III QNEC 到 Type II QFC 提升（于 `PF2` 剥离 `hArea2`） |
| `F32` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`nonabelian_qrf_gauge_covariance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L304) | 0公理非阿贝尔 1-上循环路径和乐规范协变性 |
| `F33` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`nonabelian_qrf_cech_cocycle_gluing_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L444) | 0公理非阿贝尔 Čech 1-上循环粘合等价定理 |
| `F34` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`nonabelian_commutator_abelianization_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L540) | 0公理阿贝尔化 `FiberSplit`：证伪一切标量通量闭合证书 |
| `F35` | `MultiObserverQRFGluing` | `[]`（`0` 公理） | [`d3_abelianization_blind_to_commutator_holonomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L676) | 0公理具体 `D₃` 奇偶阿贝尔化 `FiberSplit` |
| `F36` | `MultiObserverQRFGluing` | `Std 3` | [`su2_exp_formula`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L873) | 经 `HasDerivAt` 证出的精确 $SU(2)$ 指数公式 |
| `F37` | `MultiObserverQRFGluing` | `Std 3` | [`su2_unitary_saturation_ceiling`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L1011) | 强耦合酉算子上限 \|\|U - 1\|\| <= 2（`P_QRF_2`） |
| `F38` | `MultiObserverQRFGluing` | `Std 3` | [`su2_dressed_loop_gauge_covariance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L1043) | 缀饰 $SU(2)$ 和乐的规范协变性与范数不变性 |
| `F39` | `MultiObserverQRFGluing` | `Std 3` | [`su2_bch_quadratic_curvature_hasDerivAt`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L1334) | 不可约 $O(G^2 \|\phi_1\phi_2\|)$ BCH 曲率下界 |
| `F40` | `MultiObserverQRFGluing` | `Std 3` | [`pauli_triangle_zero_flux_nonabelian_obstruction`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L1603) | 零标量通量下 `(σ_x, σ_y, σ_z)` 障碍（`P_QRF_6`） |
| `F41` | `MultiObserverQRFGluing` | `Std 3` | [`pqrf6_concrete_balanced_flux_defeat`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L1804) | 具体 `(4/5, 3/5, -7/5)` 零通量证伪见证 |
| `F42` | `MultiObserverQRFGluing` | `Std 3` | [`nonabelian_qrf_mother_system_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L1917) | `MotherSystem` 折叠与零通量阿贝尔化 `FiberSplit` |
| `F43` | `MultiObserverQRFGluing` | `Std 3` | [`nonabelian_qrf_cannot_entail_nonperturbative_strong_qg`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean#L2055) | 非阿贝尔 $SU(2)$ QRF Strong Wall 2 `ParamIndep` 锁 |
| `F44` | `TypeIIIQNEC` | `Std 3` | [`raychaudhuri_einstein_area_second_deriv`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/RaychaudhuriCLPWBackreaction.lean#L56) | `C03` 剥离：`HasDerivAt` 导出 `(area/(4G))''` |
| `F45` | `TypeIIIQNEC` | `Std 3` | [`raychaudhuri_clpw_stationary_focusing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/RaychaudhuriCLPWBackreaction.lean#L118) | `C03` 剥离：稳态 `cShift` 不变 Type II QFC 聚焦 |
| `F46` | `TypeIIIQNEC` | `Std 3` | [`raychaudhuri_feeds_clpw_bridge`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/RaychaudhuriCLPWBackreaction.lean#L178) | `C03` 剥离：消解 `clpw_crossed_product_qnec_to_qfc` 的 `hArea1`/`hArea2` |
| `F47` | `TypeIIIQNEC` | `Std 3` | [`out_of_stationarity_expansion_breaks_area_concavity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/RaychaudhuriCLPWBackreaction.lean#L238) | `C03` 剥离：`θ^2/2 > σSq` 打破朴素面积凹性 |
| `F48` | `TypeIIIQNEC` | `Std 3` | [`out_of_stationarity_expansion_witness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/RaychaudhuriCLPWBackreaction.lean#L318) | `C03` 剥离：光滑 `(1+x)^2` 真空膨胀反模型 |
| `F49` | `TypeIIIQNEC` | `Std 3` | [`semiclassical_raychaudhuri_cannot_entail_nonperturbative_backreaction`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/RaychaudhuriCLPWBackreaction.lean#L495) | Wall 2 `ParamIndep` 锁：非微扰量子反作用开放 |

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error papers/multi-observer-qrf-and-emergent-gravity-frontier/verify_citations.py --strict-lines
for lab in pga1-gravity-premise-audit-and-micro-labs pga2-smeared-bd-mcmc pga2-gaussian-emergence-qnec pga2-multi-observer-qrf-lab pga3-2d-order-causal-set-mcmc pga3-null-sheet-qnec-and-sparse-metric; do
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/$lab
done
```
