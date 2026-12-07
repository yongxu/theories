# 近似 HSMI、弱弯曲有效 QNEC/QFC 与双边介观窗口（`CFP14`）

[主页](../../../README.zh.md) · [English](APPROX-HSMI-AND-EFFECTIVE-WINDOW.md) · [形式化内核 `KERNEL`](../KERNEL.zh.md) · [经纬透镜 `LIVING-LENSES`](../LIVING-LENSES.zh.md) · [`CFP9b`（`UnifiedMotherLaw`）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/UnifiedMotherLaw.lean) · [`CFP10A`（`CausalMetricEquivalence`）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-metric-equivalence/CausalMetricEquivalence.lean) · [`CFP10B`（`GravityAttractionBridge`）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean) · [`CFP11A`（`CausalContinuumPreGeometry`）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-continuum-pregeometry/CausalContinuumPreGeometry.lean) · [`CFP11B`（`LorentzianContinuumEmergence`）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-continuum-emergence/LorentzianContinuumEmergence.lean) · [`CFP11C`（`TypeIIIQNEC`）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean) · [近似 HSMI 窗口试界场](../../../experiments/cfp14-approx-hsmi-window-lab/approx_hsmi_window_lab.py) · [道 `THEWAY`](../../../THEWAY.md) · [测试账本 `TESTS`](../../../TESTS.md) · [方向 `_process/DIRECTION`](../../../_process/DIRECTION.md) · [工作板](../../../_process/BECOMING-WORKBOARD.md)

*2026 年 12 月 8 日（工作项 `CFP14` · `ApproxHSMIAndEffectiveQNEC` + `experiments/cfp14-approx-hsmi-window-lab/`）。每条陈述均标明认识论地位（`理 ⊢` Lean 4 / Mathlib `Std 3` 机检定理、`用 ▷` 纯标准库 `-B -O -W error` 试界场、`验 ⊭` 模世之界、`独 ⊭` 律义之界、`向〔生〕` [`THEWAY.md`](../../../THEWAY.md) 自主公开立场）。*

> **核心结构论断：** 精确半侧模包含（`TypeIIIQNEC`，`CFP11C`）在现实物理时空的**两端**均会失效：在**红外（IR）端**，非零零类剪切 $\sigma_{ab}$ 与黎曼曲率 $R$ 使零类全纯汇偏离分叉 Killing 对称性，注入仿射对易子缺陷 $\varepsilon_{\mathrm{IR}} = c_\sigma \sigma^2 \Delta x^2 + c_R |R| \Delta x^2$；在**紫外（UV）端**，有限视界熵容量 $\eta_S < \infty$ 确立非零普朗克局域化下限 $\ell_P = 1/(2\sqrt{\eta_S c^3}) > 0$（`InevitableLaws`），而 Kleitman–Rothschild（KR）组合熵压制（`CFP11B`）要求超临界作用量 $\beta > \beta_c = \frac{\ln 2}{4 c_{\mathrm{act}}}$ 与粗粒化零类步长 $\Delta x \gg \ell_P$，给出中心二阶差分紫外余项 $\varepsilon_{\mathrm{UV}}(\Delta x) = c_{\mathrm{UV}} (\ell_P / \Delta x)^2 + c_{\mathrm{KR}} e^{-\gamma (\Delta x / \ell_P)^2}$。双壁合流形成严格的 **U 形双边缺陷曲线** $\varepsilon(\Delta x) = c_{\mathrm{UV}} (\ell_P / \Delta x)^2 + c_{\mathrm{IR}} (\Delta x / L_{\mathrm{curv}})^2$：只要 $2\sqrt{c_{\mathrm{UV}} c_{\mathrm{IR}}} (\ell_P / L_{\mathrm{curv}}) \le \tau$，**无需**取 $\ell_P \to 0$ 或 $R \to 0$，有效 QNEC/QFC 即在介观窗口 $\Delta x \in [\Delta x_-, \Delta x_+]$ 内存活，且唯一最优尺度 $\Delta x_* = (c_{\mathrm{UV}} / c_{\mathrm{IR}})^{1/4}\sqrt{\ell_P L_{\mathrm{curv}}}$ 直接折叠入 `CFP9b`（`UnifiedMotherLaw.MotherSystem`）。四道硬边界依然显式开放：**墙 1**（四维连续 QFT 存在性）、**墙 2**（强非微扰弯曲时空量子引力/QFC）、**`验 ⊭`**（有限缺陷日志永不签发永恒证书）与 **`独 ⊭`**（律义不推）。

---

## 1. 经纬坐标：`一动 -> P1–P4 × L-physics-geometry`（`公 ⇄`）

在仓库的经纬总图（[`KERNEL.zh.md`](../KERNEL.zh.md) · [`LIVING-LENSES.zh.md`](../LIVING-LENSES.zh.md)）中，`CFP14`（`ApproxHSMIAndEffectiveQNEC`，工作板条目 `CFP14`）居于 **`L-physics-geometry`** 透镜下 **`一动`（有限立界 ↔ 无界关系网）**的介观枢纽：

- **为何双边有效窗口正是有限尺度上的 `一动`：** 精确连续 AQFT 预设零宽度零类割面（$\Delta x \to 0$、$a \to 0$）与无限对称 Killing 视界（$L_{\mathrm{curv}} \to \infty$），而有限熵容量弯曲宇宙中两端极限均不可达。在真实时空片区里立起尺度为 $\Delta x$ 的操作边界，必然陷入**双边挤压**：向内压破 $\ell_P$ 会触发史瓦西局域化坍缩与次普朗克振荡；向外拉过 $L_{\mathrm{curv}}$ 则曲率与剪切压倒 Raychaudhuri 聚焦余量 $\sigma^2 A / (4G)$。有效物理律只活在 $\ell_P \ll \Delta x_* \ll L_{\mathrm{curv}}$ 的介观走廊之中。

| 经轴母柱 | 在 `CFP14`（`L-physics-geometry`）中的角色 | 阻（`阻 ⊥`） | 构（`构 ⊤`） |
|---|---|---|---|
| **P1 · 观与盲（Observation & Closure）** | 有限尺度缺陷日志与有限割面前缀把未来曲率尖峰压入同一局域纤维；II 型迹位移 `cShift` 与双墙参数位于观测闭包之外 | 有限窗口前缀盲区（`验 ⊭`：$[0, \lambda_{\mathrm{cut}}]$ 上日志全同而 $\lambda > \lambda_{\mathrm{cut}}$ 坍缩）；墙 1、墙 2、`cShift` 与 `生生` 的 `ParamIndep` | 中心离散二阶差分 $\Delta_h^2 S_{\mathrm{rel}}$ 抹平普朗克尺度高频振荡，同时 `cShift` 在 CLPW $S_{\mathrm{gen,II}}''$ 中严格对消 |
| **P2 · 存与耗（Persistence & Dissipation）** | 仅当聚焦耗散余量 $\sigma^2 A / (4G)$ 压过曲率缺陷 $\varepsilon_{\mathrm{IR}}$ 且粗粒化压过紫外余项 $\varepsilon_{\mathrm{UV}}$ 时，二阶凸性才得以维续 | 次普朗克坍缩（$\Delta x \le \ell_P$，$r_s > \Delta x$）；亚临界 KR 熵主导（$\beta < \beta_c$）；强曲率崩溃（$\Delta x > L_{\mathrm{curv}}$，$\varepsilon_{\mathrm{IR}} > \sigma^2 A / (4G)$） | 近似 KMS 求和规则 $S_{\mathrm{rel}}'' \ge -\varepsilon_{\mathrm{IR}}$、$L_{\mathrm{curv}}$ 之下 CLPW 存活 $S_{\mathrm{gen,II}}'' \le \varepsilon_{\mathrm{IR}} - \sigma^2 A/(4G) \le 0$ 与 U 形最优尺度 $\Delta x_*$ |
| **P3 · 合与阻（Gluing & Anti-Scalarity）** | 粘合离散有限容量紫外几何（`CFP11A/B`）、Raychaudhuri 零类聚焦（`CFP10B`）与 III 型模包含（`CFP11C`） | 双端反标度律：$\Delta x \to 0^+$ 时触及紫外壁垒发散，$\Delta x \to +\infty$ 时触及红外曲率壁垒发散 | 遵循规则 4 薄折叠入 `CFP9b` [`UnifiedMotherLaw.MotherSystem`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/UnifiedMotherLaw.lean#L103)，双向传输 `Gfp` 与 `OpenFuture` |
| **P4 · 展与开（Diagonal & Unfolding）** | 微扰介观 QNEC/QFC 既不构造四维连续相互作用 QFT，也不穷尽非微扰弯曲时空量子引力 | **墙 1**（4D 连续 QFT 存在性）与 **墙 2**（强非微扰弯曲时空 QG）严格不可推（`ParamIndep`） | 显式开放前沿契约与 `NEVER_CERTIFIED_BY_FINITE_LOGS = True`，保持介观窗口可证伪 |

---

## 2. 与 `CFP9b`、`CFP10A/B` 及 `CFP11A/B/C` 的衔接

`CFP14` 在不重复造轮子的前提下将上游物理-几何链条收束为统一的介观相图：

1. **折叠入 `CFP9b`（[`UnifiedMotherLaw.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/UnifiedMotherLaw.lean)）：**
   `CFP14` 不另起平行重整化框架，而是直接实例化 `CFP9AnalyticFrontiers.MotherSystem`（`effectiveWindowMotherSystem`），使粗粒化零类步长自动继承 `UnifiedMotherLaw` 的双向 `Gfp` 不变性与 `OpenFuture` 保真传输。
2. **衔接 `CFP10A` 与 `CFP10B`（[`GRAVITY-EMERGENCE-ON-THE-MAP.zh.md`](GRAVITY-EMERGENCE-ON-THE-MAP.zh.md)、[`CausalMetricEquivalence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-metric-equivalence/CausalMetricEquivalence.lean)、[`GravityAttractionBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean)）：**
   `CFP10B` 中的 `RaychaudhuriToEinstein` 证明了 $(\sqrt{A})'' = -\frac{1}{2}\sqrt{A}(\sigma^2 + R_{kk})$ 并以 $\eta_S$ 锚定 $G = (4\hbar \eta_S)^{-1} > 0$（`InevitableLaws`）。`CFP14` 将其中的经典剪切项 $\sigma^2 A / (4G)$ 转化为可吸收弱曲率缺陷 $\varepsilon_{\mathrm{IR}}$ 的**聚焦余量**，证明只要 $\Delta x \le L_{\mathrm{curv}}$，精确 QFC（$S_{\mathrm{gen,II}}'' \le 0$）依然存活。
3. **衔接 `CFP11A` 与 `CFP11B`（[`CONTINUUM-SPACETIME-EMERGENCE.zh.md`](CONTINUUM-SPACETIME-EMERGENCE.zh.md)、[`CausalContinuumPreGeometry.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-continuum-pregeometry/CausalContinuumPreGeometry.lean)、[`LorentzianContinuumEmergence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-continuum-emergence/LorentzianContinuumEmergence.lean)）：**
   `CFP14` 从 `CFP11B` 的 `KRPhaseSuppression` 引入 Loomis–Carlip 相变临界点 $\beta_c = \frac{\ln 2}{4 c_{\mathrm{act}}}$：仅在超临界流形相（$\beta > \beta_c$）下，Kleitman–Rothschild 三层“薄饼”偏序才受指数级压制 $e^{-\gamma (\Delta x / \ell_P)^2}$，从而支撑 $\ell_P$ 之上的粗粒化离散二阶差分 $\Delta_h^2 S_{\mathrm{rel}}$。
4. **延展 `CFP11C`（[`TYPEIII-AQFT-QNEC-AND-HSMI.zh.md`](TYPEIII-AQFT-QNEC-AND-HSMI.zh.md)、[`TypeIIIQNEC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean)）：**
   `CFP11C` 将弯曲时空剪切刻画为破坏精确 HSMI 的二元壁垒（`curved_shear_breaks_exact_hsmi`）；`CFP14` 把精确 `HSMI` 推广为定量 **`ApproxHSMI`**（$\|U(t)V(\lambda)U(-t) - V(e^{-2\pi t}\lambda)\| \le \varepsilon_{\mathrm{IR}}(1 + |\lambda| e^{-2\pi t})$），在 $\varepsilon_{\mathrm{IR}} = 0$ 时严格退回精确 `HSMI`，并在 $L_{\mathrm{curv}}$ 之内定量控住弱曲率偏差。

---

## 3. Lean 4 形式化脊柱（`ApproxHSMIAndEffectiveQNEC` · `理 ⊢`）

*（Phase 1 草稿：待 `@cfp14-lean` 在 `CFP14` 完成 `[done]` 编译审计后，将在此填入 `WeaklyCurvedApproxHSMI.lean`、`FiniteCapacityCoarseGrainedQNEC.lean`、`TwoSidedWindowAndMotherFold.lean`、`ApproxHSMIAndEffectiveQNEC.lean`、`HeadlineContracts.lean`、工作板 `CFP14` 的精确 `#L` 定理行锚及回执 SHA-256。）*

---

## 4. 纯标准库数值试界场（`用 ▷`）

配套纯标准库试界场（[`approx_hsmi_window_lab.py`](../../../experiments/cfp14-approx-hsmi-window-lab/approx_hsmi_window_lab.py)、[`test_approx_hsmi_window_lab.py`](../../../experiments/cfp14-approx-hsmi-window-lab/test_approx_hsmi_window_lab.py)）在 `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/cfp14-approx-hsmi-window-lab -v` 下 **`7/7` 单元测试全部通过**（`0` 裸 `assert`，`0` 第三方依赖，`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）：

1. **受剪切 $L^2(\mathbb{R}, du)$ 幺正近似 HSMI 缺陷标度律（`verify_sheared_l2_approx_hsmi`）：**
   在对数动量空间利用 $\psi(u) = u + \delta_{\mathrm{IR}}\tanh(u)$ 诱导的精确幺正微分同胚流 $U_{\mathrm{curv}}(t)\phi(u) = \sqrt{g_t'(u)}\,\phi(g_t(u))$（$g_t(u) = \psi^{-1}(\psi(u) - 2\pi t)$）与平移群 $V(\lambda)\phi(u) = e^{i\lambda p(u)}\phi(u)$ 实现：
   - 幺正误差 $\le 8.76 \times 10^{-16}$，$\Delta x = 0$ 时精确 HSMI 误差为 `0.0`。
   - 当 $\Delta x \in \{0.05, 0.10, 0.20, 0.40\}$（$c_\sigma = 0.25, c_R = 0.15, \sigma^2 = 0.4, R = 0.6$）时，归一化对易子缺陷呈二次标度增长（$1.851 \times 10^{-5} \to 7.404 \times 10^{-5} \to 2.961 \times 10^{-4} \to 1.183 \times 10^{-3}$），`defect / Δx² ≈ 0.00740`（极差仅 $1.24 \times 10^{-5}$），且随微扰幅度（$0.25\times \to 2.0\times$）线性增长，全程满足 `ApproxHSMI` 界（`all_bounded_by_approx_hsmi = True`）。
2. **弱弯曲 CLPW 聚焦相图与 `cShift` 不变性（`verify_weakly_curved_clpw_focusing_phase`，`cShift ∈ {0.0, 2.5, -4.75}`）：**
   在 18 个相点（`weak_shear_dominated`、`balanced_curvature`、`high_curvature` $\times$ $\Delta x / L_{\mathrm{curv}} \in \{0.25, 0.50, 0.85, 1.00, 1.25, 1.80\}$）上经 CLPW 时钟数值积分验证 $\tau_c(\hat{\rho}) = 1$（误差 $\le 9.99 \times 10^{-16}$）：
   - **$L_{\mathrm{curv}}$ 之下（$\Delta x < L_{\mathrm{curv}}$）：** 全部存活（`below_l_curv_all_survive = True`），满足 $S_{\mathrm{gen,II}}'' \le \varepsilon_{\mathrm{IR}} - \sigma^2 A/(4G) < 0$（例如剪切主导支 $-2.25, -1.80, -0.666$）。
   - **临界边界（$\Delta x = L_{\mathrm{curv}}$）：** $\varepsilon_{\mathrm{IR}} = \sigma^2 A/(4G)$（剪切主导支同为 $2.4$），$S_{\mathrm{gen,II}}'' \approx -2.22 \times 10^{-12} \le 0$。
   - **$L_{\mathrm{curv}}$ 之上（$\Delta x > L_{\mathrm{curv}}$）：** 全部崩溃（`above_l_curv_all_break = True`；例如 `high_curvature` 在 $1.8\,L_{\mathrm{curv}}$ 处 $\varepsilon_{\mathrm{IR}} \approx 2.592 > 0.8 = \sigma^2 A/(4G)$，导致 $S_{\mathrm{gen,II}}'' \approx +1.792 > 0$）。
   - **`cShift` 严格无关：** 跨 `cShift ∈ {0.0, 2.5, -4.75}` 的最大二阶导数漂移 $\le 2.22 \times 10^{-12}$。
3. **有限熵容量紫外余项与双紫外反模型（`verify_finite_capacity_uv_remainder`）：**
   - 当 $\eta_S = 2500.0$（$\hbar = c = 1$）时，$G_{\mathrm{eff}} = 10^{-4}$ 且 $\ell_P = 0.01$（恒等式 $\ell_P^2 - (4\eta_S c^3)^{-1} = 0.0$）；随 $\eta_S$ 从 $25 \to 250 \to 2500 \to 25000$ 增长，$\ell_P$ 按 $0.1 \to 0.03162 \to 0.01 \to 0.003162$ 收敛至零。
   - 在 $\Delta x / \ell_P \in \{2, 4, 8, 16, 32\}$ 上，$\mathrm{uvDefect}$ 单调衰减（$0.2236 \to 0.03273 \to 0.00781 \to 0.00195 \to 0.000488$），而 $\Delta_h^2 S_{\mathrm{rel}} \ge -\mathrm{uvDefect}$ 全程成立（$0.4280 \to 0.4856$）。
   - **次普朗克崩溃（$\Delta x = 0.65\,\ell_P$）：** 史瓦西局域化半径超越尺度本身（$r_s / \Delta x \approx 2.367 > 1$），$\mathrm{uvDefect}$ 抬升至 $\approx 1.528$，普朗克尺度振荡把二阶差分压至 $\Delta_h^2 S_{\mathrm{rel}} \approx -1.929 < 0$。
   - **亚临界 KR 相（$\beta = 0.55\,\beta_c < \beta_c \approx 0.6931$）：** 配分比 `Z_KR / Z_manifold` 从 $3.88 \times 10^7$（$n = 16$）暴涨至 $1.18 \times 10^{77}$（$n = 48$），彻底破坏粗粒化流形窗口（对照超临界 $\beta = 1.45\,\beta_c \implies 4.14 \times 10^{-77}$）。
4. **完整 U 形双边缺陷曲线与介观最优尺度（`verify_two_sided_u_shaped_window`）：**
   取 $c_{\mathrm{UV}} = 0.5, c_{\mathrm{IR}} = 0.2, \ell_P = 0.01, L_{\mathrm{curv}} = 10.0$：
   - 黄金分割寻优与解析解 $\Delta x_* = (c_{\mathrm{UV}}/c_{\mathrm{IR}})^{1/4}\sqrt{\ell_P L_{\mathrm{curv}}} \approx 0.397635364$（相对误差 $5.87 \times 10^{-9}$）及最小值 $\varepsilon_{\min} = 2\sqrt{c_{\mathrm{UV}} c_{\mathrm{IR}}}(\ell_P / L_{\mathrm{curv}}) \approx 0.000632455532$（相对误差 `0.0`）精确吻合。
   - 紫外壁（$0.1\,\ell_P \implies \approx 50.0$）与红外壁（$10\,L_{\mathrm{curv}} \implies \approx 20.0$）均呈发散势垒，在 $\Delta x_*$ 左侧导数严格为负、右侧严格为正。
   - 容差窗口充要性验证：$\tau = 0.5\,\varepsilon_{\min}$ 窗口为空；$\tau = \varepsilon_{\min}$ 在 $\Delta x_*$ 处恰取等；$\tau = 4\,\varepsilon_{\min} \approx 0.002530$ 敞开介观区间 $[\Delta x_-, \Delta x_+] \approx [0.141715, 1.115719]$。
5. **有限窗口缺陷日志前缀盲区反例（`verify_finite_window_prefix_counterexample`，`验 ⊭`）：**
   两条因果片区演化历史在全部已记录前缀割面（$\lambda \in \{0.10, 0.30, 0.55, 0.80, 1.00\}$）与采样窗口尺度（$\Delta x \in \{0.5\Delta x_*, \Delta x_*, 1.8\Delta x_*\}$）上日志差异严格为 `0.0` 且均满足 $\tau = 0.01$，但在 $\lambda_{\mathrm{post}} = 1.75$ 处分叉（`safe` 维持缺陷 $\approx 0.000632$、$\Delta_h^2 S_{\mathrm{rel}} \approx +0.2886$；`blind` 恶化至缺陷 $\approx 3.3065 > \tau$、$\Delta_h^2 S_{\mathrm{rel}} \approx -3.2451 < -\tau$；`certified_by_prefix = False`）。

---

## 5. 诚实开放边界：墙 1、墙 2、`验 ⊭` 与 `独 ⊭`

- **墙 1 —— 四维相互作用连续 QFT 存在性（`未证`）：**
  介观 `ApproxHSMI`、有限容量离散二阶差分与 $L^2$ 幺正流模型，均**不**构造或证明满足公理的真实四维相互作用连续 Haag–Kastler / Wightman 量子场论的存在性（`effective_window_cannot_entail_4d_continuum_qft`）。
- **墙 2 —— 强非微扰弯曲时空量子引力（`未证`）：**
  $L_{\mathrm{curv}}$ 之下的弱曲率微扰 QFC 存活在超越 $L_{\mathrm{curv}}$ 时显式失效，永不推出强非微扰弯曲时空量子引力或全局奇点消解（`perturbative_curved_qfc_cannot_entail_strong_nonperturbative_qg`）。
- **模世之界（`验 ⊭`，`AGENTS.md` 规则 2）：**
  有限窗口缺陷日志（`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）只能证伪违例，永不替现实系统签发弱曲率、超临界 $\beta > \beta_c$ 或永恒介观 QNEC/QFC 的永久安全证书。
- **律义之界（`独 ⊭`，`ParamIndep`）：**
  双边物理窗口不等式（$\varepsilon_{\min} \le \tau$、$S_{\mathrm{gen,II}}'' \le 0$）永不推出任何规范性立向目标（`Becoming.Unrestricted` 或 `生生`）；向〔生〕公开立场独立置于 [`THEWAY.md`](../../../THEWAY.md)。

---

## 6. 本地可复现核验（`AGENTS.md` 规则 7）

```bash
# 1. 纯标准库 -B -O -W error CFP14 数值试界场（7/7 单元测试）：
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/cfp14-approx-hsmi-window-lab -v

# 2. 精简 JSON 边界摘要：
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/cfp14-approx-hsmi-window-lab/approx_hsmi_window_lab.py

# 3. Markdown 链接核验：
PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/research.py links --paths \
  theories/becoming/topics/APPROX-HSMI-AND-EFFECTIVE-WINDOW.md \
  theories/becoming/topics/APPROX-HSMI-AND-EFFECTIVE-WINDOW.zh.md
```
