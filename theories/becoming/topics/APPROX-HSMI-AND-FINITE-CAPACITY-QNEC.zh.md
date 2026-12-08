# 两条前沿推进：微扰弯曲 QFC 误差界与有限容量粗粒化 QNEC（`CFP16` · `ApproxHSMIAndFiniteCapacityQNEC`）

[首页](../../../README.md) · [English](APPROX-HSMI-AND-FINITE-CAPACITY-QNEC.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [活透镜](../LIVING-LENSES.zh.md) · [Wall 2 三重不可能定理（`CFP14`）](WALL2-QUANTUM-GRAVITY-NOGO.zh.md) · [`TypeIIIQNEC`（`CFP11C`）](TYPEIII-AQFT-QNEC-AND-HSMI.zh.md) · [重力涌现（`CFP10B`）](GRAVITY-EMERGENCE-ON-THE-MAP.zh.md) · [`ApproxHSMIAndEffectiveQNEC.lean`（`CFP15`+`CFP16` 折叠）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean) · [Phase-2 验证收据](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/approx-hsmi-effective-qnec-verification.json) · [边界实验场](../../../experiments/cfp15-approx-hsmi-finite-capacity-lab/approx_hsmi_finite_capacity_lab.py) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [方向](../../../_process/DIRECTION.md) · [看板](../../../_process/BECOMING-WORKBOARD.md)

*2026 年 12 月 8 日（条目 `CFP16`，已于 `PF1` 依规则 4 折叠并入 `ApproxHSMIAndEffectiveQNEC` + `experiments/cfp15-approx-hsmi-finite-capacity-lab/`）。每条陈述均标明认识论地位（`理 ⊢` Lean 4 / Mathlib `Std 3` 定理，`用 ▷` 纯标准库 `-B -O -W error` 边界实验，`验 ⊭` 模世之界，`独 ⊭` 律义之界，`向〔生〕` 归入 [`THEWAY.md`](../../../THEWAY.md) 的公开价值立向）。并入统一 `ApproxHSMIAndEffectiveQNEC`（`v4.30.0-rc2`，`-DwarningAsError=true`）全量验证通过：`80` 条定理 / `38` 个定义 / `8` 个类型（共 `126` 项声明），`58/58` 标题契约、`24/24` 项反篡改检验、`4/4` 项纯标准库实验通过；统一收据 SHA-256 `2d216597b784b69f9fd5ebf87fae11b94d4d100d36cd304d4d3acdb4f94fde64`（另见 [`APPROX-HSMI-AND-EFFECTIVE-WINDOW.zh.md`](APPROX-HSMI-AND-EFFECTIVE-WINDOW.zh.md)）。*

> **核心推进：** 在 [`Wall2QuantumGravityNoGo`（`CFP14`）](WALL2-QUANTUM-GRAVITY-NOGO.zh.md) 把旧半经典/平直框架的碰撞点彻底钉死之后，`CFP16` 正式把两条绕行/逼近前沿做成了定量形式化定理：
> 1. **逼近 Wall 2（`PerturbativeCurvedQFC` · 显式曲率/剪切耦合误差界）：** 把 `ApproxHSMIData` 深化为带 Raychaudhuri 运动学 + 潮汐曲率 + 模流缺陷的显式误差预算
>    $$\varepsilon_{\mathrm{curv}} = \frac{|\theta^2 / 2 - \sigma^2| A}{4 G} + R_{\mathrm{tidal}} A + \delta_{\mathrm{HSMI}}。$$
>    只要 Araki QNEC 压过 $\varepsilon_{\mathrm{curv}}$，弯曲时空下的微扰量子聚焦（$S_{\mathrm{gen}}'' \le 0$）依然严格成立；而在亚膨胀剪切区（$\theta^2/2 \le \sigma^2$）中，非零剪切 $\sigma^2 > 0$ 反而帮助聚焦；当曲率/剪切/膨胀与缺陷归零时，精确收回平直 CLPW `ParamIndep` 等价律。
> 2. **绕开 Wall 1（`FiniteCapacityCoarseGraining` · 有限容量 $\eta_S < \infty$ 粗粒化近似 QNEC）：** 不要求存在 $a = 0$ 的 4D 连续相互作用 QFT，直接在有限容量与有限格距窗口（$0 < \eta_S < \infty$、$0 < a < \Delta x$、$G = 1/(4\hbar \eta_S)$）内工作。通过 Mathlib `HasDerivAt` 与两重 `antitoneOn_of_deriv_nonpos` 夹逼，证明离散对称二阶差分满足定量误差界 $|\Delta_a^2 f(\lambda) - f''(\lambda)| \le L_3 a = L_{\mathrm{dimless}}(a/\Delta x)$，并与有限截断 Powers $R_\lambda$ Connes 上循环及 UV 有限的 Araki 相对熵联合。

---

## 1. 两条形式化支柱与锐利反例（`理 ⊢`）

| 支柱模块 | 已证定量边界与联合定理 | 恢复极限与越界反例 |
|---|---|---|
| [`PerturbativeCurvedQFC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeCurvedQFC.lean) | `perturbative_curved_cut_realizes_approx_hsmi`、`sub_expansion_shear_assists_focusing`、`small_curvature_neighborhood_preserves_qfc`、`perturbative_approx_hsmi_operator_bound` | `flat_stationary_limit_recovers_exact_clpw_qfc`（零曲率恢复）；`strong_expansion_tidal_defect_breaks_perturbative_qfc`（QNEC 饱和下强膨胀 $\theta \neq 0 \implies S_{\mathrm{gen}}'' > 0$） |
| [`FiniteCapacityCoarseGraining.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/FiniteCapacityCoarseGraining.lean) | `finite_capacity_fixes_planck_area_and_newton_G`、`discrete_second_diff_between_bounds`、`discrete_second_diff_qnec_error_bound`、`coarse_grained_dimensionless_error_shrinks`、`finite_capacity_window_powers_cocycle_and_approx_qnec` | `sub_planck_aliasing_breaks_discrete_qnec`（$f(x)=x^2 - (2/a^2)x^4$ 在 $f''(0)=2 > 0$ 下因亚普朗克混叠翻负为 $\Delta_a^2 f(0) = -2 < 0$） |
| [`ApproxHSMIAndEffectiveQNEC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean) | `approxHSMIFiniteCapacityLaw_holds`、`joint_wall1_bypass_wall2_approach_qfc`（$\varepsilon_{\mathrm{curv}} + L_3 a \le \Delta_a^2 f \implies S_{\mathrm{gen}}'' \le 0$） | Wall 1 与强 Wall 2 `ParamIndep` 非越权锁 + Boundary 1（`验 ⊭`）+ Boundary 2（`独 ⊭`） |

---

## 2. 纯标准库边界实验场（`experiments/cfp15-approx-hsmi-finite-capacity-lab/` · `用 ▷`）

纯标准库实验场（[`approx_hsmi_finite_capacity_lab.py`](../../../experiments/cfp15-approx-hsmi-finite-capacity-lab/approx_hsmi_finite_capacity_lab.py)、[`test_approx_hsmi_finite_capacity_lab.py`](../../../experiments/cfp15-approx-hsmi-finite-capacity-lab/test_approx_hsmi_finite_capacity_lab.py)）显式导出 `NEVER_CERTIFIED_BY_FINITE_LOGS = True`：
1. **微扰弯曲 QFC（`verify_perturbative_curved_qfc`）：** 检验 `curvedErrorBudget` 包络、剪切辅助聚焦区（$\sigma^2 = 1.2 > \theta^2/2 = 0.02$）、零误差平直 CLPW 恢复以及强膨胀越界反例（$\theta = 1.5$）。
2. **有限容量粗粒化（`verify_finite_capacity_coarse_graining`）：** 检验 $4\hbar \eta_S G = 1$（$\eta_S \in \{0.5, 1, 4, 1000\}$）、$|\Delta_a^2 f(\lambda) - f''(\lambda)| \le L_3 a$ 随 $a/\Delta x$ 单调线性缩小，以及亚普朗克混叠反例 $\Delta_a^2 f(0) = -2 < 0$。

---

## 3. 诚实边界与防越权声明（`验 ⊭` · `独 ⊭` · `Not proved`）

- **未证明 Wall 1（$a = 0$ 4D 连续 QFT 存在性）：** [`approx_hsmi_finite_capacity_cannot_entail_4d_continuum_qft`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean)（`ParamIndep`）保证有限容量离散 $O(a)$ 界绝不偷渡成数学连续体的存在证明。
- **未证明强 Wall 2（强非微扰量子引力普遍聚焦）：** [`approx_hsmi_finite_capacity_cannot_entail_nonperturbative_strong_qg`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean)（`ParamIndep`）保证微扰误差界绝不越权声称解决强非微扰量子引力。
- **模世之界（`验 ⊭`）：** [`finite_window_error_check_cannot_certify_global_approx_qfc`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean) 证明有限步误差检验不能签发全局近似 QFC 证书。
- **律义之界（`独 ⊭`）：** [`approx_hsmi_finite_capacity_evaluative_non_entails`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean) 与 [`approx_hsmi_finite_capacity_cannot_entail_target`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean) 保持描述性物理边界与 [`THEWAY.md`](../../../THEWAY.md) 中 `生生` 价值立向严格独立。
