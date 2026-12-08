# 非齐次与大步长稳定边缘理论（`SLB4`）

[English](SLB4-EDGE-OF-STABILITY.md) · [形式内核](../KERNEL.zh.md) · [08-METHOD §8](../chapters/08-METHOD.md#known-results) · [深度形式化闭合（`DFC1`）](DEEP-FORMAL-CLOSURES.zh.md) · [检验总账](../../../TESTS.md) · [实证实验台](../../../experiments/slb4-eos-lab/README.md) · [原始提问](../../../sources/15-codex-theory-conversations/2026-12-08-slb4-nonhomogeneous-edge-of-stability.md)

*看板条目 `SLB4`（`order: 321`）· 2026 年 12 月 8 日（`Seeing the Way / 见道`：`理 ⊢ · 验 ⊭ · 独 ⊭ · 用 ▷`）。*
*核验状态：**`StatisticalLearningBounds` 全包 `17` 个模块（`263` 条定理、`423` 条声明、`tamper_count: 27`、`0` 警告、`0` 自定义公理）已在 Lean `v4.30.0-rc2` 下机器核验通过（`sha256: d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`），且预注册实证实验台已通过核验（`13/13` 单元测试通过，`all_passed: true`）。***

> **范围与诚实声明：** `SLB4` 在既有包 [`StatisticalLearningBounds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds.lean) 内（净新增 Lean 包 `+0`）闭合当前数学界可严格证明的非齐次与大步长 **稳定边缘（Edge of Stability, EoS）** 核心机制——承接并超越线性/齐次前提下的 `SLB2`（`FlatnessStability`）与 `SLB3`（`HomogeneousKKTImplicitBias`、`DeepMatrixBalanceAndRank`、`ManifoldFlatnessDriftAndFiberWall`）——同时配套 **四堵形式化反例壁垒（`Wall 1–4`）**、**双非蕴涵边界（`验 ⊭` 与 `独 ⊭`）**、**预注册实证实验台（`P1–P6`）**，并明确标出当前数学尚未闭合的 **深度学习开放前沿**。

---

## 一、认识论分层：什么已证、何处撞墙、什么仍开放

经典梯度下降稳定性要求步长满足 $\eta < 2 / \lambda_{\max}(\nabla^2 L(\theta))$。然而现代非齐次网络与大步长训练往往在 **渐进锐化（Progressive Sharpening）** 把最大特征值推越 $2 / \eta$ 后，并不发散，而是在 **稳定边缘（EoS）** 处通过振荡实现 **自稳定（Self-Stabilization）**。`SLB4` 将这一图景严格切分为四个认识论层级：

| 层级 | 认识论地位 | `SLB4` 覆盖范围 | 形式化 / 实证载体 |
|---|---|---|---|
| **1. 可证核心机制（`理 ⊢`）** | Lean 4 机器核验定理（仅 Mathlib 三条标准公理，零自定义公理） | 谱锐度 Rayleigh 上界、Hellmann–Feynman 三阶锐度导数、Damian–Nichani–Lee 局部三次耦合 `(x_t, z_t)` 自稳定、Cohen 等人 Central Flow 相切/平衡方差与投影下降、含偏置分解 `u*v + b - 1` 破坏齐次性与层平衡、软化势 `(a/2) log(1 + (x - c)^2)` 精确周期-2 轨道与 `2/η < a < 4/η` 分岔窗口 | `EdgeOfStabilitySelfStabilization.lean`、`NonHomogeneousDiscreteEoS.lean` |
| **2. 锐利失败壁垒（`Wall 1–4`）** | Lean 4 机器核验显式反例 | **Wall 1：** 硬化势超越 `2/η` 指数发散；**Wall 2：** 含偏置 ReLU 在 `0` 点不可微折点；**Wall 3：** 周期-2 极限环锁住严格正损失；**Wall 4：** 非耦合 OOD 谓词 `FiberSplit` 盲区（`![1, 0]` vs. `![1, 1]`） | `EdgeOfStabilityWalls.lean` |
| **3. 双非蕴涵边界（`验 ⊭` / `独 ⊭`）** | 复用 `Becoming.Kernel.Modal` 定理 | 有限前缀一致观测永不认证渐近稳定性（`agree_refutes_closed_cert`）；训练与 EoS 动力学永不蕴涵规范目标或部署准则（`ParamIndep.cannot_entail`） | `EdgeOfStabilityWalls.lean` |
| **4. 预注册实验与开放前沿（`用 ▷` / `规则 2`）** | 预注册纯标准库数值实验 + 明确开放清单 | 预注册预测 `P1–P6` 全部核验（`13/13` 测试通过，`all_passed: true`）；**仍开放：** 全局任意深度非光滑 EoS、多特征值同时越界混沌、Mini-batch + Adam 耦合、无条件 OOD 泛化 | [`experiments/slb4-eos-lab/`](../../../experiments/slb4-eos-lab/README.md) |

---

## 二、可证核心机制（`理 ⊢`）

### 2.1 谱锐度、局部三次自稳定与 Central Flow（`EdgeOfStabilitySelfStabilization.lean`）

*核验回执（[`EdgeOfStabilitySelfStabilization.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/EdgeOfStabilitySelfStabilization.lean)）：**`10` 条定理、`17` 条声明（`25` 个环境常量），仅 Mathlib 标准公理（`['Classical.choice', 'Quot.sound', 'propext']`），`0` 警告**；归档于 [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json)（`sha256: d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`）。*

承接 `FlatnessStability.lean`（基于 `Becoming.Representation.rate` 证出 $2/\eta$ 线性标量阈值及双层双曲流形法向曲率），`EdgeOfStabilitySelfStabilization.lean` 将理论推进到一般 $d$ 维实对称 Hessian 与非齐次耦合动力学：

1. **谱锐度（`Mathlib.Analysis.Matrix.Spectrum`）：**
   - 对任意实对称 $d \times d$ 矩阵 $H$（$1 \le d$）定义最大特征值锐度 `eos_sharpness`。
   - 证出 Rayleigh 商上界 `eos_sharpness_ge_rayleigh`（对所有单位向量 $u$ 有 $\langle u, H u \rangle \le S(H)$）以及最大特征向量处的等号取到（`eos_sharpness_eq_top_eigval`）。
2. **Hellmann–Feynman / 三阶锐度导数：**
   - 证出 `eos_top_eigval_deriv_eq_cubic`：沿可微对称矩阵族 $H(t)$ 在固定单位特征向量 $u$ 处，特征值导数等于三阶方向变化 $\langle u, H'(t) u \rangle$，无需任何齐次性前提即可刻画锐度漂移。
3. **Damian–Nichani–Lee (2023) 局部非齐次三次自稳定：**
   - 形式化耦合三阶局部动力学 $(x_t, z_t)$，其中 $x_t$ 为失稳主特征方向坐标，$z_t$ 为其余分量，$S_t = S_0 + \langle g_S, z_t \rangle$（$g_S \ne 0$），满足：
     $$x_{t+1} = (1 - \eta S_t) x_t, \qquad z_{t+1} = z_t - \eta g_\perp - \frac{\eta}{2} x_t^2 g_S.$$
   - `eos_cubic_self_stabilization_step`：证出当 $S_t > 2 / \eta$ 时 $x_t$ 发生正负交替并呈指数放大，同时触发精确的锐度下降 $-\eta \langle g_S, g_\perp \rangle - \frac{\eta}{2} x_t^2 \|g_S\|^2$。
   - `eos_self_stabilization_restores_below_threshold`：在**零齐次性假设**下，证明经有限步后 $S_t$ 必被拉回 $2 / \eta$ 阈值以下。
4. **Cohen 等人 (ICLR 2025) Central Flow：**
   - 定义有效漂移 `eos_centralFlowDrift η g gS σSq := -(η • (g + ((1/2) * σSq) • gS))`。
   - `eos_central_flow_equilibrium_variance`：证出在渐进锐化（$\langle g_S, g \rangle < 0$）下，相切条件 $\langle g_S, v_{\mathrm{CF}} \rangle = 0$ 当且仅当平衡振荡方差满足
     $$\sigma^2 = \frac{-2 \langle g_S, g \rangle}{\|g_S\|^2} > 0.$$
   - `eos_central_flow_effective_drift` 与 `eos_central_flow_strict_loss_descent`：证出该漂移精确等于流形切空间投影梯度 $-\eta P_{g_S^\perp}(g)$，且只要 $g$ 与 $g_S$ 不共线即保证严格损失下降。

### 2.2 精确闭式离散非齐次 EoS 模型（`NonHomogeneousDiscreteEoS.lean`）

*核验回执（[`NonHomogeneousDiscreteEoS.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/NonHomogeneousDiscreteEoS.lean)）：**`21` 条定理、`39` 条声明（`94` 个环境常量），仅 Mathlib 标准公理，`0` 警告**；归档于 [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json)（`sha256: d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`）。*

为补充局部三次展开，提供 100% 精确闭式的全局离散非齐次模型，`NonHomogeneousDiscreteEoS.lean` 形式化以下两类基本景观：

1. **模型 A——非齐次含偏置分解：**
   $$L_{\mathrm{bias}}(u, v, b) = \frac{1}{2}(u v + b - 1)^2.$$
   - `eos_biased_not_homogeneous`：证出 $f(u, v, b) = u v + b$ 对任意 $L \in \mathbb{R}$ 均不满足正 $L$-齐次性（直接跳出 `HomogeneousKKTImplicitBias` 适用域）。
   - `eos_biased_breaks_layer_balance`：沿梯度流 $(u', v', b') = (-r v, -r u, -r)$（$r = u v + b - 1$），虽然 $u^2 - v^2$ 仍守恒（如 `DeepMatrixBalanceAndRank`），但 $d/dt(u^2 - b^2) = -2 r (u v - b)$ 在显式见证处严格非零，打破层间对称平衡。
   - `eos_biased_manifold_sharpness_eq` 与 `eos_biased_flatness_region_iff`：在零损失流形 $u v + b = 1$ 上，精确 $3 \times 3$ Gauss–Newton Hessian $g \otimes g$ 具有唯一非零法向锐度 $u^2 + v^2 + 1 \ge 1$，线性稳定域恰好为 $u^2 + v^2 < 2/\eta - 1$（当 $\eta \ge 2$ 时为空集）。
2. **模型 B——精确非齐次软化势：**
   $$L_{\mathrm{soft}}(x) = \frac{a}{2} \log\bigl(1 + (x - c)^2\bigr) \quad (a > 0,\ c \ne 0).$$
   - `eos_soft_grad_eq` 与 `eos_soft_hess_eq`：精确 `HasDerivAt` 一阶/二阶导数：
     $$g(x) = \frac{a(x - c)}{1 + (x - c)^2}, \qquad S(x) = \frac{a\bigl(1 - (x - c)^2\bigr)}{\bigl(1 + (x - c)^2\bigr)^2}.$$
   - `eos_soft_progressive_sharpening`：对 $0 \le z_1 < z_2 \le 1$ 恒有 $S(c + z_2) < S(c + z_1)$——向极小点 $c$ 逼近必然严格推高曲率至 $a$（渐进锐化）。
   - `eos_soft_exact_period2_orbit` 与 `eos_soft_period2_exists_iff_above_threshold`：对步映射 $\Phi(x) = x - \eta g(x)$，非平凡对称周期-2 轨道 $x_\pm = c \pm r$（$r > 0$）存在当且仅当 $a > 2/\eta$，且半径唯一为
     $$r = \sqrt{\frac{\eta a}{2} - 1}.$$
   - `eos_soft_period2_multiplier_eq` 与 `eos_soft_period2_stable_iff`：由两步链式法则算得 $(\Phi \circ \Phi)'(c + r) = (3 - 8/(\eta a))^2$，故该周期-2 EoS 极限环线性稳定（$|(\Phi \circ \Phi)'(c + r)| < 1$）当且仅当
     $$\frac{2}{\eta} < a < \frac{4}{\eta}.$$

---

## 三、四堵形式化壁垒（`Wall 1–4`）与双非蕴涵边界（`验 ⊭`、`独 ⊭`）

*核验回执（[`EdgeOfStabilityWalls.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/EdgeOfStabilityWalls.lean)）：**`17` 条定理、`31` 条声明（`70` 个环境常量），仅 Mathlib 标准公理，`0` 警告**；归档于 [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json)（`sha256: d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`）。*

每条正面 EoS 定理均强依赖具体结构前提（软化非硬化、光滑可微、主特征间隙隔离与训练-部署耦合）。`EdgeOfStabilityWalls.lean` 证出四堵反例壁垒与两条内核非蕴涵边界：

1. **Wall 1——硬化超二次爆炸壁垒（`eos_hardening_cubic_blowup_wall`）：**
   在硬化势 $L_{\mathrm{hard}}(x) = \frac{a}{2}(x - c)^2 + \frac{\gamma}{4}(x - c)^4$（$a > 2/\eta$，$\gamma > 0$）上，曲率随偏离反而增大，迫使 $|\Phi(x) - c| \ge (\eta a - 1)|x - c|$ 且 $\eta a - 1 > 1$，因此对一切 $x_0 \ne c$ 均指数发散，无法自稳定。
2. **Wall 2——含偏置 ReLU 非光滑折点壁垒（`eos_nonsmooth_relu_kink_wall`）：**
   对 $\mathrm{relu}(t) = \max(0, t)$，其在 $0$ 处不可微；含偏置 ReLU 平方损失 $L(b) = \frac{1}{2}(\max(0, b) - 1)^2$ 满足 $\neg \mathrm{DifferentiableAt}\ \mathbb{R}\ L\ 0$，直接驳倒跨越激活折点时 $C^2$/$C^3$ Hessian 锐度与三次 Taylor 展开前提。
3. **Wall 3——周期-2 极限环锁死严格正损失壁垒（`eos_period2_limit_cycle_traps_positive_loss_wall`）：**
   在 $L_{\mathrm{soft}}$ 的稳定 EoS 窗口 $2/\eta < a < 4/\eta$ 内，若从 $x_0 = c + \sqrt{\eta a / 2 - 1}$ 出发，则对所有 $t \in \mathbb{N}$ 恒有 $L_{\mathrm{soft}}(\Phi^t(x_0)) = \frac{a}{2}\log(\eta a / 2) > 0$：EoS 稳定并不意味着收敛至零损失。
4. **Wall 4——非耦合 OOD `FiberSplit` 盲区壁垒（`eos_flatness_blind_to_uncoupled_ood_fiber_wall`）：**
   复用 `Becoming.Kernel.Modal`（`FiberSplit`、`fiberSplit_refutes_reads_off`、`fiberSplit_refutes_closed_cert`），以具体 EoS 平坦见证 `![1, 0]` 与 `![1, 1]` 证明：任何仅经由训练流形可观测量判定的平坦度选择器或证书，均结构性失明于非耦合的分布外（OOD）谓词。
5. **模世之界（`验 ⊭`，`eos_prefix_twin_cannot_certify_asymptotic_wall`）：**
   经 `agree_refutes_closed_cert` 证明：有限长度的平稳训练日志永不能替全局渐近稳定性签发证书。
6. **律义之界（`独 ⊭`，`eos_evaluative_non_entails`、`eos_evaluative_witness_non_entails`）：**
   经 `ParamIndep.cannot_entail` 证明：任何 EoS 动力学、锐度阈值或 Central Flow 方程均不蕴含规范评价准则或安全目标。
7. **统合记录（`eos_SLB4Synthesis`、`eos_slb4_synthesis`）：**
   以具名结构将全部正面 EoS 机制（`EdgeOfStabilitySelfStabilization`、`NonHomogeneousDiscreteEoS`）、四堵壁垒与双非蕴涵边界统合为一。

---

## 四、预注册实证实验台（`用 ▷`，`experiments/slb4-eos-lab/`）

*核验回执：**`13/13` 单元测试通过（`94.03s`，`-B -O -W error`）且 `run_lab.py --check` 返回 `all_passed: true`（`protocol_id: SLB4-EOS-LAB-v1`），详见 [`RESULTS.json`](../../../experiments/slb4-eos-lab/RESULTS.json)。***

所有数值实验均在运行前于 [`PREREGISTRATION.md`](../../../experiments/slb4-eos-lab/PREREGISTRATION.md) 预注册，并以纯 Python 标准库（[`run_lab.py`](../../../experiments/slb4-eos-lab/run_lab.py)）确定性复现：

| 预注册预测 | 测试体系与机制 | 预注册判据 / 定位 | 实测结果（`RESULTS.json`） |
|---|---|---|---|
| **P1** | 3D 耦合三次动力学 `(x, z₁, z₂)` + 光滑含偏置两层 `tanh` MLP（`d=25`） | 渐进锐化至 `S ≈ 2/η`、振荡自稳定，时间平均方差匹配 Central Flow 理论值 `σ² ≈ -2⟨∇S, ∇L⟩/‖∇S‖²` | **通过** — P1a（`η=0.1`、`2/η=20.0`）：从 `5.0` 锐化至 `20.2667`（误差 `1.33%`）、`100%` 符号翻转、`σ²_emp=0.2675` vs `σ²_CF=0.2800`（误差 `4.45%`）。P1b（`η=1.25`、`2/η=1.60`）：`2/3` 种子满足全部严格判据（`S1_post=1.5972, 1.6054`，CF 偏差 `20.1%, 9.2%`）；种子 2 初值略超 `0.7·(2/η)`（`1.1215 > 1.12`）但仍稳定于 `1.5365`（CF 偏差 `30.3%`） |
| **P2** | 精确软化势 `L_soft`（`c=1.5, η=1.0`）跨 `2/η < a < 4/η` 与 `a > 4/η` | `4/η` 以下收敛至精确半径 `r = √(ηa/2 - 1)` 与正损失 `(a/2) log(ηa/2)`；超过 `4/η` 后周期-2 失稳 | **通过** — `a ∈ {2.4, 3.0, 3.6}` 与精确 `r_exact`、`loss_exact` 误差 `≤ 1.33e-15`；`a ∈ {4.3, 5.2, 5.5}` 全部脱离 `c ± r`（`a=4.3` 非对称 2-周期 `dev=0.3094`，`a=5.2` 4-周期，`a=5.5` 200-簇混沌区，经验 Lyapunov 指数 `+0.2004`） |
| **P3（Wall 1）** | 硬化四次势 `L_hard`（`γ=0.25, η=1.0, a ∈ {2.2, 2.5, 3.0} > 2/η`） | 每步严格满足指数级扩张下界 `|x_t - c| ≥ (ηa - 1)^t |x_0 - c|` | **通过** — 全部 3 组 `a` 在每一步均验证下界成立（损失放大倍数 `3.45e11`–`1.06e101`） |
| **P4（Wall 2）** | 含偏置 ReLU 1D 折点与单神经元跨越 `w x + b = 0` | 有限差分曲率在折点处发散跳变；穿越折点时有效锐度不连续跃迁 | **通过** — 1D 中心二阶差分以 `-1/h` 发散（`h=1e-5` 时 `-99999.5`，单侧跳变 `1.0`）；神经元 GD 于第 `7` 步跨过折点，锐度跃迁 `ΔS = 0.1222` |
| **P5（开放前沿探针）** | 较宽含偏置 `tanh` MLP（`m=10, d=41`）配 `η=1.32`（`2/η=1.5152`） | 探测 `≥ 2` 个 Hessian 特征值同时越过 `2/η` 的区域（`mixed_or_open`） | **探针触达通过（`mixed_or_open`）** — `3/3` 种子均使 `≥ 2` 个特征值同时越过 `2/η`（最大同时越界数 `2, 2, 3`）；`2` 个种子保持有界（`loss_final = 0.0520, 0.0606`，单模 CF 偏差 `41.3%, 17.3%`），种子 3 在第 `10` 步发散（`loss = 5.55e6`） |
| **P6（Wall 4）** | 两个训练损失与 Hessian 完全一致的 EoS 平坦模型（`S ≤ 2/η`） | 在非耦合 OOD 分布偏移上出现 `100%` 对 `0%` 的完全分裂 | **通过** — 两者均满足 `S = 1.0 ≤ 4.0`、`train_loss_diff = 0.0`、`train_hessian_linf_diff = 0.0`、`train_accuracy = 1.0`，但在 OOD 上分裂为 `100%` vs `0%`（`ood_accuracy_split = 1.0`） |

---

## 五、深度学习中仍未闭合的开放前沿（诚实标注）

遵循规则 2 与 `验 ⊭`，`SLB4` 明确界分“今日数学已严格闭合”与“深度学习中依然开放”的边界：

1. **全局任意深度非光滑 EoS：** 将局部 $C^3$ 单步自稳定推广到含分段线性 ReLU/LeakyReLU 折点及非 Lipschitz 曲率跃变的多层深度网络（受 `Wall 2` 阻断）。
2. **多特征值同时越界与高维谱混沌：** 当多个 Hessian 特征值缺乏谱隙地同时跨越 $2/\eta$ 时的全局收敛与分布描述（已在 `P5` 作为开放探针实测）。
3. **Mini-batch 随机噪声与 Adam / 动量自适应预处理的耦合：** 将确定性大步长自稳定与各向异性小批量方差及 Adam 自适应二阶矩缩放严格耦合。
4. **从 EoS 平坦度无条件推出 OOD 泛化：** 由 `Wall 4`（`FiberSplit`）可知，若无额外结构耦合或主动探针约束隐藏纤维，单靠平坦度或训练轨迹永远无法决定非耦合 OOD 表现。

---

## 六、可复现核验与全仓门禁状态

- **Lean 包（`statistical-learning-bounds`，`--with-tampers`）：** **通过**（`17` 个模块、`263` 条定理、`423` 条声明；`SLB4` 新三模块合计 `48` 条定理 / `87` 条声明 / `189` 个环境常量；`tamper_count = 27` 全部通过，`0` 警告，`0` 自定义公理；[`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json) SHA-256 `d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`）。
- **实证实验台（`experiments/slb4-eos-lab/`）：** **`13/13` 单元测试通过（`94.03s`，`-B -O -W error`），`run_lab.py --check` 返回 `all_passed: true`**（`RESULTS.json`）。
- **全仓门禁：** 已在 `theories-fork-20261208-2256-32a5a63a` 上运行（`EXACT_LEAN=0 check_periphery.py --check-stale`、`test_lean_manifest_sync`、`test_anti_drift_gates`、`test_duplicate_theorems`、`board.py check`、`papers/verify_collection.py --gate`、`research.py links` 与 `experiments/slb4-eos-lab` 单元测试）；`living-lenses.json` 按 `HC1` 规范保持原状未动。
