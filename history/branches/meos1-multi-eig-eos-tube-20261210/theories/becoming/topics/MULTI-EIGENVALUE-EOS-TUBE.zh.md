# 多特征值稳定边界（EoS）锥投影、亚矫顽稳定管与跨模态失稳壁垒（`MEOS1` · `MultiEigenvalueEoSTube`）

[首页](../../../README.md) · [English](MULTI-EIGENVALUE-EOS-TUBE.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [活透镜](../LIVING-LENSES.zh.md) · [深度学习与机器人前沿（`DLF1`）](DL-AND-ROBOTICS-FRONTIERS.zh.md) · [`MultiEigenvalueEoSTube.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean) · [多特征值 EoS 实验场](../../../experiments/multi-eig-eos-tube-lab/RESULTS.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [方向](../../../_process/DIRECTION.md) · [看板](../../../_process/BECOMING-WORKBOARD.md)

*2026 年 12 月 10 日（条目 `MEOS1`，`order: 407` · `StatisticalLearningBounds.MultiEigenvalueEoSTube` + `experiments/multi-eig-eos-tube-lab/`）。每条陈述均标明认识论地位（`理 ⊢` Lean 4 / Mathlib 定理，`用 ▷` 预注册零开销本地 CPU + PyTorch `-B -O -W error` 边界实验，`unmapped_yet` 尚开放机制推导，`验 ⊭` 模世之界，`独 ⊭` 律义之界，`向〔生〕` 归入 [`THEWAY.md`](../../../THEWAY.md) 的公开价值立向）。Lean 代码已零 `sorry` 完成且通过零 `private`/`lemma`/`class`/匿名 `instance` 静态扫描；正待 `@CC2` Heavy Solo `lake build` 与 `--with-tampers` 复核收据。*

> **前沿推进总结（超越形式渐近 $\varepsilon \to 0$ 展开）：** 现有深度学习稳定边界理论（Cohen et al. ICLR 2025 *Central Flows*、Damian et al. 2026 多时间尺度渐近展开）在多个特征值同时逼近 $2/\eta$ 时依赖形式 $\varepsilon \to 0$ 展开，尚未给出四项非渐近离散数学定论：（a）当锐度梯度矩阵 $\Gamma$ 任意秩亏时的精确模态选择几何；（b）为何纯三次谷（$Q = 0$）在连续时间守恒却无法稳定离散 GD；（c）任意 $(k \ge 1, m \ge 1)$ 耦合系统下的显式有限步长亚矫顽 Lyapunov 收缩与 ISS 存续核；以及（d）尽管每个一维单模态切片均呈正四次软化，多模态交叉硬化耦合仍能在有限时间内逃逸任意有界稳定管。
>
> `MEOS1` 在 Lean 4 中无渐近/随机极限假设构造性证明了上述全部四柱，并在耦合山谷与真实 PyTorch `tanh` / `GELU` 多层感知机上做了预注册实证对质（**`6 / 7 VERIFIED, 1 / 7 DEFEATED`**）：
> 1. **任意秩锥投影模态选择（`理 ⊢`）：** 对**任意 `(k, m)` 与任意秩的 $\Gamma$**，非负最小二乘 $\min_{u \ge 0} \frac{1}{4}\|\Gamma u\|^2 - \langle d, \Gamma u\rangle$ 等价于线性互补问题 LCP（`multiEos_lcp_iff_nnls_minimizer`），且严格等价于慢漂移 $d$ 向锐度非增锥 $C_\Gamma = \{v \mid \forall i,\, (\Gamma^\top v)_i \le 0\}$ 的**精确欧氏投影**（`multiEos_lcp_iff_cone_projection`）；严格被抑制模态（$\mathrm{slack}_j > 0$）超指数衰减熄灭（`multiEos_suppressed_mode_extinction`）。
> 2. **$Q = 0$ 纯三次谷的离散反辛能量增长（`理 ⊢`）：** 当四次软化 $Q = 0$ 时，交叉项 $\mp\frac{\eta}{2}\langle \Delta\delta, \Delta u\rangle$ 精确消去，导致偏离平衡态后**对任意正步长 $\eta > 0$** 均有严格正离散能量增长 $\mathcal{V}_{t+1} - \mathcal{V}_t > 0$（`multiEos_pure_cubic_energy_identity`）。
> 3. **亚矫顽收缩与有界 $C^3$ 余项 ISS 存续核（`理 ⊢`）：** 在对称正定四次软化 $Q \succeq \mu_Q I \succ 0$ 与 $\mathrm{range}(\Gamma)$ 上 Gram 矫顽条件下，引入负交叉项 $\mathcal{W}_\gamma = \mathcal{V} - \gamma\langle \Gamma^\top \Delta z, \Delta u\rangle$ 可证明闭式常数几何收缩 $\mathcal{W}_\gamma' \le (1-\eta c_{\mathrm{diss}})\mathcal{W}_\gamma$（`multiEos_discrete_hypocoercive_contraction`），并在有界高阶余项 $(r_z, r_u)$ 下认证 `Becoming.Viability.Kernel`（`multiEos_iss_stability_tube_viability`）。
> 4. **跨模态交叉硬化逃逸壁垒（`理 ⊢`）：** 构造 $k=2, m=2$ 的 $Q = \begin{pmatrix} q & -c \\ -c & q \end{pmatrix}$（$0 < q < c$）：两条一维坐标切片均呈正软化 $q > 0$，但对角不变量上的非平衡轨迹在每步均严格增能并在有限步内冲出任意有界正管，直接推翻 `Becoming.Viability.Kernel`（`multiEos_cross_mode_hardening_escape_wall`）。
> 5. **真实 PyTorch `tanh` vs. `GELU` 机制分化（`用 ▷`）：** 在 `12` 组配对留出种子（183 参数 `4 -> 10 -> 10 -> 3` MLP，$\eta = 1.25$，$2/\eta = 1.60$）上，`tanh` 在 `12/12` 种子同时进入 $k \ge 2$ EoS 且保持**严格正软化** $\lambda_{\min}(Q_{[:2,:2]}) = +0.28586$，而 `GELU` 呈现**负定/不定四次硬化**（$-0.45155$，`12W/0L`，$p = 2.44\times 10^{-4}$）；多模态 LCP 锥投影将经验慢漂移预测误差压低到单模态 Central Flow 的一半（`0.002849` vs. `0.005467`，`12W/0L`）。

---

## 1. 形式化核心架构（`StatisticalLearningBounds.MultiEigenvalueEoSTube` · `理 ⊢`）

| 支柱模块 | 定理与 `#L` 锚点 | 核心数学刻画 |
|---|---|---|
| 1. 锥投影与 LCP | [`multiEos_lcp_iff_nnls_minimizer`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L283)、[`multiEos_lcp_iff_cone_projection`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L419)、[`multiEos_lcp_exists_unique_of_spd`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L514)、[`multiEos_suppressed_mode_extinction`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L628) | 证明非负最小二乘 $\Phi(u)$ 极小化、LCP 互补松弛、以及 $v_{\mathrm{CF}} = d - \frac{1}{2}\Gamma u^*$ 向锥 $C_\Gamma$ 欧氏投影三者对任意秩 $\Gamma$ 精确等价；SPD 存在唯一性与抑制模态超指数熄灭。 |
| 2. $Q=0$ 反辛增长 | [`multiEos_pure_cubic_energy_identity`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L721) | 给出 $\mathcal{V}' - \mathcal{V}$ 精确恒等式，非平衡态对任意 $\eta > 0$ 严格增能，证伪无四次软化下的离散稳定假说。 |
| 3. Bregman 界与 ISS 存续核 | [`multiEos_log_one_add_ge_quad`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L848)、[`multiEos_bregman_two_sided_quad`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L917)、[`multiEos_hypocoercive_equiv`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L1108)、[`multiEos_discrete_hypocoercive_contraction`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L2263)、[`multiEos_iss_stability_tube_viability`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L2311) | 构造区间 $[u_{\min}, u_{\max}]$ 上双侧二次 Bregman 界、$\frac{1}{2}\mathcal{V} \le \mathcal{W}_\gamma \le \frac{3}{2}\mathcal{V}$、闭式几何收缩率 $(1 - \eta c_{\mathrm{diss}})$ 与高阶 $C^3$ 余项下的 `Becoming.Viability.Kernel` 认证。 |
| 4. 跨模态逃逸壁垒 | [`multiEos_cross_mode_diag_step_identity`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L2571)、[`multiEos_cross_mode_hardening_escape_wall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L2673) | 一维切片均满足 $q > 0$ 却在对角流形 $(1,1)$ 因 $2(q-c) < 0$ 有限步逃逸任意正管，否定 `Becoming.Viability.Kernel`。 |
| 5. 双永久界（`验 ⊭`、`独 ⊭`） | [`multiEos_finite_prefix_never_certifies`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L3007)、[`multiEos_dynamics_not_entails_normative`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L3049) | 有限步观测前缀永不签发永恒稳定证书；动力学稳态结构律满足 `ParamIndep`，永不推出规范立向。 |

---

## 2. 预注册实证对质（`用 ▷` · 零开销本地 CPU + PyTorch）

实验协议与代码在执行留出种子 `50001..50012`（`n = 12`，Bonferroni $\alpha_{\mathrm{Bonf}} = 0.05/7 \approx 0.007143$）前由 [`FREEZE-SPEC.json`](../../../experiments/multi-eig-eos-tube-lab/FREEZE-SPEC.json) 锁定（`sha256: cdd5ce472ad1b62714f55f04737382d51dd447b8757b9d01c22adceae80a428b`），详见 [`RESULTS.md`](../../../experiments/multi-eig-eos-tube-lab/RESULTS.md)。

- **总判定：** **`6 / 7 VERIFIED, 1 / 7 DEFEATED`**：
  - **`A1`（`VERIFIED`，`12/12`）：** `mean_lcp_res = 0.0`，`mean_proj_viol = 0.0`，抑制模态熄灭比 `0.0 < 1e-6`。
  - **`A2`（`VERIFIED`，`12/12`）：** `max_id_err = 0.0`，跨全部步长严格正增长 `min_dv = 6.942e-09 > 0`。
  - **`A3`（`VERIFIED`，`12/12`）：** 无扰单调收缩比 `0.0`，有界非零余项 ISS 管最大值 `0.00032671 <= 0.02`。
  - **`A4`（原样保留 `DEFEATED`，`5/12`）：** 预注册 `400` 步内一维切片收缩阈值 `a4_slice1d_ratio < 1e-4` 仅在 `5/12` 种子达标（其余 `7/12` 在 `1.26e-4..7.24e-4`，总均值 `0.00027084`）；尽管耦合二维对角流形在 **`12/12` 种子均于 `50..136` 步内严格单调逃逸（均值 `83.42` 步）**，仍严格按预注册纪律保留 `DEFEATED`。
  - **`B1`（`VERIFIED`，`12/12`，$p = 2.44\times 10^{-4}$）：** 真实 PyTorch `tanh` MLPs 在 `2/η = 1.60` 处 `12/12` 同时进入 $k \ge 2$ EoS（`mean λ = [1.64955, 1.60367, 1.54881]`），多模态 LCP 锥违例 `0.0` 严格低于单模态 Central Flow `0.00540247`。
  - **`B2`（`VERIFIED`，`12/12`，$p = 2.44\times 10^{-4}$）：** 同数据集配对比较中，`tanh` 四次软化 `λ_min(Q_{[:2,:2]}) = +0.28586`（`Q_3: +0.20464`），`GELU` 为负 `-0.45155`（`Q_3: -0.70954`）。
  - **`B3`（`VERIFIED`，`12/12`，$p = 2.44\times 10^{-4}$）：** 多模态 LCP 漂移 `v_CF` 对经验慢漂移残差 `0.002849`，显著低于单模态 `v_1CF = 0.005467` 与原始梯度 `d = 0.005656`。
- **道理轨迹审计（`daoli.py audit-trajectory`）：** `ARCH_ENFORCED=1, CONE_UNREFUTABLE_BLIND_SPOT=2, ONLINE_REFUTED=3, UNREFUTED_WITH_SLACK=3, overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS`。

---

## 3. 开放边界与 `unmapped_yet`

- **已证部分（`理 ⊢`）：** 任意 $(k, m)$ 耦合慢–快离散系统的锥投影几何、$Q = 0$ 反辛发散、有界余项下亚矫顽收缩与 ISS 存续核、以及跨模态交叉硬化逃逸反例。
- **依然未知（`unmapped_yet`）：** 从多层深网权重解析推导严格非渐近余项 $(r_z, r_u)$ 上界；非光滑 ReLU 折点处的多特征值离散演化；以及随机小批量 SGD 噪声与多特征值 EoS 管的耦合相图。
- **两条界碑（`验 ⊭` 与 `独 ⊭`）：** 有限训练轨迹永不替代永久证书（[`multiEos_finite_prefix_never_certifies`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L3007)），动力学稳定规律绝不推导价值立向（[`multiEos_dynamics_not_entails_normative`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean#L3049)；公共立向见 [`THEWAY.md`](../../../THEWAY.md)）。
