# 经典极限（$\mathbf{CPTP} \to \mathbf{Stoch} \to \mathbf{Set}/14+2$）、薛定谔–海森堡对偶（`衡`）与无复制 $\Delta$ 下的「`蕴`」与「`同`」

> **定位与认知地板：** 本文为 Deep Comb Probe 研究轨 2（Classical Projection & `衡` Duality）之专题勘探，严格对齐零历史包袱正典 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md)（`域化境合 | 同非凡有 | 动施迭量(零·益·不逾) | 称愿` + 四壁 `理 · 验 · 愿 · 闻`、`子(母) ↔ 蕴`、`和 / 齐同 / 乱`、`归 ∘ 契 ∘ 属`）。全文采用**“地面活水 + 地下岩床”**两层结构，**每一项论断严标认识论地位**：
> - **`[proved]`**：Lean 4 机检已证（逐条明标 `0`-ax `Init` 核 或 Mathlib `3`-ax `Classical.choice / propext / Quot.sound`）；
> - **`[conditional]`**：在显式动力学/物理前提出发成立；
> - **`[argued]`**：跨范畴或跨层结构推演；
> - **`[open]`**：尚未形式化或仍属基础科学未决前沿。
>
> 全文严守两道永久防火墙 **`验 ⊭`** 与 **`独 ⊭`**，并如实暴露所有范式接缝（seams）与反例警诫（caveats），绝不把特例当通则，绝不把条件退化写成无条件派生。

---

## 0. 核心结论总览（Executive Summary）

1. **精确经典投射链是一条“四阶三缝”的下降梯（§1）：** `[proved]` + `[argued]`
   $$\mathbf{CPTP} \;\xrightarrow{\;\text{对角/交换限制}\;}\; \mathbf{CommCPTP} \;\cong\; \mathbf{Stoch}_{\text{diag}} \;\hookrightarrow\; \mathbf{Stoch} \;\xrightarrow{\;\text{Dirac},\,\varepsilon=0\;}\; \mathbf{Det} \;\longleftrightarrow\; \mathbf{14+2}\;(\text{构造核 }\mathcal{C}_0).$$
   其中 **`quantum_broadcastable_iff_commute`**（可广播 $\iff$ 态矩阵交换）、**`l3_commutative_recovers_l2`**（对角等距嵌入）、**`det_copy_natural`**（复制 $\Delta$ 仅在 Dirac 确定核上自然）与 **`lift2_dirac_eps_zero_iff_commuting`**（$\varepsilon=0$ Dirac 商精确坍缩为交换方块）构成可机检骨架；但链条上横亘着**三道绝不可粉饰的真接缝**：① 构造性 `0`-ax `14+2` 核 vs 经典 `Set` / Mathlib `3`-ax `ℝ`/`Quot`；② `Prop` 布尔/构造谓词 vs `[0, 1]` 凸代数效应（`Effect`）；③ `施`（由算子非扰动与子代数对易体 $\mathcal{A}/\mathcal{A}'$ 缩回至边际写隔离再缩回逐点写隔离）与 `量`（由 `χ²₁` / `traceDist` 缩回 `tvDist` 再缩回 `boolScale` 二值离散度量）的结构性改形。
2. **非笛卡尔通道下的 `衡` 与 `蕴`：从共轭伴随到先验依赖的 Petz/Bayes 对偶（§2）：** `[proved]` + `[argued]`
   在 `CPTP` 中，薛定谔–海森堡对偶 $\langle \Phi(\rho), e\rangle = \langle \rho, \Phi^\dagger(e)\rangle$ 使 **`v*`（`Effect.pullback` / `Φ.adjoint`）完好存活**，且保序、保凸与保 `BinaryEffectCompatible`；但因效应空间非布尔、通道非纤维投射，**`14+2` 的无先验双伴随 $\Sigma_v \dashv v^* \dashv \Pi_v$ 普遍消失**，其物理替身是**依赖参考先验 $\sigma$ 的 Petz 转置恢复通道 $\mathcal{R}_{\sigma,\Phi}$**（`petzChannel`，于对角经典核严格退化为 `bayesRecover`，`petz_specializes_to_bayes`）。正本必须铭记 `PetzRecovery.lean` 的**核心反例铁律**：朴素非交换 Pinsker 界 $\frac{1}{2}\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1^2 \le \Delta D$ **在 $2\times 2$ $Z$-退相干上为假**（违例隙 $+0.022164 > 0$），真正成立的是 Barnum–Knill 二次纠缠保真度界与 $\chi^2_1$ Schur 补界（`barnum_knill_petz_bound`、`traceNorm_sq_le_chi2`），以及经典对角域的 `classical_bayes_petz_recovery_bound` / `kl_zero_exact_reversibility`。当不相容可观测量拒绝联合合取时（`pauli_xz_no_joint_povm`），**`同蕴 / 闭蕴 / 裂蕴 / 探蕴`** 与 **`定 / 略 / 缺 / ⊥`** 严格裂解为“通道纤维隐匿”与“非交换语境不相容”双轨。
3. **没有复制对角 $\Delta$ 时的 Lawvere 等同 `同 = Σ_Δ(⊤)`（§3）：** `[proved]` + `[argued]`
   在笛卡尔超教义（`14+2`）中，内部等同由对角态射 $\Delta : X \to X \times X$ 经左伴随生成：$\mathrm{Eq}_X = \Sigma_\Delta(\top)$。在 `CPTP` 中物理复制 $\Delta$ **不存在**（`quantum_broadcastable_iff_commute`），甚至在 `Stoch` 中 $\Delta$ 亦**不自然**（`stoch_copy_not_natural_witness`）。由此逼出一个决定性的本体区分：**元层面的操作不可分辨零点 `{baseDist = 0}`（等价于 `Leibniz` 全效应统计一致与 `IsSeparated`）以及先验依赖的 Petz 充分性/保真度，取代了对象级 $\Delta$-等同**；而能支撑 `同蕴` 与平行可复制 `∧` 的对象级内部 `同 = Σ_Δ(⊤)` **不是最底层的物理原初物，而是沿交换限制与退相干投影经典涌现的范畴结构**。
4. **退相干边界的严格划界：`[conditional]` vs `[open]`（§4）：** `[conditional]` + `[open]`
   `Dephasing` 与 `CommutingBroadcast` 机检证明了：**一旦给定**系统–环境划分与指针基（pointer basis）记录耦合，`recordBranch` 后约化为 `pinch`，非对角相干线性衰减 $(1-t)$，输出落入可广播对角象 `diagState` (`[proved]` + `[conditional]`)；但**为何宇宙从高维 Hilbert 空间选出特定张量分解、`3+1` 维局域商空间与低熵初态，以及有限维 Kraus 框架如何升格至无穷维/相对论场论并自发长出长期稳态活 `子`，依然完全属于 `[open]`**。

---

## 1. 精确经典投射链：$\mathbf{CPTP} \to \mathbf{Stoch} \to \mathbf{Set}/14+2$ 与三道接缝

### 1.1 四阶下降路线图（全链路锚定源码）

```mermaid
flowchart TB
  CPTP["CPTP (quantumBaseNormSpace n, HermMat, Mathlib 3-ax)"] -->|"1. 交换/对角限制: quantum_broadcastable_iff_commute & commutes_with_diagonals_iff_classical"| CommCPTP["CommCPTP (对角态 diagState p / 类型 I n_α=1 中心)"]
  CommCPTP -->|"2. 等距对角桥: l3_commutative_recovers_l2 & kernelToKraus_applyDensity_diag"| Stoch["Stoch (classicalBaseNormSpace U / FinDist & FinKernel, Mathlib 3-ax)"]
  Stoch -->|"3. 确定性 Dirac + ε=0: det_copy_natural & lift2_dirac_eps_zero_iff_commuting"| Det["Det (确定性映射 q : S → Q, 交换方块)"]
  Det -->|"4. 布尔/构造标尺核: lift1_conservative_embedding (0-ax) & WenLi.Laws"| Core["14+2 构造核 C₀ (0-ax Init-only: View, 归∘契∘属, 子↔蕴)"]
```

逐阶精确机制如下：

1. **第一降：$\mathbf{CPTP} \to \mathbf{CommCPTP}$（不可广播之门即对易之门）** `[proved]`（Mathlib `3`-ax）
   - **态级充要判定（`quantum_broadcastable_iff_commute`）：** 在 `CommutingBroadcast.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/CommutingBroadcast.lean#L2821-L2833`) 中，有限维量子态 $\rho, \sigma$ 存在同一 `KrausChannel` 将二者同时无损广播到左右边际，**当且仅当** `Commute ρ.mat σ.mat`。若交换，联合特征基构造出广播通道 `basisBroadcastChannel`（`commuting_density_broadcastable`）；若不交换，通过中点态 $\omega = \frac{1}{2}\rho + \frac{1}{2}\sigma$ 支撑投影上的海森堡乘性域（multiplicative domain）与谱分裂嵌套迫使 $\rho\omega = \omega\rho$ 从而 $\rho\sigma = \sigma\rho$（`commute_of_broadcastable`）。
   - **效应与基级对偶判定：**
     - 在 `SharpCompatibility.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SharpCompatibility.lean#L268-L277`) 中，若至少一侧是锐利正交投影 $P$（Hermitian 幂等），则与任意效应 $e$ 存在 4 元联合表（`BinaryEffectCompatible`）当且仅当 $P$ 与 Riesz 矩阵 `rieszHerm e.form` 对易（`sharp_effect_joint_iff_commute_all`，双方皆锐利时为 `sharp_joint_iff_commute`）。
     - 在 `ClassicalFamilies.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/ClassicalFamilies.lean#L117-L139`) 中，一族包含计算基投影 `basisEffect i` 的效应两两联合相容，当且仅当其中每个效应的 Riesz 矩阵均为对角阵（`joint_with_basis_iff_diagonal`、`family_with_basis_pairwise_iff_diagonal`）；任意两效应皆联合相容当且仅当载体至多为单点集 `Subsingleton n`（`all_pairs_joint_iff_subsingleton`）。
     - 在 `DiagonalImage.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/DiagonalImage.lean#L31-L88`) 中，态 $\rho$ 与所有对角投影 `basisProj i` 对易 $\iff$ 非对角元全零 $\iff$ $\rho = \mathrm{diagState}(p)$ 对唯一经典分布 $p : \mathrm{FinDist}\; U$ 成立（`commutes_with_diagonals_iff_classical`、`diagonal_iff_classical`、`diagState_injective`）。
   - **子代数局部化特例：** 在 `QuantumCommutativeBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumCommutativeBridge.lean#L536-L615`) 中，当类型 I 扇区维数 $n_\alpha = 1$ 时，`localSubalgebra` 等于中心 `centerAlgebra` 且完全交换，且在 $m_\alpha = 1$ 时条件期望 `condExpChannel` 直接坍缩为经典边际分布 `edgeLaw` 的对角矩阵（`commutative_subalgebra_induced_openComponent`）。

2. **第二降：$\mathbf{CommCPTP} \cong \mathbf{Stoch}_{\text{diag}} \hookrightarrow \mathbf{Stoch}$（等距嵌入与四大障碍消解）** `[proved]`（Mathlib `3`-ax）
   - **底空间等距（`l3_commutative_recovers_l2`）：** `QuantumL3.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumL3.lean#L1059-L1085`) 证明 `diagEmbedChannel` 把经典基范数空间 `classicalBaseNormSpace U` 等距嵌入 `quantumBaseNormSpace U`：向量级 `baseSeminorm`（$\ell^1$）严格等于 `traceNormSplit`，态级 `traceDist (diagState p) (diagState q)` 严格等于 `tvDist p q`（亦见 `diagState_traceDist_eq_tvDist`）。
   - **通道提升（`kernelToKraus_applyDensity_diag`）：** `QuantumCommutativeBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumCommutativeBridge.lean#L134-L245`) 把任意有限马尔可夫核 `K : FinKernel U V` 提升为 Kraus 算子 $K_{u,v} = \sqrt{K(u)(v)}|v\rangle\langle u|$，在 `diagState p` 上精确诱导 `diagState (pushKernel K p)`。
   - **四大 Tier +1 量子障碍在 `Stoch`（`ClassicalL2`）中全面归顺：** 在 `SimplexBase.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/SimplexBase.lean#L143-L160`) 与 `ClassicalL2.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels/ClassicalL2.lean#L75-L263`) 中，任意经典效应对皆联合相容（`l2_all_effects_joint_compatible`），投影读出均无扰动（`l2_projective_instrument_nondisturbing`），全态域均守 $|\mathrm{CHSH}| \le 2$（`l2_bipartite_chsh_bounded`；对角量子态亦同，`diagonal_state_obeys_chsh_two`），且全态域均可经 `classicalBroadcastChannel` 普遍广播（`l2_universal_broadcastable`）。
   - **算子结构从 `max` 转为加法 CK：** 在 `QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean#L150-L243`) 中，`lift2_tv_is_lift1_enrichment` 证明总变差使 Lift 2（`Stoch`）同心嵌套于 Lift 1（`realScale`）；同时 `prob_composition_not_fuzzy_max_witness` 证破模糊格幂等复合：两条互斥 $1/2$ 路径经 Chapman–Kolmogorov 合为 $1/2 + 1/2 = 1 \neq \max(1/2, 1/2) = 1/2$。

3. **第三降：$\mathbf{Stoch} \to \mathbf{Det}$（自然复制 $\Delta$ 的消失与复归）** `[proved]`（Mathlib `3`-ax）
   - 在 `Stoch` 整体上，复制核 `copyKernel`（$x \mapsto \delta_{(x,x)}$）**不是自然变换**：`stoch_copy_not_natural_witness`（`QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean#L182-L203`)）以公平硬币 `fairCoinKernel` 证出 $\Delta \circ f \neq (f \otimes f) \circ \Delta$（在 `(true, false)` 上权重 $0 \neq 1/4$）。这意味着：**在 `Stoch` 层把两扇含噪窗口拼为联合观测量，若不显式声明耦合（coupling），只凭边缘分布是不良定义的。**
   - **`det_copy_natural`（自然性复归点）：** 只有把核限制到**确定性 Dirac 像** $x \mapsto \delta_{g(x)}$ 上，复制才重新严格自然：$\Delta \circ \delta_g = (\delta_g \otimes \delta_g) \circ \Delta$（`QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean#L208-L223`)）。
   - **$\varepsilon = 0$ 无损坍缩：** 在 Dirac 核上，`lift2_dirac_eps_zero_iff_commuting`（`QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean#L247-L269`)）证明 `IsEpsApproxQuotient q (δ ∘ next) (δ ∘ nextBar) 0` 严格等价于确定性交换方块 $\forall s\, a,\; q(\mathrm{next}\; s\; a) = \overline{\mathrm{next}}(q\; s\; a)$（正是 `14+2` 中的动态之 `象`！）；`lift2_zero_eps_recovers_exact_quotient` 同时回收边际外科隔离与宏核精确性。

4. **第四降：$\mathbf{Det} \to \mathbf{14+2}$ 零公理构造核（$\mathcal{C}_0$）** `[proved]`（`0`-ax）
   - `lift1_conservative_embedding` 与 `lift1_pullback_natural`（`QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean#L92-L126`)，两项定理自身 `axioms = []`）将离散二值尺度 `boolScale` 保守嵌入 $\mathcal{C}_0$：任意普通映射均满足 `IsScaleDPI`，距离为零当且仅当相等，沿窗口拉回距离严格函子化且不修改窗口本身。
   - 在 `WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`)、`GroupFactorization.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean`) 与 `ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`)（全包核心 `0`-ax）中，窗口 `View`（`里 → 表`）、`归 ∘ 契 ∘ 属` 第一同构分解（`equivHom_factorizes_gui_qi_shu`）与 `子 ↔ 蕴` 对偶（`zi_coherence_iff_lu_no_split`）遂以纯构造方式自足运作。

### 1.2 必须直面的三道微细接缝（绝不偷渡为无缝等价）

| 接缝编号 | 两侧结构 | 真实数学差异（源码直接揭露） | 对 `14+2` 与统一图谱的含意 |
| :--- | :--- | :--- | :--- |
| **接缝 1：构造性 `0`-ax vs 经典 `Set` / Mathlib `3`-ax** | `14+2`（`WenLi/*`、`Becoming.Kernel.*`，`0`-ax `Init`-only）<br>vs<br>经典 `Set` 与 `OperationalSpace` / `CPTP` / `Stoch`（Mathlib `3`-ax） | ① `WenLi` 商像 `Coim` 用显式 setoid 等价关系 `CoimEq`/`KerRel`，**不用 `Quot`**，且 `QueV` 须给出构造见证对 `Σ_v A b ∧ Σ_v (¬ A) b`（仅 `¬ Π_v A b` 在无排中律 `propext+choice` 下推不出分裂见证）；<br>② `BaseNormSpace.baseSeminorm` 依赖实数 `sInf`，`QuantumOperatorLayer` 与 `FinDist`/`FinKernel` 依赖 `Classical.choice`、`propext`、`Quot.sound`（注意：在 `QuantitativeLift.lean` 中，Lift 1 的 `boolScale`、`discreteDist`、`pullDist`、`lift1_conservative_embedding` 与 `lift1_pullback_natural` 自身均为 `axioms: []` 的 `0`-ax 声明；3 公理自 Lift 2 的 `realScale` / `tvQuasiDist` / `copyKernel` 及 `lift2_*` 定理才正式进入）；<br>③ `Becoming/Dephasing.lean` 存在 `0`-ax 整数二分支退相干碎片（`recording_reduces_to_dephase`），由 `Dephasing.lean` 的 `recording_reduces_to_pinch` 投进 `3`-ax 复矩阵。 | `14+2` 处于 **$\mathbf{Det}$ 的构造性子核**，而非带排中律与选择公理的经典 `Set`；`CPTP → Stoch → Det` 的终点先到带 `3`-ax 的 `Det(ℝ/Bool)`，再经退去实数与经典商，才对接上 `0`-ax `14+2`。 `[proved]` + `[argued]` |
| **接缝 2：`Prop` 谓词 vs `[0, 1]` 凸效应（`Effect`）** | `WenLi.Laws` 谓词 `Inner → Prop`<br>vs<br>`BaseNormSpace` 的 `Effect B` | ① `Effect` 是实值线性泛函 `form : V →ₗ[ℝ] ℝ` 满足 $0 \le \mathrm{form}(x) \le \mathrm{trace}(x)$，在态上取值于 $[0, 1]$（`Effect.eval_bounds`）；<br>② 即使在**经典** `Stoch`（`classicalBaseNormSpace U`），`Effect` 依然是一般模糊/随机响应权重 `U → [0, 1]`，`l2_all_effects_joint_compatible` 通过乘法 `we u * wf u` 造出联合表；<br>③ 在 `CPTP` 中，非锐利（unsharp）效应**不交换也能有联合表**（`ClassicalFamilies.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/ClassicalFamilies.lean#L285-L293`) `unsharp_joint_without_commuting`：$E = \frac{1}{2}(I + \frac{1}{2}X)$ 与 $F = \frac{1}{2}(I + \frac{1}{2}Z)$ 不交换，却存在正定 4 元联合表 $G(\pm,\pm) = \frac{1}{4}(I \pm \frac{1}{2}X \pm \frac{1}{2}Z)$）。 | 从 `CPTP` 到 `Prop` 需过**两重门**：先靠**锐利投影幂等性**（`P*P=P`）把模糊 $[0,1]$ 效应压到谱投影格，再靠**态坍缩至 Dirac 点质量**（消除概率混合），才回到 `14+2` 的 `Inner → Prop` 二值真假判断。 `[proved]` + `[argued]` |
| **接缝 3：`施` 与 `量` 沿投射链的形变** | `施`（干预/写隔离）与 `量`（耗散/度量标尺）跨 `CPTP → Stoch → Det/14+2` | **① `施` 的形变：** 在 `CPTP` 里，测量与干预无法脱离对易体——测量不相容可观测量必扰动非对易对象（`incompatible_implies_instrument_disturbs`、`luders_nondisturb_iff_commute`），跨子系统写隔离呈现为**对易子代数分割 $\mathcal{A}$ vs $\mathcal{A}'$**（`commutant_drain_blind_to_local`）；降至 `Stoch` 后，投影测量普遍无扰动（`l2_projective_instrument_nondisturbing`），`施` 变为 **分布边际写隔离**（`IsEpsApproxSurgicalQuotient`）；再降至 $\varepsilon=0$ Dirac 核，`lift2_dirac_surgical_isolation_pointwise` 将其精确坍缩为 `14+2` 的**逐点写隔离**（`ModularWriteIsolated` / `ReadoutIsolated`）。<br>**② `量` 的形变：** `BaseNormSpace.baseDist_dpi` 统一统治 `CPTP`（`traceDist`）与 `Stoch`（`tvDist`），两者共用 `realOrderedScale`（`lift2_tv_is_lift1_enrichment`）；量子 $\chi^2_1$ 沿对角退化为经典 Pearson $\chi^2$（`diagState_chi2_eq_pearson`）；但最终若落入 `boolScale` 离散度量（`discreteDist`），量尺退化为仅有“零/非零”的二值分辨，因此 `14+2` 必须保留独立 `OrderedScale`（`(零, 益, 不逾)`）以承接耗散储备余裕与 Zeno 边界（`ScaleUnit.lean`）。 | `施` 与 `量` 并非随经典投影直接消失，而是**各自在四律同心核内完成拓扑换壳**：`施` 从“量子通道干预 + 非扰动障碍”壳换为“写隔离商”；`量` 从“算子迹距 / $\chi^2_1$”壳换为“TV 拟度量”或离散 `OrderedScale`。 `[proved]` + `[argued]` |

---

## 2. 非笛卡尔通道下的 `衡` 与 `蕴`：薛定谔–海森堡对偶与不相容逻辑

### 2.1 $\langle \Phi(\rho), e\rangle = \langle \rho, \Phi^\dagger(e)\rangle$：为何 $v^*$ 存活，而 $\Sigma_v \dashv v^* \dashv \Pi_v$ 瓦解？

在 `14+2`（`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L151-L173`)）中，观察窗 $v : \text{里} \to \text{表}$ 把状态空间切出不交原像纤维 $v^{-1}(b)$，谓词拉回 $v^* Q := Q \circ v$ 自动拥有**无先验**左、右伴随：
$$\Sigma_v A(b) \iff \exists e \in v^{-1}(b),\, A(e), \qquad \Pi_v A(b) \iff \forall e \in v^{-1}(b),\, A(e)$$
（`sigmaV_adj_pullback`、`pullback_adj_piV`，`0`-ax `[proved]`）。

进入 `OperationalSpace` 与 `CPTP` 后，对偶转由线性对偶与 Riesz 表示承担 `[proved]`（Mathlib `3`-ax）：
- **薛定谔–海森堡恒等式：** `Effect.eval_pullback`（`Classicality.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean#L116-L121`)）给出 `(e.pullback Φ).eval s = e.eval (Φ.applyState s)`；在有限维量子矩阵空间上，`riesz_pullback`（`Dephasing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/Dephasing.lean#L66-L73`)）与 `Φ.trace_adjoint_eq` 给出精确伴随矩阵表示：
  $$\operatorname{Tr}\bigl(\Phi(\rho)\, E\bigr) = \operatorname{Tr}\bigl(\rho\, \Phi^\dagger(E)\bigr), \qquad \mathrm{rieszHerm}(e.\mathrm{pullback}\; \Phi) = \Phi^\dagger(\mathrm{rieszHerm}\; e).$$
- **$v^*$（`Effect.pullback`）的存活：** 海森堡拉回 $\Phi^\dagger$ 将 `Effect B₂` 映为 `Effect B₁`，保线性、保正锥、保单位元（$\Phi^\dagger(I) = I$），并且**严格保持联合相容性**：`binaryEffectCompatible_pullback` 与 `jointPOVMCompatible_pullback`（`Classicality.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean#L235-L247, L860-L871`)） `[proved]`。
- **$\Sigma_v$ 与 $\Pi_v$ 为何不再存在？** `[argued]`（由以下 `[proved]` 定理迫出）：
  1. **非布尔/非分配格结构：** 量子效应不构成完备布尔/Heyting 代数；非对易锐利投影甚至无法定义合取 `E ∧ F`（`pauli_xz_no_joint_povm`、`l3_pauli_not_joint_povm_compatible`），因此无法写下不依赖上下文的布尔存在/全称前推。
  2. **相干性与不可逆通道阻塞自由量化：** 若输入效应 $E$ 与通道 Kraus 算子不对易，不存在仅由 $\Phi$ 本身唯一决定的“最弱充分前件”或“最强必要后件”效应；任何把输出态 $\tau$ 拉回输入态空间 $\mathcal{D}(\mathcal{H}_{\text{里}})$ 的“逆向推断”，**必然额外依赖一个参考先验态 $\sigma$**。

### 2.2 替换失落伴随的机制：先验依赖的 Petz / Bayes 恢复及其精确边界

当无先验伴随 $\Sigma_\Phi, \Pi_\Phi$ 缺失时，物理与概率通道的规范逆向拉回由**参考先验 $\sigma$** 索引的 **Petz 转置通道（Petz transpose channel）**给出（`PetzRecovery.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean#L647-L1106`)，Mathlib `3`-ax）：
$$\mathcal{R}_{\sigma,\Phi}(Y) := \sigma^{1/2}\,\Phi^\dagger\bigl(\Phi(\sigma)^{-1/2}\, Y\, \Phi(\sigma)^{-1/2}\bigr)\,\sigma^{1/2}$$
（全秩见 `petzChannel`，缺秩由谱支撑投影与伪逆完备化为 CPTP 的 `petzSupportChannel`）。

在 `PetzRecovery.lean` 与 `QuantumCommutativeBridge.lean` 中，这套非笛卡尔溯因对偶已证成四块精确边界 `[proved]`（Mathlib `3`-ax）：

1. **CPTP 与参考态不动点：** `petz_is_cptp` 保证 $\mathcal{R}_{\sigma,\Phi}$ 合法为量子通道；`petz_fixes_reference` 保证 $\mathcal{R}_{\sigma,\Phi}(\Phi(\sigma)) = \sigma$。在经典对角核 $\mathrm{diagState}(q)$ 与 `kernelToKraus K` 上，**`petz_specializes_to_bayes` 证明 $\mathcal{R}_{\mathrm{diag}(q), \Phi_K}(\mathrm{diag}(r)) = \mathrm{diag}(\mathrm{bayesRecover}\; q\; K\; r)$**，即 Petz 通道严格特化为古典贝叶斯逆推核 $R_{q,K}(y,x) = \frac{q(x)K(x,y)}{(Kq)(y)}$。
2. **代数精确可逆（充分性）条件：**
   - 酉通道 `unitaryChannel` 上全域精确恢复（`petz_unitary_exact_recovery`）；
   - 类型 I 条件期望 $\mathbb{E}_{\mathcal{A}}$ 上，**仅当参考先验 $\sigma \in \mathcal{A}$ 且输入 $\rho \in \mathcal{A}$ 时**精确恢复（`petz_condExp_exact_recovery`）；
   - 一旦通道不可逆且脱离充分子代数（如振幅阻尼 `ampDampHalfChannel`，$\gamma=1/2, \sigma = I_2/2, \rho=|1\rangle\langle 1|$），Petz 明确失效：`petz_ampDamp_nonrecovery_witness` 证出 $\mathrm{traceDist}(\mathcal{R}_{\sigma,\Phi}(\Phi(\rho)), \rho) = 1/3 > 0$。
3. **Barnum–Knill 近最优纠缠保真度界与 $\chi^2_1$ Schur 补控制：**
   - **`barnum_knill_petz_bound`：** 对任意竞争 CPTP 恢复通道 $\mathcal{R}$，
     $$\bigl(F_e(\sigma,\, \mathcal{R}\circ\Phi)\bigr)^2 \le F_e(\sigma,\, \mathcal{R}_{\sigma,\Phi}\circ\Phi)$$
     （缺秩推广为 `barnum_knill_petz_support_bound`）。同时 `barnum_knill_strict_suboptimality_witness` 在比特翻转通道 `bitFlipQuarterChannel`（$p=1/4, \sigma = I_2/2$）上证出严格次优性：$5/8 < 3/4$ 而 $(3/4)^2 = 9/16 \le 5/8$，说明二次界紧致真实而非恒等伪装。
   - **量子 $\chi^2_1$ DPI 与转弯余裕界：** `chi2_data_processing`（$\chi^2_1(\Phi(\rho),\Phi(\sigma)) \le \chi^2_1(\rho,\sigma)$）、`traceNorm_sq_le_chi2`（$4\,\mathrm{traceDist}(\rho,\sigma)^2 \le \chi^2_1(\rho,\sigma)$）与 `continuous_chi2_headroom_margin`（$\chi^2_1$ 控制可观测量偏移与安全余裕），全部绕开谱演算（CFC）与 Lieb 定理直接经 Schur 补证明（含缺秩版 `chi2Support_*`）。
4. **经典 Bayes–Petz 恢复界（对角极限专用）：**
   - **`classical_bayes_petz_recovery_bound`：** 对任意正参考 $q$ 与经典核 $K$，
     $$2\,\mathrm{tvDist}\bigl(p,\, \mathrm{bayesRecover}\; q\; K\; (Kp)\bigr)^2 \le D_{\mathrm{KL}}\bigl(p \,\|\, \mathrm{bayesRecover}\; q\; K\; (Kp)\bigr) \le D_{\mathrm{KL}}(p\|q) - D_{\mathrm{KL}}(Kp\|Kq).$$
   - **`kl_zero_exact_reversibility`：** 当相对熵跌落 $\Delta D_{\mathrm{KL}} = 0$ 时，强迫 $p = \mathrm{bayesRecover}\; q\; K\; (Kp)$（概率版精确可逆充分性），并与 `kl_loss_margin_transfer` 接通可行域风险转移。

> **【关键反例警诫（不可越界，`PetzRecovery.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean#L36-L37`) & `PAPER-ATTACK.md` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/PAPER-ATTACK.md#L251-L260`)）】：**
> 上述 `classical_bayes_petz_recovery_bound` 在非交换 `CPTP` 上**直接推广为 $\frac{1}{2}\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1^2 \le \Delta D := D(\rho\|\sigma) - D(\Phi(\rho)\|\Phi(\sigma))$ 是数学上错误的**！
> - 在 $M_2(\mathbb{C})$ 完全 $Z$-退相干通道下，取旋转态 $\sigma = R(0.2)\mathrm{diag}(0.95, 0.05)R(0.2)^\top$ 与 $\rho = R(1.5)\mathrm{diag}(0.99, 0.01)R(1.5)^\top$，有 $\Delta D \approx 0.357628$，而 $\frac{1}{2}\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1^2 \approx 0.379793$（违例隙 **$+0.022164 > 0$**，已在 `PAPER-ATTACK.md` §4.0a 与 `diagnose_quantum_channel.py` 数值证伪并被故意排除出正向 Lean 声明）。
> - **深层原因：** 非交换情形下未旋转的 Petz 映射不再满足 $D(\rho \| \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))) \le \Delta D$；普适非交换相对熵跌落界需要 Junge–Renner–Sutter 旋转/平均 Petz 映射 $\overline{\mathcal{R}}_{\sigma,\Phi}$ 与 Lieb/CFC/复插值，后者在本仓库当前 Mathlib `.olean` 白名单下显式标为延迟/开放（`PetzRecovery.lean` L37）。因此，**非笛卡尔海森堡 `衡` 与经典 Bayes `衡` 之间隔着一条由非对易旋转相位造成的真裂隙！**

### 2.3 不相容可观测量下的 `同蕴 / 闭蕴 / 裂蕴 / 探蕴` 与 `定 / 略 / 缺 / ⊥` 精确推广

当 $A, B$ 为不相容可观测量（如 `pauliX, pauliZ`，`pauli_xz_noncommuting`）时，`IncompatibleObservables.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean`) 证成三大结构梗阻 `[proved]`（Mathlib `3`-ax）：
1. **无共同本征基：** `noncommuting_no_common_diagonalization`；
2. **无 4 元正半定联合 POVM 表：** `pauli_xz_no_joint_povm`、`l3_pauli_not_joint_povm_compatible`（亦见 `SharpCompatibility.lean`：`sharp_joint_iff_commute`）；
3. **非选择性 Lüders 测量必扰动对方：** `luders_nondisturb_iff_commute`、`noncommuting_luders_disturbs`、`pauli_luders_disturbs_x`（测 $Z$ 将 $|+\rangle\langle +|$ 的 $X$ 期望从 $1$ 砸碎至 $0$），且满足 Robertson 不确定性下界 `robertson_uncertainty`（`pauli_xy_robertson_attained`）。

据此，在一般通道 $\Phi : \mathcal{B}(\mathcal{H}_{\text{里}}) \to \mathcal{B}(\mathcal{H}_{\text{表}})$（或 `PositiveUnitMap`）下，`14+2` 的原像拓扑与五重认知位态得到如下**精确非笛卡尔推广** `[argued]`（全部锚定上述 `[proved]` 定理）：

#### （一）`蕴` 四族谱的精确推广

| 概念 | `14+2` 笛卡尔核（`WenLi/Laws.lean`、`ScaleUnit.lean`、`0`-ax） | `CPTP` 非笛卡尔推广（通道 + 效应代数 + 先验 Petz） |
| :--- | :--- | :--- |
| **`蕴`** | 窗口原像纤维 $v^{-1}(b) = \{e \in \text{里} \mid v(e)=b\}$ | **通道原像凸态切片 $\Phi^{-1}(\tau) := \{\rho \in \mathcal{D}(\mathcal{H}_{\text{里}}) \mid \Phi(\rho)=\tau\}$**（对偶地，由可观测子代数 $\mathcal{A}$ 与其交换体 $\mathcal{A}'$ 构成的微观自由度，$J_\alpha$ 因子） |
| **`同蕴`** | `ViewAgree v x y := (v.proj x = v.proj y)` | **精确同蕴**：$\Phi(\rho_1) = \Phi(\rho_2)$（等价于 $\mathrm{traceDist}(\Phi(\rho_1),\Phi(\rho_2))=0$）；**$\varepsilon$-同蕴**：$\mathrm{traceDist}(\Phi(\rho_1),\Phi(\rho_2)) \le \varepsilon$（由 `abs_effect_diff_le_baseDist` 等价于一切输出效应差距不超 $\varepsilon$） |
| **`闭蕴`** | 静态 `LueV v A`（$A = v^* Q$，`lueV_iff_exact_factor`）；动态 `DynamicXiang` / `ZiMacroCoherent` | ① **可观测量静态闭蕴**：$E \in \operatorname{Im}(\Phi^\dagger)$（存在输出效应 $e'$ 使 $E = \Phi^\dagger(e')$，或 $E \in \mathcal{A}$ 于 $\mathbb{E}_{\mathcal{A}}$）；<br>② **动力学/仪器闭蕴**：$\Phi \circ \mathcal{U} = \overline{\mathcal{U}} \circ \Phi$，或 Lüders 仪器对 $B$ **无扰动**（`luders_nondisturb_iff_commute`：$[P_k, B]=0$），或 $\mathcal{R}_{\sigma,\Phi}(\Phi(\rho))=\rho$（**Petz 充分性**，`petz_condExp_exact_recovery`） |
| **`裂蕴`** | `QueV v A b`（$\exists e_1, e_2 \in v^{-1}(b),\; A e_1 \wedge \neg A e_2$） | 分裂为**两类不可混淆的非笛卡尔裂口**：<br>① **纤维隐匿裂蕴（State/Subalgebra Split）**：$\Phi(\rho_1)=\Phi(\rho_2)$ 而 $\operatorname{Tr}(E\rho_1)\neq \operatorname{Tr}(E\rho_2)$（如 `commutant_drain_blind_to_local`，或边际相同而纠缠违背 CHSH）；<br>② **非对易语境裂蕴（Incompatibility Split）**：对 $[P, Q]\neq 0$，**同一态上根本不存在联合分布**（`¬ BinaryEffectCompatible`），测 $P$ 的真实物理动作（`ludersChannel`）必撕裂 $Q$ 的分布（`noncommuting_luders_disturbs`） |
| **`探蕴`** | `ProbeSubst` 沿更细窗 `RefinesView` 无扰消债（`queV_debt_probe_discharges`） | ① **拓展子代数界面** $\mathcal{A} \hookrightarrow \widetilde{\mathcal{A}}$ 治盲（`widening_subalgebra_heals_blindness`）；<br>② **带反作用的语境选择仪器**：对不相容对 $(P, Q)$，只能选择其一作介入测量（承担 `incompatible_implies_instrument_disturbs` 物理扰动代价 `施`），或若欲保留量子相容性则退让为**非锐利弱测量**（`unsharp_joint_without_commuting`）并辅以先验 Petz 溯因 $\mathcal{R}_{\sigma,\Phi}$ |

#### （二）`定 / 略 / 缺 / ⊥` 在 `CPTP` 下的精确推广（针对目标效应 $E$ 或效应对 $(E, F)$ 于输出态 $\tau$）

- **`定`（Grounded Truth）：**
  - *单效应*：$\Phi^{-1}(\tau) \neq \emptyset$ 且对一切 $\rho \in \Phi^{-1}(\tau)$ 均有 $\operatorname{Tr}(E\rho) = 1$（当 $E = \Phi^\dagger(e')$ 且 $\operatorname{Tr}(e'\tau)=1$ 时成立；在无通道退化即 $\Phi = \mathrm{id}$、$\tau = \rho$ 时，即 $\rho$ 落入 $E$ 的 $+1$ 本征子空间）；
  - *联合对 $(E, F)$*：必须额外满足 `BinaryEffectCompatible`（若皆锐利则 $[E, F] = 0$）且联合 4 元表的 `(true, true)` 单元在 $\Phi^{-1}(\tau)$ 上恒取 $1$。
- **`略`（Safe Omission / `LueV`）：**
  - 对单效应 $E$：$E \in \operatorname{Im}(\Phi^\dagger)$（在 $\mathbb{E}_{\mathcal{A}}$ 下即 $E \in \mathcal{A}$），此时任何仅发生在 $\ker(\Phi)$ 或交换体 $\mathcal{A}'$ 上的微观扰动不改变 $E$ 的期望值（`luders_preserves_measured`、`commutative_subalgebra_induced_openComponent`），可以安全省略；
  - 对仪器过程 $I$：当且仅当 `InstrumentNonDisturbing`（即被测效应族与关切效应 $f$ 对易）时，测量过程对 $f$ 属于 `略`。
- **`缺`（Blindness / Debt / Unsharp Indeterminacy）：**
  - 在 `CPTP` 中，`缺` 精确呈**三重结构**：
    1. *纤维盲区 `缺`*：存在 $\rho_1, \rho_2 \in \Phi^{-1}(\tau)$ 使 $\operatorname{Tr}(E\rho_1) \neq \operatorname{Tr}(E\rho_2)$（如 `commutant_drain_blind_to_local`）；
    2. *语境不相容 `缺`*：对非对易锐利对 $(P, Q)$，因 `pauli_xz_no_joint_povm`，合取命题“`P=1` 且 `Q=1`”甚至没有算子载体（无联合效应可言），一旦测出 $P$，$Q$ 便必然沦为结构性 `缺`；
    3. *凸概率中间值 `缺`*：当效应 $e$ 为非锐利 POVM 或态处于叠加态（如在 $|+\rangle$ 上测 $Z$ 得 $1/2 \in (0, 1)$）时，单一结果既非 `定` ($1$) 亦非 `FalseV` ($0$)，仅给出 $[0,1]$ 期望分布，须由外加信息或重复制备/统计逼近，且永受 `验 ⊭` 约束。
- **`⊥`（`EmptyV` 过约束空纤维 vs `FalseV` 证伪反例）：**
  - *`EmptyV`（过约束 `⊥`）*：$\Phi^{-1}(\tau) = \emptyset$（声称的输出 $\tau$ 不在 $\Phi$ 的正定值域内），或要求一个量子态实现违背量子联合表/Tsirelson 界的边缘分布（如在 `pauli_xz_no_joint_povm` 意义下索求同时赋予 $X, Z$ 锐利联合分布的 4 元 PSD 表，结构本身为空集 $\emptyset$）；
  - *`FalseV`（证伪 `⊥`）*：$\Phi^{-1}(\tau) \neq \emptyset$ 且对一切 $\rho \in \Phi^{-1}(\tau)$ 均有 $\operatorname{Tr}(E\rho) = 0$（即全部兼容微观态均正交于 $E$ 的支撑）。

---

## 3. 杀手级问题：没有复制对角 $\Delta$ 时，Lawvere 等同 `同 = Σ_Δ(⊤)` 往何处去？

在笛卡尔超教义（Cartesian Hyperdoctrine）中，Lawvere 揭示了一阶逻辑等同（equality）的本质：它不是额外硬塞的公理，而是沿着对角态射 $\Delta : X \to X \times X$（$x \mapsto (x, x)$）对真值 $\top_X$ 取存在量词（左伴随）：
$$\mathrm{Eq}_X \;:=\; \Sigma_\Delta(\top_X) \quad \Longleftrightarrow \quad \bigl(\forall \phi : X \times X \to \Omega,\; (\Delta^* \phi \ge \top_X) \;\text{的泛性质}\bigr).$$
在 `14+2` 核中，`同`（$=$）与 `合`（$\times$）、`有`（$\Sigma_v$）相互咬合，直接支撑 `ViewAgree`（`同蕴`）与替换律 `Eq.rec`（`descentTransport`，`WenLi/Laws.lean`）。

然而，**一旦进入 `CPTP`（甚至 `Stoch`），对角 $\Delta$ 本身崩解了**：
1. 在 `CPTP` 中，`quantum_broadcastable_iff_commute`（`CommutingBroadcast.lean`）与 `l3_no_universal_broadcasting_via_operational_dpi`（`QuantumL3.lean`）证明**不存在把任意未知态 $\rho$ 映为双边际均等于 $\rho$ 的 CPTP 通道 $\Delta : \mathcal{D}(\mathcal{H}) \to \mathcal{D}(\mathcal{H} \otimes \mathcal{H})$**——既无物理拷贝算符，亦无普适的“内部全态判等效应”`Eq ∈ Effect (B ⊗ B)` 能在单次测量中精确判定两份未知混合态是否相等（即便是 SWAP 测试 $\operatorname{Tr}(\mathrm{SWAP}\, (\rho \otimes \sigma)) = \operatorname{Tr}(\rho\sigma)$ 也仅在纯态时满足 $\operatorname{Tr}(\rho\sigma)=1 \iff \rho=\sigma$，对一般混合态 $\operatorname{Tr}(\rho^2) < 1$ 完全失效）。
2. 甚至退一步到经典概率 `Stoch`，`stoch_copy_not_natural_witness`（`QuantitativeLift.lean`）也证出 `copyKernel` **不是自然变换**（$\Delta \circ f \neq (f \otimes f) \circ \Delta$），从而 `Stoch` 只是一个**非笛卡尔 Markov 范畴**：对象上虽可硬写 $(x, x)$ 记号，但该记号无法与随机映射交换，无法像笛卡尔范畴那样自动支撑普遍的 Lawvere 对角替换！

### 3.1 `CPTP` 中究竟是什么取代了 `同`？

在无 $\Delta$ 的操作/量子基底上，`同` 分裂为四个非等价的精确替代概念（均已在仓库源码中显式落位）：

1. **操作不可分辨零点（`baseDist ρ σ = 0` / `traceDist ρ σ = 0`）— 最普遍的“外延同一”替身 `[proved]`：**
   - `quantum_isSeparated`（`QuantumL3.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumL3.lean#L130`)）与 `classical_isSeparated`（`SimplexBase.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/SimplexBase.lean#L85-L92`)）证明：在 `quantumBaseNormSpace` 与 `classicalBaseNormSpace` 上，
     $$\mathrm{baseDist}(\rho, \sigma) = 0 \;\Longleftrightarrow\; \rho = \sigma.$$
   - 结合普适 Helstrom 界 `abs_effect_diff_le_baseDist`（`Classicality.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean#L164-L176`)）：$|e.\mathrm{eval}\,\rho - e.\mathrm{eval}\,\sigma| \le \mathrm{baseDist}(\rho, \sigma)$，可知 **`baseDist = 0` 正是 Leibniz 不可分辨者同一律的物理形式化**：不存在任何允许效应能以非零统计差分辨 $\rho$ 与 $\sigma$。而 `lift1_conservative_embedding`（`QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean#L92-L94`)）证明在 `boolScale` 下 `(discreteDist S).d x y = false ↔ x = y`，直接把这一零点收归为 `=`。
2. **量子散度零点与保真度极值（$\chi^2_1(\rho,\sigma)=0$ / 纠缠保真度 $F_e = 1$）— 定向非对称“重合”替身 `[proved]`：**
   - 当参考 $\sigma > 0$ 时，`traceNorm_sq_le_chi2`（`4 * traceDist² ≤ chi2Divergence`，`PetzRecovery.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean#L2941, L3028`)）强制 $\chi^2_1(\rho, \sigma) = 0 \implies \mathrm{traceDist}(\rho, \sigma) = 0 \implies \rho = \sigma$。
   - 在通道级，纠缠保真度 `entanglementFidelity` $F_e(\sigma, \mathcal{E}) = 1$ 度量通道 $\mathcal{E}$ 在参考 $\sigma$ 支撑上“等同于恒等通道”的程度（也是 `barnum_knill_petz_bound` 优化的目标）。
3. **通道充分性与 Petz 不动点等价（$\mathcal{R}_{\sigma,\Phi}(\Phi(\rho)) = \rho$ 与 $\Phi(\rho_1) = \Phi(\rho_2)$）— 跨尺度“同蕴”替身 `[proved]`：**
   - 向下看，两微观态在通道 $\Phi$ 下是否**不可区分（`同蕴`）**，由 `traceDist (Φ ρ₁) (Φ ρ₂) = 0`（而非可复制的内部 $\Delta$）判定；
   - 向上看，粗粒化通道 $\Phi$ 是否对态族保持**无损重构等同**，由 Petz 充分性 $\mathcal{R}_{\sigma,\Phi}(\Phi(\rho)) = \rho$（`petz_condExp_exact_recovery`）或零 KL 跌落（`kl_zero_exact_reversibility`）刻画。
4. **对易指针子代数上的受限对角 $\Delta_{\mathcal{B}}$（`basisBroadcastChannel`）— 局部恢复的 Lawvere 等同 `[proved]`：**
   - 只有当态被限制在一个共同对易本征基 $\mathcal{B}$ 内时（`commuting_density_broadcastable`），`basisBroadcastChannel` 才存在；此时对角态像 `Set.range diagState` 内部重新拥有自然复制（至 Dirac 层 `det_copy_natural`），Lawvere 的 $\Sigma_\Delta(\top)$ 才得以作为有效宏观构造重启。

### 3.2 本体裁定：`同` 是原初第一性，还是经典涌现？

把上述 `[proved]` 定理放到一起，我们必须作出一个**二元分层、不打糊涂账的精确哲学-数学裁定** `[argued]`：

- **分清两件绝不能混同的“同”：**
  1. **元语言/操作外延意义上的不可分辨同一（`baseDist(ρ, σ) = 0`，等价于 Leibniz `∀ e, ⟨ρ, e⟩ = ⟨σ, e⟩`）：** 在 `CPTP`、`Stoch` 与 `14+2` **全层皆存且不可消去**（由 `quantum_isSeparated`、`classical_isSeparated` 与 `lift1_conservative_embedding` 担保）。在这个最朴素的意义上，“差异为零者即为同”是跨越所有操作基底的**元层公设**（对应 `OrderedScale` 中 `d x y = zero`）。
  2. **对象范畴内部由对角 $\Delta$ 驱动的笛卡尔等同谓词（`同_obj = Σ_Δ(⊤)`，自带自然复制、自由丢弃、可合取交截 `joinView` 与无反作用观测）：** **它在根本物理基底 `CPTP` 中根本不存在**（`quantum_broadcastable_iff_commute`），在 `Stoch` 中也**不自然**（`stoch_copy_not_natural_witness`），**唯有当量子系统通过交换限制/退相干投影至 $\mathbf{CommCPTP} \to \mathbf{Stoch}_{\mathrm{diag}} \to \mathbf{Det}$ 时，对象级 `同 = Σ_Δ(⊤)` 才作为经典涌现结构生成出来！**

**这一裁定对 `14+2` 架构的深远意义：**
它并不推翻 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 的 `14+2` 构造核，而是**给 `14+2` 精准定了位**——`14+2`（特别是带 `同 = Σ_Δ(⊤)` 与 `合 = ×` 的 `WenLi.Laws`）并非宣称“宇宙最底层在 Hilbert/Planck 尺度上是笛卡尔集合范畴 `Set`”，而是**一切经典宏观世界、可控语言推演、有限确定性实验记录与多主体符号共识所必然落居的 `0`-ax 构造性经典商核（$\mathcal{C}_0$）**。在量子更深层，`OrderedScale` 与 `OperationalSpace.Base`（以“度量区分度 `QuasiDist / baseDist`”为底而非以可复制 `Δ` 为底）已经提前预留了无 $\Delta$ 的接口：先有“区分度与信息处理单调收缩（`baseDist_dpi`）”，后有经典极限下零距离聚合出可自由复制的“实体 `同` 与稳定 `名`”。

---

## 4. 退相干的严格认识论边界：`[conditional]` vs `[open]`

为了彻底杜绝“把玩具模型矩阵对角化吹成解释了整个经典宇宙的涌现”，下表严格划分 `Dephasing.lean`、`CommutingBroadcast.lean`、`SubalgebraBoundary.lean` 已证边界与真正悬而未决的开放边界：

| 问题层面 | 已证结果 / 条件机制（源码锚点） | 认识论标签 | 未解决的真缺口 |
| :--- | :--- | :---: | :--- |
| **给定指针基后的退相干数学结构** | ① 完整基 Lüders 通道 `pinch` 把任意密度矩阵压至对角 `diagState (diagDist ρ)`（`pinch_state`、`pinch_range`），将迹距压成总变差（`pinch_traceDist`），且使任意拉回效应联合相容（`pinched_effects_joint`）；<br>② 部分退相干 `partialPinch t` 按 $(1-t)$ 线性抹除同对角态非对角迹距（`partial_same_diag_distance`），而 $Z, X$ 效应仅在 $t=1$ 才联合相容（`partialPinch_zx_joint_iff`）；<br>③ 整数两分支控制态经可逆受控记录 `recordBranch` 后约化为控制阵，数学上**精确等于**基退相干 `pinch`（`recording_reduces_to_dephase` + `recording_reduces_to_pinch`）。 | **`[proved]`** | 无（在有限维与给定 `basisProj` 签名下完全封闭）。 |
| **从“环境记录”到“多观察者经典共识”（Quantum Darwinism 核心机制）** | **若**微观动力学对某个系统–环境划分 $\mathcal{H}_S \otimes \mathcal{H}_E$ 存在针对特定指针基的受控无反作用拷贝记录（`recordBranch` 型相互作用），**且**环境自由度被追踪丢弃（`controlDensity` / `pinch`），**则**系统态被压入互相交换的指针基谱域，且此时（且仅此时）不同环境片段可将该经典信息同时广播给多个宏观观察者（`quantum_broadcastable_iff_commute`、`commuting_density_broadcastable`），同时双体对角态必然守住 Bell 局域极限 $|\mathrm{CHSH}| \le 2$（`diagonal_state_obeys_chsh_two`）。 | **`[conditional]`** | 必须事先假定**哪一个**张量分解 $\mathcal{H}_S \otimes \mathcal{H}_E$、**哪一组**指针基 `basisProj` 以及环境浴初态/相互作用形式。 |
| **为何宇宙自发挑出特定子系统切分与指针基？（Quantum Factorization Problem）** | `CommutingBroadcast.lean` 与 `Dephasing.lean` 中的索引类型 `n`、`basisProj`、`SubalgebraBoundary.lean` 中的 `SectorIdx I J` 均为**外部传入类型参数**；没有任何定理从“裸无穷维 Hilbert 空间 + 哈密顿量 $H$”出发推导出“局域时空格点 + 位置基为何成为自然指针基”。 | **`[open]`** | 基础量子测量理论与量子引力中著名的“优选基 / 张量分解优选”难题。 |
| **为何我们的宇宙涌现为宏观 `(3+1)`D、低纠缠、充满稳态活 `子` 的 `14+2` 经典世界？** | 正如 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md#L163) 所明言：`QuantitativeLift` 与 `QuantumOperatorLayer` 对时空维数不提供先验杠杆；从宏观加密混沌反例仅能给出**条件性**局域窄窗，而**低熵初态（Past Hypothesis）从何而来、高维 Hilbert 空间如何涌现出低纠缠 `(3+1)`D 局域商、以及真实物理化学条件下第一批跨尺度自相似活 `子`（`ScaleUnit`）如何由热力学非平衡流稳定自持**，均超出现有形式系统之外。 | **`[open]`** | 基础物理（量子引力/宇宙学初态）与非平衡生命起源的深层开放前沿。 |
| **有限维 Kraus 模型向无穷维/相对论代数量子场论的推广** | 现行 `CommutingBroadcast`、`SharpCompatibility`、`PetzRecovery` 全部带 `[Fintype n] [DecidableEq n]`；`PetzRecovery.lean`（L37）显式延迟了需 Lieb 凹性与连续泛函演算的普遍 JRS 旋转 Petz 与一般 Umegaki相对熵 DPI；相对论量子场论中的 Type III 冯·诺依曼代数**根本不存在**秩-1 纯投影原子，无法直接使用有限矩阵迹与 `basisProj`。 | **`[open]`** | 虽有 `OperationalSpace/InfiniteDim.lean` 在一般基范数空间上铺垫无矩阵底座，但量子算子代数层的无穷维 Petz 与类型 III 局域代数退相干桥尚未形式化。 |

---

## 5. 地下岩床：全量源码锚点与公理分级总账

> 以下所有路径、声明名与公理等级均逐字核验自仓库源码，零虚构、零混标；相对路径以本文件 [`02-classical-limit-and-heng-duality.md`](./02-classical-limit-and-heng-duality.md) 为基点。

### 5.1 核心文件与公理分级索引

| 模块文件 | 公理等级 | 核心核验声明（Verbatim Identifiers） | 在本文承担之角色 |
| :--- | :---: | :--- | :--- |
| `CommutingBroadcast.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/CommutingBroadcast.lean`) | Mathlib `3`-ax | `commuting_density_joint_basis` (`L30`), `basisBroadcastChannel` (`L86`), `commuting_density_broadcastable` (`L145`), `commute_of_broadcastable` (`L2755`), `no_broadcasting_noncommuting` (`L2810`), `quantum_broadcastable_iff_commute` (`L2821`) | 第一降充要网关：可广播 $\iff$ 交换；无全局 $\Delta$ 铁证 |
| `Dephasing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/Dephasing.lean`) | Mathlib `3`-ax | `pinch` (`L23`), `pinch_apply` (`L27`), `pinch_state` (`L37`), `pinch_range` (`L47`), `pinch_traceDist` (`L59`), `riesz_pullback` (`L66`), `pinch_pullback_matrix` (`L76`), `pinched_effects_joint` (`L84`), `recording_reduces_to_pinch` (`L97`), `partialPinch` (`L105`), `partial_same_diag_distance` (`L120`), `partialPinch_zx_joint_iff` (`L143`) | 指针基退相干、`riesz_pullback` 对偶、$(1-t)$ 相干衰减与 $t=1$ 相容阈值 |
| `Becoming/Dephasing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Dephasing.lean`) | `0`-ax `Init` | `controlDensity` (`L97`), `dephase` (`L101`), `withBlank` (`L120`), `recordBranch` (`L123`), `recording_reduces_to_dephase` (由 `Dephasing.lean:L100` 直接调用) | `0`-ax 整数控制碎片：记录后约化即退相干 |
| `SharpCompatibility.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SharpCompatibility.lean`) | Mathlib `3`-ax | `below_sharp_absorbed` (`L99`), `commuting_effects_joint` (`L181`), `sharp_effect_joint_iff_commute` (`L227`), `sharp_joint_iff_commute` (`L243`), `effect_eq_effectOfMatrix` (`L256`), `sharp_effect_joint_iff_commute_all` (`L268`) | 锐利测量联合相容 $\iff$ Riesz 矩阵对易 |
| `ClassicalFamilies.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/ClassicalFamilies.lean`) | Mathlib `3`-ax | `IsDiagonalEffect` (`L66`), `diagonal_effects_joint` (`L103`), `joint_with_basis_iff_diagonal` (`L117`), `family_with_basis_pairwise_iff_diagonal` (`L131`), `all_pairs_joint_iff_subsingleton` (`L196`), `unsharp_joint_without_commuting` (`L285`) | 与基投影全相容 $\iff$ 对角；**非锐利可不交换而联合相容**（接缝 2 关键见证） |
| `DiagonalImage.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/DiagonalImage.lean`) | Mathlib `3`-ax | `diagDist` (`L19`), `diagonal_iff_classical` (`L31`), `basisProj` (`L50`), `commute_basisProj_iff_offDiag_zero` (`L56`), `commutes_with_diagonals_iff_classical` (`L74`), `diagState_injective` (`L81`) | 对角态即经典 `FinDist` 单射像 |
| `IncompatibleObservables.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean`) | Mathlib `3`-ax | `comm` (`L33`), `pauli_xz_noncommuting` (`L119`), `noncommuting_no_common_diagonalization` (`L128`), `pauli_xz_no_joint_povm` (`L310`), `ludersChannel` (`L350`), `luders_preserves_measured` (`L384`), `luders_nondisturb_iff_commute` (`L395`), `noncommuting_luders_disturbs` (`L510`), `pauli_luders_disturbs_x` (`L523`), `robertson_uncertainty` (`L598`), `luders_classicalProj_diagDensity` (`L911`), `classical_vs_quantum_incompatibility_contrast` (`L937`), `l3_pauli_not_joint_povm_compatible` (`L1019`), `l3_nondisturb_iff_commutes` (`L1031`) | 无联合 POVM、信息–扰动对易刻画、经典 vs 量子不相容对照 |
| `PetzRecovery.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean`) | Mathlib `3`-ax | `petzChannel` (`L647`), `petz_is_cptp` (`L686`), `petz_fixes_reference` (`L698`), `petz_unitary_exact_recovery` (`L712`), `petz_condExp_exact_recovery` (`L1083`), `petz_ampDamp_nonrecovery_witness` (`L1506`), `entanglementFidelity` (`L1625`), `barnum_knill_petz_bound` (`L1962`), `barnum_knill_strict_suboptimality_witness` (`L2106`), `barnum_knill_petz_support_bound` (`L2704`), `chi2Divergence` (`L2864`), `chi2_data_processing` (`L2890`), `traceNorm_sq_le_chi2` (`L2941`), `continuous_chi2_headroom_margin` (`L3042`), `chi2Support_data_processing` (`L3164`), `traceNorm_sq_le_chi2Support` (`L3201`), `classical_pinsker` (`L3527`), `bayesKernel` (`L3543`), `bayesRecover` (`L3567`), `classical_bayes_petz_recovery_bound` (`L3574`), `kl_zero_exact_reversibility` (`L3684`), `kl_loss_margin_transfer` (`L3704`); 注释 `L36–37` 显式记录 `4.0a` 证伪与 `4.0b` 延迟 | 非笛卡尔 `衡` 恢复主阵地 + `0.5‖ρ-RΦ(ρ)‖₁² ≤ ΔD` 反例警诫（细节在 `PAPER-ATTACK.md` §4.0a (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/PAPER-ATTACK.md#L251-L260`)） |
| `QuantumCommutativeBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumCommutativeBridge.lean`) | Mathlib `3`-ax | `diagState` (`L39`), `diagState_traceDist_eq_tvDist` (`L55`), `diagState_chi2_eq_pearson` (`L104`), `kernelToKraus` (`L134`), `kernelToKraus_apply_diag` (`L178`), `kernelToKraus_applyDensity_diag` (`L239`), `petz_specializes_to_bayes` (`L277`), `diagState_prod_isSeparable` (`L451`), `diagonal_state_obeys_chsh_two` (`L499`), `commutative_subalgebra_induced_openComponent` (`L536`) | 量子 $\to$ 古典概率/对角/开放组件全方位退化桥 |
| `QuantumL3.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumL3.lean`) | Mathlib `3`-ax | `HermMat` (`L78`), `quantumBaseNormSpace` (`L100`), `quantum_baseNorm_eq_traceNormSplit` (`L117`), `quantum_isSeparated` (`L130`), `krausPositiveUnitMap` (`L176`), `rieszHerm` (`L365`), `rieszHerm_eval` (`L392`), `l3_chsh_separable_vs_entangled` (`L918`), `pure_uniqueProductMarginal` (`L933`), `l3_no_cloning_zeroQubit_plusState` (`L997`), `l3_no_universal_broadcasting_via_operational_dpi` (`L1014`), `diagEmbedChannel` (`L1028`), `l3_commutative_recovers_l2` (`L1059`), `l3_pauliZ_not_nondisturbing` (`L1119`) | 基范数公理模型 B、Riesz 对偶、无广播 DPI 证明、$L3 \to L2$ 等距恢复 |
| `SubalgebraBoundary.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean`) | Mathlib `3`-ax | `localSubalgebra` (`L57`), `commutant_drain_blind_to_local` (`L2345`), `widening_subalgebra_heals_blindness` (`L2645`) | 量子体内的 `施`/旁道隔离与扩展界面治盲（`探蕴`） |
| `Classicality.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean`) | Mathlib `3`-ax | `Effect` (`L53`), `Effect.eval_bounds` (`L96`), `Effect.pullback` (`L107`), `Effect.eval_pullback` (`L116`), `abs_effect_diff_le_baseDist` (`L164`), `BinaryEffectCompatible` (`L184`), `binaryEffectCompatible_pullback` (`L235`), `OperationalInstrument` (`L265`), `InstrumentNonDisturbing` (`L302`), `binaryEffectCompatible_of_nonDisturbing_binary` (`L339`), `incompatible_implies_instrument_disturbs` (`L382`), `BipartiteComposite` (`L394`), `CHSHBounded` (`L548`), `Broadcasts` (`L706`), `no_cloning_of_product_dist_expansion` (`L735`), `no_broadcasting_of_dist_expansion` (`L753`), `JointPOVMCompatible` (`L820`), `jointPOVMCompatible_pullback` (`L860`), `jointPOVMCompatible_of_nonDisturbing_instrument` (`L902`) | 与矩阵无关的普适操作经典性、Helstrom 界、信息–扰动普遍定理、无广播 DPI |
| `SimplexBase.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/SimplexBase.lean`) & `ClassicalL2.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels/ClassicalL2.lean`) | Mathlib `3`-ax | `classicalBaseNormSpace`, `classical_isSeparated`, `l2_all_effects_joint_compatible`, `l2_projective_instrument_nondisturbing`, `l2_bipartite_chsh_bounded`, `classicalBroadcastChannel`, `l2_universal_broadcastable` | 经典 `Stoch` 模型上四大 Tier +1 障碍全部归顺 |
| `QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean`) | Lift 1 定理 `0`-ax<br>Lift 2 定理 Mathlib `3`-ax | **Lift 1 (`0`-ax `[]`)**：`lift1_conservative_embedding` (`L92`), `lift1_pullback_natural` (`L121`)；<br>**Lift 2 (`3`-ax)**：`lift2_tv_is_lift1_enrichment` (`L150`), `stoch_copy_not_natural_witness` (`L182`), `det_copy_natural` (`L208`), `prob_composition_not_fuzzy_max_witness` (`L228`), `lift2_dirac_eps_zero_iff_commuting` (`L247`), `lift2_dirac_surgical_isolation_pointwise` (`L286`), `lift2_zero_eps_recovers_exact_quotient` (`L306`), `lift2_preserves_boundaries_and_ville_radius` (`L351`) | $\mathbf{Stoch} \to \mathbf{Det} \to \mathcal{C}_0$ 关键接缝：复制不自然 vs Dirac 自然、CK 加法 vs 模糊 `max`、$\varepsilon=0$ 无损回退 |
| `WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`) | `0`-ax `Init` | `View` (`L48`), `ViewAgree` (`L52`), `pullback` (`L68`), `StrictDescent` (`L78`), `descentTransport` (`L84`), `RefinesView` (`L114`), `joinView` (`L125`), `SigmaV` (`L151`), `PiV` (`L156`), `sigmaV_adj_pullback` (`L161`), `pullback_adj_piV` (`L168`), `EmptyV` (`L186`), `DingV` (`L195`), `FalseV` (`L200`), `QueV` (`L205`), `LueV` (`L210`), `lueV_iff_exact_factor` (`L281`), `StepRetired` (`L377`), `DebtTel` (`L407`), `ProbeSubst` (`L426`), `queV_debt_probe_discharges` (`L446`), `wall1_prefix_split_refutes_eternal_cert` (`L471`), `wall2_forgetVal_split_refutes_normative_entailment` (`L500`), `GfpViable` (`L527`), `ModeHom` (`L645`), `StrictQuote` (`L706`), `ge_diagonal_po_ge` (`L718`) | 构造性 `14+2` 核：$\Sigma_v \dashv v^* \dashv \Pi_v$、五重认知位态、`退`、`探` 与两道防火墙 |
| `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`) & `WenLi/GroupFactorization.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean`) | `0`-ax `Init` | `Zi` (`L99`), `zenoDyadicDrawInfiniteRunWitness` (`L351`), `zi_coherence_iff_lu_no_split` (`L392`), `nestedPreimageFactorization` (`L498`), `zi_compose_emerges_macro_zi` (`L780`), `LinSection` (`L1179`); `equivHom_factorizes_gui_qi_shu` (`L243`), `writeIsolated_shu_transfers_law` (`L451`), `writeIsolated_iff_readout_xiang` (`L498`), `ambient_sidechannel_refutes_naive_shu_transfer` (`L535`) | `子 ↔ 蕴` 对偶、Zeno 边界、`归 ∘ 契 ∘ 属` 与写隔离迁律 |
