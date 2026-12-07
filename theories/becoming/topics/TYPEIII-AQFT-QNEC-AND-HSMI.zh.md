# III 型代数量子场论、Borchers–Wiesbrock 半侧模包含、Connes 上链与 QNEC（`CFP11C`）

[主页](../../../README.zh.md) · [English](TYPEIII-AQFT-QNEC-AND-HSMI.md) · [形式化内核 `KERNEL`](../KERNEL.zh.md) · [经纬透镜 `LIVING-LENSES`](../LIVING-LENSES.zh.md) · [`CFP8`（`QuantumFrontierFoundations`）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-frontier-foundations/QuantumFrontierFoundations.lean) · [`CFP9`（`CFP9AnalyticFrontiers`）](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers.lean) · [III 型 QNEC 实验场](../../../experiments/cfp11-typeiii-qnec-lab/typeiii_hsmi_cocycle_lab.py) · [道 `THEWAY`](../../../THEWAY.md) · [测试账本 `TESTS`](../../../TESTS.md) · [方向 `_process/DIRECTION`](../../../_process/DIRECTION.md) · [工作板](../../../_process/BECOMING-WORKBOARD.md)

*2026 年 12 月 7 日（工作项 `CFP11C` · `TypeIIIQNEC` + `experiments/cfp11-typeiii-qnec-lab/`）。每条陈述均标明认识论地位（`理 ⊢` Lean 4 / Mathlib `Std 3` 机检定理、`用 ▷` 纯标准库 `-B -O -W error` 试界场、`验 ⊭` 模世之界、`独 ⊭` 律义之界、`向〔生〕` [`THEWAY.md`](../../../THEWAY.md) 自主公开立场）。*

> **核心结构论断：** 相对论量子场论中的局域代数 $\mathcal{M}(\mathcal{O})$ 普遍为 **III 型（Type III）**冯·诺伊曼因子（`CFP8` / `CFP9`）：任何有限截断下的迹纠缠熵 $S_{\mathrm{vN}}(\Omega^{(N)})$ 均随紫外模式数 $N \to \infty$ 线性发散，使朴素密度矩阵分解失效。经由满足谱条件 $P \ge 0$ 的 **Borchers–Wiesbrock 半侧模包含（HSMI）**仿射代数 $U(t) V(\lambda) U(-t) = V(e^{-2\pi t}\lambda)$、**Connes Radon–Nikodym 上链** $u_s = (D\Psi : D\Omega)_s = \rho_\Psi^{is}\rho_\Omega^{-is}$（及其 KMS 带解析延拓）与 **Araki 相对熵** $S_{\mathrm{rel}}(\Psi \| \Omega; u)$，紫外发散彻底对消：沿零类割面（null cut）的 0 阶 / 1 阶 / 2 阶导数层级——$S_{\mathrm{rel}} \ge 0$、$S_{\mathrm{rel}}' \le 0$（DPI）与 $S_{\mathrm{rel}}'' \ge 0$（QNEC）——保持有限且紫外稳定；进而在 **CLPW** 观察者时钟交叉积正则化（`Type III → Type II`）下，QNEC 与半经典**量子聚焦猜想（QFC）**等价（$S_{\mathrm{rel}}'' \ge 0 \iff S_{\mathrm{gen}}'' \le 0$），且严格独立于 II 型迹归一化常数 `cShift`。同时公开立住四道硬边界：**墙 1**（四维相互作用构造性 QFT 存在性）、**墙 2**（含非零剪切的一般弯曲时空 QFC）、**`验 ⊭`**（有限割面前缀盲区）与 **`独 ⊭`**（律义不推）。

---

## 1. 经纬坐标：`一动 -> P1–P4 × L-physics-geometry`（`公 ⇄`）

在仓库的经纬总图（[`KERNEL.zh.md`](../KERNEL.zh.md) · [`LIVING-LENSES.zh.md`](../LIVING-LENSES.zh.md)）中，`CFP11C`（`TypeIIIQNEC`）直接由母张力 **`一动`（有限立界 ↔ 无界关系网）**在 **`L-physics-geometry`** 透镜内展开：

- **为何 III 型 AQFT 是 `一动` 的几何化：** 在相对论量子场中划出一条锐利的零类割面 $u$，即是在无界真空纠缠网 $\Omega$ 中切出有限区域代数 $\mathcal{M}(u)$。边界附近短波模式跨割面持续纠缠，迫使 $\mathcal{M}(u)$ 落入 III 型（无忠实有限迹），令单个子系统截断熵 $S_{\mathrm{vN}}(N)$ 随 $N$ 线性发散；而跨同一边界比较两态 $\Psi$ 与 $\Omega$ 的关系不变量——Connes 上链 $u_s$ 与 Araki 相对熵 $S_{\mathrm{rel}}$——却能彻底脱去截断依赖。

| 经轴母柱 | 在 `CFP11C`（`L-physics-geometry`）中的角色 | 阻（`阻 ⊥`） | 构（`构 ⊤`） |
|---|---|---|---|
| **P1 · 观与盲（Observation & Closure）** | 有限割面 / 有限前缀观测把不同未来延拓压入同一纤维；`cShift` 与双墙参数均位于观测闭包之外 | 有限割面前缀盲区（`验 ⊭`：$[0, u_{\mathrm{cut}}]$ 上全同而在 $u > u_{\mathrm{cut}}$ 出现 $S_{\mathrm{rel}}'' < 0$）；墙 1、墙 2、`cShift` 与 `生生` 的 `ParamIndep` | Araki 相对熵 $S_{\mathrm{rel}}(\Psi \| \Omega; u)$ 与 Connes 上链 $u_s$ 无需有限迹即可跨边界保真辨别态差异 |
| **P2 · 存与耗（Persistence & Dissipation）** | 嵌套零类割面包含链 $\mathcal{M}(u_2) \subset \mathcal{M}(u_1)$ 沿零类生成元诱导单调耗散 | ANEC 违背（$P$ 含负本征值 $\implies S_{\mathrm{rel}}'' < 0$）；有限截断 $S_{\mathrm{vN}}(N) \propto N$ 线性发散 | 0/1/2 阶导数层级（$S_{\mathrm{rel}} \ge 0$、$S_{\mathrm{rel}}' \le 0$ DPI、$S_{\mathrm{rel}}'' \ge 0$ QNEC）+ KMS 带凸性 + CLPW 广义第二定律（$S_{\mathrm{gen}}' \ge 0$、$S_{\mathrm{gen}}'' \le 0$） |
| **P3 · 合与阻（Gluing & Anti-Scalarity）** | 局域代数与对易子（commutant）粘合，以及弯曲时空横向剪切阻障 | 错位推升（misaligned boost）反模型；弯曲时空剪切（$\sigma_{ab} \neq 0$）破坏 $[K, P] = 2\pi i P$；非交换上链（$[u_s, u_t] \neq 0$） | 非阿贝尔 1-上链粘合 $u_{s+t} = u_s \sigma_s^\Omega(u_t)$、对易子不变性 $\Delta_{\Psi\mid\Omega}^{is}\Delta_\Omega^{-is} = u_s \otimes \mathbf{1}_{\mathcal{M}'}$ 与 HSMI 仿射 Weyl 粘合 |
| **P4 · 展与开（Diagonal & Unfolding）** | 任何有限割面或自由/Powers 逼近均不能穷尽四维相互作用 QFT 或一般弯曲时空 QG | **墙 1**（4D 相互作用 QFT 存在性）与 **墙 2**（一般弯曲时空 QFC）不可由有限/1+1D/HSMI 前提推出 | 显式开放前沿标记（`ParamIndep`、`NEVER_CERTIFIED_BY_FINITE_LOGS = True`），向外部数学物理与实证敞开 |

---

## 2. 与 `CFP8`、`CFP9` 及 `CFP10` 的衔接

`CFP11C` 在不重复造轮子的前提下承接量子基础与时空涌现主线：

1. **承接 `CFP8`（[`QuantumFrontierFoundations.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-frontier-foundations/QuantumFrontierFoundations.lean)）：**
   `CFP8` 建立了无穷维 Haag–Kastler `VonNeumannMicrocausalityNet`、III 型无忠实有限迹定理（`HasTwoSelfOrthogonalIsometries`）、Bisognano–Wichmann 推升-模流对齐及错位壁垒，以及带 `cShift` `ParamIndep` 自由度的 CLPW 交叉积 `Type III → Type II`。`CFP11C` 将该静态与一阶图景推进至 **HSMI 半侧模包含**、**Connes 上链动力学**、**二阶零类割面凸性（QNEC：$S_{\mathrm{rel}}'' \ge 0$）** 与 **CLPW 下 QNEC $\iff$ QFC 等价（$S_{\mathrm{rel}}'' \ge 0 \iff S_{\mathrm{gen}}'' \le 0$）**。
2. **承接 `CFP9`（[`CFP9AnalyticFrontiers.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers.lean)）：**
   `CFP9b` 构造了超有限 Powers $R_\lambda$ $\mathrm{III}_\lambda$ 柱面代数，证明有限切片冯·诺伊曼熵线性发散（`powersCylinder_vonNeumannEntropy_diverges`）与 $N$ 无关的 Araki 相对熵 / DPI 收缩（`arakiRelEnt_localPerturb_eq`），并把 CLPW 接入 1+1D JT 引力 Page 曲线。`CFP11C` 直接复用 `CFP9AnalyticFrontiers`，在增长的 Powers 紫外截断下追踪 Connes 上链 $u_s$ 与完整的 0/1/2 阶 Araki 导数层级。
3. **对接 `CFP10`（`CFP10A` / `CFP10B` / `cfp10-labs`，因 `CFP10` 文件尚未并入当前 `main` 分支，此处仅以编号与文本引用，不放相对路径链接）：**
   `CFP10`（`CFP10A` 因果-度规等价与 Alexandrov 前几何、`CFP10B` 洛伦兹连续体涌现与引力吸引桥）从离散/连续因果序重构光锥、度规体积与经典 Raychaudhuri 聚焦；`CFP11C` 在同一零类全纯汇（null congruence）上补齐**量子物质与模熵侧**：以 HSMI + Connes 上链 + QNEC（$S_{\mathrm{rel}}'' \ge 0$）对接 CLPW QFC（$S_{\mathrm{gen}}'' \le 0$），同时将**墙 2**精准锚定在弯曲时空非零剪切 $\sigma_{ab} \neq 0$ 破坏精确仿射 HSMI 之处。

---

## 3. Lean 4 形式化脊柱（`TypeIIIQNEC` · `理 ⊢`）

[`TypeIIIQNEC`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean) 已在 Lean `v4.30.0-rc2`（`-DwarningAsError=true`，严格标准公理 `["Classical.choice", "Quot.sound", "propext"]`，**`56` 条定理 / `27` 个定义 / `9` 个类型 = `92` 条声明**，**`45/45` `HeadlineContracts.lean`** 全部核验，**`22/22` 反篡改**全部通过，**Gate 2–4 `0` 发现**，[`typeiii-qnec-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/typeiii-qnec-verification.json) SHA-256 `ef7d53a1040ad9d850b385a96540679f8e323ba9ba8d258d2836bd81d31c6f52`）下通过全量编译审计：

| 模块 | 已证明条件定理（`#L` 行锚） | 显式反模型与边界壁垒（`#L` 行锚） |
|---|---|---|
| [`HalfSidedModularInclusion.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/HalfSidedModularInclusion.lean) | Borchers–Wiesbrock 仿射关系 [`affine_borchers_wiesbrock`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/HalfSidedModularInclusion.lean#L308) 与 $L^2(\mathbb{R})$ 驻留见证 [`affineHSMIWitness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/HalfSidedModularInclusion.lean#L450)；谱正性 [`hsmi_anec_positivity`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/HalfSidedModularInclusion.lean#L617) 与模哈密顿量平移 [`hsmi_modular_hamiltonian_shift`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/HalfSidedModularInclusion.lean#L640) | 错位推升破坏精确 HSMI 标度律 [`misaligned_boost_breaks_hsmi_scaling`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/HalfSidedModularInclusion.lean#L689) |
| [`ConnesCocycleAndKMSStrip.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ConnesCocycleAndKMSStrip.lean) | 抽象上链流 [`ConnesCocycleFlow`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ConnesCocycleAndKMSStrip.lean#L55)；矩阵幺正性 [`matrixConnesCocycle_unitary`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ConnesCocycleAndKMSStrip.lean#L209) 与精确非阿贝尔 1-上链律 [`matrixConnesCocycle_law`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ConnesCocycleAndKMSStrip.lean#L230)；Powers $R_\lambda$ 截断无关性 [`powersConnesCocycle_cutoff_independent`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ConnesCocycleAndKMSStrip.lean#L382)；基于 Mathlib `HasDerivAt` 的 KMS 带求和规则凸性 [`kms_strip_sum_rule_convexity`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ConnesCocycleAndKMSStrip.lean#L571) | 对易子不变性与非阿贝尔分离内嵌于 `ConnesCocycleFlow` 与有限柱面 Powers $R_\lambda$ 张量延拓 |
| [`ArakiQNECAndCLPWBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean) | HSMI + ANEC $\implies$ QNEC [`typeIII_qnec_from_hsmi_and_anec`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L133)；调用 `CFP9AnalyticFrontiers` 证明有限 $S_{\mathrm{rel}}''$ 与线性发散 $S_{\mathrm{vN}}$ 共存 [`araki_qnec_finite_while_vn_diverges`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L186)；能动张量 QNEC 等价 [`araki_qnec_iff_stress_tensor_qnec`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L230)；对接 `QuantumFrontierFoundations` 的 CLPW QNEC $\to$ QFC 桥 [`clpw_crossed_product_qnec_to_qfc`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L258) 与 Raychaudhuri 聚焦符号匹配 [`araki_qnec_focusing_sign_matches_raychaudhuri`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L313) | ANEC 违背破坏 QNEC 凸性 [`anec_violation_breaks_qnec_convexity`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L337)；弯曲时空剪切破坏精确 HSMI [`curved_shear_breaks_exact_hsmi`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L405)；III 型迹阻塞对 Araki 存活 [`typeIII_trace_obstruction_vs_araki_survival`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L454) |
| [`TypeIIIQNEC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean) | 联合律束 [`TypeIIIQNECLaw`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L90)、构造定理 [`typeIIIQNECLaw_holds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L108) 与非空驻留见证 [`typeIIIQNECLaw_inhabited`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L135) | **墙 1** [`typeIII_qnec_cannot_entail_4d_interacting_qft_existence`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L164)；**墙 2** [`typeIII_qnec_cannot_entail_general_curved_qfc`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L196)；**`验 ⊭`** [`finite_cut_prefix_cannot_certify_typeIII_qnec`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L217)；**`独 ⊭`** [`typeIII_qnec_evaluative_non_entails`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L239) 与 [`typeIII_qnec_cannot_entail_target`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean#L249) |

---

## 4. 纯标准库数值试界场（`用 ▷`）

配套纯标准库试界场（[`typeiii_hsmi_cocycle_lab.py`](../../../experiments/cfp11-typeiii-qnec-lab/typeiii_hsmi_cocycle_lab.py)、[`test_typeiii_qnec_lab.py`](../../../experiments/cfp11-typeiii-qnec-lab/test_typeiii_qnec_lab.py)）在 `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/cfp11-typeiii-qnec-lab -v` 下 **`8/8` 单元测试全部通过**（`0` 裸 `assert`，`0` 第三方依赖，`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）：

1. **Borchers–Wiesbrock HSMI 代数（`verify_borchers_wiesbrock_hsmi`）：**
   在对数动量坐标 $u = \ln p$（$p = e^u > 0$，$P\phi(u) = e^u\phi(u)$，$U(t)\phi(u) = \phi(u - 2\pi t)$）的 $L^2(\mathbb{R}, du)$ 空间上实现：
   - 谱正性 $\langle \phi, P\phi \rangle \approx 0.2568 > 0$、上半平面解析收缩 $\|V(0.15i)\phi\|^2 \approx 0.9267 < 1.0$、无穷小对易子误差 $\|[K, P]\phi - 2\pi i P\phi\|_{L^2} \approx 2.76 \times 10^{-16}$、幺正误差 $\le 5.55 \times 10^{-16}$、仿射 Weyl 等式误差 $\le 1.90 \times 10^{-16}$。
   - **错位推升反模型**违背误差达 $\approx 0.5980$；**不定号 $P$ 反模型**（$\langle P \rangle \approx -0.2568 < 0$）在上半平面呈指数发散（$\|V(0.15i)\psi_-\|^2 \approx 1.134 \times 10^7$）。
2. **Connes 上链与多格点 Powers $R_\lambda$ 紫外无关性（`verify_connes_cocycle_and_powers_uv`，$\lambda = 0.35$）：**
   - 非对易两比特激发态 $\rho_\Psi$ 相对 $\rho_\Omega = \rho_\lambda^{\otimes 2}$（$s = 0.72, t = -0.48$）：幺正误差 $\approx 1.11 \times 10^{-15}$、真非阿贝尔性（$\|[u_s, u_t]\|_F \approx 0.3781$、$\|\sigma_s^\Omega(u_t) - u_t\|_F \approx 0.4784$）、精确非阿贝尔 1-上链律误差 $\approx 5.94 \times 10^{-16}$、缠结律误差 $\approx 7.02 \times 10^{-16}$，以及 $16 \times 16$ 纯化空间上的对易子不变性误差 $\approx 6.16 \times 10^{-14}$（$\|[u_s \otimes I_4, X']\|_{\max} \approx 2.22 \times 10^{-16}$）。
   - 当总格点数 $N \in \{4, 8, 12, 16\}$（希尔伯特维数 $16 \to 65536$）增长时，$S_{\mathrm{vN}}(\Omega^{(N)})$ 从 $2.2891 \to 4.5782 \to 6.8674 \to 9.1565$ 线性发散，而 $S_{\mathrm{rel}}(\Psi^{(N)} \| \Omega^{(N)}) = 0.253907045237$ 与 $\mathrm{Tr}(\rho_\Omega^{(N)} u_s^{(N)})$ 保持不变（漂移 $\le 7.89 \times 10^{-16}$）。
3. **Araki 相对熵 0/1/2 阶导数层级与紫外稳定性（`verify_araki_qnec_derivative_hierarchy`）：**
   沿零类割面 $u \in [0.1, 1.3]$ 满足 $S_{\mathrm{rel}}(u) > 0$、$S_{\mathrm{rel}}'(u) < 0$（DPI）与 $S_{\mathrm{rel}}''(u) > 0$（QNEC），在 $N \in \{4, 8, 12, 16\}$ 下紫外漂移 $\approx 2.50 \times 10^{-10}$，并由含非平凡 $\Delta S''(u) \neq 0$ 的连续零类射线积分交叉核验。
4. **三组数值反模型（`verify_three_qnec_countermodels`）：**
   - **ANEC 违背：** $P_{\mathrm{indef}}$ 含负本征值 $-1.35$，给出 $\langle P \rangle \approx -1.1881$、负 ANEC 积分 $\int T_{++} dx \approx -0.6606 < 0$，以及 $S_{\mathrm{rel}}''(0.75) \approx -7.4648 < 0$。
   - **弯曲时空剪切：** 零剪切平坦极限下仿射 HSMI 误差 $\approx 6.52 \times 10^{-17}$，而横纵向剪切（`shear_rate = 3.0`）将其破坏至 $L^2$ 误差 $\approx 0.0998$。
   - **有限割面前缀盲区（`验 ⊭`）：** 两态在观测前缀 $[0, 1.0]$ 上局部能流密度与因果区间积分差均严格为 `0.0` 且均满足 $S_{\mathrm{rel}}'' > 0$，但在 $u_{\mathrm{post}} = 1.65$ 处分叉为 $+0.3796$ 对 $-7.4744$（`certified_by_prefix = False`）。
5. **CLPW 观察者时钟正则化（`verify_clpw_qnec_qfc_cshift`，`cShift ∈ {0.0, 2.5, -4.75}`）：**
   数值积分验证 $\tau_c(\hat{\rho}_u) = 1$（误差 $\sim 10^{-15}$）、$S_{\mathrm{rel}}''(u) + S_{\mathrm{gen}}''(u) = 0$ 精度达 $\le 2.19 \times 10^{-10}$（无论在 QNEC 成立支 $S_{\mathrm{rel}}'' > 0 \iff S_{\mathrm{gen}}'' < 0$，还是在 ANEC 违背支 $S_{\mathrm{rel}}'' \approx -8.4817 \iff S_{\mathrm{gen}}'' \approx +8.4817$），且 `cShift` 对 $S_{\mathrm{gen}}'$ 与 $S_{\mathrm{gen}}''$ 的漂移严格为 `0.0`。

---

## 5. 诚实开放边界：墙 1、墙 2、`验 ⊭` 与 `独 ⊭`

- **墙 1 —— 四维相互作用构造性 QFT 存在性（`未证`）：**
  超有限 Powers $R_\lambda$ 因子、有限维矩阵上链、1+1D 自由/手征零类射线及抽象 HSMI 公设，均**不**构造或证明满足 $P \ge 0$ 与 HSMI 的非平凡四维相互作用 Haag–Kastler / Wightman 量子场论（或四维连续 Yang–Mills）的存在性。
- **墙 2 —— 一般弯曲时空量子聚焦猜想（`未证`）：**
  精确仿射 HSMI（$U(t)V(\lambda)U(-t) = V(e^{-2\pi t}\lambda)$）依赖分叉/零类平面 Killing 对称性。弯曲时空剪切反模型已直接展示非零剪切 $\sigma_{ab} \neq 0$ 与一般引力反作用会破坏精确仿射 HSMI；在一般非微扰四维弯曲时空中证明 QFC（$S_{\mathrm{gen}}'' \le 0$ / $\Theta' \le 0$）依然开放。
- **模世之界（`验 ⊭`，`AGENTS.md` 规则 2）：**
  有限割面前缀检验与有限 $N$ 数值试界场（`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）永不替现实系统签发满足 $P \ge 0$、零剪切或永恒 QNEC 的证书。
- **律义之界（`独 ⊭`，`ParamIndep`）：**
  量子模不等式（$S_{\mathrm{rel}}'' \ge 0$、$S_{\mathrm{gen}}'' \le 0$）永不推出任何规范性立向目标（`Becoming.Unrestricted` 或 `生生`）；向〔生〕公开立场独立置于 [`THEWAY.md`](../../../THEWAY.md)。

---

## 6. 本地可复现核验（`AGENTS.md` 规则 7）

```bash
# 1. Lean 4 TypeIIIQNEC 回执、HeadlineContracts（45/45）与反篡改（22/22）：
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error \
  experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/check_typeiii_qnec.py \
  --check-only --with-tampers --jobs 4

# 2. 纯标准库 -B -O -W error CFP11 数值试界场（8/8 单元测试）：
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/cfp11-typeiii-qnec-lab -v

# 3. Markdown 链接核验（与 CFP11C Lean 分支统一检查）：
PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/research.py links --paths \
  theories/becoming/topics/TYPEIII-AQFT-QNEC-AND-HSMI.md \
  theories/becoming/topics/TYPEIII-AQFT-QNEC-AND-HSMI.zh.md
```
