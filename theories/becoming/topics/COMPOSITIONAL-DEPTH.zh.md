# 组合深度、否定接缝与自然证明防火墙（`CB4`）

[首页](../../../README.zh.md) · [English](COMPOSITIONAL-DEPTH.md) · [形式内核](../KERNEL.zh.md) · [规范总图](../CANONICAL-MAP.zh.md) · [测试总账](../../../TESTS.zh.md)

*2026 年 12 月 3 日。Lean 4 机检包 [`CompositionalDepth`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/README.md)（`5` 个模块、`252` 条定理、`188` 条定义/缩写、`15` 个类型、`60` 份独立头契约、`22/22` 活体篡改对照）+ 前沿实验 [`compositional-depth-lab`](../../../experiments/compositional-depth-lab/README.md)（`9/9` 动态判定准则、`7/7` `-O` 实时复算与负向篡改测试）。*

---

## 1. 核心问题与四象限全景席位

为什么“局域因果传递 + 信息丢失（DPI）”本身推不出 `P ≠ NP`？而真正能穿透 `NOT` 门抵消与 Razborov–Rudich 自然证明壁垒的纯数学组合障碍，究竟长什么样、证到了哪一步、又精确卡在什么边界上？

本工作（`CB4`）与三个完全无重叠的姊妹复杂度任务并肩，补齐整个四象限复杂度架构，并严格向下建立在 [`Becoming.Kernel.*`](../KERNEL.zh.md)、[`Becoming.DescriptionComplexity`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionComplexity.lean)、[`OperationalSpace.Base`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean)、[`ProbabilityCore.DonskerVaradhan`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-core/ProbabilityCore/DonskerVaradhan.lean) 与 [`ProjectionAudit.Core`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/ProjectionAudit/Core.lean) 之上：

| 象限 | 任务行 | Lean 4 包 | 核心数学角色 |
|---|---|---|---|
| **1. 基础与相对化壁垒** | `CB1` | `ComplexityBarriers` | `P ⊊ EXP`、Baker–Gill–Solovay 相对化防火墙、CSP 多态性二分（`3-SAT ≤_p 3-着色`）、Haken 归结证明系统 `PHP_n` 指数下界、投影盲区 vs 计算困难防火墙 |
| **2. 第二时间箭头与物理公设** | `CB2` | `ComputationalArrow` | 非公理化 `NPHardnessPostulate` 接口、`P = NP ⇒ ¬∃ OWF`、CTC / 非线性 / `PostBQP` 坍缩 vs CPTP DPI、热力学与闭系统幺正复杂度双箭头独立性、对齐穿透 |
| **3. 代数抵消与 `VP vs VNP`** | `CB3` | `AlgebraicCancellation` | 算术电路（`Det` vs `Perm`）、Pólya $n \ge 3$ 符号不可行 + Grenet $7 \times 7$ 逃逸、Jerrum–Snir 单调与 Nisan 非交换 ABP 指数下界、玻色采样、Bürgisser `VP ≠ VNP ⇏ P ≠ NP` 防火墙 |
| **4. 非单调组合深度、否定接缝与元复杂度** | **`CB4`** | **`CompositionalDepth`** | **Karchmer–Wigderson 对偶（`NOT` = 零代价角色互换）与 Khrapchenko 组合律、$\theta$-倾斜 `DonskerVaradhan` 组合矩形下界与条件 KRW 斜率定理、Markov–Fischer 否定界与低否定 PRF 障碍、Razborov–Rudich 自然证明防火墙、香农对称性 vs 等燃料受限描述不对称、以及 Cook $\le 20 n^4$ 扩展归结对 `PHP_n` 的反驳** |

**诚实边界（Rule 1 & Rule 2）：** `CB4` 及任何姊妹包均**未**宣称证明了完整的 `P ≠ NP`、`P ⊄ NC^1`、一般非单调 KRW 猜想，也未在任何否定门预算下构造出安全的 PRF。下面每条定理都精确对齐 [`HeadlineContracts.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/HeadlineContracts.lean) 的前提；每一堵尚未打穿的真实前沿墙——非均衡分布偏斜（`4/5` 跌落）、低损耗 DV 分支松弛回升、跨块条件化互信息（精确 `log 2` nats）、Razborov–Rudich PRF 障碍以及有限前缀盲区——均以机检反例、实验边界墙或防火墙形式立在明处。

---

## 2. 本地复核方式（`-O` 安全）

```bash
# 1. Lean 4 干净重建、环境与公理审计、60 份头契约、22 项活体篡改测试与已存回执核验
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/check_compositional_depth.py --check-only

# 2. 前沿实验（9/9 动态判定准则 + 实时复算与负向篡改测试 + tools/daoli.py 锁定）
python3 -B -O experiments/compositional-depth-lab/run_lab.py
python3 -B -O experiments/compositional-depth-lab/test_compositional_depth_lab.py -v
```

- **工具链：** `leanprover/lean4:v4.30.0-rc2`（`-j1 -DwarningAsError=true`，零 `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`opaque`/`partial`/`lemma`/`private`/`class`/`instance`，零未用定理前提，零 `UniversalKernel` 导入）。
- **公理轮廓：**
  - 模块 1（`CompositionalDepth.KarchmerWigderson`）：全部 `504` 个导出内核常量严格 **`0` 公理 `[]`**（启用 `-DgenInjectivity=false -DgenSizeOfSpec=false`，仅依赖 `Init` + `Becoming.Kernel.{Modal,FiniteCounting}` + `ProjectionAudit.Core`）。
  - 模块 2–5：仅依赖 Lean 标准三公理（`Classical.choice`、`Quot.sound`、`propext`）。
- **验证回执：** [`compositional-depth-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/compositional-depth-verification.json)（`status: "passed"`、`headline_contracts_verified: true`、`tampers_checked: true`、`frozen_paths_checked_untouched: true`，覆盖 `18` 条冻结路径；`--check-only` 会逐项比对所有持久字段，并通过活体控制项 `check_only_receipt_mismatch` 拒绝被篡改的回执）。

---

## 3. 五条汇流路径：精确已证定理与边界

### 3.1 路径 1A —— Karchmer–Wigderson 对偶与非单调组合律（`KarchmerWigderson.lean`，`134` 条定理，`[]` 零公理）

- **宏观分裂必有微观差异见证（`macro_split_witnesses_micro_coord`）：** 直接接入 `Becoming.Kernel.Modal.agree_refutes_closed_cert` 与 `ProjectionAudit.Core.exists_diff_fin_coord`：只要外延谓词在两个 $n$ 比特字上分裂（$f(x)=\mathrm{true}, f(y)=\mathrm{false}$），必存在坐标 $i \in \mathrm{Fin}\;n$ 满足 $x_i \neq y_i$。
- **Karchmer–Wigderson 精确对偶（`kw_of_formula`、`formula_of_kw`、`formula_of_kw_total`）：** 含显式 `NOT` 门的一般布尔公式可经 `GenFormula.toDeMorgan` 规范化为德摩根公式，且不增加叶子数与二元门深度。任意德摩根公式 $\varphi$ 都可构造性地转为两人分裂见证协议 `KWProtocol n`，精确保持 `depth` 与 `leaves`；反之，对任意非空有限见证表 $A, B$（或任意非常数外延函数 $f$），协议可反向构造出满足 `φ.depth ≤ p.depth` 与 `φ.leaves ≤ p.leaves` 的德摩根公式。
  - *边界反例（`empty_B_counterexample`）：* 当 $B = \emptyset$ 且 $A$ 为全集时，1 叶协议空洞成立，但深度为 0 的单文字公式无法分离 $A$ 与 $B$——证明非空前提不可省去。
- **`NOT` 门的零代价角色互换消解（`kw_swap_dissolves_not`）：** 取反 $f \mapsto \neg f$ 在协议层只是 Alice 与 Bob 互换角色（`KWProtocol.swap`），`depth` 与 `leaves` 严格不变。
- **纯 `Nat` 零公理非单调 Khrapchenko 下界（`khrapchenko_leaves_bound`、`khrapchenko_formula_leaves_bound`、`khrapchenko_depth_bound`、`parity_formula_leaves_quadratic`）：** 对任意两两互异（`WordNodup`）且被非单调德摩根公式 $\varphi$ 分离的有限表 $A, B$，
  $$|\mathrm{crossEdges}(A, B)|^2 \le \varphi.\mathrm{leaves} \cdot |A| \cdot |B| \le 2^{\varphi.\mathrm{depth}} \cdot |A| \cdot |B|。$$
  对任意 $n \ge 1$ 的奇偶函数 `parity n`，所有含 `NOT` 门的德摩根公式都必满足 $n^2 \le \varphi.\mathrm{leaves}$ 且 $n^2 \le 2^{\varphi.\mathrm{depth}}$。
- **结构组合、均衡乘法 Khrapchenko 与通用关系深度（`kw_compose_upper`、`khrapchenko_balanced_compose_exact`、`balanced_khrapchenko_product`、`balanced_composed_formula_bound`、`parity_iter_compose`、`univ_leaves_lower_bound`、`univ_depth_lower_bound`、`universal_relation_compose_depth`）：**
  - 协议组合恒满足深度可加、叶子数可乘；对互异且无交的外层表 $(A, B)$（$m \ge 1$）以及均衡、互异且无交的内层见证表 $(G, H)$（`BalancedWitness G H`，$|G| = |H|$），提升后的跨边数满足精确公式 $\mathrm{crossEdges}(\mathrm{lift}\;A, \mathrm{lift}\;B) = \mathrm{crossEdges}(A, B) \cdot |G|^{m-1} \cdot \mathrm{crossEdges}(G, H)$，从而在分母为正时（$|A||B| > 0$、$|G| > 0$），归一化 Khrapchenko 比值**精确相乘**（`balanced_khrapchenko_product`，以及在提升面积为正时的 `balanced_composed_formula_bound`）。另行，`parity_iter_compose` 通过把 `iterParity k t`（$k \ge 1$）归约到 `parity (k^t)` 并调用 `parity_formula_leaves_quadratic` 给出 $(k^t)^2 \le \varphi.\mathrm{leaves}$。
  - *偏斜边界墙（`unbalanced_xor_and_khrap_gap`）：* 在非均衡组合 `XOR_2 ⋄ AND_2` 上（`6` 个正字与 `10` 个负字间恰有 `16` 条跨边），全集 Khrapchenko 严格跌落为乘积的 `4/5`（`64/15 < 16/3`），精确证明均衡或重加权前提不可省去。
  - 对通用关系 `SolvesUniv n p`，对角交集计数给出 $2^n \le 2 \cdot p.\mathrm{leaves}$（`univ_leaves_lower_bound`）与 $n \le p.\mathrm{depth} + 1$（`univ_depth_lower_bound`）；作用在乘积宽度的扁平通用关系 `SolvesUniv ((m+1)*(k+1)) p` 上，`universal_relation_compose_depth` 给出可加推论 $m + k \le p.\mathrm{depth}$（本包未另建两阶段复合通用关系的等价性）。

### 3.2 路径 1B —— $\theta$-倾斜 `DonskerVaradhan` 组合矩形引擎与 KRW 开放墙（`KRWPotentialAndTilting.lean`，`25` 条定理）

直接构建于 [`ProbabilityCore.DonskerVaradhan`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-core/ProbabilityCore/DonskerVaradhan.lean) 之上：

- **配分函数精确守恒与单侧 1 比特漂移界（`partitionFn_split_conservation`、`dv_conditional_drift_bound`、`dv_one_bit_branch_drift`）：** 每次无交分裂 $S = T_0 \sqcup T_1$ 精确守恒指数配分和 $Z_S(\theta) = Z_{T_0}(\theta) + Z_{T_1}(\theta)$。在满支承先验 `IsFullSupportPrior S π` 与 $\theta > 0$ 下，任意非空子集 $T \subseteq S$ 满足单侧漂移不等式
  $$\Lambda_\theta(T, \pi_T, \ell) \le \Lambda_\theta(S, \pi, \ell) + \frac{1}{\theta}\log\frac{1}{P_\pi(T)},$$
  且每次二分裂至少有一支的 $\Lambda_\theta$ 漂移不超过 $(\log 2) / \theta$。
- **单色组合矩形下界（`leafRects_isCombRect`、`partitionFn_sum_leafRects_eq`、`kw_protocol_dv_leaves_lower_bound`、`kw_protocol_dv_depth_lower_bound`、`kw_protocol_dv_log_depth_lower_bound`）：** 从任意组合矩形 `IsCombRect S`（$S = A \times B$）出发，`leafRects p S` 的每个叶节点仍严格是组合矩形（`leafRects_isCombRect`）。若每个**单色组合矩形** `IsMonoRect R`（$R = A' \times B' \subseteq S$ 且全对在同一坐标上相异）满足 $Z_R(\theta) \le \tau$（$\tau > 0$），则任意求解 $S$ 的 `KW` 协议必满足
  $$Z_S(\theta) \le p.\mathrm{leaves} \cdot \tau \le 2^{p.\mathrm{depth}} \cdot \tau，$$
  且当 $0 < Z_S(\theta)$ 时（`kw_protocol_dv_log_depth_lower_bound`），$\log(Z_S(\theta) / \tau) \le p.\mathrm{depth} \cdot \log 2$。
- **偏斜矩形严格 $\theta$-倾斜见证与分支不对称诊断（`kw_dv_monotone_theta_witness`）：** 在 4 态偏斜矩形 $\pi=(0.70,0.15,0.10,0.05)$、$\ell=(0,1,2,4)$ 上证出 $0.55 < \Lambda_1(\ell) \le \Lambda_2(\ell) < 4$。在配套实验（`H3_DV_THETA_DRIFT_AND_BRANCH_WALL`）中，单侧漂移界在原始未截断松弛度上于 $\theta \in \{0.25, 0.5, 1, 2, 5, 10\}$ 的两支均成立：高损耗分支 `{2, 3}` 的松弛度从 $\theta=0.25$ 时的 **`5.512614`**（`0.5` 时 `1.814268`、`1.0` 时 `0.277134`、`2.0` 时 `0.005818`）单调收紧至 $\theta=5, 10$ 时的 **`0.000000`**；而低损耗分支 `{0, 1}` 保持宽松并在 $\theta=5 \to 10$ 时从 **`2.774104`** 回升至 **`2.890118`**（证实增大 $\theta$ 仅收紧最坏高损耗分支）。
- **条件 KRW 斜率定理与单函数超对数定理（`krw_iterated_depth_linear`、`krw_conditional_escapes_nc1`、`krw_superlog_escapes_every_nc1_constant`、`krw_parity_two_threshold`）：**
  - 对固定数组 `D` 与固定元数 `arity ≥ 2` 满足 `KRWAdditiveLaw D arity δ`，`krw_conditional_escapes_nc1` 证明：对任意满足 $c < (D(1, \mathrm{arity}) - \delta) / \log_2(\mathrm{arity})$ 的给定斜率 $c$，当迭代层数 $k$ 足够大时有 $D(k+1, \mathrm{arity}^{k+1}) > c \cdot \log_2(\mathrm{arity}^{k+1})$（递推本身不给 `D` 设上界，而对固定 `(arity, D, δ)`，定理给出的下界本身与 $O(\log N)$ 增长相容，例如 $D(k, 2^k) = 2k$；2 比特奇偶函数恰好压在系数 `2` 的临界线上，`krw_parity_two_threshold`）。
  - `krw_superlog_escapes_every_nc1_constant` 给出针对**单一深度函数 `F : Nat → ℝ`** 的超对数条件定理：若同一个函数 `F` 对**每一个**正斜率 $c > 0$ 都能嵌入某个满足 `KRWAdditiveLaw` 且净余量 $D(1, \mathrm{arity}) - \delta > c \cdot \log_2(\mathrm{arity})$ 的基底 `(arity ≥ 2, D, δ)`（即 $\forall k, D(k+1, \mathrm{arity}^{k+1}) \le F(\mathrm{arity}^{k+1})$），则 **`F` 绝非 $O(\log N)$**（$\neg \exists c > 0, \exists N_0, \forall N \ge N_0, F(N) \le c \cdot \log_2 N$）。（将 `F` 绑定到某个显式 `P` 语言的最小公式深度仍是开放问题——这是 KRW 纲领的核心动机，而非此处已证的等价命题。）
- **精确跨块纠缠墙（`krw_cross_block_correlation_wall`）：** 在独立均匀块上对 `XOR_2(MAJ_3(X_1), MAJ_3(X_2)) = true`（`64` 对中的 `32` 对）做条件化后，两块边缘分布仍严格均匀（`1/8`），但两块之间产生**精确等于 $\log 2 > 0$ nats 的互信息**（经 `Becoming.FreeEnergy.divergence`）——精准定位为何朴素独立块势函数尚不能闭合一般非单调 KRW。

### 3.3 路径 2A —— 有限 `NOT` 门翻转接缝、Markov–Fischer 界与低否定 PRF 障碍（`NegationSeamsAndPhaseTransition.lean`，`42` 条定理）

带 $r$ 个 `NOT` 门的电路分解为 $r+1$ 层单调层，其间夹着 $r$ 道翻转接缝：

- **Markov (1958) 接缝下界（`monotone_zero_decreases`、`neg_circuit_seam_partition`、`markov_negation_lower_bound`）：** 把拓扑序的 $r$ 个 `NOT` 门输出编码成 `< 2^r` 的二进制秩，证明沿任意单调链每当任一 `NOT` 门翻转，该秩严格递减，因此任意 $r$-否定电路在任意单调链上最多只能发生 $2^r - 1$ 次 $1 \to 0$ 下降。
- **Fischer (1975) 构造性多项式反相器（`fischer_poly_inverter_exists`）：** 显式构造多输出电路 `fischerInverter n`，同时取反全部 $n$ 个输入比特，**精确仅用 `Nat.clog 2 (n + 1)` 个 `NOT` 门**，总门数不超过 **`24 * (n + 1)^3`**。（注：`CB4` 证明该反相器本身，未形式化把任意一般电路经由 `fischerInverter` 编译的变换，也未在该预算下构造安全 PRF。）
- **无条件无单调单向置换定理（`monotone_bijection_is_coord_perm`）：** 任意单调双射 $F : \{0,1\}^n \to \{0,1\}^n$ 必保持汉明重且严格是坐标置换 $F(x)_i = x_{\sigma(i)}$——0 个 `NOT` 门的电路无法实现非平凡双射搅混。
- **低否定预算下的无条件链区分器（`uniform_chain_expected_decreases`、`no_prf_below_log_negations`、`keyed_chain_advantage`）：** 在规范单调链 `canonChain n`（$n \ge 1$）上，均匀随机函数的下降次数期望严格为 $n/4$，且超过 $2^r - 1$ 次下降的概率至少为 $\mathrm{vacuumGap}(n, r) := (n - 4(2^r - 1)) / (2(n+1))$，而任意 $r$-否定电路超过该阈值的概率恒为 `0`。对任意非空有限密钥空间 `[Nonempty κ]` 及充分窗口 $4(2^r - 1) < n$ 内的任意 $r$-否定电路族，`keyed_chain_advantage` 证出区分优势 $\ge \mathrm{vacuumGap}(n, r) > 0$。（窗口 $4(2^r - 1) < n$ 是充分而非紧致的：例如 $n=4, r=1$ 时链串 `10100` 已有 2 次下降。）
- **操作基范数桥梁（`chain_step_baseNorm_eq_variation`）：** 接入 `OperationalSpace.Models.ClassicalL2`，证明规范链步差向量的操作基范数**精确等于** $2 \cdot \mathrm{chainDecreases}(f, \mathrm{canonChain}\;n) + (\mathbf{1}_{f(1^n)} - \mathbf{1}_{f(0^n)})$。

### 3.4 路径 2B 与路径 3 —— 自然证明防火墙、等燃料受限描述不对称与 Cook `PHP_n` 反驳（`NaturalProofsAndMetaFirewall.lean`，`44` 条定理）

- **Razborov–Rudich 自然证明防火墙（`razborov_rudich_breaks_prf`、`natural_proofs_paramIndep_firewall`、`natural_proofs_witness_pair`、`vacuum_window_vs_prf_ceiling_dichotomy`、根模块 `chain_test_natural_proofs_gap`）：** 对任意非空有限密钥空间 `[Nonempty κ]` 与落入 `C` 的族 `F`，任何对 `C` 有用（`Useful`）、在密度 $\delta \ge 0$ 上普遍（`Large`）且被 `Dist` 接纳（`Dist P`）的真值表检验 `P`，均满足 `familyAcceptProb F P = 0` 且 `δ ≤ distinguishAdvantage F P`，从而否定一切 $\varepsilon < \delta$ 的 `IsPRFSecure F Dist ε`。结合 `Becoming.Kernel.Modal.ParamIndep.cannot_entail` 与模块 3，`chain_test_natural_proofs_gap` 证明在充分窗口 $4(2^r - 1) < n$ 内、只要 `Dist` 接纳 `chainDistinguisher n r`，该链检验本身即构成攻破一切非空 $r$-否定族的有用且普遍的测试。
- **香农链式对称性 vs 等燃料受限描述不对称（`shannon_chain_rule_symmetry`、`shannon_bijection_zero_asymmetry`、`kt_forward_low_conditional`、`kt_symmetry_of_information_implies_boundedInverse`、`no_fast_inverter_forces_kt_asymmetry`、`identity_inverted_at_same_fuel`）：**
  - 有限香农熵对显式条件熵和严格满足链式对称 $H(X) + H(Y \mid X) = H(X,Y) = H(Y) + H(X \mid Y)$，从而对任意双射 $f$ 恒有 $H(f(X) \mid X) = H(X \mid f(X)) = 0$。
  - 在 `Becoming.DescriptionComplexity` 的燃料单调描述模型下，`kt_symmetry_of_information_implies_boundedInverse` 证明：若单射 `f` 对所有 `x` 都存在燃料 `t'`、至多 `Δ` 比特的逆向条件描述，则可执行受限搜索 `boundedInverse`（至多枚举 `2^Δ` 个候选种子并用 `f` 校验）能从 `f x` 精确恢复每个 `x`。
  - 逆否之下（`no_fast_inverter_forces_kt_asymmetry`）：对任何前向燃料 `t_f ≤ t'`、开销 `c_f < Δ` 的 `ForwardBoundedInjection`，可执行反演器 `boundedInverse` 的独立运行失败（`BoundedInverseFails run U pair f t' Δ`）推出存在输入 `x`，在**同一燃料上限 `t'`** 下前向描述不超过 `c_f` 比特、而逆向描述在 `Δ` 比特内失败；并且 `identity_inverted_at_same_fuel` 证出当 `t_f ≤ t'` 且 `c_id ≤ Δ` 时，恒等映射 `f = id` 不可能触发该失败。（注：因 `boundedInverse` 枚举至多 `2^Δ` 个种子，这是有限逐点资源受限描述定理，而非多项式时间密码学 OWP 等价定理。）
- **Cook (1976) 扩展归结对 `PHP_n` 的多项式反驳（`extRes_sound`、`php_extRes_poly_refutation`、`phpCNF_unsat_via_extRes`）：** 允许二元 Tseitin 扩展定义（$q \leftrightarrow a \land b$、$q \leftrightarrow a \lor b$）保持完全可靠性（`extRes_sound`），并在**至多 $20 n^4$ 步**内反驳 `phpCNF n`（由 `phpCNF_unsat_via_extRes` 推出不可满足），与 `CB1` 中普通归结在 `PHP_n` 上的 Haken 指数下界形成精确对照。

### 3.5 防火墙 1 与防火墙 2（`CompositionalDepth.lean`，`7` 条定理）

- **防火墙 1（Rule 2 经验前缀极限，经 `Becoming.FinitePrefixFirewall`）：** 对任意地平线 `T`，`finite_depth_prefix_cannot_certify_asymptotic_krw`、`sound_prefix_monitor_passes_asymptotic_collapse` 与 `finite_prf_audit_prefix_cannot_certify_asymptotic_security`（定义域为 `Advantage := Set.Icc (0 : ℝ) 1` 且要求 `0 ≤ ε < 1`；在 `ε = 1` 时阈值在 `[0, 1]` 上平凡成立）证明：任何对 `prefixOf T` 封闭的分类器或可靠有限监控器，都不能将“在**每一个**下标均满足阈值”的任意轨迹（`∀ t, c < tr t` 或 `∀ n, tr n ≤ ε`）与在 `T` 前一致、而在 `T + 1` 坍缩的轨迹区分开来（与实验端在精确 `TV = 0` 有限前缀盲区 `CB4_FinitePrefix_TailSwitch_TV0` 上由 `tools/daoli.py audit-trajectory` 返回 `NEVER_CERTIFIED_BY_FINITE_LOGS` 一致）。
- **防火墙 2（价值独立性，经 `OperationalSpace.metaethical_firewall_universal` 与 `ParamIndep.cannot_entail`）：** `compositional_depth_firewall_not_entails` 证明 `CompositionalDepthLaw` 永不蕴含 `Becoming.Unrestricted`（`生生`）；`compositional_depth_cannot_entail_target` 证明对任意存在反例评估者 `v₀`（满足 `¬ target v₀`）的目标，`CompositionalDepthLaw` 永不蕴含 `∀ d v, CompositionalDepthLaw d → target v`。
