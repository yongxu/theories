# 多层级最优符号核：字 × 数学/逻辑 双轨伴随稿（Paper 6 伴随核）

> **身份定位（Stratum 1 · Firewall 1 · Firewall 2）：** 本伴随核作为主论文 [paper6-universal-grammar-of-multilevel-codes.md](paper6-universal-grammar-of-multilevel-codes.md) 的概念与形式紧缩版本，依据 [Ren 的字本位探索路径](../../sources/15-codex-theory-conversations/2026-12-03-multilevel-optimal-symbol-kernel.md) 与 `DL2` 四角色正典规范构造：**凡有 `DL2` 单字严格对齐之处以单字入式，并标明四角色（`Map / Projection / Construction / Orientation`）；凡涉 Paper-6 特有领域结构或实数定量域且无现成 `DL2` 根字者，明确标注 `[Paper-6 本地记号]` 并直接使用纯数学/逻辑记号。** 全稿避免「生」字在规范伦理（`生[∅_dyn]`）之外的日常词碰撞。

---

## 一、字 × 数学/逻辑 正典对照表（严格对齐 `DL2` 角色体系）

> 严格边界声明：`通` 在 `DL2` 中已由 `«两向有常则通»` 占定为双向可达关系，本稿不再复用 `通` 指代信道容量；原有 `扩` 亦不复用，扩展细化统一回归 `DL2` 已验证之 **`宽`**（`Becoming.Kernel.Modal.widening_refines_separates`）。

| 记号 | 来源与 `DL2` 四角色 | 形式语义与数学/逻辑表达 | Lean 4 精准锚点 |
|---|---|---|---|
| `界` | `DL2 根字` (`R1 · Map`) | $\forall c,\; \mathrm{live}(c, x) \leftrightarrow \mathrm{live}(c, y)$（`ContextEq`） | `Becoming.Kernel.Modal.ContextEq` |
| `同` | `DL2 根字` (`R1 · Map`) | 等价同纤维：$\mathrm{mc.encode} = \pi \circ q'$ | `MultiLevelCodes.Core.exactProtocol_alphabet_lower_bound` |
| `合` | `DL2 根字` (`R1 · Map`) | $J(u, v, w) := u \mathbin{\Vert} v = w$，`Joining.Lifts` 同态维持 | `MultiLevelCodes.Core.CompEncoder.lifts_concatJoining` |
| `限` | `DL2 根字` (`R2 · Map`) | 统一负担 `unifiedBurden` 与有限维持上限 `cap` | `Core.unified_burden_separation` |
| `失` | `DL2 根字` (`R2 · Map`) | $(a - (s + b))^2$ 或 `SharedCodes.Loses` 失去区分 | `MultiLevelCodes.Core.overcoarse_imposition_loses_and_needs_outside` |
| `序` | `DL2 根字` (`R2 · Map`) | 严格序三明治 $|\Sigma_{\text{粗}}| < |\Sigma_{\text{中}}| < |\Sigma_{\text{细}}|$ | `MultiLevelCodes.Core.sweetSpot_finite_carrier_witness` |
| `代` | `DL2 根字` (`R4 · Map`) | $t \in \mathbb{N}$ 世代迭代传习：`recIterEncode` / `IteratedCompTrace` | `MultiLevelCodes.Learning.sampled_iterated_learning_survives_forever` |
| `盲` | `DL2 派生` (`Map`) | 粗码合流对立境：$\neg \mathrm{ExactSummary}(\mathrm{live}, q)$ | `MultiLevelCodes.Core.alphabet_too_small_forces_blindness` |
| `码` | `DL2 派生` (`Projection`) | 有界原子核：`BoundedCompEncoder`，最小商：`MinimalCanonicalCode` | `MultiLevelCodes.Core.bounded_compositional_dictionary_separation` |
| `锁` | `DL2 派生` (`Map`) | 共识停驻不动点：$\forall k\,i,\; r_{n+k}(i,m)=f_2$ | `MultiLevelCodes.Core.shared_code_lockin_preserves_redundancy` |
| `宽` | `DL2 派生` (`Construction`) | 显式划分器构造 `splitObsStage` 且打破 `¬ SealingConstraint` | `MultiLevelCodes.Learning.open_refinement_discovers_blind_pair` |
| `开` | `DL2 派生` (`Construction`) | 守核且具余量时必存在可扩接口 `nonSealingExtensionStage` | `MultiLevelCodes.Core.living_symbol_system_cannot_seal` |
| `漂` | `DL2 派生` (`Projection`) | 跨群漂移耗失率 $d_{\mathrm{drift}} > d_{\mathrm{dec}}$ | `MultiLevelCodes.Core.cross_community_drift_drives_decoupling` |
| `探` | `DL2 派生` (`Construction`) | 对称绝对探针 `pEff >= 2b` 全轴真值极小与符号存在检出 | `MultiLevelCodes.Dynamics.probed_abs_truthful_global_min` |
| `c₁, c₂, λ, λ*` | `[Paper-6 本地记号]` | 连续代价 $c_{\mathrm{surf}} < c_{\mathrm{sem}}$ 与临界耦联率 $\lambda^* = \frac{c_{\mathrm{sem}} - c_{\mathrm{surf}}}{d_{\mathrm{drift}} - d_{\mathrm{dec}}}$ | `MultiLevelCodes.Dynamics.real_decoupling_critical_rate` |
| `b, N, [aᵢ]` | `[Paper-6 本地记号]` | Crawford–Sobel 激励偏置 $b>0$、单调 $N$ 区间平衡刻画与全局偏离 | `MultiLevelCodes.Dynamics.csPartition_sender_all_cells_best` |
| `E_k(m)` | `[Paper-6 本地记号]` | 扁平枚举下界 $(m+1)^k$ 与对数比特 $\log_2((m+1)^k)$ | `MultiLevelCodes.Dynamics.flat_hierarchy_log_bits_vs_compositional` |
| `⊬ Worth` | `Firewall 2 (Orientation 边界)` | 记入独立性防线：结构最优定律不蕴涵任意规范优劣 `Worth` | `MultiLevelCodes.Core.symbol_optimality_never_entails_worth` |

---

## 二、九条核心定理式（`[前提] ⊢ 结论` 严格写明前提与边界）

全部形式化内核归于 `MultiLevelCodes`（**`140` 条机检定理 / `200` 项声明**：零公理 `[]` 占 `Core` `61` 条 [`87` 声明] + `Learning` `35` 条 [`50` 声明]；标准 Mathlib 公理占 `Dynamics` `44` 条 [`63` 声明]）：

1. **商码唯一性（附截面与给定最小码前提）**  
   $[\mathrm{mc} : \mathrm{MinimalCanonicalCode}\ \mathrm{live}\ \Sigma,\; \mathrm{ExactSummary}\ \mathrm{live}\ q',\; q'(\mathrm{rep}'(\sigma')) = \sigma']$  
   $\vdash \exists! \pi : \Sigma' \to \Sigma,\; \forall s,\; \pi(q'(s)) = \mathrm{mc.encode}(s)$（即 $\mathrm{mc.encode} = \pi \circ q'$；`MultiLevelCodes.Core.minimalCode_universal_factorization`、`MultiLevelCodes.Core.minimalCodes_unique_up_to_iso`）。

2. **有限载体甜点三明治（`TriState` 三元载体非空见证）**  
   在真三元有限载体 `MultiLevelCodes.Core.TriState` 上以 `2 < 3 < 5` 实证确立中间精密且可行之甜点序（`MultiLevelCodes.Core.sweetSpot_finite_carrier_witness`）。

3. **同一加法负担泛函下的组合充分分离（`unifiedBurden`）**  
   $[\mathrm{enc} : \mathrm{BoundedCompEncoder}\ \Sigma_0\ m,\; \forall w \in \mathrm{allWords}\ k\ m,\; q_{\mathrm{flat}}(w) \in \mathrm{alph}_{\mathrm{flat}},\; \mathrm{ExactSummary}(\mathrm{levelLive}\ k, q_{\mathrm{flat}}),\; (m+1)+\mathrm{opUpkeep}+k < (m+1)^k + 1]$  
   $\vdash \mathrm{unifiedBurden}\langle m+1, \mathrm{opUpkeep}, k\rangle < \mathrm{unifiedBurden}\langle |\mathrm{alph}_{\mathrm{flat}}|, 0, 1\rangle$  
   注：上述 `qFlat` 为在全列表域上满足上下文精确之编码（在正深度 $k$ 下其实质象域必至少含 $(m+1)^k$ 个不同符号）；在两元有限载体 `boolBoundedEncoder` 上具象为 `2 + 2 + 4 = 8 < 17`（`MultiLevelCodes.Core.unified_burden_separation`、`MultiLevelCodes.Core.unified_burden_bool_witness`）。

4. **双群解耦相变临界率 $\lambda^*$ 与零漂退化**  
   $[c_{\mathrm{surf}} < c_{\mathrm{sem}},\; d_{\mathrm{dec}} < d_{\mathrm{drift}}] \vdash B_{\mathrm{dec}} < B_{\mathrm{surf}} \iff \lambda > \lambda^*$；零漂 $d_{\mathrm{drift}} \le d_{\mathrm{dec}}$ 下表层码全频占优。整数见证为 `15 < 21` vs. **`25 < 55`**（`MultiLevelCodes.Core.decoupled_multidialect_witness`、`MultiLevelCodes.Dynamics.real_decoupling_critical_rate`）。

5. **死记穷尽与原子覆全下的代际自持**  
   - 非平凡构造编码 `MultiLevelCodes.Learning.altBinaryEnc`（`atom 2 ≠ 2`）仅凭 $\{0,1\}$ 一致零样本对齐全部 $16$ 态（`MultiLevelCodes.Learning.understanding_vs_memorizer_witness`）。  
   - 不预先假设 `atom_transmitted` 之显式学习链 `recIterEncode`：$[\forall t,\, \mathrm{atomicExemplars}\ m \subseteq \mathrm{samples}\ t] \vdash$ 全代全深精确自持（`MultiLevelCodes.Learning.sampled_iterated_learning_survives_forever`）；遗漏任意两原子即崩（`MultiLevelCodes.Learning.learnCompEncode_collapses_on_two_omitted_atoms`）。条件版由 `MultiLevelCodes.Learning.compositional_language_survives_bottleneck_forever` 给出。  
   - **原子基核棘轮、随机几何衰减与共享基核启蒙（Row `MC5`）：** `MultiLevelCodes.Learning.atomic_homonym_ratchet`（`0` 公理）证明任意不同两原子于某代被遗漏且无外源注入时即便后续补齐样本亦永久锁并并摧毁各层 `ExactSummary`；`MultiLevelCodes.Dynamics.random_sampling_survival_decays_geometrically` 证明固定抽样量下随机存活率指数衰减至 $0$；`MultiLevelCodes.Learning.shared_nucleus_vs_position_specific_primer` 证明共享原子核仅需 $m+1$ 启蒙项（`3 < 9 < 27`，`MultiLevelCodes.Learning.shared_nucleus_witness_k3_m2`）。

6. **锁闭停驻与过粗强加之外源依赖**  
   同采 `f2` 永驻；前态 $X$ 切入全群同采粗码 $c$ 且无外存则此后永不复分（`MultiLevelCodes.Core.shared_code_lockin_preserves_redundancy`、`MultiLevelCodes.Core.overcoarse_imposition_loses_and_needs_outside`、`MultiLevelCodes.Core.overcoarse_imposition_witness`）。

7. **单调 $N$-区间 Crawford–Sobel 平衡刻画与全消息偏离最优化**  
   - 离散 `MultiLevelCodes.Core.State3`（`0` 公理）：`bias >= 2` 强制全均衡塌为恒定接收动作（`MultiLevelCodes.Core.large_bias_forces_babbling_only`）。  
   - 连续 $[0,1]$（`Dynamics`）：对任意满足 `CSPartition` 边界条件之 $N$-区间划分，证明区间后验均值达成全局弱最优（`≤`；积分损失 $\Delta^3/12$，对应条件方差 $\Delta^2/12$：`MultiLevelCodes.Dynamics.csPartition_receiver_best_response`），且每型发送者在所有 $N$ 个消息中皆以本区间均值弱最优（全消息偏离证明：`MultiLevelCodes.Dynamics.csPartition_sender_all_cells_best`）；反之，任意严格单调分区加上各内边界对邻近中点之无差异即导出 `CSPartition` 与 $b \ge 1/4$ 无非退化单调均衡（`MultiLevelCodes.Dynamics.monotone_equilibrium_implies_csPartition`、`MultiLevelCodes.Dynamics.monotone_equilibrium_quarter_bias_babbling`）。任意可测策略能否归约至单调区间仍依循 Crawford & Sobel (1982)。

8. **突击私探、三区间/全轴弱极小与显式分裂器构造破封**  
   - 存在性检出 `MultiLevelCodes.Core.private_probe_restores_honest_resolution`；有符号罚项线性位移 `probed_quadratic_loss_effective_bias`（`MultiLevelCodes.Dynamics.probed_effective_bias_below_quarter_iff`）；而对与 `MC4` 仿真一致之**绝对值对称罚项** `probedAbsSenderLoss s a b pEff = (a - (s + b))^2 + pEff * |a - s|`，`MultiLevelCodes.Dynamics.probed_abs_truthful_global_min` 在前提 $0 \le b$、$0 \le p_{\mathrm{eff}}$ 与 $2b \le p_{\mathrm{eff}}$ 下证出真值 $a = s$ 为全实轴 `a : ℝ` 上之弱全局极小点（`probedAbsSenderLoss s s b pEff ≤ probedAbsSenderLoss s a b pEff`；从而在 `b = 0.35, p_eff = 0.90` 排除负偏置假设）。  
   - 配合全绝对值惩罚 `ProbedCSPartition` 三区间精确定理（Row `MC5`）：$\kappa \le 2b - 1/2$ 必废话塌缩（`MultiLevelCodes.Dynamics.probed_collapse_below_escape_threshold`）；$2b - 1/2 < \kappa < 2b$ 严格存在解像上限 $(2b-\kappa)N(N-1)<1$ 与 `MC3` 双区间解析点 $a_1=1/30$（`MultiLevelCodes.Dynamics.probed_mc3_point_caps_at_two`、`MultiLevelCodes.Dynamics.probed_two_interval_exact_equilibrium`）；$2b \le \kappa$ 当且仅当双向真言（`MultiLevelCodes.Dynamics.probed_strict_global_truthful_of_ge_two_bias`、`MultiLevelCodes.Dynamics.probed_global_truthful_iff`），以及离散 $G$ 点网格刀刃定理 `MultiLevelCodes.Dynamics.finite_grid_quarter_bias_knife_edge`。  
   - $[O.\mathrm{obs}\ s_1 = O.\mathrm{obs}\ s_2 \land O.\mathrm{live}\ c\ s_1 \land \neg O.\mathrm{live}\ c\ s_2 \land \mathrm{dist}\ s_1 \ne \mathrm{dist}\ s_2] \vdash$ 显式配对 `(O.obs s, dist s)`（`MultiLevelCodes.Learning.open_refinement_discovers_blind_pair`）直接分裂盲区并打破 `OpenOntology.SealingConstraint`；在单扩展上 `MultiLevelCodes.Learning.symbol_refinement_repairs_blind_split` 与有核余量 `MultiLevelCodes.Core.living_symbol_system_cannot_seal` 并举。

9. **Firewall 2 三前提非蕴涵律**  
   $[\mathrm{ParamIndep}(\mathrm{optLaw}),\; \mathrm{optLaw}\ p\ v,\; \neg \mathrm{Worth}\ v_0] \vdash \neg (\forall p'\,v',\; \mathrm{optLaw}\ p'\,v' \to \mathrm{Worth}\ v')$（`MultiLevelCodes.Core.symbol_optimality_never_entails_worth`）。

---

## 三、Firewall 1 三轮预注册实测对照（`MC3` `5/9` · `MC3-R2` `7/8` · `MC4` `4/8`）

### 3.1 `MC3` 初始冻结实验（`5/9 PASS · 4/9 FAIL`，`FREEZE-SPEC.json` 绝不改动）
- **实验 A (`P-A1..A3` 3/3 PASS)**：`drift=10` 从 `0.0100` (`λ=1`) 跃至 `0.9938` (`λ=5`)；零漂 `λ=12` 守于 `0.0105`；锁定对照 `0.9907` vs. `0.0115`。
- **实验 B (`P-B1, P-B2 FAIL · P-B3 PASS`)**：无结构随机抽样下单指定 `(位, 值)` 遗漏率虽仅 $2.6\%$（$=(2/3)^9$），任一槽位出现遗漏之总概率实为 $pprox 21.59\%$：`comp_full(9, 0.0) = 0.2037`，`comp_full(9, 0.05) = 0.0648`（种子 `20950` 揭示有噪条件下已合并映射亦可被突变重劈，故非无噪全吸收），高噪壁 `0.0574`。
- **实验 C (`P-C1 PASS · P-C2, P-C3 FAIL`)**：`b=0 -> mse=0.001445 (7.75 符)`；`b=0.25 -> mse=0.081840 (1.60 符)`（100 点网格平局 artifact）；`b=0.35 -> probed_mse=0.073725 (2.00 符)`（因 $p_{\mathrm{eff}}=0.25 \ll 2b=0.70$）。

### 3.2 `MC3-R2` 二轮机制对照（`7/8 PASS · 1/8 FAIL`，`FREEZE-SPEC-R2.json` SHA-256 `be3f99cf...`）

| 预测编号 | 实测判决 | 20 粒种子核心数据 | 理论对照与诚实留壁诊断 |
|---|---|---|---|
| `P-B2-1..3` (`Exp B2`) | **3/3 PASS** | `noise=0`: `pos_primer=1.0000` vs. `random=0.1333`；`noise=0.05`: `shared_primer=1.0000 (unseen=1.0000)` vs. `pos_primer=0.1241` vs. `random=0.0741` | 显式 3 词对角启蒙消除无噪棘轮；含噪同预算（`cap=9`）下，共享核池化以 `3` 参胜 `9` 槽位 `+0.8759` |
| `P-C2-1..3, P-C2-5` | **4/4 PASS** | `κ=0.0,0.15 -> act=1.00`；`κ=0.25 -> act=2.00 (mse=0.073725)`；`κ=0.60 -> act=2.00 (mse=0.044850)`；`b=0.25 -> act=1.35` vs. `b=0.26 -> act=1.00` | 精确复现 `κ ≤ 0.20` 塌缩、`(0.20, 0.70)` 上限封顶及 `G=100` 在 `b=1/4` 的刀刃跳变 |
| `P-C2-4` ($\kappa \in \{0.70, 0.90\}$) | **FAIL**（留壁） | `κ=0.70`: `act=7.25, mse=0.035180`；`κ=0.90`: `act=7.60, mse=0.027509`（`act ≥ 6.0` 通过，`mse < 0.005` 未过） | $\kappa \ge 2b$ 确实跨越 `2 -> 7+` 活跃符分水岭，但绝对值折点左右不对称斜率使随机初值异步最优响应停驻于局部分区（均方误 `0.028–0.035`） |

### 3.3 `MC4` 干预闭环与真实世界跨领域基准（`4/8 PASS · 4/8 FAIL`，`MC4-FREEZE-SPEC.json` SHA-256 `7303b5c2...`）
| 实验与预测 | 判决 | 实测关键数字与严格同类对比 |
|---|---|---|
| **`P-B4` (Exp B 无噪 3-正交原子锚)** | **PASS** | `cap = 9` 下保留 3 个正交样本 + 6 随机抽样，40 代准确率与单射度全恢复 **`1.0000`** |
| **`P-B5` (Exp B 有噪 `0.05` 原子锚)** | **FAIL** | 仅覆 `1×` 最小正交跨度下 `comp_full = 0.1444`（`78/540`，同类准确率对比同种子无覆盖对照组 `0.0519` [`28/540`] 增益 `50/540 = +0.0926`；同度量**不同输出类比例**为 `0.4037` [`218/540`] 对无覆盖对照组 `0.2148` [`116/540`]）——最小单次跨度虽保护了输出差异度免于彻底坍缩，但对单次噪声漂移仍脆弱（冗余多次核验为合理待验假说） |
| **`P-C4` (`b=0.35` 跨 `2b` 探针扫参)** | **FAIL** | 随 `p_eff` 跨过 `2b=0.70` 活跃符数从 `1.00 -> 2.00 -> 7.25 -> 7.60` 跃升；按已证之对称绝对惩罚定理 `probed_abs_truthful_global_min`，在 $0 \le b, 0 \le p_{\mathrm{eff}}, 2b \le p_{\mathrm{eff}}$ 下真值 $a = s$ 为全轴弱全局极小点（故不存在负偏置），实测 `probed_mse = 0.027511` 未达 `< 0.015` 之故在于**近视贪心离散最佳响应停驻在不规则多区间局部分区** |
| **`P-C5` (1-消息吸收陷阱逃逸)** | **PASS** | 确定性最优响应永久死锁于 `1.00` 符（`mse=0.083325`），加入 `eps=0.10` 探索扰动即逃逸至 **`7.75`** 符（`mse=0.027386`） |
| **`P-R1` (`Real-Bio` 标准 IUPAC 遗传密码)** | **FAIL** | 真实 64 密码子化学组守恒率 `0.5104`（同义 `0.2396`）高于 2,000 个等简并度随机密码子均值 `0.4497 ± 0.0321`，处于 **`96.03%`** 分位（$85/2000 = 0.0425$，Monte Carlo $p = 0.0430$，未达预注册门槛 `> 98.0%`） |
| **`P-R2` (`Real-Unicode-CJK` 官方大表)** | **PASS** | 基于正式库 `Unihan_Variants.txt` 全部 8 个异体字段（含 `kSpoofingVariant`）连通归并得 `16825 -> 7554` 商类（压缩率 **`0.5510`**）；ISO 639-3 现存个体语言 `7021` 对 ISO 15924 全部 226 个登录项之比 **`31.07x`** |
| **`P-R3` (`Real-AI-RL` REINFORCE 泛化)** | **PASS** | 在 `3×3` 仅见 `6/9` 训练对条件下，采用**分槽信号奖励 + 分解结构**之策略梯度未见准确率 **`1.0000`** vs. 单奖励扁平结构 **`0.0000`** |
| **`P-R4` (`Real-AI-RL` 偏置便宜话策略梯度)** | **FAIL** | 软策略梯度自身熵噪声遏制了完全废话塌缩（`unprobed_mse = 0.062500 < 0.065`），探针 `0.90` 虽降 MSE 至 `0.051389`（降幅 `0.011111 < 0.030`），但固定步长限制了边界锐化 |
