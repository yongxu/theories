# 多层级最优符号核：字 × 数学/逻辑 双轨伴随稿（Paper 6 伴随核）

> **身份定位（Stratum 1 · Firewall 1 · Firewall 2）：** 本伴随核作为主论文 [paper6-universal-grammar-of-multilevel-codes.md](paper6-universal-grammar-of-multilevel-codes.md) 的概念与形式紧缩版本，依据 [Ren 的字本位探索路径](../../sources/15-codex-theory-conversations/2026-12-03-multilevel-optimal-symbol-kernel.md) 与 `DL2` 四角色正典规范构造：**凡有 `DL2` 单字严格对齐之处以单字入式，并标明四角色（`Map / Projection / Construction / Orientation`）；凡涉 Paper-6 特有领域结构或实数定量域且无现成 `DL2` 根字者，明确标注 `[Paper-6 本地记号]` 并直接使用纯数学/逻辑记号。** 全稿避免「生」字在规范伦理（`生[∅_dyn]`）之外的日常词碰撞。

---

## 一、字 × 数学/逻辑 正典对照表（严格对齐 `DL2` 角色体系）

> 严格边界声明：`通` 在 `DL2` 中已由 `«两向有常则通»` 占定为双向可达关系，本稿不再复用 `通` 指代信道容量；原有 `扩` 亦不复用，扩展细化统一回归 `DL2` 已验证之 **`宽`**（`Becoming.Kernel.Modal.widening_refines_separates`）。

| 记号 | 来源与 `DL2` 四角色 | 形式语义与数学/逻辑表达 | Lean 4 精准锚点 |
|---|---|---|---|
| `界` | `DL2 根字` (`R1 · Map`) | $\forall c,\; \mathrm{live}(c, x) \leftrightarrow \mathrm{live}(c, y)$（`ContextEq`） | `Becoming.Kernel.Modal.ContextEq` |
| `同` | `DL2 根字` (`R1 · Map`) | 等价同纤维：$q(s)=q(t) \implies \mathrm{ContextEq}(s,t)$ | `MultiLevelCodes.Core.exactProtocol_alphabet_lower_bound` |
| `合` | `DL2 根字` (`R1 · Map`) | $J(u, v, w) := u \mathbin{\Vert} v = w$，`Joining.Lifts` 同态维持 | `MultiLevelCodes.Core.CompEncoder.lifts_concatJoining` |
| `限` | `DL2 根字` (`R2 · Map`) | 统一负担 `unifiedBurden` 与有限维持上限 `cap` | `MultiLevelCodes.Core.unified_burden_separation` |
| `失` | `DL2 根字` (`R2 · Map`) | $(a - (s + b))^2$ 或 `SharedCodes.Loses` 失去区分 | `MultiLevelCodes.Core.overcoarse_imposition_loses_and_needs_outside` |
| `序` | `DL2 根字` (`R2 · Map`) | 严格序三明治 $|\Sigma_{\text{粗}}| < |\Sigma_{\text{中}}| < |\Sigma_{\text{细}}|$ | `MultiLevelCodes.Core.sweetSpot_finite_carrier_witness` |
| `代` | `DL2 根字` (`R4 · Map`) | $t \in \mathbb{N}$ 世代迭代传习：`recIterEncode` / `IteratedCompTrace` | `MultiLevelCodes.Learning.sampled_iterated_learning_survives_forever` |
| `盲` | `DL2 派生` (`Map`) | 粗码合流对立境：$\neg \mathrm{ExactSummary}(\mathrm{live}, q)$ | `MultiLevelCodes.Core.alphabet_too_small_forces_blindness` |
| `码` | `DL2 派生` (`Projection`) | 有界原子核：`BoundedCompEncoder`，最小商：`MinimalCanonicalCode` | `MultiLevelCodes.Core.bounded_compositional_dictionary_separation` |
| `锁` | `DL2 派生` (`Map`) | 共识停驻不动点：$\forall k\,i,\; r_{n+k}(i,m)=f_2$ | `MultiLevelCodes.Core.shared_code_lockin_preserves_redundancy` |
| `宽` | `DL2 派生` (`Construction`) | 显式划分器构造 `splitObsStage` 且打破 `¬ SealingConstraint` | `MultiLevelCodes.Learning.open_refinement_discovers_blind_pair` |
| `开` | `DL2 派生` (`Construction`) | 守核且具余量时必存在可扩接口 `nonSealingExtensionStage` | `MultiLevelCodes.Core.living_symbol_system_cannot_seal` |
| `漂` | `DL2 派生` (`Projection`) | 跨群漂移耗失率 $d_{\mathrm{drift}} > d_{\mathrm{dec}}$ | `MultiLevelCodes.Core.cross_community_drift_drives_decoupling` |
| `探` | `DL2 派生` (`Construction`) | 突击布尔校验与期望罚项 $p_{\mathrm{eff}}\,|a-s|$ | `MultiLevelCodes.Core.private_probe_restores_honest_resolution` |
| `c₁, c₂, λ, λ*` | `[Paper-6 本地记号]` | 连续代价 $c_{\mathrm{surf}} < c_{\mathrm{sem}}$ 与临界耦联率 $\lambda^* = \frac{c_{\mathrm{sem}} - c_{\mathrm{surf}}}{d_{\mathrm{drift}} - d_{\mathrm{dec}}}$ | `MultiLevelCodes.Dynamics.real_decoupling_critical_rate` |
| `b, N, [aᵢ]` | `[Paper-6 本地记号]` | Crawford–Sobel 激励偏置 $b>0$、任意 $N$ 分区与均衡等价 | `MultiLevelCodes.Dynamics.monotone_equilibrium_implies_csPartition` |
| `E_k(m)` | `[Paper-6 本地记号]` | 扁平枚举下界 $(m+1)^k$ 与对数比特 $\log_2((m+1)^k)$ | `MultiLevelCodes.Dynamics.flat_hierarchy_log_bits_vs_compositional` |
| `⊬ Worth` | `Firewall 2 (Orientation 边界)` | 记入独立性防线：结构最优定律不蕴涵任意规范优劣 `Worth` | `MultiLevelCodes.Core.symbol_optimality_never_entails_worth` |

---

## 二、九条核心定理式（`[前提] ⊢ 结论` 严格写明前提与边界）

全部形式化内核归于 `MultiLevelCodes`（**`109` 条机检定理 / `158` 项声明**：零公理 `[]` 占 `Core` `61` 条 + `Learning` `27` 条；标准 Mathlib 公理占 `Dynamics` `21` 条）：

1. **商码唯一性（附截面与给定最小码前提）**  
   $[\mathrm{mc} : \mathrm{MinimalCanonicalCode}\ \mathrm{live}\ \Sigma,\; \mathrm{ExactSummary}\ \mathrm{live}\ q',\; q'(\mathrm{rep}'(\sigma')) = \sigma']$  
   $\vdash \exists! \pi : \Sigma' \to \Sigma,\; \forall s,\; \pi(q'(s)) = \mathrm{mc.encode}(s)$（`MultiLevelCodes.Core.minimalCode_universal_factorization`、`MultiLevelCodes.Core.minimalCodes_unique_up_to_iso`）。

2. **有限载体甜点三明治（`TriState` 三元载体非空见证）**  
   在真三元有限载体 `MultiLevelCodes.Core.TriState` 上以 `2 < 3 < 5` 实证确立中间精密且可行之甜点序（`MultiLevelCodes.Core.sweetSpot_finite_carrier_witness`）。

3. **同一加法负担泛函下的组合充分分离（`unifiedBurden`）**  
   $[\mathrm{enc} : \mathrm{BoundedCompEncoder}\ \Sigma_0\ m,\; (m+1) + \mathrm{opUpkeep} + k < (m+1)^k + 1]$  
   $\vdash \mathrm{unifiedBurden}\langle m+1, \mathrm{opUpkeep}, k\rangle < \mathrm{unifiedBurden}\langle |\mathrm{alph}_{\mathrm{flat}}|, 0, 1\rangle$  
   在两元有限载体 `boolBoundedEncoder` 上具象为 `2 + 2 + 4 = 8 < 17 ≤ |alphFlat| + 1`（`MultiLevelCodes.Core.unified_burden_separation`、`MultiLevelCodes.Core.unified_burden_bool_witness`）。

4. **双群解耦相变临界率 $\lambda^*$ 与零漂退化**  
   $[c_{\mathrm{surf}} < c_{\mathrm{sem}},\; d_{\mathrm{dec}} < d_{\mathrm{drift}}] \vdash B_{\mathrm{dec}} < B_{\mathrm{surf}} \iff \lambda > \lambda^*$；零漂 $d_{\mathrm{drift}} \le d_{\mathrm{dec}}$ 下表层码全频占优。整数见证为 `15 < 21` vs. **`25 < 55`**（`MultiLevelCodes.Core.decoupled_multidialect_witness`、`MultiLevelCodes.Dynamics.real_decoupling_critical_rate`）。

5. **死记穷尽与原子覆全下的代际无假设自持**  
   - 非平凡构造编码 `MultiLevelCodes.Learning.altBinaryEnc`（`atom 2 ≠ 2`）仅凭 `{0,1}` 一致零样本对齐全部 $16$ 态（`MultiLevelCodes.Learning.understanding_vs_memorizer_witness`）。  
   - 无前置传真假设之显式学习链 `recIterEncode` 只要每代样本覆全 `atomicExemplars m` 即全代永存（`MultiLevelCodes.Learning.sampled_iterated_learning_survives_forever`）；遗漏任意两原子即崩（`MultiLevelCodes.Learning.learnCompEncode_collapses_on_two_omitted_atoms`）。条件版由 `MultiLevelCodes.Learning.compositional_language_survives_bottleneck_forever` 给出。

6. **锁闭停驻与过粗强加之外源依赖**  
   同采 `f2` 永驻；前态 $X$ 切入全群同采粗码 $c$ 且无外存则永不复分（`MultiLevelCodes.Core.shared_code_lockin_preserves_redundancy`、`MultiLevelCodes.Core.overcoarse_imposition_loses_and_needs_outside`、`MultiLevelCodes.Core.overcoarse_imposition_witness`）。

7. **任意 $N$ 区间 Crawford–Sobel $\leftrightarrow$ 贝叶斯–纳什均衡等价桥**  
   - 离散 `MultiLevelCodes.Core.State3`（`0` 公理）：`bias >= 2` 强制全均衡塌为恒定接收动作（`MultiLevelCodes.Core.large_bias_forces_babbling_only`）。  
   - 连续 $[0,1]$（`Dynamics`）：`MultiLevelCodes.Dynamics.csPartition_receiver_best_response` 与 `MultiLevelCodes.Dynamics.csPartition_sender_incentive_compatible` 直接证明任意 $N$ 分区均满足后验均值最优与发送方严格激励相容；逆定理 `MultiLevelCodes.Dynamics.monotone_equilibrium_implies_csPartition` 证明任意单调边界均衡必为 `CSPartition`，直接导出 `b >= 1/4` 无非退化单调均衡（`MultiLevelCodes.Dynamics.monotone_equilibrium_quarter_bias_babbling`）。

8. **突击私探、等价偏置与显式分裂器构造破封**  
   - 存在性检出 `MultiLevelCodes.Core.private_probe_restores_honest_resolution` 与配平方有效偏置 $b_{\mathrm{eff}} = b - p_{\mathrm{eff}}/2$（`MultiLevelCodes.Dynamics.probed_quadratic_loss_effective_bias`）。  
   - 在单一 `OpenOntology.RefiningExtension` 上，`MultiLevelCodes.Learning.symbol_refinement_repairs_blind_split` 与显式分裂台阶段构造 `MultiLevelCodes.Learning.open_refinement_discovers_blind_pair`（配对 `(O.obs s, dist s)`）无需外加前提即同时保持旧证书、切分盲区并打破 `OpenOntology.SealingConstraint`。

9. **Firewall 2 三前提非蕴涵律**  
   $[\mathrm{ParamIndep}(\mathrm{optLaw}),\; \mathrm{optLaw}\ p\ v,\; \neg \mathrm{Worth}\ v_0] \vdash \neg (\forall p'\,v',\; \mathrm{optLaw}\ p'\,v' \to \mathrm{Worth}\ v')$（`MultiLevelCodes.Core.symbol_optimality_never_entails_worth`）。

---

## 三、Firewall 1 双轮预注册实测对照（`MC3` `5/9` · `MC4` `4/8`）

### 3.1 `MC3` 初始冻结实验（`5/9 PASS · 4/9 FAIL`，`FREEZE-SPEC.json` 绝不改动）
- **实验 A (`P-A1..A3` 3/3 PASS)**：`drift=10` 从 `0.0100` (`λ=1`) 跃至 `0.9938` (`λ=5`)；零漂 `λ=12` 守于 `0.0105`；锁定对照 `0.9907` vs. `0.0115`。
- **实验 B (`P-B1, P-B2 FAIL · P-B3 PASS`)**：无结构随机抽样下单指定 `(位, 值)` 遗漏率虽仅 $2.6\%$（$=(2/3)^9$），任一槽位出现遗漏之总概率实为 $\approx 21.59\%$：`comp_full(9, 0.0) = 0.2037`，`comp_full(9, 0.05) = 0.0648`（种子 `20950` 揭示有噪条件下已合并映射亦可被突变重劈，故非无噪全吸收），高噪壁 `0.0574`。
- **实验 C (`P-C1 PASS · P-C2, P-C3 FAIL`)**：`b=0 -> mse=0.001445 (7.75 符)`；`b=0.25 -> mse=0.081840 (1.60 符)`（100 点网格平局 artifact）；`b=0.35 -> probed_mse=0.073725 (2.00 符)`（因 $p_{\mathrm{eff}}=0.25 \ll 2b=0.70$）。

### 3.2 `MC4` 干预闭环与真实世界跨领域基准（`4/8 PASS · 4/8 FAIL`，`MC4-FREEZE-SPEC.json` SHA-256 `7303b5c2...`）

| 实验与预测 | 判决 | 实测关键数字与科学发现 |
|---|---|---|
| **`P-B4` (Exp B 无噪 3-正交原子锚)** | **PASS** | `cap = 9` 下保留 3 个正交样本 + 6 随机抽样，40 代准确率与单射度全恢复 **`1.0000`** |
| **`P-B5` (Exp B 有噪 `0.05` 原子锚)** | **FAIL** | 仅覆 `1×` 最小正交跨度下 `comp_full = 0.1444`（仅比 MC3 高 `+0.0796`，未达 `+0.50`），但 **`injectivity = 0.4037`** 远高于无覆盖对照组 `0.0519`——**有噪信道需 $\ge 3\times$ 冗余校验，单倍覆盖仍会被单次噪声篡改** |
| **`P-C4` (`b=0.35` 跨 `2b` 探针扫参)** | **FAIL** | `p_eff` 跨过 `2b=0.70` 时活跃符数从 `1.00 -> 2.00 -> 7.25 -> 7.60` 陡升，但因近视最劣解停在非均分多段与偏置反转（`b_eff=-0.10`），`probed_mse = 0.027511`（未达 `< 0.015`） |
| **`P-C5` (1-消息吸收陷阱逃逸)** | **PASS** | 确定性最优响应永久死锁于 `1.00` 符（`mse=0.083325`），加入 `eps=0.10` 探索扰动即逃逸至 **`7.75`** 符（`mse=0.027386`） |
| **`P-R1` (`Real-Bio` 标准 IUPAC 遗传密码)** | **FAIL** | 真实 64 密码子单碱基突变化学组守恒率 `0.5104`（同义 `0.2396`）高于 2,000 个等简并度随机密码子均值 `0.4497 ± 0.0321`，处于 **`96.03%`** 分位（略低于预注册激进门槛 `98.0%`） |
| **`P-R2` (`Real-Unicode-CJK` 官方大表)** | **PASS** | 基于正式库 `Unihan_Variants.txt`、`16825` 个异体相关码位归并为 `7554` 商类（压缩率 **`0.5510`**）；现存个体语言数 `7021` 与书写系统 `226` 之比达 **`31.07x`** |
| **`P-R3` (`Real-AI-RL` REINFORCE 泛化)** | **PASS** | 在 `3×3` 仅见 `6/9` 训练对条件下，分解式策略梯度在 3 个未见组合达 **`1.0000`** vs. 扁平式 **`0.0000`** |
| **`P-R4` (`Real-AI-RL` 偏置便宜话策略梯度)** | **FAIL** | 软策略梯度自身熵噪声遏制了完全废话塌缩（`unprobed_mse = 0.062500 < 0.065`），探针 `0.90` 虽降 MSE 至 `0.051389`（降幅 `0.011111 < 0.030`），但离散策略梯度步长限制了精细收敛 |
