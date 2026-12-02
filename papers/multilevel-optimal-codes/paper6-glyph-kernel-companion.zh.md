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
| `限` | `DL2 根字` (`R2 · Map`) | 维持上限 $\mathrm{cap} \in \mathbb{N}$ 与字典规则代价 | `MultiLevelCodes.Core.communication_sweet_spot_sandwich` |
| `失` | `DL2 根字` (`R2 · Map`) | $(a - (s + b))^2$ 或 `SharedCodes.Loses` 失去区分 | `MultiLevelCodes.Core.overcoarse_imposition_loses_and_needs_outside` |
| `序` | `DL2 根字` (`R2 · Map`) | 严格序三明治 $|\Sigma_{\text{粗}}| < |\Sigma_{\text{中}}| < |\Sigma_{\text{细}}|$ | `MultiLevelCodes.Core.sweetSpot_finite_carrier_witness` |
| `代` | `DL2 根字` (`R4 · Map`) | $t \in \mathbb{N}$ 世代迭代传习：`recIterEncode` / `IteratedCompTrace` | `MultiLevelCodes.Learning.sampled_iterated_learning_survives_forever` |
| `盲` | `DL2 派生` (`Map`) | 粗码合流对立境：$\neg \mathrm{ExactSummary}(\mathrm{live}, q)$ | `MultiLevelCodes.Core.alphabet_too_small_forces_blindness` |
| `码` | `DL2 派生` (`Projection`) | 有界原子核：`BoundedCompEncoder`，最小商：`MinimalCanonicalCode` | `MultiLevelCodes.Core.bounded_compositional_dictionary_separation` |
| `锁` | `DL2 派生` (`Map`) | 共识停驻不动点：$\forall k\,i,\; r_{n+k}(i,m)=f_2$ | `MultiLevelCodes.Core.shared_code_lockin_preserves_redundancy` |
| `宽` | `DL2 派生` (`Construction`) | 细化等价划界 $\mathrm{Obs}_2 \subseteq \mathrm{Obs}_1$ 且不封死 `¬ SealingConstraint` | `MultiLevelCodes.Learning.symbol_refinement_repairs_blind_split` |
| `开` | `DL2 派生` (`Construction`) | 守核且具余量时必存在可扩接口 `nonSealingExtensionStage` | `MultiLevelCodes.Core.living_symbol_system_cannot_seal` |
| `漂` | `DL2 派生` (`Projection`) | 跨群漂移耗失率 $d_{\mathrm{drift}} > d_{\mathrm{dec}}$ | `MultiLevelCodes.Core.cross_community_drift_drives_decoupling` |
| `探` | `DL2 派生` (`Construction`) | 突击布尔校验与期望罚项 $p_{\mathrm{eff}}\,|a-s|$ | `MultiLevelCodes.Core.private_probe_restores_honest_resolution` |
| `c₁, c₂, λ, λ*` | `[Paper-6 本地记号]` | 连续代价 $c_{\mathrm{surf}} < c_{\mathrm{sem}}$ 与临界耦联率 $\lambda^* = \frac{c_{\mathrm{sem}} - c_{\mathrm{surf}}}{d_{\mathrm{drift}} - d_{\mathrm{dec}}}$ | `MultiLevelCodes.Dynamics.real_decoupling_critical_rate` |
| `b, N, [aᵢ]` | `[Paper-6 本地记号]` | Crawford–Sobel 激励偏置 $b>0$、分区数 $N$ 与 $2bN(N-1)<1$ | `MultiLevelCodes.Dynamics.crawford_sobel_partition_ceiling` |
| `E_k(m)` | `[Paper-6 本地记号]` | 扁平枚举下界 $(m+1)^k$ 与对数比特 $\log_2((m+1)^k)$ | `MultiLevelCodes.Dynamics.flat_hierarchy_log_bits_vs_compositional` |
| `⊬ Worth` | `Firewall 2 (Orientation 边界)` | 记入独立性防线：结构最优定律不蕴涵任意规范优劣 `Worth` | `MultiLevelCodes.Core.symbol_optimality_never_entails_worth` |

---

## 二、九条核心定理式（`[前提] ⊢ 结论` 严格写明前提与边界）

全部形式化内核归于 `MultiLevelCodes`（`128` 条机检定理 / `182` 项声明：零公理 `[]` 占 `Core` `59` 条 + `Learning` `34` 条；标准 Mathlib 公理占 `Dynamics` `35` 条）：

1. **商码唯一性（附截面与给定最小码前提）**  
   $[\mathrm{mc} : \mathrm{MinimalCanonicalCode}\ \mathrm{live}\ \Sigma,\; \mathrm{ExactSummary}\ \mathrm{live}\ q',\; q'(\mathrm{rep}'(\sigma')) = \sigma']$  
   $\vdash \exists! \pi : \Sigma' \to \Sigma,\; \forall s,\; \pi(q'(s)) = \mathrm{mc.encode}(s)$  
   （任意两最小商码互为规范同构：`MultiLevelCodes.Core.minimalCode_universal_factorization`、`MultiLevelCodes.Core.minimalCodes_unique_up_to_iso`。）

2. **有限载体甜点三明治（`TriState` 三元载体非空见证）**  
   $[\mathrm{DistinctUnder}(\mathrm{ContextEq}\ \mathrm{live}, xs),\; |\Sigma_{\text{粗}}| < |xs|,\; \mathrm{upkeep}(|\Sigma_{\text{中}}|) \le \mathrm{cap} < \mathrm{upkeep}(|\Sigma_{\text{细}}|),\; \mathrm{ExactSummary}(\Sigma_{\text{中}})]$  
   $\vdash \neg \mathrm{ExactSummary}(\Sigma_{\text{粗}}) \land |\Sigma_{\text{粗}}| < |\Sigma_{\text{中}}| < |\Sigma_{\text{细}}|$  
   （在真三元有限载体 `MultiLevelCodes.Core.TriState` 上以 `2 < 3 < 5` 实证成立：`MultiLevelCodes.Core.sweetSpot_finite_carrier_witness`。）

3. **多层级字典-规则分离的构造性充分定理（不宣称绝对「唯一必要」）**  
   $[m \ge 1,\; k \ge 1,\; \mathrm{enc} : \mathrm{BoundedCompEncoder}\ \Sigma_0\ m,\; (m+1) + \mathrm{opUpkeep} < (m+1)^k]$  
   $\vdash$（扁平单符词典必遭 $\ge (m+1)^k$ 指数墙；有界有限载体如 `Bool` 组合编码以 $m+1$ 原子词典 + $\mathrm{opUpkeep}$ 规则 + 长度 $k$ 串精确分辨全部 $(m+1)^k$ 状态并保持 `合`。）  
   （分离「词典量」「规则量」与「串长 $k$」三者：`MultiLevelCodes.Core.bounded_compositional_dictionary_separation`、`MultiLevelCodes.Core.boolBounded_separation_witness`、`MultiLevelCodes.Dynamics.flat_hierarchy_log_bits_vs_compositional`。）

4. **双群解耦相变临界率 $\lambda^*$ 与零漂退化**  
   $[c_{\mathrm{surf}} < c_{\mathrm{sem}},\; d_{\mathrm{dec}} < d_{\mathrm{drift}}]$  
   $\vdash B_{\mathrm{dec}} < B_{\mathrm{surf}} \iff \lambda > \lambda^* = \frac{c_{\mathrm{sem}} - c_{\mathrm{surf}}}{d_{\mathrm{drift}} - d_{\mathrm{dec}}}$；且当 $d_{\mathrm{drift}} \le d_{\mathrm{dec}}$ 时 $\forall \lambda \ge 0,\; B_{\mathrm{surf}} < B_{\mathrm{dec}}$。  
   （整数 `0`-公理见证更正精确算数：$15 < 21$ vs. `25 < 55`：`MultiLevelCodes.Core.decoupled_multidialect_witness`、`MultiLevelCodes.Dynamics.real_decoupling_critical_rate`、`MultiLevelCodes.Dynamics.real_zero_drift_always_favors_surface`。）

5. **死记穷尽与原子覆全下的代际无假设自持**  
   - **有限样例记忆必盲：** $[|\mathrm{seen}| + 1 < (m+1)^k] \vdash \neg \mathrm{ExactSummary}(\mathrm{levelLive}\ k, \mathrm{memoCode})$；反之上，非平凡互异构造编码 `MultiLevelCodes.Learning.altBinaryEnc`（在原子 $2$ 处取 $3 \neq 2$）仅凭在 $\{0,1\}$ 一致即在 `allWords 4 1` 全部 $16$ 态上零样本精确对齐真值（`MultiLevelCodes.Learning.understanding_vs_memorizer_witness`）。  
   - **真正无前置传真假设的样本学习链：** 定义显式采样复原算子 `recIterEncode`；只要每代样本均覆全 `atomicExemplars m`（$m+1$ 项单原子样本），无需假设原子不失真即证全代精确存活（`MultiLevelCodes.Learning.sampled_iterated_learning_survives_forever`）；反之，只要随机遗漏任意两原子 $v_1 \neq v_2$，学习器即刻塌并至统一退避符并摧毁 `ExactSummary`（`MultiLevelCodes.Learning.learnCompEncode_collapses_on_two_omitted_atoms`）。  
   - **条件保留对照：** 在显式假设 `atom_transmitted` 前提下的条件延续结论见 `MultiLevelCodes.Learning.compositional_language_survives_bottleneck_forever`。
   - **原子基核棘轮、随机几何衰减与共享基核启蒙（Row `MC5`）：** `MultiLevelCodes.Learning.atomic_homonym_ratchet`（`0` 公理）证明任意不同两原子于某代被遗漏且无外源注入时，即便后续全代补齐样本亦永久锁并至退避符并摧毁各层 `ExactSummary`；`MultiLevelCodes.Dynamics.random_sampling_survival_decays_geometrically` 证明固定抽样量下随机存活率 $(1-(m/(m+1))^N)^T$ 严格指数衰减至 $0$；`MultiLevelCodes.Learning.shared_nucleus_vs_position_specific_primer` 证明共享原子核仅需 $m+1$ 启蒙项（例 `3 < 9 < 27`，`MultiLevelCodes.Learning.shared_nucleus_witness_k3_m2`），严格少于分槽启蒙表 $k(m+1)$。

6. **锁闭停驻与过粗强加之外源依赖**  
   $[r_n(i,m)=r_n(j,m)=f_2] \vdash \forall k,\; r_{n+k}(i,m)=f_2 \land f_2 \neq f_0 \land f_2 \neq f_1$；从强加前态 $X$（$X_i(m) \neq X_i(m')$）切入全群同采粗码 $c$（$c(m)=c(m')$）之运行 $r_n = \mathrm{impose}\ c\ X$，不仅当步抹除区分，且内外无保留则此后 $\forall k\,h,\; r_{n+k}(h,m)=r_{n+k}(h,m')$（`MultiLevelCodes.Core.shared_code_lockin_preserves_redundancy`、`MultiLevelCodes.Core.overcoarse_imposition_loses_and_needs_outside`、`MultiLevelCodes.Core.overcoarse_imposition_witness`）。

7. **策略便宜话塌缩与构造性双区间均衡桥**  
   - 离散 `MultiLevelCodes.Core.State3`（`0` 公理）：$\mathrm{bias}=0$ 支撑真值全显；$1 \le \mathrm{bias}$ 毁全显；$2 \le \mathrm{bias}$ 迫使全体均衡塌为恒定接收动作（`MultiLevelCodes.Core.large_bias_forces_babbling_only`）。  
   - 连续 $[0,1]$（`Dynamics`）：对满足边界差分方程之 `MultiLevelCodes.Dynamics.CSPartition` 成立 $2bN(N-1)<1$ 与 $b \ge 1/4$ 时 $N \ge 2$ 不可行（`MultiLevelCodes.Dynamics.crawford_sobel_quarter_bias_forces_babbling`）；且在 $0 < b < 1/4$ 下直接证得 `twoIntervalBoundary` 满足 Uniform[0,1] 后验均值最优响应与发送方激励相容，整体方差严格降至 $(a_1^3 + (1-a_1)^3)/12 < 1/12$（`MultiLevelCodes.Dynamics.twoInterval_receiver_best_response`、`MultiLevelCodes.Dynamics.twoInterval_sender_incentive_compatible`）。一般博弈均衡到 `CSPartition` 的完整归约依循文献引用 Crawford & Sobel (1982)。

8. **突击私探、等价偏置与单一开放扩展的耦合破封**  
   - `MultiLevelCodes.Core.private_probe_restores_honest_resolution` 证明对掩蔽表面政策**存在**可捕获之布尔突击挑战（存在性检出，非随机单抽必中，亦非完整群体恢复证明）。  
   - `MultiLevelCodes.Dynamics.probed_quadratic_loss_effective_bias` 配平方恒等式揭示有效偏置 $b_{\mathrm{eff}} = b - p_{\mathrm{eff}}/2$：$2b \le p_{\mathrm{eff}}$ 时真值占优，而跨越 $1/4$ 门槛等价于 $2(b - 1/4) < p_{\mathrm{eff}}$（`MultiLevelCodes.Dynamics.probed_effective_bias_below_quarter_iff`）。
   - **突击私探全绝对值三区间定理与离散刀刃边界（Row `MC5`）：** 对含全绝对值惩罚 $L_S(s,a)=(a-(s+b))^2+\kappa|a-s|$ 之 `MultiLevelCodes.Dynamics.ProbedCSPartition` 精确确立三重相位：（i）$\kappa \le 2b - 1/2$ 仍完全塌缩为 `N=1` 废话（`MultiLevelCodes.Dynamics.probed_collapse_below_escape_threshold`）；（ii）$2b - 1/2 < \kappa < 2b$ 严格存在解像上限 $(2b-\kappa)N(N-1)<1$（如 `MC3` 点 `b=0.35, kappa=0.25` 必限 $N \le 2$：`MultiLevelCodes.Dynamics.probed_mc3_point_caps_at_two`）及闭式双区间均衡 $a_1 = 1/2 - 2b/(1+2\kappa)$（`MultiLevelCodes.Dynamics.probed_two_interval_exact_equilibrium`）；（iii）$2b \le \kappa$ 当且仅当严格全局真言（双向越界 $a \neq s$ 均劣于真报，`MultiLevelCodes.Dynamics.probed_strict_global_truthful_of_ge_two_bias`、`MultiLevelCodes.Dynamics.probed_global_truthful_iff`）。另证 `MultiLevelCodes.Dynamics.finite_grid_quarter_bias_knife_edge` 刻画有限 $G$ 点网格在 $k=1, b=1/4$ 的精准平局与 $1/4 < b$ 全塌缩。  
   - 在**同一条** `OpenOntology.RefiningExtension`（$O_1 \to O_2$）上，`MultiLevelCodes.Learning.symbol_refinement_repairs_blind_split` 由 `ext.obs_refines` 直接推出新码继承旧全数封闭证书、切分粗码盲区、并打破 `OpenOntology.SealingConstraint ext`（不再将静态永固宣称为「必亡」，而是证明有余量阶段总存非封死可扩台阶：`MultiLevelCodes.Core.living_symbol_system_cannot_seal`）。

9. **Firewall 2 三前提非蕴涵律（不裁剪前提）**  
   $[\mathrm{ParamIndep}(\mathrm{optLaw}),\; \mathrm{optLaw}\ p\ v,\; \neg \mathrm{Worth}\ v_0] \vdash \neg (\forall p'\,v',\; \mathrm{optLaw}\ p'\ v' \to \mathrm{Worth}\ v')$  
   （三条件缺一不可：无 `optLaw p v` 则矛盾前提可推出一切，无反例 `v₀` 则平凡真 `Worth := True` 可被推出；见 `MultiLevelCodes.Core.symbol_optimality_never_entails_worth` 与 `MultiLevelCodes.Core.decoupling_never_entails_community_worth`。）

---

## 三、Firewall 1 预注册实测对照（`MC3`：`5/9 PASS · 4/9 FAIL`，绝不改阈值）

冻结规范 `FREEZE-SPEC.json` SHA-256 `53e20ff63adc08583d678c389a9a521e35bf71fc2f1d19add4c139c3176aeaaf`（勘误注：元数据 `created_utc` 误记了本地 UTC+7 时钟 `2026-12-03T02:11:00Z`，实际对应 UTC `19:11:00Z`，早于冻结提交 `ad27bf3517` `19:15:13Z` 与实验提交 `86ea5e164d` `19:16:56Z`）。20 粒种子严格重算实测总分 **`5/9 PASS · 4/9 FAIL`**：

| 实验与预测 | 判决 | 20 粒种子实测关键数值 | 机械诊断与模型修正启示 |
|---|---|---|---|
| **实验 A (`P-A1..A3`)** | **3/3 PASS** | `drift=10, λ=1 -> 0.0100`，`λ=5 -> 0.9938`；零漂 `λ=12 -> 0.0105`；锁定对照 `0.9907` vs. `0.0115` | 高漂移跨界群确于 $\lambda^*$ 锐翻，零漂永久驻留表层，且 `coord_bonus = 20.0` 造成极强迟滞锁定 |
| **实验 B (`P-B1, P-B2 FAIL · P-B3 PASS`)** | **1/3 PASS** | `comp_full(9, 0.0) = 0.2037`，`comp_full(9, 0.05) = 0.0648`；高噪崩壁 `comp_full(6, 0.30) = 0.0574` | 无结构随机抽样下，单个指定 `(位, 值)` 遗漏率虽仅 $2.6\%$（$=(2/3)^9$），任一槽位出现遗漏之总概率却达 $\approx 21.59\%$；在无噪恒等初值模型下，遗漏原子跌落退避 `0` 即永久合并（Lean 定理 `learnCompEncode_collapses_on_two_omitted_atoms` 之精确实例）；**但一旦加入非零噪声**（如 `P-B2` 种子 `20950` 第 9 代），随机突变会将已合并位置 `[0,0,0]` 重新劈分为 `[2,0,0]`，故失败机制必须严格区分「无噪吸收合流」与「有噪误差重分」，且需区分仿真 9 位独立映射与 Lean 共享单核的区别；制度化原子词典覆盖是防遗漏的核心待验假说 |
| **实验 C (`P-C1 PASS · P-C2, P-C3 FAIL`)** | **1/3 PASS** | `b=0 -> mse=0.001445 (7.75 符)`；`b=0.25 -> mse=0.081840 (1.60 符)`，`b=0.35, 0.50 -> mse=0.083325 (1.00 符)`；`b=0.35` 突击 `probed_mse=0.073725 (2.00 符)` | `b=0.25` 恰落 100 点网格临界平局边界 artifact 上；`b=0.35` 下固定惩罚权重 `0.25` 依 `b_eff = 0.35 - 0.125 = 0.225 < 1/4` 仅把偏置压至刚过 `1/4` 门限（对应 `active = 2.00`），远未达到压零真相阈值 `2b = 0.70` |

### 二轮冻结实验（`MC3-R2`：`FREEZE-SPEC-R2.json`，`7/8 PASS · 1/8 FAIL` 如实保留）

二轮冻结规格 `FREEZE-SPEC-R2.json`（SHA-256 `be3f99cfe1480120b2fcd1aefe0a5018130f2d9f1da95b1627e76e1dd84ef986`）在不触碰一轮任何记录的前提下，专门检验上述三项新机制定理：

| 预测编号 | 实测判决 | 20 粒种子核心数据 | 理论对照与诚实留壁诊断 |
|---|---|---|---|
| `P-B2-1..3` (`Exp B2`) | **3/3 PASS** | `noise=0`: `pos_primer=1.0000` vs. `random=0.1333`；`noise=0.05`: `shared_primer=1.0000 (unseen=1.0000)` vs. `pos_primer=0.1241` vs. `random=0.0741` | 显式 3 词对角启蒙彻底消除无噪棘轮；含噪同预算（`cap=9`）下，共享核池化以 `3` 参胜 `9` 槽位 `+0.8759` |
| `P-C2-1..3, P-C2-5` | **4/4 PASS** | `κ=0.0,0.15 -> act=1.00`；`κ=0.25 -> act=2.00 (mse=0.073725)`；`κ=0.60 -> act=2.00 (mse=0.044850)`；`b=0.25 -> act=1.35` vs. `b=0.26 -> act=1.00` | 精确复现 `κ ≤ 0.20` 塌缩、`(0.20, 0.70)` 上限封顶及 `G=100` 在 `b=1/4` 的刀刃跳变 |
| `P-C2-4` ($\kappa \in \{0.70, 0.90\}$) | **FAIL**（留壁） | `κ=0.70`: `act=7.25, mse=0.035180`；`κ=0.90`: `act=7.60, mse=0.027509`（`act ≥ 6.0` 通过，`mse < 0.005` 未过） | $\kappa \ge 2b$ 确实跨越 `2 -> 7+` 活跃符分水岭，但绝对值折点处向左右两翼斜率极度不对称（右斜率 `0` 对左斜率 `-4b`），使随机初值异步最优响应停留在非对称局部极值（均方误 `0.028–0.035`） |

---

## 四、跨域候选对应与 Rule 2 证伪前置声明（Candidate Correspondences）

| 域别 | 候选测量量 | 满足 Lean 理论所需实证依据 | 可直接证伪该对应的经验观测（Defeaters） |
|---|---|---|---|
| **生命演化（密码子与发育核）** | 原子表大小 $m+1$（$4$ 核苷酸 / $20$ 氨基酸）、校正校对酶消耗与代际错误率 | 遗传/形态通道保留离散有限原子表与保真校对界面，免于多基因型彻底退化坍缩 | 观测到无原子校对机制且低样本暴露下高复合体持续 40+ 代无退化 |
| **人类文字史（汉字与表音文字）** | 跨方言音系漂移耗损率 $d_{\mathrm{drift}}$、跨区域持久化交流率 $\lambda$、字素构形学成本 | $\lambda$ 与 $d_{\mathrm{drift}}$ 在汉字多方言大一统区长期超越表音临界值，且字表启蒙识字承担原子覆盖 | 定量语料证明高方言漂移区之纯表音字母比语素文字维护耗损更低且可无字典稳定跨千年，或稳定期非零漂移反占主导 |
| **AI 多智能体与对齐协议** | 语义离散化精度、`probe_prob * probe_penalty`、隐状态跨训练漂移 | 存在 $b>0$ 优化器偏向与有效偏置公式 $b_{\mathrm{eff}} = b - p_{\mathrm{eff}}/2$ | $p_{\mathrm{eff}} \ge 2b$ 仍出现大规模策略欺骗，或单靠表征组合无需验证锚定即可抵抗分布漂移 |
