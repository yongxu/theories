# 多层级最优符号集合内核 · 字 × 数学/逻辑 双基线手册（Row `MC1 + MC2 + MC5 + PP3`）

> **立据原则（对齐 Ren 与 `DL2` 四角色正典）：**  
> 本手册服务于 `MultiLevelCodes`（`128` 条 Lean 4 机检定理 / `182` 项声明：零公理 `[]` 占 `Core` `59` 条与 `Learning` `34` 条；标准 Mathlib 公理占 `Dynamics` `35` 条）。凡已有 `DL2` 校验单字者直接使用单字并标明角色；原有歧义字（`扩` -> **`宽`**；禁用 `通` 复用）已全面对齐；无法以单字无歧义表达之领域结构与连续定量域直接采用数学/逻辑符号。

---

## 一、核心符号词表（字 + 数学/逻辑）

| 符号 | 类别（`DL2` 四角色 / 本地记号） | 精确数学或逻辑定义 | `MultiLevelCodes` Lean 锚点 |
|---|---|---|---|
| `界` | `DL2 根字` (`R1 · Map`) | $\forall c,\; \mathrm{live}(c, x) \leftrightarrow \mathrm{live}(c, y)$（`ContextEq live`） | `Core.exactProtocol_alphabet_lower_bound` |
| `同` | `DL2 根字` (`R1 · Map`) | 忠实商映射：$q(s)=q(t) \implies \mathrm{ContextEq}\ s\ t$ | `Core.minimalCode_universal_factorization` |
| `合` | `DL2 根字` (`R1 · Map`) | 层级并置算子 `concatJoining` 及同态保持 `Joining.Lifts` | `Core.CompEncoder.lifts_concatJoining` |
| `限` | `DL2 根字` (`R2 · Map`) | 有限维持上限 $\mathrm{cap} \in \mathbb{N}$ 与字典维持函数 $\mathrm{upkeep}$ | `Core.communication_sweet_spot_sandwich` |
| `序` | `DL2 根字` (`R2 · Map`) | 严格序夹逼 $|\Sigma_{\text{粗}}| < |\Sigma_{\text{中}}| < |\Sigma_{\text{细}}|$ | `Core.sweetSpot_finite_carrier_witness` |
| `代` | `DL2 根字` (`R4 · Map`) | 世代时间轴 $t \in \mathbb{N}$：`recIterEncode` 与 `IteratedCompTrace` | `Learning.sampled_iterated_learning_survives_forever` |
| `盲` | `DL2 派生` (`Map`) | $\neg \mathrm{ExactSummary}\ \mathrm{live}\ q$（商盲不可分辨） | `Core.alphabet_too_small_forces_blindness` |
| `码` | `DL2 派生` (`Projection`) | 有界原子编码器 `BoundedCompEncoder`（如 `boolBoundedEncoder`） | `Core.bounded_compositional_dictionary_separation` |
| `锁` | `DL2 派生` (`Map`) | 共享听取进入一致不动点 $\forall k\,i,\; r_{n+k}(i,m)=f_2$ | `Core.shared_code_lockin_preserves_redundancy` |
| `宽` | `DL2 派生` (`Construction`) | 细化等价关系并打破 `SealingConstraint` | `Learning.symbol_refinement_repairs_blind_split` |
| `开` | `DL2 派生` (`Construction`) | 有界余量下非封死延伸：`nonSealingExtensionStage` | `Core.living_symbol_system_cannot_seal` |
| `漂` | `DL2 派生` (`Projection`) | 跨群体表面失配耗损率 $d_{\mathrm{drift}} > d_{\mathrm{dec}}$ | `Core.cross_community_drift_drives_decoupling` |
| `探` | `DL2 派生` (`Construction`) | 私有突击验证捕获伪装策略及有效偏置缩减 | `Core.private_probe_restores_honest_resolution` |
| $\lambda^*$ | `[Paper-6 本地记号]` | 连续相变临界耦联频率 $(c_{\mathrm{sem}} - c_{\mathrm{surf}}) / (d_{\mathrm{drift}} - d_{\mathrm{dec}})$ | `Dynamics.real_decoupling_critical_rate` |
| $b, N$ | `[Paper-6 本地记号]` | Crawford–Sobel 激励偏置 $b$ 与分区数 $N$ ($2bN(N-1)<1$) | `Dynamics.crawford_sobel_partition_ceiling` |
| `⊬ Worth` | `Firewall 2 (Orientation)` | 三前提参数独立性：结构最优从不蕴涵规范价值 `Worth` | `Core.symbol_optimality_never_entails_worth` |

---

## 二、九大机制一图总览（全称精确陈述）

1. **商码普遍性质**：给定 `MinimalCanonicalCode live Sym` 与带截面 `rep'` 的精确协议 `q'`，存在唯一忘却态射 $\pi$ 因子分解 `mc.encode`；任意两最小商码存在典范双向同构。
2. **有限甜点夹逼**：在三元有限载体 `TriState` 上以 `2 < 3 < 5` 实证确立：过粗必盲、过细溢限、适中精确可行。
3. **字典-规则组合分离（构造性充分）**：明确区隔原子词典规模 $m+1$、规则维护项 $\mathrm{opUpkeep}$ 与输出串长 $k$；有界有限载体 `boolBoundedEncoder` 证明 `compGrammarUpkeep 1 2 = 4 < 16 = 2^4`，而一切扁平精确单符编码均需 $\ge (m+1)^k$。
4. **双群解耦相变**：连续相变率 $\lambda^*$ 与整数二分见证精确成立（`15 < 21` vs. **`25 < 55`**）；零漂 $d_{\mathrm{drift}} \le d_{\mathrm{dec}}$ 下表层码在一切非负频次上永久占优。
5. **理解 vs. 记忆 & 样本驱动代际传递**：
   - `altBinaryEnc`（原子 2 处取 3）仅凭 $\{0,1\}$ 对齐即匹配全 `16` 个组合，反证死记 `memoCode` 必盲（`understanding_vs_memorizer_witness`）。
   - 无前置传输假设的 `recIterEncode` 证明当且仅当每代样本覆盖 `atomicExemplars m` 时全代永存；遗漏两原子立即合流 collapse（`learnCompEncode_collapses_on_two_omitted_atoms`）。
6. **锁闭停驻与强加抹除**：同采 `f2` 永驻；由前置态 $X$ 切入全群同采粗码 $c$ 且无外存时此后永不复分（`overcoarse_imposition_loses_and_needs_outside` 与非空见证 `overcoarse_imposition_witness`）。
7. **策略塌缩与 2-区间均衡桥**：离散 `State3` 在 `bias >= 2` 强制恒定响应；连续 $[0,1]$ 对 `CSPartition` 成立 $1/4 \le b$ 仅存废话，$0 < b < 1/4$ 下明证 `twoIntervalBoundary` 满足 Uniform[0,1] 后验最优与发送方严格激励相容（`twoInterval_receiver_best_response`、`twoInterval_sender_incentive_compatible`）。
8. **突击验证与单扩展破封**：存在性突击检出 + 全绝对值精确三区间门槛（$\kappa \le 2b - 1/2$ 废话塌缩；$2b - 1/2 < \kappa < 2b$ 精确解像天花板 $(2b-\kappa)N(N-1)<1$ 与 $a_1 = 1/2 - 2b/(1+2\kappa)$；$\kappa \ge 2b$ 当且仅当严格全局真言、`finite_grid_quarter_bias_knife_edge`）；单一 `OpenOntology.RefiningExtension` 下由 `ext.obs_refines` 直接导出保核破封扩展。
9. **Firewall 2（三前提）**：`ParamIndep` + 可满足见证 + 同动力学下反例 $\neg \mathrm{Worth}\ v_0$ $\vdash$ 永不蕴涵全称 `Worth`。
10. **原子棘轮、共享基核启蒙与二轮实测（Row `MC5` + `MC3-R2`）**：无外源重启之多代无噪迭代中一旦遗漏两不同原子即成永久不可逆同音合并（`atomic_homonym_ratchet`），随机固定样本存活率呈几何衰减（`random_sampling_survival_decays_geometrically`），而位置共享原子核仅需 $m+1$ 启蒙 exemplar 严格优于槽位表 $k(m+1)$（`shared_nucleus_vs_position_specific_primer`，`3 < 9 < 27`）；`MC3-R2` 冻结复测达 **`7/8 PASS, 1/8 FAIL`**（`shared_primer` 在 `noise = 0.05, cap = 9` 下保真 `1.0000` 对 `0.1241` / `0.0741`；`P-C2-4` 在 $\kappa \ge 2b$ 虽恢复 `7.25` / `7.60` 活跃符，但非对称斜率局部极值使均方误停在 `0.035180` / `0.027509` 而如实留壁）。
