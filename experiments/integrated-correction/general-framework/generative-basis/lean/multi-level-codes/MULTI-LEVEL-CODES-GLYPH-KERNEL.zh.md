# 多层级最优符号集合内核 · 字 × 数学/逻辑 双基线手册（Row `MC1 + MC2 + MC4 + MC5 + PP3`）

> **立据原则（对齐 Ren 与 `DL2` 四角色正典）：**  
> 本手册服务于 `MultiLevelCodes`（**`140` 条 Lean 4 机检定理 / `200` 项声明**：零公理 `[]` 占 `Core` `61` 条 [`87` 声明] 与 `Learning` `35` 条 [`50` 声明]；标准 Mathlib 公理占 `Dynamics` `44` 条 [`63` 声明]）。凡已有 `DL2` 校验单字者直接使用单字并标明角色；原有歧义字（`扩` -> **`宽`**；禁用 `通` 复用）已全面对齐；无法以单字无歧义表达之领域结构与连续定量域直接采用数学/逻辑符号。

---

## 一、核心符号词表（字 + 数学/逻辑）

| 符号 | 类别（`DL2` 四角色 / 本地记号） | 精确数学或逻辑定义 | `MultiLevelCodes` Lean 锚点 |
|---|---|---|---|
| `界` | `DL2 根字` (`R1 · Map`) | $\forall c,\; \mathrm{live}(c, x) \leftrightarrow \mathrm{live}(c, y)$（`ContextEq live`） | `Core.exactProtocol_alphabet_lower_bound` |
| `同` | `DL2 根字` (`R1 · Map`) | 忠实商映射：$\mathrm{mc.encode} = \pi \circ q'$ | `Core.minimalCode_universal_factorization` |
| `合` | `DL2 根字` (`R1 · Map`) | 层级并置算子 `concatJoining` 及同态保持 `Joining.Lifts` | `Core.CompEncoder.lifts_concatJoining` |
| `限` | `DL2 根字` (`R2 · Map`) | 统一负担 `unifiedBurden` 与有限维持上限 `cap` | `Core.unified_burden_separation` |
| `序` | `DL2 根字` (`R2 · Map`) | 严格序夹逼 $|\Sigma_{\text{粗}}| < |\Sigma_{\text{中}}| < |\Sigma_{\text{细}}|$ | `Core.sweetSpot_finite_carrier_witness` |
| `代` | `DL2 根字` (`R4 · Map`) | 世代时间轴 $t \in \mathbb{N}$：`recIterEncode` 与 `IteratedCompTrace` | `Learning.sampled_iterated_learning_survives_forever` |
| `盲` | `DL2 派生` (`Map`) | $\neg \mathrm{ExactSummary}\ \mathrm{live}\ q$（商盲不可分辨） | `Core.alphabet_too_small_forces_blindness` |
| `码` | `DL2 派生` (`Projection`) | 有界原子编码器 `BoundedCompEncoder`（如 `boolBoundedEncoder`） | `Core.bounded_compositional_dictionary_separation` |
| `锁` | `DL2 派生` (`Map`) | 共识停驻不动点 $\forall k\,i,\; r_{n+k}(i,m)=f_2$ | `Core.shared_code_lockin_preserves_redundancy` |
| `宽` | `DL2 派生` (`Construction`) | 显式划分器 `splitObsStage` 细化等价关系并打破 `SealingConstraint` | `Learning.open_refinement_discovers_blind_pair` |
| `开` | `DL2 派生` (`Construction`) | 有界余量下非封死延伸：`nonSealingExtensionStage` | `Core.living_symbol_system_cannot_seal` |
| `漂` | `DL2 派生` (`Projection`) | 跨群体表面失配耗损率 $d_{\mathrm{drift}} > d_{\mathrm{dec}}$ | `Core.cross_community_drift_drives_decoupling` |
| `探` | `DL2 派生` (`Construction`) | 对称绝对探针全局真相最优（`pEff >= 2b`）与符号存在性捕获 | `Dynamics.probed_abs_truthful_global_min` |
| $\lambda^*$ | `[Paper-6 本地记号]` | 连续相变临界耦联频率 $(c_{\mathrm{sem}} - c_{\mathrm{surf}}) / (d_{\mathrm{drift}} - d_{\mathrm{dec}})$ | `Dynamics.real_decoupling_critical_rate` |
| $b, N$ | `[Paper-6 本地记号]` | 单调 $N$-区间平衡刻画（附内边界无差异）与 `CSPartition` | `Dynamics.csPartition_sender_all_cells_best` |
| `⊬ Worth` | `Firewall 2 (Orientation)` | 三前提参数独立性：结构最优从不蕴涵规范价值 `Worth` | `Core.symbol_optimality_never_entails_worth` |

---

## 二、九大机制一图总览（全称精确陈述）

1. **商码普遍性质**：给定 `MinimalCanonicalCode live Sym` 与带截面 `rep'` 的精确协议 `q'`，存在唯一忘却态射 $\pi$ 使 `mc.encode = π ∘ q'`；任意两最小商码存在典范双向同构。
2. **有限甜点夹逼**：在三元有限载体 `TriState` 上以 `2 < 3 < 5` 实证确立：过粗必盲、过细溢限、适中精确可行。
3. **统一加法负担模型下的组合分离**：给定扁平覆盖 `hCover`、全局上下文精确性 `ExactSummary (levelLive k) qFlat` 与条件 `(m+1) + opUpkeep + k < (m+1)^k + 1`，以 `unifiedBurden` 在同一尺度上度量；`boolBoundedEncoder` 证明 `8 < 17 ≤ alphFlat.length + 1`（`unified_burden_separation`、`unified_burden_bool_witness`）。
4. **双群解耦相变**：连续相变率 $\lambda^*$ 与整数二分见证精确成立（`15 < 21` vs. **`25 < 55`**）；零漂 $d_{\mathrm{drift}} \le d_{\mathrm{dec}}$ 下表层码在一切非负频次上永久占优。
5. **理解 vs. 记忆 & 样本驱动代际传递**：`altBinaryEnc` 与基于原子全覆条件的 `recIterEncode`（`sampled_iterated_learning_survives_forever`），以及遗漏两原子塌缩（`learnCompEncode_collapses_on_two_omitted_atoms`）；`MC4` `P-B4` 证得无噪正交覆盖恢复 `1.0000` 而 `P-B5` 揭示 `1×` 跨度对 `0.05` 噪声仍脆弱。
6. **锁闭停驻与强加抹除**：同采 `f2` 永驻；前态 $X$ 切入全群同采粗码 $c$ 且无外存则此后永不复分（`overcoarse_imposition_loses_and_needs_outside` 与见证 `overcoarse_imposition_witness`）。
7. **单调 $N$-区间均衡刻画与绝对探针**：正逆双向证明任意单调边界序列（配合内边界无差异与全局 $N$-元全消息偏离检验 `csPartition_sender_all_cells_best`）与 `CSPartition` 等价，导出 `b >= 1/4` 必退化（积分损失 $\Delta^3/12$，条件方差 $\Delta^2/12$）；对称绝对罚项 `probed_abs_truthful_global_min` 证明 `2b ≤ pEff` 时 `a = s` 为全实轴弱全局极小点，配合三区间刻画（$\kappa \le 2b - 1/2$ 塌缩；$2b - 1/2 < \kappa < 2b$ 精确解像上限 $(2b-\kappa)N(N-1)<1$ 与 $a_1 = 1/2 - 2b/(1+2\kappa)$；$\kappa \ge 2b$ 当且仅当严格/弱双向真言、`finite_grid_quarter_bias_knife_edge`）。
8. **显式分裂器构造与单一扩展破封**：输入模糊对 `(s₁, s₂)`、对立可行状态与分辨器 `dist`，`open_refinement_discovers_blind_pair` 直接构造 `(O.obs s, dist s)` 打破 `SealingConstraint`；另在原台账有余量时 `living_symbol_system_cannot_seal` 构造具体保核非封死台阶。
9. **Firewall 2（三前提）与 `MC4` 跨域真数据锚**：`ParamIndep` + 可满足见证 + 反例 $\neg \mathrm{Worth}\ v_0$ $\vdash$ 从不蕴涵全称 `Worth`；真实 64 密码子化学守恒 `96.03%`（`P-R1` FAIL，$p=0.0430$）、`Unihan_Variants.txt` `0.5510` 商压缩与 `31.07x` 语言/文字比（`P-R2` PASS）、REINFORCE 分解策略梯度 `1.0000` vs 扁平 `0.0000`（`P-R3` PASS）。
10. **原子棘轮、共享基核启蒙与 `MC3-R2` 二轮实测（Row `MC5`）**：无外源重启之多代无噪迭代中一旦遗漏两不同原子即成永久不可逆同音合并（`atomic_homonym_ratchet`），随机固定样本存活率呈几何衰减（`random_sampling_survival_decays_geometrically`），而位置共享原子核仅需 $m+1$ 启蒙 exemplar 严格优于槽位表 $k(m+1)$（`shared_nucleus_vs_position_specific_primer`，`3 < 9 < 27`）；`MC3-R2` 冻结复测达 **`7/8 PASS, 1/8 FAIL`**（`shared_primer` 在 `noise = 0.05, cap = 9` 下保真 `1.0000` 对 `0.1241` / `0.0741`；`P-C2-4` 在 $\kappa \ge 2b$ 虽恢复 `7.25` / `7.60` 活跃符，但非对称斜率局部极值使均方误停在 `0.035180` / `0.027509` 而如实留壁）。
