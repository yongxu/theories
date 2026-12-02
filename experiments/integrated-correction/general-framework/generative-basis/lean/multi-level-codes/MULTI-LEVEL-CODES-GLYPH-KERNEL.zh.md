# 多层级最优符号集合内核 · 字 × 数学/逻辑 双基线手册（Row `MC1 + MC2 + MC4 + PP3`）

> **立据原则（对齐 Ren 与 `DL2` 四角色正典）：**  
> 本手册服务于 `MultiLevelCodes`（**`109` 条 Lean 4 机检定理 / `158` 项声明**：零公理 `[]` 占 `Core` `61` 条与 `Learning` `27` 条；标准 Mathlib 公理占 `Dynamics` `21` 条）。凡已有 `DL2` 校验单字者直接使用单字并标明角色；原有歧义字（`扩` -> **`宽`**；禁用 `通` 复用）已全面对齐；无法以单字无歧义表达之领域结构与连续定量域直接采用数学/逻辑符号。

---

## 一、核心符号词表（字 + 数学/逻辑）

| 符号 | 类别（`DL2` 四角色 / 本地记号） | 精确数学或逻辑定义 | `MultiLevelCodes` Lean 锚点 |
|---|---|---|---|
| `界` | `DL2 根字` (`R1 · Map`) | $\forall c,\; \mathrm{live}(c, x) \leftrightarrow \mathrm{live}(c, y)$（`ContextEq live`） | `Core.exactProtocol_alphabet_lower_bound` |
| `同` | `DL2 根字` (`R1 · Map`) | 忠实商映射：$q(s)=q(t) \implies \mathrm{ContextEq}\ s\ t$ | `Core.minimalCode_universal_factorization` |
| `合` | `DL2 根字` (`R1 · Map`) | 层级并置算子 `concatJoining` 及同态保持 `Joining.Lifts` | `Core.CompEncoder.lifts_concatJoining` |
| `限` | `DL2 根字` (`R2 · Map`) | 统一负担 `unifiedBurden` 与有限维持上限 `cap` | `Core.unified_burden_separation` |
| `序` | `DL2 根字` (`R2 · Map`) | 严格序夹逼 $|\Sigma_{\text{粗}}| < |\Sigma_{\text{中}}| < |\Sigma_{\text{细}}|$ | `Core.sweetSpot_finite_carrier_witness` |
| `代` | `DL2 根字` (`R4 · Map`) | 世代时间轴 $t \in \mathbb{N}$：`recIterEncode` 与 `IteratedCompTrace` | `Learning.sampled_iterated_learning_survives_forever` |
| `盲` | `DL2 派生` (`Map`) | $\neg \mathrm{ExactSummary}\ \mathrm{live}\ q$（商盲不可分辨） | `Core.alphabet_too_small_forces_blindness` |
| `码` | `DL2 派生` (`Projection`) | 有界原子编码器 `BoundedCompEncoder`（如 `boolBoundedEncoder`） | `Core.bounded_compositional_dictionary_separation` |
| `锁` | `DL2 派生` (`Map`) | 共享听取进入一致不动点 $\forall k\,i,\; r_{n+k}(i,m)=f_2$ | `Core.shared_code_lockin_preserves_redundancy` |
| `宽` | `DL2 派生` (`Construction`) | 显式划分器 `splitObsStage` 细化等价关系并打破 `SealingConstraint` | `Learning.open_refinement_discovers_blind_pair` |
| `开` | `DL2 派生` (`Construction`) | 有界余量下非封死延伸：`nonSealingExtensionStage` | `Core.living_symbol_system_cannot_seal` |
| `漂` | `DL2 派生` (`Projection`) | 跨群体表面失配耗损率 $d_{\mathrm{drift}} > d_{\mathrm{dec}}$ | `Core.cross_community_drift_drives_decoupling` |
| `探` | `DL2 派生` (`Construction`) | 私有突击验证捕获伪装策略及有效偏置 $b_{\mathrm{eff}} = b - p_{\mathrm{eff}}/2$ | `Core.private_probe_restores_honest_resolution` |
| $\lambda^*$ | `[Paper-6 本地记号]` | 连续相变临界耦联频率 $(c_{\mathrm{sem}} - c_{\mathrm{surf}}) / (d_{\mathrm{drift}} - d_{\mathrm{dec}})$ | `Dynamics.real_decoupling_critical_rate` |
| $b, N$ | `[Paper-6 本地记号]` | Crawford–Sobel 激励偏置 $b$ 与任意 $N$ 单调区间均衡等价 | `Dynamics.monotone_equilibrium_implies_csPartition` |
| `⊬ Worth` | `Firewall 2 (Orientation)` | 三前提参数独立性：结构最优从不蕴涵规范价值 `Worth` | `Core.symbol_optimality_never_entails_worth` |

---

## 二、九大机制一图总览（全称精确陈述）

1. **商码普遍性质**：给定 `MinimalCanonicalCode live Sym` 与带截面 `rep'` 的精确协议 `q'`，存在唯一忘却态射 $\pi$ 因子分解 `mc.encode`；任意两最小商码存在典范双向同构。
2. **有限甜点夹逼**：在三元有限载体 `TriState` 上以 `2 < 3 < 5` 实证确立：过粗必盲、过细溢限、适中精确可行。
3. **统一加法负担模型下的组合分离**：以 `unifiedBurden ⟨dictSize, ruleSize, maxMsgLen⟩ := dictSize + ruleSize + maxMsgLen` 在同一尺度上度量两类表征；`boolBoundedEncoder` 证明 `8 < 17 ≤ |alphFlat| + 1`（`unified_burden_separation`、`unified_burden_bool_witness`）。
4. **双群解耦相变**：连续相变率 $\lambda^*$ 与整数二分见证精确成立（`15 < 21` vs. **`25 < 55`**）；零漂 $d_{\mathrm{drift}} \le d_{\mathrm{dec}}$ 下表层码在一切非负频次上永久占优。
5. **理解 vs. 记忆 & 样本驱动代际传递**：`altBinaryEnc` 与无前置假设的 `recIterEncode`（`sampled_iterated_learning_survives_forever`），以及遗漏两原子塌缩（`learnCompEncode_collapses_on_two_omitted_atoms`）；`MC4` 实验 `P-B4`/`P-B5` 实证无噪正交覆盖恢复 `1.0000` 而有噪 `0.05` 下需冗余纠错。
6. **锁闭停驻与强加抹除**：同采 `f2` 永驻；前态 $X$ 切入全群同采粗码 $c$ 且无外存则此后永不复分（`overcoarse_imposition_loses_and_needs_outside` 与见证 `overcoarse_imposition_witness`）。
7. **任意 $N$ 区间 Crawford–Sobel $\leftrightarrow$ 贝叶斯–纳什均衡等价桥**：正逆双向证明任意单调边界序列满足发送方诱导相容与接收方后验均值最优当且仅当构成 `CSPartition`，故 $1/4 \le b$ 绝不存在非退化单调区间均衡（`csPartition_receiver_best_response`、`csPartition_sender_incentive_compatible`、`monotone_equilibrium_implies_csPartition`、`monotone_equilibrium_quarter_bias_babbling`）。
8. **突击验证与显式分裂器构造破封**：`probed_quadratic_loss_effective_bias`（`b_eff = b - pEff / 2`）与显式划分器扩展 `open_refinement_discovers_blind_pair`；`MC4` `P-C5` 证实探索扰动可将吸收池从 `1.00` 符号解救至 `7.75` 符号。
9. **Firewall 2（三前提）与跨域真数据锚**：`ParamIndep` + 可满足见证 + 同动力学下反例 $\neg \mathrm{Worth}\ v_0$ $\vdash$ 从不蕴涵全称 `Worth`；真实 64 密码子化学守恒 `96.03%`（`P-R1` FAIL $<98\%$）、`Unihan_Variants.txt` `0.5510` 商压缩与 `31.07x` 语言/文字比（`P-R2` PASS）、REINFORCE 组合 `1.0000` vs 扁平 `0.0000`（`P-R3` PASS）。
