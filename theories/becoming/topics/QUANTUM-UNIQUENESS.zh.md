# 四项后量子障碍与条件自对偶布洛赫球唯一性（$D=3$）：围绕「为何是量子力学」的形式边界

[首页](../../../README.md) · [English](QUANTUM-UNIQUENESS.md) · [论文 17][paper] · [复数空间与投影](CAUSAL-SPACES-AND-PROJECTIONS.zh.md) · [因果流物理](CAUSAL-FLOW-PHYSICS.zh.md) · [形式内核](../KERNEL.zh.md) · [规范地图](CANONICAL-MAP.zh.md) · [内在因果链](IMMANENT-CAUSAL-CHAIN.zh.md) · [检验](../../../TESTS.md)

## 1. 围绕同一问题的三条分离分支

**超越仅仅从内部诠释量子力学——物理关联究竟*为什么*遵守 Tsirelson 上界 $2\sqrt{2}$ 并占据三维复量子比特布洛赫球，而不是达到 $4$ 的 Popescu–Rohrlich（PR）盒？**
`QuantumUniqueness` 包（[工作行 `CFP5`](../../../_process/BECOMING-WORKBOARD.md)）在「见道」与映射道理／智慧的方向下，把**四项后量子障碍**、一项**条件自对偶布洛赫球 $D=3$ 判据**与 **`QuantumL3` 参照见证**清晰地整合在一起。必须如实说明：`QuantumUniqueness` 并不单独从 `NSBox` 表导出欧氏布洛赫球或 $\mathbb{C}^2$；这一重构桥梁属于外部文献（Hardy 2001；CDP 2011；Masanes–Müller 2011；Dakić–Brukner 2011；Müller–Masanes 2013；Masanes、Müller、Augusiak 与 Pérez-García 2014）。

| 分支 / 支柱 | Lean 证明了什么 | 诚实边界 |
|---|---|---|
| 一、去极化信息因果律 | 真正局域的共享随机去极化；i.i.d. 深度 $n$ 偏置乘积树；`SatisfiesDepolarizedVanDamIC p ↔ \|chshScore p\| ≤ 2√2`；在 $n=1$ 排除 PR 盒。 | `allcock_biased_box_passes_depolarized_ic_exceeds_uffink`（均一边缘分布、非对称关联子，`CHSH = 14/5 ≤ 2√2` 且 `221/200 > 1`）证明去极化 IC 严格弱于 Uffink（2002）／Allcock 等（2009）非各向同性量子界。 |
| 二、局域正交性 | `LO₁` 放过 PR 盒（$\le 1$）；`PR ⊗ PR` 在 `lo2Clique` 上违反 `LO₂`（$5/4 > 1$）；二元输入二元输出的量子投影 `LO` 对任意方数 $m$ 成立。 | 偏置阈值 `4/√5 - 1` 与 Tsirelson 兼容均针对 5 事件团 `lo2Clique`（Fritz 等 2013 年 10 事件 `LO₂` 团可压至 `3/4`）；`almost_quantum_static_law_cannot_separate`（`{}`）是逻辑 `ParamIndep` 模式（物理 $\tilde{Q} \setminus Q$ 属外部文献）。 |
| 三、盒世界动力学平庸性 | 单 `gbit` 可逆 `RevAuto` 坍缩为离散 $D_4$；16 条双边 `gbit` 极值乘积射线张成全部效应；双边 `RevAuto` 保持乘积态可分性与 $\lvert\mathrm{CHSH}\rvert \le 2$。 | 连续禁行仅针对可逆 `RevAuto`（任意连续可逆路径必为常值映射，仍存在不可逆压缩）；非乘积 `prBoxState` 在 `id` 下仍保持 `4`；完整 `SLOC ⋊ S₂` 分类见 Gross 等（2010）。 |
| 四、熵障碍 | 纯 `prBoxState` 在四组固定 CHSH `X/Y` 乘积测量下最小香农熵均为 `log 2`；公理化的 Short–Wehner / Al-Safi–Short 表约束与反事实 `ClassicalJointPRDist` 均导出矛盾。 | 量子 `bellPhiPlus` 在 CHSH 局域最优设定下香农熵约 `1.1096` nats（在对齐 `Z ⊗ Z` 乘积测量下为 `log 2`），但量子理论允许熵为 `0` 的秩 1 纠缠读出，而 `gbitBip` 零非可分效应。 |
| 五、条件布洛赫球唯一性 | $D=1,2,3$ 球分别与经典比特、实量子比特、复量子比特等距；Householder 全对正交 $O(D)$ 纯态传递性与平面 $SO(2)$ 连续旋转；对 $1 \le D$ 唯一固定 `BallBip` 配对；`IsSelfDualAnsatzEPRCandidate` 强制 $D=3$。 | 局域层析（`dim = (D+1)^2`，已先排除 10 维双实量子比特）与 `ballBipInner D E E = 1` 是显式拟设前提（`ballEPRMat 3 1` 采用含反射的 `det = +1` 约定，无需乘积界）；$d_A, d_B \ge 2$ 实复分离由 `CausalSpaceProjection` 给出。 |

```mermaid
flowchart TD
    O["基范数操作空间：无信号性 + DPI"] --> A["分支 A · 后量子障碍（NSBox、gbit、gbitBip）"]
    O --> B["分支 B · 条件布洛赫球判据（BallVec D、BallBip D）"]
    O --> C["分支 C · QuantumL3 参照见证"]

    A --> A1["去极化 IC ↔ |S| ≤ 2√2（Allcock 等反例位于带内）"]
    A --> A2["LO₁ 盲区；PR⊗PR 在 lo2Clique 给出 5/4 > 1"]
    A --> A3["单 gbit RevAuto = D₄；双边 RevAuto 保持可分性"]
    A --> A4["纯 PR 乘积熵 log 2；Short–Wehner 与 ClassicalJointPRDist 被否决"]

    B --> B1["D=1,2,3 等距 + Householder 纯态传递性 + SO(2) 子群"]
    B1 --> B2["局域层析 + ballBipInner EPR 范数=1 拟设 ⇒ D=3（排除 D=4 与 D≤2）"]

    C --> C1["(I⊗H)·CZ 纠缠 |++⟩ 至 bellPhiPlus；Reeb–Wolf 与 CZ 平衡"]

    A -.->|"外部重构文献（Masanes–Müller、CDP、Dakić–Brukner）"| B
    A2 -.->|"0 公理 ParamIndep 静态模式（Q~ \ Q 在外部）"| F["防火墙一（规则二精确表前缀）与防火墙二（ParamIndep）"]
    B2 --> F
```

## 2. 三条分支与无填充合取根定律如何配合

1. **去极化信息因果律（`InformationCausality`）：** `depolarizeBox` 使用真正局域的共享随机重标 `(a ⊕ γ ⊕ βx, b ⊕ γ ⊕ αy ⊕ αβ)`（Alice 仅依赖本地输入 `x` 而不依赖 `y`），把任意 `NSBox` 映至同 CHSH 得分的各向同性盒。基于已证的 1 盒二元解码概率（`isotropicBox_pair_success`、`isotropicBox_pair_marginal_indep`），i.i.d. 深度 $n$ 偏置乘积递推 `vanDamTreeSuccess E n = (1 + E^n)/2` 结合 `log2_sub_binEnt_ge_half_sq` 给出精确等价 `SatisfiesDepolarizedVanDamIC p ↔ |chshScore p| ≤ 2√2`（`depolarized_vanDam_ic_iff_tsirelson`），在 $n=1$ 排除 `prBoxTable`。同时 `allcock_biased_box_passes_depolarized_ic_exceeds_uffink` 给出具有均一边缘分布与非对称关联子的 `allcockBiasedBox`（`CHSH = 14/5 ≤ 2√2` 且二次值 `221/200 > 1`；由外部 Uffink 2002 与 Allcock 等 2009 超越量子界，从操作 IC 到去极化 IC 的桥梁见外部 Pawłowski 等 2009），表明去极化 IC 仅是必要而非充分条件。
2. **局域正交性（`LocalOrthogonality`）：** 单拷贝 `LO₁` 放过 PR 盒（`prBox_satisfies_lo1`），双拷贝 `PR ⊗ PR` 在 5 事件团 `lo2Clique` 上给出 `5/4 > 1`（`prBox_two_copies_violates_lo2`）。对 $E \ge 0$ 的各向同性盒，`lo2Clique` 和超过 $1$ 当且仅当 $E > 4/\sqrt{5} - 1$，而 $E = 1/\sqrt{2}$ 保持 $\le 1$（`tsirelson_satisfies_lo2_clique`；Fritz 等 2013 年的 10 事件 `LO₂` 团可进一步压至 `E = 3/4`）。`quantum_projective_satisfies_lo` 证明有限方数、任意有限维希尔伯特空间且二元输入／输出的量子投影测量满足 `LO`。`almost_quantum_lo_boundary_firewall`（`Std 3`）与 `almost_quantum_static_law_cannot_separate`（`{}`）给出对 `StaticLOAndTsirelson` 的逻辑 `ParamIndep` 边界模式（由 `uniformBox` 见证非空），而物理 $\tilde{Q} \setminus Q$ 关联来自 Navascués 等（2015）。
3. **盒世界动力学平庸性（`BoxworldDynamicalTriviality`）：** 单 `gbit` 可逆 `RevAuto` 坍缩为 $D_4$（`gbit_revAuto_is_d4`），任何连续可逆路径必为常值映射（`gbit_no_continuous_revAuto_path`）。双对偶可分性（`gbitBip_every_effect_separable`）迫使双边 `RevAuto` 置换生成全部效应的 16 条极值乘积射线并保持 `zeroRayCount`，禁止乘积顶点（12 个零）到达 `prBoxState`（8 个零，`gbitBip_no_reversible_entangling_gate`），并保持可分性与 $\lvert\mathrm{CHSH}\rvert \le 2$（`gbitBip_no_product_to_nonlocal_chsh`），与量子 `(I ⊗ H) * CZ`（`quantum_has_reversible_entangling_gate`）对照。
4. **熵障碍（`EntropicObstruction`）：** `prBox_pure_state_nonzero_measEnt` 证明极值 `prBoxState` 在四组固定 CHSH `X/Y` 乘积测量下最小香农熵为 `log 2`（对照量子 `bellPhiPlus` 在 CHSH 局域最优设定下香农熵约 `1.1096` nats、在 `Z ⊗ Z` 对齐乘积测量下为 `log 2`，但允许熵为 `0` 的秩 1 纠缠测量，而 `gbitBip` 零非可分效应）。`no_consistent_causal_entropy_on_prBox` 否决公理化的 Short–Wehner / Al-Safi–Short 表约束，`prBox_joint_dist_contradiction` 否决强于边缘无信号性的反事实四变量联合分布 `ClassicalJointPRDist`，`quantum_satisfies_causal_entropy_balance` 提供单侧 `QuantumL3` Reeb–Wolf / `CZ` 参照见证。
5. **条件布洛赫球唯一性（`BlochBallUniqueness`）与根定律（`QuantumUniqueness`）：** `ballBaseNormSpace D` 对所有 $D$ 分离、自对偶（`ballGPT_self_dual`），通过 Householder 反射满足全对正交 $O(D)$ 纯态传递性（`ballGPT_orthogonal_pure_transitive`），在 $D \ge 2$ 拥有 `(1, 2)` 平面连续 $SO(2)$ 子群（`ballGPT_continuous_reversible_ge_two`），并与 `ClassicalL2`（$D=1$）、`RealQuantumL3`（$D=2$）、`QuantumL3`（$D=3$）等距。对 $1 \le D$，`ballBip_pairing_unique` 唯一固定 `BallBip D` 上的双线性配对为 `ballBipInner D`，`selfDual_ansatz_epr_candidate_forces_D_eq_three` 在显式局域层析与自对偶归一化拟设下强制 $D=3$（其中 `ballEPRMat 3 1` 为反射约定且 `det = +1`，手征双线性条件直接给出 $(1+D)/4 = 1$ 而无需先验乘积界；`ballBellRefl i` 的正交 `det = -1` 矩阵给出另一种手征符号模式）。根定律 `QuantumUniquenessLaw` 无填充地合取 `depolarizedIC`、`gbitSeparable` 与 `eprSelfDualCandidate`，从而严格排除 `D = 4`、`prBoxTable` 与 `prBoxState`。

## 3. 六模块阅读指南

| 模块 | 必须保留的精确前提 | 机器核验的结论 | 边界 |
|---|---|---|---|
| [`InformationCausality`][ic] | 二元 `NSBox`；真正局域的共享随机去极化；基于 1 盒解码概率的 i.i.d. 深度 $n$ 偏置乘积递推。 | `depolarized_vanDam_ic_iff_tsirelson`、`prBox_violates_depolarized_ic_at_depth_one`、`allcock_biased_box_passes_depolarized_ic_exceeds_uffink`。 | 仅刻画去极化各向同性 IC；严格弱于 Uffink（2002）／Allcock 等（2009）非各向同性界；操作 IC→去极化 IC 属外部文献（Pawłowski 等 2009）。 |
| [`LocalOrthogonality`][lo] | `PairwiseLO` 列表；二元输入二元输出的有限维量子 `LOEvent m`；对 `StaticLOAndTsirelson` 的 `ParamIndep` 模式。 | `prBox_satisfies_lo1`、`prBox_two_copies_violates_lo2`、`isotropic_lo2_threshold`、`tsirelson_satisfies_lo2_clique`、`quantum_projective_satisfies_lo`、`almost_quantum_static_law_cannot_separate`（`{}`）。 | `4/√5 - 1` 与 Tsirelson 兼容针对 `lo2Clique`（10 事件团达 `3/4`）；物理 $\tilde{Q} \setminus Q$ 构造属外部文献。 |
| [`BoxworldDynamicalTriviality`][bw] | `gbitBaseNormSpace`、`gbitBipBaseNormSpace` 与 `quantumBaseNormSpace (Fin 2 × Fin 2)` 上的可逆通道对 `RevAuto`。 | `gbit_revAuto_is_d4`、`gbit_no_continuous_revAuto_path`、`gbitBip_every_effect_separable`、`gbitBip_no_reversible_entangling_gate`、`gbitBip_no_product_to_nonlocal_chsh`、`quantum_has_reversible_entangling_gate`。 | 仅限可逆自同构（连续路径均为常值；存在不可逆压缩）；非乘积 `prBoxState` 在 `id` 下保持 `4`；`SLOC ⋊ S₂` 见 Gross 等（2010）。 |
| [`EntropicObstruction`][ent] | `gbitBipMinMeasEnt` 仅取四组 CHSH `X/Y` 设定；公理化 `ConsistentCausalEntropyOnPRBox`；反事实 `ClassicalJointPRDist`；`QuantumL3` `SupportLe`。 | `prBox_pure_state_nonzero_measEnt`、`no_consistent_causal_entropy_on_prBox`、`prBox_joint_dist_contradiction`、`quantum_satisfies_causal_entropy_balance`。 | 公理化 Short–Wehner / Al-Safi–Short 表约束；`ClassicalJointPRDist` 强于边缘无信号性；`QuantumL3` 为单侧参照。 |
| [`BlochBallUniqueness`][ball] | `ballBaseNormSpace D` 洛伦兹锥；`ballBip_pairing_unique` 需 $1 \le D$；`IsSelfDualAnsatzEPRCandidate`（`dim = (D+1)^2` 局域层析 + `ballBipInner D E E = 1`）。 | `ballGPT_self_dual`、`ballGPT_orthogonal_pure_transitive`、`ballGPT_continuous_reversible_ge_two`、`ballGPT_one_iso_classicalBit`、`ballGPT_two_iso_realRebit`、`ballGPT_three_iso_complexQubit`、`selfDual_ansatz_epr_candidate_forces_D_eq_three`、`ballBip_D3_bell_basis_orthonormal`、`ballBip_D3_chiral_exclusion`。 | 局域层析与 `ballBipInner` 归一化均为拟设前提（`det = +1` 含反射 EPR 约定，无需乘积界）；$\mathbb{C}^2 \otimes \mathbb{C}^2$ 完备性与 `diag(1,1,-1)` 部门排除属外部；$d_A,d_B \ge 2$ 复数分离见 `CausalSpaceProjection`。 |
| [`QuantumUniqueness` 根模块][root] | 无填充偶然定律 `QuantumUniquenessLaw`（`depolarizedIC`、`gbitSeparable`、`eprSelfDualCandidate`）；精确表 `EmpiricalPrefixMonitor`；`ParamIndep` 模式。 | `quantumUniquenessLaw_inhabited`、`quantumUniquenessLaw_forces_tsirelson_and_dim`、`quantumUniquenessLaw_forbids_dim_four`、`prBox_inadmissible_under_uniqueness_law`、`empirical_prefix_monitor_sound_never_certifies`、`quantum_uniqueness_firewall1_prefix_wall`、`quantum_uniqueness_open_frontier_wall`（`{}`）、`quantum_uniqueness_param_indep_firewall`。 | 不从 `NSBox` 导出布洛赫球；`EmpiricalPrefixMonitor` 仅检在时步 `T`（即 `T + 1` 之前）切换的精确 `NSBox` 表；单一结果本体论与 II/III 型场论仍开放。 |

## 4. 诚实边界、外部文献与两道防火墙

- **机器核验（`QuantumUniqueness`）与外部文献的界线：** Lean 精确核验了四项 `NSBox`/`gbitBip` 障碍、无填充 `QuantumUniquenessLaw`，以及在显式局域层析与自对偶归一化拟设下的 $D=3$ 布洛赫球 EPR 判据。从一般操作公理导出单系统欧氏球与局域层析（Hardy 2001；CDP 2011；Masanes & Müller 2011；Dakić & Brukner 2011；Müller & Masanes 2013；Masanes、Müller、Augusiak 与 Pérez-García 2014）、闭合 $\tilde{Q} \setminus Q$ 间隙（Navascués 等 2015）、操作 IC→去极化 IC 与非各向同性界（Pawłowski 等 2009；Uffink 2002；Allcock 等 2009）、10 事件 `LO₂` 团 $E=3/4$（Fritz 等 2013）以及完整 `SLOC ⋊ S₂` 分类（Gross 等 2010），均明确归入外部文献；$d_A, d_B \ge 2$ 实复维数分离见 `CausalSpaceProjection`。
- **防火墙一（规则二经验对应）：** `EmpiricalPrefixMonitor` 检查时步 $T$（即 $T + 1$ 之前）之前有限长度的精确 `NSBox` CHSH 表（`|chshScore b| > 2√2`），而非有限样本统计误差棒、`LO₂` 或层析重构，且永不返回 `some true`（道可道，非常道）。
- **防火墙二（`ParamIndep` 评价独立）：** 即便物理态空间条件收窄至 `D = 3` 与 `|CHSH| ≤ 2√2`，动力学与几何仍不决定规范目标；[生生](../../../THEWAY.md) 仍是在数学之外公开提出的第三层级规范方向。

## 5. 阅读与核验

[核验回执][receipt]（时间戳 `20261204T220438Z`，工具链 `leanprover/lean4:v4.30.0-rc2`，SHA-256 `88d7e1d2448c0042e3f8dfe8693884b2d9195ebf4849a13cc8963bd0764edb9f`）核验了六个模块中的 **227 个作者定理、114 个作者定义和 7 个作者类型**、`HeadlineContracts.lean` 中的 **78 项直接定理契约加 1 项包投影契约**（`QuantumUniquenessLaw`）、**31/31 项通过的篡改与定义变异对照**，以及 **0 项防漂移门违规**（含 `gate3b_law_trivial_field_violations = 0`）。[论文 17 §6.2][paper] 列出 **50 个已核验的定理锚点**（`P1.1`–`P6.13`），并由 `verify_citations.py` 对 `forbidden_claim_patterns` 禁用断言模式与 `{}` 零公理集实施强门控。

在仓库根目录运行[引用核验程序][verifier]或非覆写 Lean 回执核验：

```sh
python3 -B -O papers/causal-flux-and-quantum-uniqueness/verify_citations.py --strict-lines --gate
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/check_quantum_uniqueness.py --check-only
```

[paper]: ../../../papers/causal-flux-and-quantum-uniqueness/paper-en.md
[verifier]: ../../../papers/causal-flux-and-quantum-uniqueness/verify_citations.py
[ic]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/InformationCausality.lean
[lo]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/LocalOrthogonality.lean
[bw]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/BoxworldDynamicalTriviality.lean
[ent]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/EntropicObstruction.lean
[ball]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/BlochBallUniqueness.lean
[root]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness.lean
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/quantum-uniqueness-verification.json
