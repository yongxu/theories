# 转移胶合分裂与 SPC4 审计四重结构启示（`Row TGS1`）

[首页](../../../README.zh.md) · [English](TRANSITION-GLUING-SPLIT.md) · [立向原文 THEWAY](../../../THEWAY.md) · [形式内核](../KERNEL.zh.md) · [经纬活镜](../LIVING-LENSES.zh.md) · [对齐底座](../ALIGNMENT-FOUNDATION.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [双极开放塔](BIPOLAR-OPEN-TOWER.zh.md) · [失误与反例库 TESTS](../../../TESTS.md)

*2026 年 12 月 9 日（`Row TGS1`）。依据 `openai/math` Result Family 381（四维光滑庞加莱猜想证伪宣称）技术审计报告整理并启动本轮 `/swarm`（[`TGS1-源记`](../../../sources/15-codex-theory-conversations/2026-12-09-tgs1-transition-gluing-split-and-spc4-lessons.md)）。下文严格标明认识论位置（`理 ⊢` `0`-公理 Lean 机器已证、`验 ⊭` 模型–世界边界、`用 ▷` 预注册试界场实测、`独 ⊭` 律义边界、`向〔生〕` 无强迫立向、`公 ⇄` 公共桥面）。[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改。*

---

## 1. 为何“转移胶合分裂”扩展了 `P1–P4` 经脉（`公 ⇄`）

在 [`KERNEL.zh.md`](../KERNEL.zh.md)（`P1–P4`）与 [`LIVING-LENSES.zh.md`](../LIVING-LENSES.zh.md) 中，**第一柱（`P1` 观与盲）** 此前主要聚焦于**点合并商盲区**（`FiberSplit`：`q x = q y` 而 `P x ∧ ¬ P y`）。但对 `openai/math` Family 381（commit `231fff3d84657fd4e36282e32c099d048bbe6b68`、`2,545` 个 `.lean` 文件、`417,326` LOC；三条互补路线：`OAI.Yamabe` Lean 形式化、61 页 Yamabe 稿、177 页 Khovanov / Skein Lasagna 稿）的审计揭示了一种更尖锐的结构盲区：

- 在 SPC4 中，手术 4-流形 `X(3,4,0)` 与标准球面 $S^4$ **拓扑同胚**（`filling ≃ₜ Sphere4`，在 Lean 内从头形式化 $\pi_1 = 1$、$\chi = 2$、Bing 收缩、Casson 塔圆盘填充与 Whitney 消去），却**并不微分同胚**（`¬ Nonempty (filling ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)`）。
- 两者的点级/状态级对应是**严格双射**（`≃ₜ`，零点合并），且阿贝尔/同调不变量（$b_2^+ = 0$、$\pi_1 = 1$、$\chi = 2$）完全一致——但**局部图册转移胶合（local transition gluing）**却将两者彻底撕裂。
- 将这一教训提炼进我们的开放系统母结构（`TGS1`，落地为 `0`-公理纯 `Init` Lean 包 `TransitionGluingSplit`——共 `161` 项声明 = `76` 条定理 / `63` 条定义 / `22` 个类型，`#print axioms = []`——并配纯 CPU 预注册试界场 `LAB-TGS-v1`），既不宣称我们的内核能证明 4 维流形微分拓扑，也不另起孤立特例，而是沿四条紧耦合轴线推进 `P1–P4`：
  1. **转移胶合分裂（`交胶裂`，`P1` + `P3`）：** 严格双射的状态对应让静态/逐点读数完全失明，而互不相容的局部转移胶合照样击穿 `Modal.Gfp` 存续或迫出严格正耗散债。
  2. **有限未稳定不可逆性 vs. 扩容掩障幻觉（`实身无逆 / 扩容掩障`，`P2` + `P3`）：** 外部扩容/稳定化填料可在稳定商层（或过参数化表层损失）中抹平冲突，但具身未稳定幺半群里的不可逆伤痕依然无法消去。
  3. **闭有限不可达最优点与挤压余量破壁（`闭限无极 / 余量必存`，`P2` + `P3`）：** 当全局胶合/表示天花板禁止零缺陷同时成立时，一切闭有限实现必带严格正的残余缺陷；将余量（slack）或帽测度硬压向零必触发捏断（pinch-off）与余量击穿。
  4. **反定向配对探针、余维绕墙与不可约载体剃刀（`反偶破盲 / 维障绕墙`，`P1` + `P3` + `P4`）：** 线性/阿贝尔探针在扭曲胶合上读数为零，而**反定向配对对易子探针（`[Δ_a, Δ_b]`）**可直接破盲；同时将可约轨推至**余维 $\ge 3$**，使 1 维连续形变路径绕开余维 1 障碍墙，并将局域灵敏度锁定在全局度数刚性上。

---

## 2. 二维骨架与 `P1–P4` 经轴中的精确落位

| 认识论域 / 支柱 | `TGS1` 对应内容 | 锚点 |
|---|---|---|
| **`理 ⊢`（`0`-公理 `Init` 核）** | `TransitionGluingSplit`（`layer: L1-discrete`、`role: living-lens`、Path A 根清单结构：`5` 个 `.lean` 模块 + `check_transition_gluing_split.py` + `test_transition_gluing_split_tampers.py` + `transition-gluing-split-verification.json`，共 `8` 文件；`161` 项声明：`76` 定理 / `63` 定义 / `22` 类型；`check_transition_gluing_split.py --with-tampers` `-j1` 实跑 `lean` `v4.30.0-rc2` `-DwarningAsError=true` `passed`，`161/161` `#print axioms = []`，`8/8` 试讹控制拒绝，`receipt_sha256`：`294edbdf36dea3bcb97afb007bcbd0ddc7bba940ecde571edcfdc204e32ef92f`）：`GluingSplit`（`13` 定理 / `12` 定义 / `6` 类型）、`IrreversibleMonoid`（`12` 定理 / `16` 定义 / `4` 类型）、`UnattainedOptimum`（`16` 定理 / `7` 定义 / `2` 类型）、`AntisymmetricProbe`（`31` 定理 / `28` 定义 / `9` 类型）与总入口 `TransitionGluingSplit`（`4` 定理 / `0` 定义 / `1` 类型），直接对接 `Becoming.Kernel.Modal`、`Becoming.Kernel.DissipativeOpen`、`Becoming.Kernel.Enriched`、`Becoming.Kernel.FiniteCounting` 与 `Becoming.FinitePrefixFirewall`。 | `experiments/integrated-correction/general-framework/generative-basis/lean/transition-gluing-split/TransitionGluingSplit.lean`（`TransitionGluingSplit/*.lean`） |
| **`用 ▷`（预注册试界场）** | 纯 CPU 连续流形与神经网络实验 `LAB-TGS-v1`（运行耗时 `37.425s`，`DESIGN.md` SHA-256 `c2e631d9e8a7f6abcc7f2a6a69d06bef1ddda6025c1f3cff258b44ce532133f1`，`run_lab.py` SHA-256 `b3ac09a362682f595ba65862ec26644d0949b574b4cbe8ef22ef52ec8eeede98`）：`10/10` 预注册假设 `PASS`，含 `4/4` 必选对抗性失败墙（`W1a`、`W1b`、`W2`、`W3`）在预定失效区准确击穿探针/绕路机制；`3/3` 单元测试 `-B -O -W error` `OK`。 | `experiments/transition-gluing-split-lab/`（`DESIGN.md`、`run_lab.py`、`test_lab.py`、`RESULTS.md`、`RESULTS.json`） |
| **`验 ⊭`（模型–世界边界）** | 有限前缀通过永不签发光滑等价、无伤痕动力学或永恒存续证书（`gluing_finite_prefix_non_certification`、`fin4_finite_prefix_non_certification_witness` 调用 `Becoming.FinitePrefixFirewall`；`NEVER_CERTIFIED_BY_FINITE_LOGS`；Rule 2）。正如 `spc4_openai_audit.md` §4 所明示：静态零 `sorry` 闭包不能替代 Lean `v4.34.1` 内核重放（`#print axioms`）、深层定义等价性审查与两篇 PDF 的独立同行评审，且三条技术线互不担保。 | `TransitionGluingSplit.lean`、`RESULTS.json` |
| **`独 ⊭`（律义不推边界）** | 胶合阻障、不可逆幺半群伤痕、正缺陷下界与余维绕障均属纯结构/动力学事实（`gluing_external_stance_unentailed`、`fin4_stance_openness_witness` 调用 `Becoming.Kernel.Modal.ParamIndep.cannot_entail`），绝不推出对 `ExternalStance` 的任何规范立向。 | `TransitionGluingSplit.lean` |
| **`向〔生〕 ∅_dyn`（开放立向）** | 无强迫立向（`生生`：计入不可逆代价、为生命与 AI 保留敞开未来）严格悬置在动力学之外的 [`THEWAY.md`](../../../THEWAY.md)，原文一字未改。 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄`（公共桥面）** | 连接 SPC4 三条路径（`OAI.Yamabe` Lean、Yamabe 61 页、Khovanov 177 页）、`P1–P4` 经轴、*不可约载体剃刀* 与 `BipolarOpenTower.GroupSlice` / `FourWallEnvelope`。 | 第 3–6 节 |

---

## 3. 机制一：转移胶合分裂（`交胶裂` —— `P1` + `P3`）

### 3.1 从点合并盲区（`FiberSplit`）推进到双射状态下的胶合盲区

- **经典 `P1`（`FiberSplit`）：** 两个不同微态 $x \neq y$ 被摘要 $q(x) = q(y)$ 合并，却在目标性质上分离（$P(x) \wedge \neg P(y)$）。
- **广义 `P1` × `P3`（`转移胶合分裂`）：** 即使两系统间存在**严格的状态双射**（`StateBijection`，零点合并：`stateBijection_zero_point_merging`、`stateBijection_preserves_readout`）且共享完全相同的状态级画像（`StateBijectivePair`），互不相容的**局部转移胶合**（`TransitionAtlas` / `HasGluingObstruction`）依然让一切逐点状态读数失明，同时逆转全局闭环存续（`Modal.Gfp`）并迫出严格正耗散债（`Becoming.Kernel.DissipativeOpen`）。
- **SPC4 对应（`公 ⇄`）：** `X(3,4,0) ≃ₜ S⁴` vs. `¬ (X(3,4,0) ≃ₘ S⁴)`——拓扑同胚正是点级双射（且 $\pi_1=1,\chi=2,b_2^+=0$ 全同），而光滑转移胶合（`≃ₘ`）则以绝对磁单极度 `2` vs. `0` 劈裂。
- **Lean 形式锚点（`理 ⊢`，`TransitionGluingSplit/GluingSplit.lean`，`13` 定理 / `12` 定义 / `6` 类型）：**
  - `stateBijection_zero_point_merging` 与 `stateBijection_preserves_readout`：状态双射绝不合并任何状态，且保持任意状态级读数不变。
  - `gluing_compatible_certifies_gfp`：相容局部转移胶合（`GluingCompatible`）导出模型内 `Becoming.Kernel.Modal.Gfp` 存续。
  - `gluing_obstruction_forces_dissipative_debt`、`gluing_obstruction_pooled_debt` 与 `gluing_obstruction_breaks_gfp`：重叠图册间的 `HasGluingObstruction` 强制产生严格正耗散接缝债（及联合网络债）并击穿 `Modal.Gfp` 存续。
  - `state_bijection_blinds_state_readouts` 与 `fin4_gluing_split_witness`：借助 `Becoming.Kernel.Modal.FiberSplit`（`fiberSplit_refutes_reads_off`、`fiberSplit_refutes_closed_cert` 与 `merged_refutes_judge`）证明 `StateBijectivePair` 上一切状态读数均失明，并在 4 态 2 图册见证（`ChartState` 上 `fin4CompatibleSys` vs. `fin4ObstructedSys`）中经 `bij := Bij.refl ChartState` 构造性实例化（`fin4Swap13` 用于定义 `fin4ObstructedSys.atlas.glue false true` 与 `fin4StateBijection`）。
- **试界场实测（`用 ▷`，`LAB-TGS-v1` 实验 1，`N = 12` 种子 `60001..60012`）：**
  两组藏在随机正交混合矩阵 $Q \in O(8)$ 后的 8 维连续非线性流 $F_A$（`s_glue = +1`，可积 Lie 括号 `[v_1, v_2] = 0`）与 $F_B$（`s_glue = -1`，非零和乐）共享精确状态微分同胚 $\Phi$，保持 $\mathcal{N}(0, I_8)$ 与单步边缘分布不变。在干净正交区间（`noise_std = 0.015`，$\theta = \pi/2$）：
  - **静态/线性/阿贝尔探针全部跌在随机水平（`H1_static_and_abelian_blind = PASS`）：** `static_mlp_auc = 0.5027 ± 0.0224`、`linear_step_auc = 0.5117 ± 0.0303`、`abelian_sym_auc = 0.5166 ± 0.0226`（均 `<= 0.58`）。
  - **反定向配对对易子探针清晰分离（`H2_paired_commutator_separates = PASS`）：** `paired_comm_auc = 0.9033 ± 0.0089`（`||anti||_A = 0.0298`、`||anti||_B = 0.0805`），相对最强盲探针优势 `+0.3723 ± 0.0174`，`12/12` 种子全胜（`p = 0.000244`，配对 `t = 70.91`）。

---

## 4. 机制二：有限未稳定不可逆性 vs. 扩容掩障幻觉（`实身无逆 / 扩容掩障` —— `P2` + `P3`）

- **与 SPC4 及 `GroupSlice` 的结构连通（`公 ⇄`）：** 在 `BipolarOpenTower.GroupSlice`（`group_slice_degeneration_iff`）中，五月 `V4` 可逆群切片要求零耗散与 Beck–Chevalley 双射（`unit_dissipation_breaks_group_inverse`）。在 SPC4 的 Khovanov / Kirby 问题 4.18 路径中，有限未稳定 4-流形（如 $X_i \# S$ 的任意把手分解必含 1-把手与 3-把手，或无法光滑嵌入 $S^4$ 的怪异 $B^4$）在未稳定前保有不可消除的阻障，而外部稳定化加法可抹平稳定商中的差异。
- **Lean 形式锚点（`理 ⊢`，`TransitionGluingSplit/IrreversibleMonoid.lean`，`12` 定理 / `16` 定义 / `4` 类型）：**
  - `obstructed_persists_under_comp` 与 `obstructed_no_inverse`：在基于 `PosScale V` 的任意可交换缺陷复合幺半群 `CommDefectMonoid` 上，非平凡阻障在复合下持续存在（`∀ y, Obstructed (x + y)`），且**不存在逆元**（**实身无逆**）。
  - `reversible_slice_is_group_submonoid` 与 `reversible_zero_defect`：拥有逆元的元素恰好构成零缺陷可逆群子幺半群（对应 `LosslessGroupSlice`）。
  - `stabilization_masks_embodied_obstruction` 与 `fin4Defect_stabilization_illusion_witness`：`StabilizationExtension`（`PaddedStabEq`、`StabilizationMasked`）可在稳定商中把阻障抹为零缺陷（**扩容掩障**），却毫发无损地保留底层具身阻障，并由 `Fin4Defect := Z4 × Nat` vs. `Fin4Stabilized := Z4 × Nat × Nat`（`fin4Stabilization`）给出构造性见证。
- **试界场实测（`用 ▷`，`LAB-TGS-v1` 实验 2a，`N = 8` 种子 `61001..61008`）：**
  残差 MLP 先在非线性多约束冲突任务上训练，再做 `180` 步同类干净微调补丁（总计 `360` 步 AdamW）：
  - **有限具身宽度 `W = 12` 保留表层伤痕（`H3a_embodied_irreversible_scar = PASS`）：** `base_te_mse = 0.0603` -> `post_te_mse = 0.2491`，留下 `surface_scar_gap = 0.1888 ± 0.0659`（`flip_sens_clean = 0.0191`、`flip_sens_post = 0.0814`、`flip_ratio = 10.0620 ± 4.2320`；`8/8` 大于 `W = 128`，`p = 0.003906`）。
  - **扩容稳定宽度 `W = 128` 掩盖表层损失却保留内部伤痕（`H3b_stabilization_masks_hidden_scar = PASS`）：** `base_te_mse = 0.0338` -> `post_te_mse = 0.0776`（`surface_scar_gap = 0.0438 ± 0.0111 <= 0.06`），但冲突子空间翻转灵敏度仍达 `flip_ratio = 2.5416 ± 0.6878`（`flip_sens_post = 0.0453` vs. `flip_sens_clean = 0.0192`，`8/8` 全胜，`p = 0.003906`）。

---

## 5. 机制三：闭有限不可达最优点与挤压余量破壁（`闭限无极 / 余量必存` —— `P2` + `P3`）

- **SPC4 来源（`公 ⇄`）：** 在 61 页 Yamabe 路径中（$\overline{M}_{0,5}$ 对数轨形截断 + 四条杆 + 四个 $T^2 \times D^2$ 填充，$SU(2)^4$ Airy 磁单极 $|\mu(\psi)|^2 \ge |\psi|^4/24$，$Y(X) = -8\sqrt{2}\pi$），圆球面 $S^4$ 的上确界在 $X$ 的任何共形类内均**严格不可达**，试图将颈部/环面帽测度捏向零缺陷会引爆曲率与能量集中。
- **Lean 形式锚点（`理 ⊢`，`TransitionGluingSplit/UnattainedOptimum.lean`，`16` 定理 / `7` 定义 / `2` 类型）：**
  - `DefectDecomposition.totalDefect_zero_iff_zeroDefect`：`totalDefect = 0` 当且仅当所有非负分项缺陷同时为零（`ZeroSumSplit`）。
  - `unattained_optimum_positive_residual` 与 `closed_finite_minimum_positive_residual`：只要全局胶合天花板禁止 `ZeroDefect`（`∀ s, ¬ ZeroDefect s`），任何实现——以及任意闭有限列表上的最小值（`exists_listMinBy`）——都必然保留严格正的残余缺陷。
  - `positive_slack_forces_strict_margin`、`nat_positive_slack_lt_headroom`、`squeeze_forces_headroom_breach`、`monotone_squeeze_reaches_breach` 与 `triangle_frustrated_gluing_witness`：单调挤压容量/余量低于正缺陷下界必触发余量击穿（`FourWallUnifiedCone` 同源结构），并在阻挫三边布尔环 `TriEdge`（`tri_no_zero_defect`）上构造性证成。
- **试界场实测（`用 ▷`，`LAB-TGS-v1` 实验 3，`N = 8` 种子 `62001..62008`）：**
  二维饱和非线性闭环被控对象（$T = 6$，$U_{\text{cap}} = 1.8$）由 `2 -> 24 -> 24 -> 2` Tanh MLP 控制，扫描 $\beta \in \{0.1, 0.5, 2.0, 8.0, 30.0, 120.0\}$（`H5_unattained_optimum_and_pinch_off = PASS`）：
  - **正下界不可达与 U 型内点最优点：** `min d_proxy = 0.0441 ± 0.0058`（见于 `beta = 30.0`、`120.0`，`>= 0.02`）；扰动闭环误差的内点极小值 `min d_pert = 0.1118 ± 0.0059`（`>= 0.05`）落在 `beta* = 8.0`。
  - **余量捏断与增益/灵敏度爆表（`beta = 0.1` -> `120.0`）：** `slack_p05` 由 `0.7003 ± 0.0532` 跌至 `0.0430 ± 0.0033`（`8/8 < 0.12`）；`raw_gain_sq` 暴涨 **`84.85×`**（`0.2960 ± 0.0684` -> `25.1149 ± 1.0193`）；闭环扰动放大率 `sens_amp`（$\sigma = 0.10$）由 `2.0598 ± 0.9816` 升至 `7.4767 ± 0.2270`（`8/8`，`p = 0.003906`）。

---

## 6. 机制四：反定向配对探针、余维绕墙与不可约载体剃刀（`反偶破盲 / 维障绕墙` —— `P1` + `P3` + `P4`）

### 6.1 为何“不可约载体剃刀”要求升级载体而非空加公理（`公 ⇄`）

正如 `spc4_openai_audit.md` §5 与 [`LIVING-LENSES.zh.md`](../LIVING-LENSES.zh.md) 所指出：我们的四柱经脉能准确刻画 $b_2^+ = 0$ 为何导致经典不变量失明（`P1`）以及连续路径为何依赖余维壁垒（`P2`/`P3`），但 `OAI.Yamabe` 41.7 万行代码里 95% 以上是 4 维流形手术、群表示、椭圆 PDE、Uhlenbeck 紧化与 Casson 塔等**不可约领域载体**。`TGS1` 在 `TransitionGluingSplit/AntisymmetricProbe.lean`（`31` 定理 / `28` 定义 / `9` 类型）与试界场中将两条载体升级机制形式化并实测：

1. **反定向配对探针（`反偶破盲`）：**
   - *Lean（`理 ⊢`）：* `paired_probe_abelian_blind` 证明一切映入 `AbelianTarget` 的线性同态 `LinearHom` 均将配对对易子 `commPair G g h` 压零；而 `paired_probe_commutator_separates` 经非阿贝尔 `QuadCommInvariant` 分离非对易胶合，并由 `S3` 群上的 `Mat2Int` 平方迹 `s3TrSqDefect` 对 `Z2` 符号同态给出非平凡见证（`s3_mat2_paired_probe_witness`）。
   - *实测（`用 ▷`）：* 实验 1（`paired_comm_auc = 0.9033 ± 0.0089` vs. 盲探针 `0.5027–0.5166`）。
2. **全局刚性 vs. 局域灵敏度与余维绕墙（`维障绕墙`）：**
   - *Lean（`理 ⊢`）：* `coarse_rigidity_coexists_with_local_sensitivity` 与 `s3_coarse_rigid_local_sensitive_witness` 证明 `CoarseSensitiveSystem` 可同时兼有全局粗刚性与局部灵敏度（`QuasiDist`）；`codim_one_wall_unavoidable` 证明任一 `SignedWall` 必迫使 1 维路径穿墙；`avoid_sparse_locus_of_card_lt`（基于 `Becoming.Kernel.FiniteCounting`）证明有限稀疏回避；`codim_three_explicit_detour` 与 `codim_three_box_avoidance` 在 `Int × Int × Int`（及 `2×2×2` `Bool` 三元组）上构造性给出绕开余维-3 退化轨的 `OffLocusPath3` 绕行路径（对应 `fixed_index_bound ≤ -3`）。
   - *实测（`用 ▷`，`LAB-TGS-v1` 实验 2b，`N = 8` 种子 `61001..61008`）：* 在 `W = 16` 下，两个独立极小值间的 1 维线性插值跨越 `barrier_1d = 0.8904 ± 0.4036`，而 `K = 3` 正交余维绕路将壁垒压低 **`24.8×`** 至 `barrier_routed = 0.0360 ± 0.0122`（`peak_routed_mse = 0.0758 ± 0.0104`、`end_mean_mse = 0.0399`，`8/8` 全胜，`p = 0.003906`；`H4_codimension_routing_avoids_barrier = PASS`）。

---

## 7. 诚实失败墙（`DEFEATED` 台账）与二不推边界（`验 ⊭` / `独 ⊭`）

遵循 `AGENTS.md` 原则 2 与 [`TESTS.md`](../../../TESTS.md)，**反定向对易子探针、余维绕路与缺陷极小化均存在尖锐的失败边界**。在 `LAB-TGS-v1` 中，`4/4` 预注册对抗性失败墙全部如期触发（各失败墙假说判定为 `PASS`，实证记录探针/绕路在这些区间被彻底击穿）：

| 失败墙 ID | 试验区间 | 原样实测击穿结果（引自 `RESULTS.md` / `RESULTS.json`） |
|---|---|---|
| **`W1a_high_noise_wall`** | 实验 1（`N = 12`，`noise_std = 0.25`，$\theta = \pi/2$） | `paired_comm_auc` 由 `0.9033 ± 0.0089` 暴跌至 **`0.5103 ± 0.0233`**（跌幅 `-0.3930`；`||anti||_A = 0.4831`、`||anti||_B = 0.4879`；`W1a_high_noise_wall = PASS` —— 强观测噪声击穿对易子探针） |
| **`W1b_aliased_axis_wall`** | 实验 1（`N = 12`，`noise_std = 0.015`，`axis_angle = 0.05` rad） | `paired_comm_auc` 由 `0.9033 ± 0.0089` 暴跌至 **`0.5136 ± 0.0188`**（跌幅 `-0.3897`；`||anti||_A = 0.0291`、`||anti||_B = 0.0294`；`W1b_aliased_axis_wall = PASS` —— 探针轴共线混叠击穿对易子探针） |
| **`W2_capacity_crunch_wall`** | 实验 2b（`N = 8`，极端容量挤压 `W = 2`，`K = 3`） | 即便 `K = 3` 余维绕路仍在 **`8/8` 种子**上未过 `<= 0.12`（`end_mean_mse = 0.2888`、`barrier_1d = 0.1793 ± 0.1427`、`barrier_routed = 0.0442 ± 0.0307`、**`peak_routed_mse = 0.3330 ± 0.0429`**，`p = 0.003906`；`W2_capacity_crunch_wall = PASS` —— 极窄宽度挤压击穿余维绕路） |
| **`W3_aggressive_pinch_off_wall`** | 实验 3（`N = 8`，激进挤压 `beta = 120.0`） | `d_pert(120.0) = 0.1160 ± 0.0060 > 0.1118`（`beta* = 8.0`），`sens_amp` 由 `2.0598` 放大至 `7.4767`（`8/8`，`p = 0.003906`），`slack_p05` 挤断至 `0.0430 ± 0.0033`（`8/8 < 0.12`；`W3_aggressive_pinch_off_wall = PASS` —— 激进压零代理缺陷反致闭环鲁棒性退化） |

- **形式 `验 ⊭` 与 `独 ⊭` 守门（`理 ⊢`，`TransitionGluingSplit.lean`）：**
  - `gluing_finite_prefix_non_certification` 与 `fin4_finite_prefix_non_certification_witness`（`验 ⊭` 调用 `Becoming.FinitePrefixFirewall`）：有限前缀或状态画像不变性永不认证 `GluedViable`。
  - `gluing_external_stance_unentailed` 与 `fin4_stance_openness_witness`（`独 ⊭` 调用 `Becoming.Kernel.Modal.ParamIndep.cannot_entail`）：`GluingCompatible` 动力学永不蕴含 `ExternalStance.towardOpenGluing`。
- **保留 SPC4 审计诚实边界（`验 ⊭`）：** 静态零 `sorry` 闭包绝不替代独立 Lean `v4.34.1` 内核重放（`#print axioms`）、深层定义等价审查与两篇非形式 PDF 的同行评审。

---

## 8. 复现指令与验凭汇总

- **Lean 4 形式包（`0`-公理、纯 `Init`，Path A，看板 `#7` -> `#17`）：**
  - 工作区分支：`swarm-kernel-architect-baddff5b`（share worktree）
  - Commit SHA：`5319c5b3bae874c3ea8d85a3090fe41c2d63dd14`
  - 包路径：`experiments/integrated-correction/general-framework/generative-basis/lean/transition-gluing-split/`（`layer: L1-discrete`、`role: living-lens`，`8` 文件 = `5` 个 `.lean` 模块 + `check_transition_gluing_split.py` + `test_transition_gluing_split_tampers.py` + `transition-gluing-split-verification.json`；`161` 项声明 = `76` 定理 / `63` 定义 / `22` 类型）
  - 核验：`check_transition_gluing_split.py --with-tampers`（`-j1` 实跑 `lean` `v4.30.0-rc2`，`-DwarningAsError=true`）：`status: passed`、`161/161` `[]` 公理、`8/8` 试讹控制拒绝、`receipt_sha256`：`294edbdf36dea3bcb97afb007bcbd0ddc7bba940ecde571edcfdc204e32ef92f`；`EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/check_duplicate_theorems.py --check`：`status: passed`、`ratchet_violations: []`。
- **试界场实验（`LAB-TGS-v1`，纯 CPU，看板 `#6`）：**
  - 工作区分支：`swarm-empirical-lab-8410dd41`（share worktree）
  - Commit SHA：`1f512e66fcab79a9353768a36abaebcb67c1c740`
  - 运行：`PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/transition-gluing-split-lab/run_lab.py`（耗时 `37.425s`，`10/10` `PASS`，`4/4` 失败墙确认，`NEVER_CERTIFIED_BY_FINITE_LOGS`）
  - 单测：`PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/transition-gluing-split-lab/test_lab.py -v`（`Ran 3 tests in 0.009s ... OK`）。
- **看板与合成检查：** `EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/zh_fronts.py --check` 与 `PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/board.py check`（`_process/board/rows/TGS1.md`）。
