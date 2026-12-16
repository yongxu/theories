# 未认领物理前沿第三波：相互作用多体 QNEC、规范禁闭边缘模、四维因果集障碍、`B03`/BMS 形式化与国际单位制量子引力可达性（`PF3`）

**前沿综合报告（`PF3`，`order: 335`）** · [English Version](paper-en.md) · [论文导览](README.md) · [关联论文（`PF1`–`PF2`）](../multi-observer-qrf-and-emergent-gravity-frontier/paper-zh.md) · [引证清单](citations.json) · [论文总目](../README.md)

> **仓库状态（Track C — 仓库内部技术文档）：** 本文按 `AGENTS.md` 规则 7 仅作为本地仓库内部技术文档留存与核验，未推送、未投稿、未公开发表。

**认知层级纪律：** 本文严格标明每项论断的认知地位：
- **`[理 ⊢]` 形式理论：** 于 `Lean v4.30.0-rc2` 机检通过（`0` `sorryAx`，`-DwarningAsError=true`），严格区分为 **`0` 公理构造性 `Init`-only 层**（`[]`，`DiscreteCausalSpacetime`）与 **Mathlib 解析层（`Std`，`LorentzianSpacetimeGravity`）**。
- **`[用 ▷]` 实证/数值接触：** 预注册、确定性 C99 + 纯标准库 Python 边界实验（`20/20` 单元测试通过，`-B -O -W error`，零裸 `assert`，`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）。`PGA4` 全部预注册败绩（`Track 1`: `2/7`、`Track 2A`: `6/6`、`Track 3`: `4/9`，共计 `10 SUPPORTED / 12 DEFEATED`）均逐条原样保留。
- **`[验 ⊭]` 模实边界与 `[独 ⊭]` 律义边界：** 由 `FinitePrefixFirewall` 与 `ParamIndep` 机检锁定——有限观测日志永不签发连续流形证书，物理动力学永不推演出规范应当（[`THEWAY.md`](../../THEWAY.md)）。

---

## 摘要

物理前沿第三波（`PF3`）集中攻克 `PF1`–`PF2` 留下的四个核心缺口：（1）将互信息度规与 QNEC 实验从自由高斯费米子与 `L <= 10` 限制推进至**强相互作用与规范耦合多体量子系统**（`Track 1`，C99 双格点 DMRG / TEBD2 / 稀疏 Krylov ED，最高达 `L=64` 与 `2+1D Z_2` 晶格规范链路）；（2）把无约束因果集 MCMC 从 2D 推进至**四维 Benincasa–Dowker–Glaser（`BDG`）与 `1D–4D` 跨维跃迁**（`Track 2A`）；（3）在 **零公理 `P_2D_6` / KR 抑制核心** 与 **无穷维 $\ell^1$ BMS 超平移边缘模 QRF 粘合** 之间完成 **`B03` 去前提化剥离**（`Poisson` 撒点集中性直驱 `discrete_sprinkling_converges_to_lorentzian_limit`，`Track 2B`）；（4）将整套涌现图像严格锚定到 **CODATA 国际单位制可观测量纲**（`Track 3`）。在理论与数值双侧，`PF3` 均在给出锐利正构造的同时保留同等锐利的负壁垒（`22` 项预注册预测中 `10 SUPPORTED / 12 DEFEATED`）。

---

## 1. 相互作用多体涌现度规、Bethe-Ansatz 零射线 QNEC 与规范禁闭（`PGA4 Track 1` · `用 ▷`）

预注册 SHA-256 `edfd3b1539404b1e3930f0a6307cab27aaca4798fde6ba6c74cfb613f2904ca6`（[`experiments/pga4-interacting-manybody-qnec/RESULTS.md`](../../experiments/pga4-interacting-manybody-qnec/RESULTS.md)；`5/5` 单元测试通过；`5 SUPPORTED / 2 DEFEATED` 原样保留）：

1. **1+1D XXZ Bethe-Ansatz 自旋子零射线 QNEC（`L in {32, 64}`，`P_MB_XXZ_CONV` SUPPORTED，`P_MB_XXZ_METRIC` / `P_MB_XXZ_QNEC` 原样 DEFEATED）：**
   在 `L=10` 上，C99 双格点 DMRG 与精确 $S_z=0$ Lanczos ED 基态能量偏差 `<= 7.99e-15`、成对互信息偏差 `<= 4.88e-15`。在 `L=32`（$\Delta \in \{0.0, 0.5, 1.0\}$）与 `L=64`（$\Delta=0.5$，变分收敛 `E(chi=64) = -23.82852039 <= E(chi=48) = -23.82851992`）上，TEBD2 严格满足三格点相互作用能流连续性方程（`1.45e-5 < 1e-3`）。代入 Bethe-Ansatz 精确自旋子速度 $v_s(\Delta) = \pi\sqrt{1-\Delta^2}/(2\arccos\Delta)$（`1.0000 / 1.2990 / 1.5708`）与相互作用能流 `J_E`，所有临界区在同子格尺度 `h=2` 空间切片（`<= +0.00001`）与真实 TEBD2 时空零射线 `du=4`（`<= +0.00017`）下全部严格满足 QNEC，而反手征 $T_{--}$ 对比控制均以 `+0.04251..+0.05388` 显著违背。`P_MB_XXZ_QNEC` 判负仅因光滑波包（`sigma=2.5`）令紫外 `h=1` 残差也压在 `+1e-3` 以下（`+0.00006..+0.00071`）；而 `P_MB_XXZ_METRIC` 则在有能隙易轴相 $\Delta=2.0$ 处诚实揭露出更深的物理：临界 Luttinger 液体全部呈现清晰对数弦标度（`corr_log1d = 0.9777..0.9826 > corr_1d = 0.9198..0.9392`），但在无外加交错破缺场的 $\Delta=2.0$（`L=32`）上，DMRG 收敛至偶宇称 $Z_2$ 对称破缺 Néel 猫态（GHZ 叠加态），长程互信息平台（`MI(mid, mid+10) = 0.110`、`S_half = 0.8894`）短路了欧氏线性度规重构。
2. **混沌混合场 Ising（MFI）vs. 可积 TFIM 对照（`L=32`，`P_MB_MFI_CHAOS` SUPPORTED）：**
   不可积有能隙 MFI（`hx=1.05, hz=0.5`）满足连续性（`2.42e-4`），`MI(10)` 较临界 TFIM 指数压制 `7.6x`（`0.00683` vs. `0.05160`），在 `h=2` 满足空间 QNEC（`-0.00002`）并保留显著非饱和余量（`slack = 1.6944`）。
3. **1+1D 晶格 Schwinger `U(1)` 禁闭转变（`L in {12, 16}` 精确 Krylov ED + `L=32` DMRG，`P_MB_SCHWINGER_CONFINEMENT` SUPPORTED）：**
   `L=12` DMRG 与 ED 误差 `3.29e-14`。随规范耦合 $g/J \in \{0.0, 0.5, 1.5\}$ 增强，`L=16`（`12,870` 维 $Q=0$ 子空间）质量能隙单调打开（`0.3824 -> 0.6466 -> 1.8128`），精确 `expmv` 中性偶极淬火方差在 $t=3.0$ 被禁闭大幅压缩（`25.01 -> 21.35 -> 8.45`），`L=32` 半链纠缠单调下降（`0.7978 -> 0.6023 -> 0.3805`），且不同于对称破缺 XXZ 猫态，Schwinger 唯一基态下的稀疏互信息度规从临界对数型（`0.9852 > 0.9507`）干净翻转并锐化至 `corr_1d = 0.99985` 的精确一维欧氏几何。
4. **2+1D `Z_2` 晶格规范理论与边缘模中心分裂（`P_MB_Z2_TOPOLOGICAL`、`P_MB_Z2_EDGE_SPLIT` SUPPORTED）：**
   在 `2x3` 环面（`128` 维物理闭合回路子空间嵌入于 `4,096` 维链路全空间）上，$h=0$ 呈现精确 4 重拓扑简并（`E3 - E0 = 0.0`、激发能隙 `4.0000`），越过 $h_c$ 后分裂从 `0.0172`（`h=0.2`）跃升至 `1.8815`（`h=0.8`），同期 `3x3` 平面 `2x2` Wilson 圈从 `1.0000 -> 0.7449 -> 0.0170` 衰减。在 6 链路柱面子区上，Soni–Trivedi 电场中心分解 `S_ext = H_edge + S_distill` 精确成立至 `<= 4.4e-16`，而可蒸馏量子纠缠跨禁闭崩塌（`0.6931 -> 0.6745 -> 0.1080`），直接展示规范中心 `FiberSplit`。

---

## 2. 四维无约束因果集 MCMC 障碍（`PGA4 Track 2A` · `用 ▷`）

预注册 SHA-256 `868d501cc9309b6145dff757a45990bd5a9d43cd72d286361f2d581864ac4c19`（[`experiments/pga4-4d-bdg-unconstrained-mcmc/RESULTS.md`](../../experiments/pga4-4d-bdg-unconstrained-mcmc/RESULTS.md)；`6/6` 单元测试通过；`0 SUPPORTED / 6 DEFEATED` 原样保留）：

- **128 位 C99 内核精确核验与 `P_2D_6` 见证（`P_4D_1` DEFEATED）：** C99 位掩码内核在 `N in {12, 16}` 与纯 Python 对照误差分别达 `7.11e-15`（作用量）与 `1.33e-15`（增量），链高-2 稀疏二分反例在不产生任何内区间（`N_1 = N_2 = N_3 = 0`）的情况下精确复现 2D 与 4D 撒点菱形的覆连总数 $N_0$。
- **四维 KR 病理、滞后性与充分性证伪（`P_4D_2`–`P_4D_6` DEFEATED）：** 横跨 `N in {24, 48, 64}` 的朴素 4D BDG、涂抹作用量（$\epsilon=0.25$）、反号作用量与 Loomis–Carlip 链接惩罚 $I_{\mathrm{link}} = N_0$ 均表明：仅压制 KR 病理并不足以催生四维闵氏流形相；在无流形约束条件下，跨维 `1D–4D` 采样器流向 1D 链与瓶颈偏序。

---

## 3. 因果抑制与 `B03` / BMS 的 Lean 4 形式化（`Track 2B` · `理 ⊢`）

### 3.1 零公理 `Init`-only 因果集抑制核心（`DiscreteCausalSpacetime`）

在 [`CausalSetSuppressionAndFiberSplit.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean)（密封回执 `0cfd45c085bc`，`296` 定理 / `661` 声明，`[]` 公理，`tampers_checked: true`）中，我们不引入实数或选择公理即形式化了 `P_2D_6` 与 Track 2A 的必要性–非充分性结构：
- **`P_2D_6` 链接预算 `FiberSplit`（`W1`–`W3`）：** 构造基数与覆连数完全相同的 `sparseBipartitePoset k` 与 `linearChainPoset k`，证明二者在 1-区间计数 `intervalCount C 1` 上分离，从而彻底证伪任何仅读链接预算的流形分类器（`p2d6_link_budget_cannot_certify`）。
- **Boltzmann KR 抑制与反例（`W4`–`W9`）：** 以 `2`-进 Boltzmann 权重证明耦合强于 $N^2/4$ 熵指数即指数量压制 KR 部门（`loomis_carlip_kr_suppression_threshold`、`loomis_carlip_kr_vs_manifold_boltzmann_gap`），同时用 `linearChainPoset` 与 `antichainPoset` 构造证明 KR 抑制永不蕴涵高维时空流形（`kr_suppression_insufficient_for_higher_dim`；认知边界 `W7`、`W8` 与根定理 `W9`）。

### 3.2 `B03` 去前提剥离与无穷维 BMS 超平移桥（`LorentzianSpacetimeGravity`）

在 [`PoissonSprinklingAndBMSBridge.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean)（回执 `153fe6302706`，`170` 定理 / `309` 声明，`132/132` `HeadlineContracts`）中，完成 `B03` 剥离并把 QRF 粘合扩展至类光无穷远：
- **`B03` 剥离（`W10`–`W13`）：** 推导可和 Borel–Cantelli 有限网孔洞失败界 `poisson_void_union_bound_summable`（`W10`），直接把截断后撒点畸变送入 `LorentzianLengthAndRadar.discrete_sprinkling_converges_to_lorentzian_limit`（`poisson_sprinkling_concentration_converges_to_limit`，`W11`），给出非空具体见证（`W12`）与有界密度不收敛墙（`W13`）。
- **无穷维 $\ell^1$ BMS 桥接（`W14`–`W21`）：** 形式化 $\ell^1$ 可和 `BMSFrame` 超平移群及其非阿贝尔洛伦兹半直积（`bms_semidirect_nonabelian`，`W14`）、有界探测器荷配对可和界（`W15`）、对接 `bondiMassLossRate` 的引力记忆 Bondi 新闻和乐位移（`W16`、`W17`）、有限极多极截断诱导的尖锐 `FiberSplit`（`W18`），以及严格认知边界与根综合（`W19`–`W21`）。

---

## 4. 精确 CODATA 国际单位制量子引力观测可达性（`PGA4 Track 3` · `用 ▷`）

预注册 SHA-256 `dfdcd77204a8b5592182f92f963782a0874841bbb327488bc1e7f69fe3002d85`（[`experiments/pga4-si-unit-qg-predictions/RESULTS.md`](../../experiments/pga4-si-unit-qg-predictions/RESULTS.md)；`9/9` 单元测试通过；`5 SUPPORTED / 4 DEFEATED` 原样保留）：

| 物理领域 | 定量国际单位制发现（`SUPPORTED`） | 诚实观测天花板（原样 `DEFEATED`） |
|---|---|---|
| **BMV 微金刚石干涉**（`1e-14 kg`, `200 um`, `2 s`） | `P_SI_1A`：牛顿纠缠相位 `0.63289 rad`，紧致比 `Gm/(c^2 d) = 3.7131e-38` | `P_SI_1B`：$O(G^2)$ QRF 对易相位 `2.3500e-38 rad`（低于 `1e-6 rad` 噪底 `31.6` 量级） |
| **100 米原子干涉仪**（`MAGIS/AION/MIGA`） | `P_SI_2A`：GR/QRF 红移相位 `41.2816 rad`（`1 cm` `4.13e-3 rad`，`SNR 412.8`） | `P_SI_2B`：四维 Poisson 应变 $N_4^{-1/2} = 7.2202\times 10^{-74}$（低于 `1e-19` 达 `54.1` 量级） |
| **双黑洞铃宕视界回声**（`30–1e6 M_sun`） | `P_SI_3A`：视界紧致度放大 `1.3466e37x`；回声延迟 `0.0541–2008 s`、`1/ln(r_s/l_P) ~ 0.01` | `P_SI_3B`：局域曲率修正 $(l_P/r_s)^2 \le 3.328\times 10^{-80} \ll 10^{-4}$ 完全不可见 |
| **高能伽马射线暴色散**（`090510`, `221009A`） | `P_SI_4A`：Poisson 因果集洛伦兹不变性严格预测 `0.0 s` 真空延迟 | `P_SI_4B`：规则晶格 `c_1=1` 线性 LIV（`1.163 s`、`105.52 s`）被排除至 `> 10.55x E_P` |
| **量子模拟平台**（离子阱/超导/冷原子） | `P_SI_5`：`tau_sim / T_2 <= 0.02546`（`h=8`）；`D_hol in [0.0706, 0.6379]`（`SNR 1.34–19.01`） | （该域预注册预测无败北项） |

---

## 5. 诚实认知边界（`验 ⊭`、`独 ⊭`）与开放前沿

1. **有限实验与截断不签发永恒证书（`验 ⊭`，`W7`、`W19`）：** 预注册试验（`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）精准暴露对称破缺 GHZ 平台（`P_MB_XXZ_METRIC`）、四维无约束塌缩（`P_4D_1`–`P_4D_6`）与桌面级超小量级压制，但有限日志永不推演出连续时空或全局动力学证明（`causal_suppression_prefix_never_certifies`、`bms_finite_cutoff_cannot_certify`）。
2. **事实与规范的不可越界性（`独 ⊭`，`W8`、`W20`）：** 因果集抑制律与渐近 BMS 荷代数均不蕴涵任何规范优先级（`causal_suppression_not_entails_normative`、`bms_bridge_not_entails_normative`）。
3. **尚未证明的开放前沿：** 非阿贝尔 2+1D/3+1D QCD 连续极限禁闭以及无前提的 `C01`/`C02` 连续流形涌现仍属开放前沿。

---

## 6. 机检定理总账本（`W1`–`W21`）

| 形式化包 | 收据路径（`experiments/integrated-correction/general-framework/generative-basis/lean/...`） | SHA-256 前缀 | 自撰定理 / 声明 |
|---|---|---|---|
| `DiscreteCausalSpacetime`（`PF3` 轻量级） | `discrete-causal-spacetime/discrete-causal-spacetime-verification.json` | `0cfd45c085bc` | `296` / `661`（`[]` ax） |
| `LorentzianSpacetimeGravity`（`PF3` 重量级） | `lorentzian-spacetime-gravity/lorentzian-spacetime-gravity-verification.json` | `153fe6302706` | `170` / `309`（`Std 3`） |

| ID | Package | Axiom Tier | Lean Theorem (`#L`) | Verified Claim |
|---|---|---|---|---|
| `W1` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`p2d6_link_budget_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean#L471) | 0公理 `P_2D_6`：同基数与同覆连预算在 1-区间上分裂 |
| `W2` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`p2d6_link_budget_cannot_certify`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean#L489) | 0公理 `Modal.Closed` 证伪一切仅读链接预算之分类器 |
| `W3` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`p2d6_interval_widening_resolves`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean#L503) | 0公理补入 `intervalCount C 1` 严格分离 `P_2D_6` 纤维 |
| `W4` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`loomis_carlip_kr_suppression_threshold`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean#L552) | 0公理 `2`-进 Boltzmann 阈值定理压制 KR 占比 |
| `W5` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`loomis_carlip_kr_vs_manifold_boltzmann_gap`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean#L586) | 0公理二维因果菱形相对 KR 偏序的指数 Boltzmann 优势 |
| `W6` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`kr_suppression_insufficient_for_higher_dim`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean#L791) | 0公理必要性–非充分性反模型群（`P_4D_4`） |
| `W7` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`causal_suppression_prefix_never_certifies`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean#L842) | 0公理有限抑制前缀不证永恒流形边界（`验 ⊭`） |
| `W8` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`causal_suppression_not_entails_normative`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean#L851) | 0公理 `ParamIndep` 律义边界（`独 ⊭`） |
| `W9` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`discreteCausalSpacetime_suppression_law_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime.lean#L310) | 0公理 `DiscreteCausalSpacetime` `PF3` 根包统一综合 |
| `W10` | `LorentzianSpacetimeGravity` | `Std 3` | [`poisson_void_union_bound_summable`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L71) | Borel-Cantelli 可和有限网孔洞失败概率上界 |
| `W11` | `LorentzianSpacetimeGravity` | `Std 3` | [`poisson_sprinkling_concentration_converges_to_limit`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L112) | `B03` 剥离：Poisson 集中性直接喂入洛伦兹连续极限 |
| `W12` | `LorentzianSpacetimeGravity` | `Std 3` | [`sprinkling_concrete_witness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L175) | 非空 1D Poisson 撒点集中性具体见证 |
| `W13` | `LorentzianSpacetimeGravity` | `Std 3` | [`sprinkling_bounded_density_void_wall`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L217) | 有界密度下非零孔洞不收敛锐利壁垒 |
| `W14` | `LorentzianSpacetimeGravity` | `Std 3` | [`bms_semidirect_nonabelian`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L260) | 非阿贝尔洛伦兹–超平移 BMS 半直积群结构 |
| `W15` | `LorentzianSpacetimeGravity` | `Std 3` | [`bms_charge_pairing_summable_and_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L292) | 绝对 l1 可和有界探测器超平移荷配对界 |
| `W16` | `LorentzianSpacetimeGravity` | `Std 3` | [`bms_memory_holonomy_shift`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L317) | 无穷维引力记忆–Bondi 新闻超平移和乐位移 |
| `W17` | `LorentzianSpacetimeGravity` | `Std 3` | [`bms_truncation_matches_finite_bondi_news`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L364) | 有限多极 BMS 截断精确对齐 `bondiMassLossRate` |
| `W18` | `LorentzianSpacetimeGravity` | `Std 3` | [`bms_finite_cutoff_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L389) | 有限角动量截断盲区 `FiberSplit` |
| `W19` | `LorentzianSpacetimeGravity` | `Std 3` | [`bms_finite_cutoff_cannot_certify`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L427) | 有限截断 BMS 日志永不认证全角荷守恒（`验 ⊭`） |
| `W20` | `LorentzianSpacetimeGravity` | `Std 3` | [`bms_bridge_not_entails_normative`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PoissonSprinklingAndBMSBridge.lean#L438) | 渐近 BMS 荷动力学律义不越界锁（`独 ⊭`） |
| `W21` | `LorentzianSpacetimeGravity` | `Std 3` | [`sprinkling_and_bms_bridge_synthesis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity.lean#L610) | `B03` 集中性剥离与无穷维 BMS 桥根包统一综合 |
