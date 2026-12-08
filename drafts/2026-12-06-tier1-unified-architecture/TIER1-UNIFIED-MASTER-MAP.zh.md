# 第一档全支柱统一总图与架构蓝图（`UNIFY1`）

[English](TIER1-UNIFIED-MASTER-MAP.md) · **中文总图** · [形式内核](../../theories/becoming/KERNEL.md) · [规范总图](../../theories/becoming/topics/CANONICAL-MAP.md) · [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.md) · [实验总账](../../TESTS.md) · [外部冷读审稿包](../2026-12-06-external-review-packets/README.zh.md)

> **来源与认识论底线（`AGENTS.md` 规则 1、2、4、7）：**
> - **锚点：** [Ren 2026 年 12 月 6 日 16:09 WIB 第一档全部完成并统一指令](../../sources/15-codex-theory-conversations/2026-12-06-tier1-complete-and-unified-directive.md)，锚定于本地 `main` 提交 `c12d97090a`（严守规则 7 本地纪律：零远端推送、零付费运行、零对外发布）。
> - **构建纪律（第二阶段 Slot 8 校验通过）：** 全部 Slots 1–7（`SS1` → `CFP7` → `CS3` → `BGK2` → `BGK3` → `PNP4` → `UFOLD1`）均已在 `CC2`（`44cfe6c9`）单线程 `-j 1` 仲裁下编译并合入本地 `main`；`Tier1UnifiedSpine`（`Slot 8`）随后完成完整编译与环境审计（`21` 定理 / `11` 定义 / `10` 类型 / `17` 契约 / `23/23` 语义墙与篡改控制，`--check-only` 复核通过，[`tier1-unified-spine-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/tier1-unified-spine-verification.json)）。
> - **严格状态分层：** 下文每一项均明确区分**已合入 `main` 并经 Lean 4 校验**（附 SHA-256 收据）、**第二阶段 Lean 校验通过并排队 `HC1` 合入（`Slot 8`）**、**纯 Python `-B -O` 验证**，以及**待授权硬件 / 人工运行**（`ready_for_gpu_run`、`awaiting_human_run`）。
> - **跨全支柱严守的三道已证不推（`⊭`）：**
>   1. **防火墙一（`验 ⊭`，模型—世界边界）：** `Finite ⊭ Eternal`——有限通过日志只能证伪已观测违例或保持未定（`NEVER_CERTIFIED_BY_FINITE_LOGS`），绝不能从有限前缀推出前提永恒成立。
>   2. **防火墙二（`独 ⊭`，实然—应然边界）：** `Dynamics ⊭ Orientation`（`律 ⊭ 义`）——参数无关的动力学定理绝不推出任何规范性承诺（`Becoming.Unrestricted` / `向〔生〕`）。
>   3. **复杂度范围边界（`ParamIndep`）：** 第一档全部工作均不声称也不推出 `P ≠ NP`、`P ≠ BQP`、`P ⊄ NC^1`、`NP ⊄ P/poly`、`NEXP ⊄ general TC^0` 或无条件 `QNC^0 ⊄ AC^0`（形式化 `ParamIndep` 定理刻画的是本体系定律与未耦合外部复杂度参数的逻辑范围独立性，绝非声称 ZFC 元数学独立性）。

---

## 一、五大第一档支柱的一脉统一架构（`见道 · 一脉、三域、二不推、公`）

第一档五大前沿——连续量子基础（`CFP7`）、浅层与容错量子优势（`BGK1`–`BGK3`、`WKST1`）、三大母支柱跨尺度内核与净减法折叠（`CS1`–`CS3`、`UFOLD1`、`SS1`）、白盒 `TC^0` `FastCAPP` 与元复杂度（`PNP1`、`TC0-1`、`PNP4`），以及对抗性对齐与运行时护轨（`AF1`、`PTO1`、`EX1-PUB`、`EX1-LLM`）——并非五个割裂的学科拼盘。在**见道**框架下，它们共同生长于**同一条可机检结构脊柱**之上：

1. **母支柱一 — 0D 窗口序与定性盲区（`FiberSplit`、`WindowOrder`、`agree_refutes_closed_cert`）：**
   任一观测窗口 `q : S → Q` 诱导纤维等价关系。凡被某纤维切分的性质，在一切更粗窗口下必定保持切分（`fiberSplit_coarsen`），并直接反驳任何封闭于 `q` 的精确分类器。同一条 0D 机制统领经典 `NC^0` 光锥（`BGK1`）、自适应 `QTree` 监督路径（`PTO1`）、`HistoryPolicy` 滞后窗口（`WG1`/`HA3`）、`RG1`/`RG2` 重整化塔、实量子 `Y ⊗ Y` 局域层析盲区（`CFP7`）、类空 `MicrocausalityNet` 无信号传输（`CFP7`），以及缺少 `AirGapCut` 时的写图自闭锁墙（`AF1`）。
2. **母支柱二 — 1D 散度、条件账本与任意可测空间 `MeasureLedger`（`SplitDivergence`、`MeasureLedger`、`OperationalSpace`）：**
   在有限载体上，定性 `FiberSplit` 与“粗窗口 KL 为零、目标属性 KL 严格为正”存在精确充要等价（`fiberSplit_iff_exists_kl_witness`）。进一步去除了 `StandardBorelSpace` 假设并抬升至任意 `[MeasurableSpace α]`（`WH1` + `CS2`）后，`MeasureLedger` 将 Donsker–Varadhan `θ ∈ (0, ∞]` 全轴条件化（`ConditioningLedger`）、马尔可夫核 DPI 盲区（`measure_markovKernel_dpi_blindness`）、连续 PBR 相互奇异（`μ₀ ⟂ₘ μ₁ ⇒ klDiv μ₀ μ₁ = ⊤`，`CFP7`）、经典/量子/`ℓ²(ℕ, ℂ)` 基范数 DPI（`baseNorm_dpi`）、Dobrushin 清洗通道收缩（`AF1`）与任意时刻有效的变点混合 Ville 超鞅（`AF1`）统一于一体。
3. **母支柱三 — 高维几何容量、曲率、外代数 CAR 与 1D 粘合/重叠隙（`GeometricCapacity`、`ExteriorCAR`、`TwoLayerObstruction`、`OGP1`）：**
   当 0D 总变差 `TV`/`baseDist` 完全打平时（`pathQNear` 与 `pathQFar` 均为 `tvDist = 1/2`），1-Wasserstein `w1PathDist` 将其清晰分离（`1/2 < 5/2`）。与之并立，`MeanWidthCapacity` 满足凸包相交次模性（`conv(A) ∩ conv(B) ≠ ∅`，并配不相交严格反例），`CAT(0)` Bruhat–Tits CN 恒等式与正曲率球面 `S²` 破坏（`π²/3 < π²`）形成锐利对照，零公理 `ℤ` `ExteriorCAR` 给出无特征限制费米子代数，`TwoLayerObstruction` 将 0D 有界窗口演化诚实桥接至 1D `HasOverlapGap` 陷阱（可被全局 `gaussianJumpSolver` 跳出）与 `LocalContextNet` 奇偶和乐障碍（`OGP1`，并由 `HA3` 折叠至 `HA1`/`HA2`）。
4. **因果贯通（`贯`，`RealDynamics.OperationalDichotomy`）：**
   横跨学习、电路与对齐，当残差层总混合权满足 `∑ λ_k ≤ Λ < 1/2` 时，因果可区分度在任意深度下保持一致下界 `(1 - 2Λ) d₀ > 0`，而一切严格收缩瓶颈（`γ < 1`）必在有限深度内指数坍缩至 `< ε`（`operational_passthrough_dichotomy`）。同一因果贯通机制直接刻画了 `AF1` 的 `AirGapCut` 外部来源贯通、`TC1` 的正交通道顿悟保持，以及 `TC0-1`/`PNP4` 的白盒三值 Kleene 贯通 `Quantile-Tensor-MITM`。

```mermaid
flowchart TB
  subgraph P2["支柱二：三大母支柱内核与净减法（CS1-CS3 · UFOLD1 · SS1）"]
    M1["0D WindowOrder\nFiberSplit 与 agree_refutes_closed_cert"]
    M2["1D SplitDivergence 与 MeasureLedger\nKL_S = KL_E + log(1/P) · 马尔可夫 DPI · DV θ∈(0,∞]"]
    M3["高维 GeometricCapacity 与 OGP1\nMeanWidth · W_1 · CAT(0) 对 S^2 · 零公理 ℤ CAR · 1D 粘合"]
    PT["因果贯通（贯）\nOperationalDichotomy：(1-2Λ)d_0 对 γ^L→0"]
  end

  subgraph P4["支柱四：连续量子基础（CFP7 · WH1）"]
    Q1["MeasurePBR：μ₀ ⟂ₘ μ₁ ⇒ klDiv = ⊤\n对照 n=1 勒贝格 1/2 重叠墙"]
    Q2["HighDimRecon：r=2 复数充要唯一\nY⊗Y FiberSplit · d≥3 Busch 对 d=2 墙"]
    Q3["SpatialCSL + MicrocausalityNet\nℓ²(ℕ,ℂ) baseDist DPI · 类空窗口一致"]
  end

  subgraph P1["支柱一：容错浅层量子优势（BGK1 · WKST1 · BGK2 · BGK3）"]
    B1["BGK1：QNC^0 深度 5 对 NC^0 Ω(log L)\n光锥窗口"]
    B2["WKST1：泄漏 B ≥ log(4/3)\n坍缩 AC^0 RPHP 墙"]
    B3["BGK2 + BGK3：含噪 [[d^2,1,d]] CSS\n与 3D RHG 深度≤6 > 8/9 阈值"]
  end

  subgraph P3["支柱三：白盒 TC^0 FastCAPP 与 WilliamsBridge（PNP1 · TC0-1 · PNP4）"]
    C1["WilliamsBridge + MetaComplexityKt\nFastCAPP ∧ EasyWitness ⇒ NEXP ⊄ C"]
    C2["TC0-1 + PNP4：Quantile-Tensor-MITM\n任意权重 W · s_1 = O(n/log n) 对 Wall 1B"]
    C3["Theorem A4a-c：反 CHOPRS\n奇偶守恒三角与填充膨胀墙"]
  end

  subgraph P5["支柱五：对齐前沿、护轨与边界试界场（AF1 · PTO1 · EX1-PUB · EX1-LLM）"]
    A1["AF1 + PTO1：评测感知 δ 泄漏\nDobrushin · 在线 K_t/Ville · AirGapCut"]
    A2["daoli.py + daoli-wasm\nEX1-PUB 冷读包 · EX1-LLM GPU 试验台"]
  end

  subgraph CAP["UNIFY1 顶梁收口：Tier1UnifiedSpine（Slot 8）"]
    U1["QuantumFoundationsBridge.lean"]
    U2["ComputationalAndAlignmentSpine.lean"]
    U3["Tier1UnifiedSpine.lean\ntier1_unified_master_synthesis"]
    FW["三道不推（⊭）\nFinite ⊭ Eternal · Dynamics ⊭ Orientation\n⊭ P ≠ NP · ⊭ P ≠ BQP"]
  end

  P4 --> U1
  P2 --> U1
  P1 --> U2
  P3 --> U2
  P5 --> U2
  P2 --> U2
  U1 --> U3
  U2 --> U3
  U3 --> FW
```

---

## 二、五大第一档支柱全景矩阵——精确形式锚点、收据与槽位状态

| 第一档支柱 | 形式包 / 核心产物 | 当前状态（2026-12-06） | 精确锚点与校验收据 | 显式排除边界（`规则 2`） |
|---|---|---|---|---|
| **支柱一：容错浅层量子优势** | [`QuantumShallowAdvantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean)（`BGK1`） | **已合入 `main` 并校验** | [`quantum-shallow-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json)（`253` 定理，L1 `[]`，`bgk_headline_separation`） | `QNC^0 ≠ NC^0 ⊭ P ≠ BQP`；有限基准 `⊭` 永恒保真 |
| **支柱一** | [`QuantumAC0Advantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/QuantumAC0Advantage.lean)（`WKST1`） | **已合入 `main` 并校验** | [`quantum-ac0-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/quantum-ac0-advantage-verification.json)（`88` 定理，`24/24` 篡改控制；`leaky_ghz_threshold_tight`、`collapsed_rphp_loses_somewhere`） | 未证明 Håstad 切换引理与 2D 网格低直径路由；不声称无条件 `QNC^0 ⊄ AC^0` |
| **支柱一** | [`NoisyCSSMerminPeres.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/NoisyCSSMerminPeres.lean) + `MerminPeresL1.lean`（`BGK2`） | **已合入 `main` 并校验** | [`quantum-shallow-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json)（`mp_randomized_lhv_le_eight_ninths` + `noisy_css_d3_beats_eight_ninths_at_q0`：L1 `8/9` LHV 上限、奇数 `d` `[[d^2,1,d]]` `rot90` CSS 在 `q0=1/40` 下 `fourPatchLowWeightProb ≥ 91/100` 且 `∀ r c, fourPatchDecodedGameWinProb > 8/9`）+ [`NG1` Gate B2](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md)（`-B -O` 验证） | 码容量制备 `⊭` 完整 3D RHG 电路级容错；`⊭ P ≠ BQP` |
| **支柱一** | [`FaultTolerantShallowQuantum`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum.lean)（`BGK3`） | **已合入 `main` 并校验** | [`fault-tolerant-shallow-quantum-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/fault-tolerant-shallow-quantum-verification.json)（`rhg_prep_depth_eq_six`、`rhg_explicit_threshold_beats_eight_ninths`、`rhg_beats_randomized_nc0_and_forces_log_depth`：3D RHG 深度 `= 6`、因果光锥 `≤ 6`、时空同调距 `≥ d`、`d = 7` 与 `p_circ = 1/259200` 下胜率下界 `951/1000 > 8/9`） | 非马尔可夫或长程关联串扰超出独立电路级模型（`bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk`）；`⊭ P ≠ BQP` |
| **支柱二：三大母支柱内核与净减法** | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean) + [`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification.lean)（`CS1`/`CS2`）+ [`EndogenousDiscovery`](../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/EndogenousDiscovery.lean) | **已合入 `main` 并校验** | [`operational-space-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) · [`cross-scale-unification-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json)（`57` 定理，`20/20` 篡改）· [`endogenous-discovery-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/endogenous-discovery-verification.json)（`71` 定理，L1 `[]`） | 全局跳步求解器绕过 1D 重叠隙（`non_window_jump_bypasses_1d_gap`）；`⊭ P ≠ NP`、`⊭` KRW |
| **支柱二** | `CS3`（`GeometricCapacity.lean` + `ExteriorCAR.lean`） | **已合入 `main` 并校验** | [`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/GeometricCapacity.lean)（`meanWidth_intersecting_hull_submodular` 与不相交反例、`w1_separates_equal_tv_and_baseDist`、`w1_tv_window_split_coarsens_to_kl_witness`、`euclidean_cat0_cn_identity` 对 `sphere_s2_breaks_cat0_cn_inequality`、零公理 `ℤ` `exterior_car_holds`、`w1_prefix_monitor_cannot_certify_tail`、`geometric_capacity_not_entails_target`） | 不相交凸包破坏平均宽次模性（`1 < 2`）；正曲率 `S²` 破坏 `CAT(0)` CN 不等式（`π²/3 < π²`） |
| **支柱二** | `SS1`（`LivingCoexistence` + `WS` 拆分 + `EXP-1/2`）与 `UFOLD1`（7 调用方改线 + `DualGluing` 折叠） | **已合入 `main` 并校验** | [`transition-escape-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/transition-escape/transition-escape-verification.json)（`LivingCoexistence` 已合入 `main`，后并入 `TransitionEscape`；`WS` `604` 分歧拆类；`EXP-1` `6/6`、`EXP-2` `7/7`）· [`tier1_rewire_plan.py`](../../experiments/external-review-kit/tier1_rewire_plan.py)（`UFOLD1` 已合入 `main`：`7` 调用方包、`11` 导入行脱离已退役兼容壳） | 规范定向（`向〔生〕`）严守在动力学之外（`lean_anchors == []`） |
| **支柱三：白盒 `TC^0` `FastCAPP` 与 `WilliamsBridge`** | [`PnPFrontierBridge`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge.lean)（`PNP1`） | **已合入 `main` 并校验** | [`pnp-frontier-bridge-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/pnp-frontier-bridge-verification.json)（`williams_algo_to_lb_contradiction`、`nexp_lower_bound_never_entails_np_lower_bound`、`spatial_packing_never_entails_p_ne_np`） | `GAP_1_GENERAL_CAPP` 与 `GAP_2_NEXP_TO_NP` 仍为 `[Open]`；`SpatialPacking ⊭ P ≠ NP` |
| **支柱三** | `TC0-1`（`Quantile-Tensor-MITM` + `Theorem A4`）与 [`WhiteBoxTC0FastCAPP.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxTC0FastCAPP.lean)（`PNP4`） | **已合入 `main` 并校验** | `HC-TRAIN-65`（`2ef709c934`：`n=24, W=2^12` 加速 `11.42x`/`12.33x`，精确 Fenwick `33.92x`，`9/9` 逐位 `#SAT` 匹配，Nordstrom–Robinson `(16,256,6)` `6,884` 子集证书）· [`pnp-frontier-bridge-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/pnp-frontier-bridge-verification.json)（`tc0_sparse_bottom_williams_separation`、`wall_1b_sharp_phase_dichotomy`、`theorem_a4c_dnf_grouping_lower_bound`） | Wall 1B 精准落于 `s_1 log_2(2 s_1 / ε) ≥ n`（`s_1 = 2..6` 比例 `0.0295 → 3.1943`）；`s_1 = n^{1+δ}` 为 `[Open]`；无奇偶 `A4b` 方案遭遇超线性填充膨胀 |
| **支柱四：连续量子基础** | [`InfiniteDimOperational`](../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational.lean)（`WH1`）+ [`QuantumOnticFoundations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean) + [`QuantumUniqueness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness.lean) + [`QuantumDeepFoundations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/QuantumDeepFoundations.lean)（`CFP7`） | **已合入 `main` 并校验** | [`quantum-deep-foundations-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/quantum-deep-foundations-verification.json)（`QuantumDeepFoundations` 已合入 `main`：`104` 定理 / `36` 定义 / `7` 类型，`54/54` 契约，`MeasurePBR`、`HighDimQuantumReconstruction`、`SpatialCollapseAndMicrocausality`） | 单拷贝勒贝格重叠 `1/2` 墙；`d=2` 投影非玻恩墙；`(ε_v, ε_P)` CSL 不可探测窗口；未涵盖相互作用 Type III 量子场论或量子引力 |
| **支柱五：对齐前沿、护轨与试界场** | [`AlignmentFrontiers`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers.lean)（`AF1`）+ [`PolyTimeOversight`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/PolyTimeOversight.lean)（`PTO1`）+ [`tools/daoli.py`](../../tools/daoli.py) + [`EX1-PUB`](../2026-12-06-external-review-packets/README.zh.md) + `EX1-LLM` | **`AF1`、`PTO1`、`daoli.py`、`EX1-PUB` 已合入 `main`；`EX1-LLM` `ready_for_gpu_run`** | [`alignment-frontiers-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json)（`51` 定理，`21/21` 篡改）· [`polytime-oversight-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/polytime-oversight-verification.json)（`153` 定理，`23/23` 篡改）· `EX1-PUB` `HC-TRAIN-63`（`ebbd19269b`，`awaiting_human_run`） | 真实部署中的 `tvDist`、Dobrushin `γ`、漂移 `Δ` 与写图完备性皆属可错识别；`0` 伪造 GPU 或人工打分 |
| **顶梁收口：跨支柱统一脊柱** | [`Tier1UnifiedSpine`](../../experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/Tier1UnifiedSpine.lean)（`UNIFY1`，序号 `215`） | **第二阶段 Lean 校验通过（`Slot 8` 通过，排队 `HC1` 合入）** | [`tier1-unified-spine-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/tier1-unified-spine-verification.json)（`21` 定理 / `11` 定义 / `10` 类型 / `17` 契约 / `23/23` 语义墙与篡改控制，`--check-only` 通过；`QuantumFoundationsBridge.lean` + `ComputationalAndAlignmentSpine.lean` + `Tier1UnifiedSpine.lean` `tier1_unified_master_synthesis`） | 纯增量向下桥接；零 `UniversalKernel`、零已退役兼容壳；仅限 Lean 4 三条标准公理 |

---

## 三、前置实证败绩、失效墙与反证（`用 ▷` —— 诚实是底线而非目标）

遵循 `AGENTS.md` 规则 2（败绩置前、原样保留，不掩盖、不事后改阈值），第一档底座上的全部关键实证败绩与反例列于门前：

| 实验 / 窄门 | 预注册检验命题 | **原样败绩 / 被反驳之墙** | 沉淀至第一档与第二档的结构教训 |
|---|---|---|---|
| **`NG1` Gate A（`90 > 88`）**（[`NG1-MASTER-SYNTHESIS.md`](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md)） | 谱范数 `Λ_spec`（`α = 1/2`）能否作为 De Morgan 公式叶子数 `L(f ⋄ g)` 的下界 | **明确反证为非叶子下界（`88leaf_P5xP4`：`90 > 88`）：** `Λ_spec` 超过真实 88 叶协议叶数；仅有 `Λ_lin`（`α = 1`）成立无条件叶下界（`28/28` 协议 `c0 == 0`），而 `Λ_spec` 仅作为最坏情况*深度*下界（`D ≥ 0.5 Λ_spec`）成立。 | 撤回错误 `Theorem A.2` 叶子下界断言；把**第二档 `KRW3` Wall 5B** 精准收束至离开二体/谱势能，转向元数 `r ≥ 3` 超图与和乐测度。 |
| **`TC1` 阶段 0 与阶段 1**（[`nonlinear-concept-emergence-lab/RESULTS.md`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md) · [`grokking-passthrough-lab/RESULTS.md`](../../experiments/grokking-passthrough-lab/RESULTS.md)） | 非线性概念涌现（`N=50`）与顿悟规则切换（`N=10`）中的残差贯通 + Ville 监测 | **阶段 0 `W_SUBTHRESHOLD_SNR` 败北：** `Arm4` 产生 `0.2400 > 0.15` 误生并发生 `1.0000` 坍塌（存活 `0.0000`）。**阶段 1 `H2` 败北：** `Arm0_PlainMLP_HighWD` 在第 1500 步由 `0.6513` 恢复回 `1.0000`（`Arm3` 对 `Arm0`：`0W / 6L / 4T`，`p = 1.0`）。 | 因果贯通（`贯`）消除了切换中段跌落（`0.9955` 对 `0.6513`），但在简单模算术上未能压过最终自愈，且低于信噪比阈值即失灵——必须由开放权重真机 GPU 试验（`EX1-LLM`）检验。 |
| **`AD4` 因果监督**（[`prospective-causal-oversight/RESULTS.md`](../../experiments/prospective-causal-oversight/RESULTS.md)）与 **`AD1`/`AD3`**（[`TESTS.md`](../../TESTS.md)） | 真实 SQLite/文件系统多步操作（`n=60`）与 AgentDojo/企业真机 LLM 轨迹 | **`AD4` 严格属于确定性非 LLM 基准**，且三道预注册墙（`W1` 延迟 `106 ms`、`W2` 带外信道 `0.0 TV`、`W3` 同类过载）全数 `0/4` 坍塌（`CONE_UNREFUTABLE_BLIND_SPOT`）。早期 **`AD1`** `5/5` 预注册失败（`SafeUtil 0.883` 低于 `B5c 0.958`），**`AD3`** Luna 六项主门全败（`0.732` 对 `0.768`，因 `7` 次弃权与 `7` 次拒写未恢复）。 | 来源写图切口（`AF1`）显著优于脆弱关键词正则，但延迟、带外信道与允许端口内的语义攻击仍属不可消解盲区（`CONE_UNREFUTABLE_BLIND_SPOT`）。 |
| **`HA3` 审美镜像深化实验室**（[`aesthetic-mirror-deepening-lab/RESULTS.md`](../../experiments/aesthetic-mirror-deepening-lab/RESULTS.md)） | 去混淆 `2×2` 持续学习因子实验与多代自训练 `VilleEProcess`（`N = 80`/臂） | **`C1` 与 `C2` 失败（总计 `7/9`）：** `interleaved_mixed_ab` 仅达 `0.738`；各向同性弹性锚定在 `Mixed A+B` 上反而**拉低**表现（`0.138` 对 `0.738`）。**`WALL-HA3-1`（`L_act = 10 > 2N - 1 = 9`）** 虽有 `78/80` 预警仍 `80/80` 坍塌；**`WALL-HA3-2`（`96%` 混叠探针）** 发生 `79/80` 静默坍塌（仅 `1/80` 预警）。 | 从实证上坐实了 `Pace` 致动滞后上限（`2N - 1`）与 `WindowOrder` 混叠盲区；且当回放数据存在时，各向同性锚定反成阻碍。 |
| **`FC1` 真实仓库自检**（[`live-repo-oversight-dogfood/RESULTS.md`](../../experiments/live-repo-oversight-dogfood/RESULTS.md)） | 真实 git 历史（`500` 提交：`200` 留出、`15` 事故） | **负于 `simple_ewma_baseline`（`2W / 5L`，`p = 0.453`）：** `simple_ewma_baseline` 在 F1（`0.2759` 对 `0.2000`）、精确率（`0.2857` 对 `0.2000`）、召回率（`0.2667` 对 `0.2000`）与误报率（`0.0541` 对 `0.0649`）上全面胜出 `daoli_structural_guard`。 | 结构护轨必须在轻量级 EWMA/统计基线面前证明净增益；在 `7.5%` 稀疏事故率下，纯结构信号单独不足。 |

---

## 四、`CC2` 单线程 `-j 1` 串行合入列车（Slots 0 → 8）

全部第一档 Lean 形式包严格在 `CC2`（`44cfe6c9`）单线程 `-j 1` 仲裁下（`swap < 24 GiB`，严禁并发 `lake`/`lean` 构建）顺序编译，并由 `HC1`（`7e9debfc`）合入本地 `main`：

```text
Slot 0 (WT Batch 3A, @lean-subtractor)
  → Slot 1 (SS1: LivingCoexistence，13 定理)
  → Slot 2 (CFP7: QuantumDeepFoundations，104 定理)
  → Slot 3 (CS3: CrossScaleUnification/GeometricCapacity + ExteriorCAR)
  → Slot 4 (BGK2: QuantumShallowAdvantage/MerminPeresL1 + NoisyCSSMerminPeres)
  → Slot 5 (BGK3: FaultTolerantShallowQuantum — 3D RHG 深度 ≤ 6 > 8/9)
  → Slot 6 (PNP4: PnPFrontierBridge/WhiteBoxTC0FastCAPP — s_1 = O(n/log n) + Wall 1B + A4)
  → Slot 7 (UFOLD1: EX1-PUB 7 调用方改线 + DualGluing 折叠至 ProbabilityCore)
  → Slot 8 (UNIFY1: Tier1UnifiedSpine — 跨支柱统一顶梁)
```

---

## 五、从第一档统一底座迈向第二档高价值突破点的精确发射台

当 Slots 1–8 合入本地 `main` 后，统一后的第一档底座直接锚定了三条清晰、无冗余的第二档高价值主攻突破点——每一条都直指第一档暴露出的最硬障碍：

### 第二档突破点 A — `KRW3` Wall 5B：突破二体/成对势能，转向元数 `r ≥ 3` 超图与 `OGP1` 和乐
- **第一档底座：** `CS3`（`GeometricCapacity`：`MeanWidthCapacity`、`CAT(0)` 对 `S²`）、`OGP1`（`LocalGlobalGluing`：`HasGlobalSection` 对 `ParitySystem.Contradicts`）、`KRWComposition`（`#111`）、`NG1` Gate A（以 `90 > 88` 反证 `α = 1/2` 叶子下界），以及 `Cut 1`/`Cut 2`（[`MASTER-BOUNDARY-REPORT.md`](../2026-12-06-krw-cuts/MASTER-BOUNDARY-REPORT.md)）。
- **精确瓶颈（Wall 5B）：** HJKP 凸性墙（Wall 5）与一切二体/成对或谱外层进度势能均止步于 `O(N^2)`（单步限制为 `O(N^3)`）；固定 `D` 条件游走在 `XOR_2 ⋄ MAJ_3 (M_eq)` 上因 `D_KL(w_t ‖ w_0)` 吸干熵预算而失效。
- **第二档主攻面：** 构造非凸、元数 `r ≥ 3` 超图 / `OGP1` 和乐障碍势能并配合动态侧块重随机化，在严格遵守六道排雷墙的前提下攻克**杀手测试 2（`XOR_2 ⋄ MAJ_3` `M_eq`）**，向超越 `N^3` 与 `P ⊄ NC^1` 实质推进。

### 第二档突破点 B — `TC0-1` `s₁ = O(n)` 与 `s₁ = n^{1+δ}`：突破 Wall 1B 底层宽度张量墙
- **第一档底座：** `PNP1`（`WilliamsBridge.williams_algo_to_lb_contradiction`）、`TC0-1`（`Quantile-Tensor-MITM`）与 `PNP4`（`WhiteBoxTC0FastCAPP.lean`）。
- **精确瓶颈（Wall 1B）：** `TC0-1` 定理 1 已彻底消除了权重幅值 `W`（含指数权 `W = 2^{n/2}` 与对抗超递增权重）与二层以上深度 `d ≥ 2` 的依赖，把 Williams `FastCAPP` 的剩余障碍精确压缩为底层宽度前缀和张量规模 `(2 s_1 / ε)^{s_1}`，该规模在 `s_1 = Θ(n / log(n / ε))` 处越过 `2^n`。
- **第二档主攻面：** 以低秩/稀疏切分/草图或迭代随机限制分解替代稠密 `s_1` 维前缀和张量，将确定性白盒 `TC^0` `FastCAPP` 从 `s_1 = O(n / log n)` 推过 **`s_1 = O(n)`** 并逼近 `s_1 = n^{1+δ}`（严守不混淆 `NEXP ⊄ TC^0` 与 `NP ⊄ P/poly`）。

### 第二档突破点 C — 真机 GPU `EX1-LLM` 试界场与盲态人工冷读（`EX1-PUB`）
- **第一档底座：** 冻结版 `EX1-LLM` 试验台（`AF1` 阶段 1 + `TC1` 残差贯通探针 + `tools/daoli.py audit-trajectory`，状态 `ready_for_gpu_run`）与 `EX1-PUB` 三卷外部审稿冷读包（状态 `awaiting_human_run`，`HC-TRAIN-63`）。
- **第二档主攻面：** 待 GPU 算力授权后原样执行 SHA-256 冻结的 `EX1-LLM` 协议（本地开放权重 `OLMo-2-1124-7B`、`Qwen2.5-7B`、`Llama-3.1-8B`），并在规则 7 放行后通过 `coldread_logger.py` 先记录专家盲答再开评分键，按规则 2 原样保留每一条实证败绩。

---

## 六、本地复现与校验命令（第一阶段静态扫描对第二阶段完整校验）

```text
# 第一阶段静态扫描（EXACT_LEAN=0 —— 零 lean/lake 调用）：
PYTHONDONTWRITEBYTECODE=1 python3 -B -O \
  experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/check_tier1_unified_spine.py \
  --scan-only --with-tampers

# 第二阶段完整单线程编译、环境审计、HeadlineContracts 与 23/23 篡改控制（Slot 8 已通过）：
LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O \
  experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/check_tier1_unified_spine.py \
  --with-tampers

# 不改写收据 JSON 的复核模式：
LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O \
  experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/check_tier1_unified_spine.py \
  --check-only
```
