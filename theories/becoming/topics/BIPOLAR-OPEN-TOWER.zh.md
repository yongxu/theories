# 双极开放塔统一结构（`BipolarOpenTower`，看板行 `BOT1`）

[首页](../../../README.zh.md) · [English](BIPOLAR-OPEN-TOWER.md) · [立向原文 THEWAY](../../../THEWAY.md) · [形式内核](../KERNEL.zh.md) · [对齐底座](../ALIGNMENT-FOUNDATION.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [三层双极 × 多元谐和总纲](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.zh.md) · [试界场实验](../../../experiments/bipolar-open-tower-trial/README.md)

*2026 年 12 月 7–8 日（`Rows BOT1`, `PHN1`, `PHN2`）。依据 Ren 于 2026 年 12 月 7 日统一数学结构原话归档（[`BOT1-指令`](../../../sources/15-codex-theory-conversations/2026-12-07-bipolar-open-tower-swarm-directive.md)）、12 月 8 日关于`元 · 灵 · 神 · 愿`多元谐和校准的原话归档（[`PHN1-指令`](../../../sources/15-codex-theory-conversations/2026-12-08-phn1-plural-harmonic-yuan-ling-shen.md)），以及 12 月 8 日关于五重方向错位全面校正的原话归档（[`PHN2-指令`](../../../sources/15-codex-theory-conversations/2026-12-08-phn2-plural-foundations-five-inversions.md)）。下文每条判断严格标明其认识论位置（`理 ⊢` `0`-公理 Lean 机器已证、`验 ⊭` 模型–世界边界、`用 ▷` 确定性试界场实测、`独 ⊭` 律义边界、`向〔生〕` 无强迫立向、`公 ⇄` 公共桥面）。[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改。*

---

## 1. 为何 `BipolarOpenTower` 收束整条结构脊线（`公 ⇄`）

此前仓库中并存着三条看似彼此分离的脉络：
1. **2026 年 5 月可逆代数脊线（`V4 / R0–R8`）：** `(Z/2)^n` 倍增层级与 Klein 四群 `V4` 对称（`{id, cuo, zong, cuoZong}` / `Bool × Bool` 按位异或；历史归档见 [`I_八卦全集.md`](../../../sources/07-shengsheng-buxi/ssbx-repo/义理/I_八卦全集.md)），其变换无损、双射、可逆。
2. **11–12 月耗散与增广形式内核（`Becoming.Kernel.*`）：** 开放存量–通量守恒（[`DissipativeOpen.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean)）、松弛度量模拟（[`Enriched.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean)）、商盲区与 `Modal.Gfp`（[`Modal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)）、对角开放展开（[`Diagonal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean)）、Oplax 历史跨度（[`OplaxHistory.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OplaxHistory.lean)），以及竞争时钟死线（[`DeadlineCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DeadlineCore.lean)）。
3. **三层具身双极对（`物↔子 · 动↔生 · 位↔命`）× 多元谐和三元（`元 · 灵 · 神`）与多元外悬之`愿`（`向〔生〕`）：** 详见 [因果轮回与多元谐和总纲](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.zh.md)。

`BipolarOpenTower` 用一个 **`0`-公理、纯 `Init` 的 Lean 4 形式包**将三者扣成一体——并在 `Row PHN1` 补全 `PluralHarmonicNexus.lean`、在 `Row PHN2` 补全 `PluralFoundations.lean`（全包 `7` 模块总计 `110` 条定理 / `113` 条定义 / `19` 个类型，共 `242` 项声明：原单塔 `68` 条定理 + `PluralNexus` `30` 条定理 / `31` 条定义 / `5` 个类型 + `PluralFoundations` `12` 条定理 / `30` 条定义 / `4` 个类型，`#print axioms` 全为 `[]`，`-DwarningAsError=true`，验凭 SHA-256 `2a4215ef551f2e395ea240f644399d9283fecf5679b6881f65df2889347d813d`）：
- **五月 `V4 / R0–R8` 可逆群不再是独立支线：** 它被严格证明是**零耗散 + 满足 Beck–Chevalley（`chi` 双射）时的等价退化切片**（`LosslessGroupSlice`）；一旦出现 `1` 单位不可逆存量耗散或 Beck–Chevalley 失效，群逆立刻断裂。
- **精确结构席位（`«位核»`）自然推广为近似席位管（`VSimulation`）：** 把零偏移精确互模拟与吸收半径不变量（`gain r ≤ radius`）及超临界有限步逃逸（`supercritical_drift_escapes_seat_tube`）统一到同一 `OrderedScale` 接口。
- **四堵运行存续硬墙收束为一条母等价不等式（`unified_four_wall_headroom_iff`）：** 其余三堵墙各自达标时，只要任一单墙突破余量或 `CutAt` 死线，整体存续锥立刻击穿。
- **单塔具身处所 vs. 无方展开`神`内的多元谐和网：** `Core.lean` 刻画单个具身载体/塔（`物↔子 · 动↔生 · 位↔命` 与有界局内读写 `AgencyUnfoldingLayer`），向下投射、向上不强定；而在 `PluralHarmonicNexus.lean` 中，**构造上 `神`（`AmbientUnfolding`）不系于任何局处索引（指标重排不变属于构造定义），Lean 严格证明没有任何局处的有限阶段、任何单极顶点或合并展开所区分索引的商映射能穷尽它**；并跨多元不可约之`元`（`PluralLoci` / `PluralSigmaState`）经读取基质供需与外部残差之`灵`（`phnHarmonicDraw` 读 `S.replenish - S.extResidual`，胜过固定**基质盲策略** `activeNeed + extResidual`；仅随时间变化的外部残差使残差响应成为严格必需尚属 `unmapped_yet`）分离三态（`乱`、`同`、`和`），且在 `独 ⊭` 与 `验 ⊭` 之外保留多元异质之`愿`（`PluralStances`）。（*注*：将无方展开之`神`进一步哲学解读为“显现为无主之`和`”，属 `公 ⇄` 论证与 `unmapped_yet` 边界，非 `理 ⊢` 已证定理。）

---

## 2. 二维骨架中的精确落位

| 二维域 | `BOT1` 对应内容 | 锚点 |
|---|---|---|
| **`理 ⊢ · 本`（`0`-公理 `Init` 核）** | `BipolarOpenTower`（`7` 个模块共 `242` 项声明：`110` 定理 / `113` 定义 / `19` 类型，`#print axioms` = `[]`，验凭 SHA-256 `2a4215ef551f2e395ea240f644399d9283fecf5679b6881f65df2889347d813d`）：单塔模块（`68` 定理）含 `BipolarTower`、`group_slice_degeneration_iff`、`v4_klein_group_slice_witness`、`approxSeat_zero_recovers_exact_bisim`、`approxSeat_absorbing_preserves_gfp`、`unified_four_wall_headroom_iff`、`unified_four_wall_certifies_gfp` 及击穿反例；`PluralHarmonicNexus`（`30` 定理 / `31` 定义 / `5` 类型）含 `ambient_unfolding_reindexing_invariant`、`no_locus_quotient_exhausts_unfolding`、`ambient_unfolding_transcends_every_locus`、`no_monistic_apex_exhausts_unfolding`、`monistic_collapse_creates_fiber_split`、`monistic_collapse_breaks_plural_viability`、`phn_solipsistic_distinct_from_uniform`、`plural_responsive_coupling_beats_residual_blind`、`plural_harmony_three_way_separation`、`phn_heterogeneous_stances_compatible`、`plural_nexus_leaves_each_stance_open`、`harmonic_coexistence_refutes_one_way_drain` 与 `phn_finite_prefix_cannot_certify_open_viability`；`PluralFoundations`（`12` 定理 / `30` 定义 / `4` 类型）含 `phn2_difference_prior_to_quotient_equivalence`、`phn2_plurality_exceeds_homogeneous_multiplicity`、`phn2_plural_sight_without_common_coarsest_summary`、`phn2_blindness_and_shift_recur_at_every_stage`、`phn2_public_counterpart_precedes_self_sight` 与 `phn2_plural_foundations_dual_boundaries`。 | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/Core.lean)、[`GroupSliceDegeneration.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/GroupSliceDegeneration.lean)、[`ApproximateSeatInvariance.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/ApproximateSeatInvariance.lean)、[`FourWallUnifiedCone.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/FourWallUnifiedCone.lean)、[`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean)、`BipolarOpenTower/PluralFoundations.lean` |
| **`验 ⊭`（模型–世界边界）** | `T = 40` 有限步试验与模型内 `Modal.Gfp` 存续永不签发世界永恒安全证书（`never_certified_by_finite_logs: true`、`phn_finite_prefix_cannot_certify_open_viability`、`phn2_plural_foundations_dual_boundaries`）；任何现实系统是否满足塔或多元谐和前提，仍属可错经验辨认（Rule 2）。 | [`README.md`](../../../experiments/bipolar-open-tower-trial/README.md)、[`RESULTS.json`](../../../experiments/bipolar-open-tower-trial/RESULTS.json)、[`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean)、`BipolarOpenTower/PluralFoundations.lean` |
| **`用 ▷`（试界场实测）** | 预注册确定性实验 `BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1`（`T = 40`、`7` 组对照情境、`7/7` 预注册检验全过、`6/6` 单元测试 `-B -O -W error` 零警告通过）。 | [`run_trial.py`](../../../experiments/bipolar-open-tower-trial/run_trial.py)、[`RESULTS.json`](../../../experiments/bipolar-open-tower-trial/RESULTS.json) |
| **`独 ⊭`（律义不推边界）** | 单塔 `ExternalStance`（`tower_leaves_external_stance_open`）与多元网络 `PluralStances : I → ExternalStance`（`plural_nexus_leaves_each_stance_open`、`phn_heterogeneous_stances_compatible`、`phn2_plural_foundations_dual_boundaries`）均严格位于动力学之外，经 `Becoming.Kernel.Modal.ParamIndep.cannot_entail` 证成不可推导；条件共在否定单向抽干（`harmonic_coexistence_refutes_one_way_drain`）。 | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/Core.lean)、[`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean)、`BipolarOpenTower/PluralFoundations.lean` |
| **`向〔生〕 ∅_dyn`（开放立向）** | 多元无强迫之`愿`（`PluralStances` / `towardOpenness`）悬在动力学塔与多元展开网之外；[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改。 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄`（公共桥面）** | 单塔具身三层（`物↔子 · 动↔生 · 位↔命`）与有界能动界面、多元谐和枢纽（`元 · 灵 · 神`）、`V4` 退化嵌入、`VSimulation` 近似席位管，与四墙统一锥读法。 | 第 3–6 节 |

---

## 3. 单塔具身层（`Core.lean`）与多元谐和网（`PluralHarmonicNexus.lean`）

`BipolarOpenTower.Core` 刻画**单个具身存在/开放塔**的向下遗忘投影（`toInvariance`、`toDissipative`、`toCarrier`）——**并构造性证明下层永不唯一决定上层**；同时按 `Row PHN1` 方向校准：前三层对应单塔内部的具身双极（`物↔子 · 动↔生 · 位↔命`），`AgencyUnfoldingLayer` 仅是**该单塔内有界局部读数策略与开放对角展开 `Unfolds` 的接触界面，而非容纳《易》之 `神` 的“第四层顶端”**。全局非局域展开 **`神`**（`AmbientUnfolding`）与跨中心多元谐和（`元 · 灵`）由 §3.1 的 `PluralHarmonicNexus` 正式刻画：

| 单塔结构层 | 对应双极 / 界面 | Lean 类型 | 向下投影与构造性分离定理 |
|---|---|---|---|
| **第一层（底层载体）** | **`物 ↔ 子`**（具象载体 / 成员生成元） | `CarrierLayer` | 基础载体实例化（由 `DissipativeLayer` 经 `toCarrier` 投射）。 |
| **第二层（开放通量）** | **`动 ↔ 生`**（关系迁变 / 开放生成） | `DissipativeLayer` | 引入 `DiscreteDissipative` 存量–通量平衡。**`carrier_not_determines_dissipative`** 证明同一载体层可承载截然不同的耗散结构。 |
| **第三层（席位–境遇）** | **`位 ↔ 命`**（不变结构席位 / 非自选境遇） | `InvarianceLayer` | 引入商关系/等价境遇 `Rel`。**`dissipative_not_determines_invariance`** 证明相同耗散动力学可对应不同的商不变性。 |
| **单塔能动界面（非`神`之顶层）** | **有限局内策略 × 开放对角接缝** | `AgencyUnfoldingLayer` | 将单塔局部商策略 `policy : Q → U` 接入 `Becoming.Kernel.Diagonal.Unfolds` 开放对角线。**`invariance_not_determines_agency`** 证明定分不变性不决定能动接口；**`disembodied_agency_bypasses_mutual_renewal`** 刻画脱离互生更新的离身能动体；且不以任何单一塔顶独占全局展开 `神`。 |
| **单塔集成接口** | 单塔 `理 ⊢` 汇总 | `BipolarTower` | 通过 **`tower_leaves_external_stance_open`**（调用 `ParamIndep.cannot_entail`）严格与 `ExternalStance`（`towardOpenness \| againstOpenness`）隔离。 |

### 3.1 多元谐和枢纽（`PluralHarmonicNexus.lean`，命名空间 `BipolarOpenTower.PluralNexus`，行 `PHN1`）

为了将单塔具身处所置于真正的多元共在网络与无方展开之中，`BipolarOpenTower.PluralNexus`（`0` 公理 `Init`，`30` 定理 / `31` 定义 / `5` 类型，以 `canonicalPluralHarmonicNexus` 给出零公理构造性实例）证成四组核心定理与 `验 ⊭` 边界：

1. **无局处索引之`神`超越一切有限局阶（`AmbientUnfolding`）：** 构造上 `AmbientUnfolding` 的展开族 `family` 不带任何局处索引 `I`（故 `PluralLoci.reindex` / `AmbientUnfolding.reindex` 下的 `ambient_unfolding_reindexing_invariant` 属构造定义）。基于 `PluralLoci I`（每个指标中心各自携带完整的 `InvarianceLayer` = `物↔子 · 动↔生 · 位↔命`），Lean 证明没有任何局处的有限阶段（`ambient_unfolding_transcends_every_locus`）、任何单极顶点（`no_monistic_apex_exhausts_unfolding`）或任何合并所区分索引的商映射（`no_locus_quotient_exhausts_unfolding`）能穷尽该展开。（*注*：将无方展开之`神`进一步阐释为“无执宰地显现为多元之`和`”，属 `公 ⇄` 哲学论证 / `unmapped_yet`，不在本模块 `理 ⊢` 定理之内。）
2. **横向不可约多元之`元` vs. 一元压扁之`同`：** `monistic_collapse_creates_fiber_split`（在直和载体 `PluralSigmaState phnPluralOriginsLoci` 上擦除 `元` 指标使目标可读性丧失，调用 `InvarianceLayer.exactReadout_iff_rel_respects`）与 `monistic_collapse_breaks_plural_viability` 证明将不同不可约的 `元` 压平为同一商类必然制造 `FiberSplit` 盲区，并使统一策略在至少一个中心上失去可行性，而尊重多元的策略保持全体存续。
3. **有限`元`中读取基质供需与残差之`灵`与三态严分（`乱` vs. `同` vs. `和`）+ `验 ⊭`：** 在共享再生基底（`RegenerativeSubstrate` 含 `activeNeed`、`PluralSubstrateState`）上，证明非对称单向抽干 `phnSolipsisticProcess` 严格不同于固定齐一 `phnUniformProcess`（`phn_solipsistic_distinct_from_uniform`、`solipsistic_agency_drains_shared_substrate`），无外部残差校准的固定齐一之`同`同样抽干基底（`uniform_consensus_without_residual_drains`），而读取 `S.replenish - S.extResidual` 的 `phnHarmonicDraw` 在 `S.activeNeed + S.extResidual ≤ S.replenish` 下维持**模型内** `Modal.Gfp` 级 `OpenViable`（`plural_responsive_coupling_preserves_open_viability`）并严格胜过一切对 `activeNeed + extResidual` 盲目的固定**基质盲**策略（`plural_responsive_coupling_beats_residual_blind`；而仅随时间变化的残差本身使残差响应成为严格必需尚属 `unmapped_yet`），总成 **`plural_harmony_three_way_separation`**（`和实生物，同则不继`）；同时 `phn_finite_prefix_cannot_certify_open_viability` 经 `Becoming.FinitePrefixFirewall` 明确守住 `验 ⊭`。
4. **跨 `独 ⊭` 的异质多元之`愿`（`PluralStances : I → ExternalStance`）：** `phn_heterogeneous_stances_compatible` 显式构造相互分歧的立向 `σ false ≠ σ true` 与谐和枢纽并存，`plural_nexus_leaves_each_stance_open` 经 `ParamIndep.cannot_entail` 证明动力学与多元谐和结构均不蕴含任何中心的外在立向，而 `harmonic_coexistence_refutes_one_way_drain` 证明在条件谐和共在前提下单向抽干必被反驳。

### 3.2 多元基础与五重方向校正（`BipolarOpenTower/PluralFoundations.lean`，命名空间 `BipolarOpenTower.PluralFoundations`，行 `PHN2`）

在 `Row PHN1` 之上，`BipolarOpenTower.PluralFoundations`（纯 `Init`、`0` 公理 `[]`、`12` 条定理 [`6` 核心 + `6` 支撑] / `30` 条定义 / `4` 个类型 `Phn2DiffState` · `Phn2TriWorld` · `Phn2PublicWorld` · `Phn2PluralFoundationState`，使全包达到 `7` 模块 `110` 定理 / `242` 项声明，验凭 SHA-256 `2a4215ef551f2e395ea240f644399d9283fecf5679b6881f65df2889347d813d`）将五重方向校准点锚定并汇总如下：

1. **差异（`异`）先于局域等价商切（`同`）（`phn2_difference_prior_to_quotient_equivalence`、`phn2_coarsening_breaks_exact_readout`）：** 在异质状态空间 `Phn2DiffState` 上，保留细差异允许精确目标读出（`HasExactTargetReadout`），而合并商等价 `同` 经 `InvarianceLayer.exactReadout_iff_rel_respects` 摧毁精确读出，唯有回返细分（本见证诚实以同一 `phn2DiffFineInvariance` 见证，即三态上细化 `phn2DiffCoarseInvariance` 且分开 `liveA` 与 `collapsed` 的唯一关系）方可恢复精确读出。
2. **Bool 冲击族内的互补二元（`多元`）与常数灵敏度同质复数（`≥ 2`）（`phn2_plurality_exceeds_homogeneous_multiplicity`、`phn2_homogeneous_pair_fails_together`、`phn2_homogeneous_multiplicity_collapses_under_shock`）：** 在 `phnOriginDissipative` Bool 冲击模型族内，任意常数灵敏度的 `n ≥ 2` 同质拷贝阵都在某冲击下全溃，而异质互补 `PluralLoci Bool` 组合在全冲击族各保一席存续（严格限定于该模型族对比，不宣称普遍“不可约性”或“唯有”）。
3. **无共同最粗充分摘要的多元和见（`phn2_plural_sight_without_common_coarsest_summary`、`phn2_common_coarsening_is_constant`、`phn2_uniform_bool_quotient_splits`）：** 本节三态构造是 `deeper/WisdomResponseStructure.lean`（`no_coarsest_adequate_description`）的 `Init`-only 移植（与原作合并计为同一核心结果，非独立新证据），并新增 `phn2_uniform_bool_quotient_splits` 与共享**更细**互补交叉读数 `phn2CrossRead`（`Bool × Bool` 配 `phn2CrossResp`）的联合充分性：两位观察者 `obsA`、`obsB` 不存在共同的充分粗商（`同见`），而共享更细的 `phn2CrossRead`（`和见`）保持联合可行性。
4. **`蔽`与`迁`沿开放对角展开在每一阶段重现（`phn2_blindness_and_shift_recur_at_every_stage`）：** 在带无不动点 `shift` 的 `Becoming.Kernel.Diagonal.Unfolds` 条件下打包 `Diagonal.Unfolds.{gap_new, chases, incomplete, keeps, never_returns}`（归功于 `Becoming.Kernel.Diagonal`），记录任意有限阶段 $n$ 之后仍不断生成新的商盲区（`蔽`）与严格更细阶段（`迁`）。
5. **外部对照坐标补足孤立商盲区（`phn2_public_counterpart_precedes_self_sight`）：** 在玩具二比特世界 `Phn2PublicWorld` 上实例化 `Becoming.Kernel.Modal.widening_refines_separates`：孤立自观 `phn2ObsSelf` 必陷纤维分裂，而并置第二坐标 `phn2ObsPublic` 形成严格细化并恢复健全完备读出（时序先在性与多主体异质性属外部对照解读，未在 `Phn2PublicWorld` 中形式化）。
6. **双边界严格守门（`phn2_plural_foundations_dual_boundaries`、`phn2_prefix_agree_le`）：** 同时在 `PHN2` 构造上证毕有限前缀永不认证（`验 ⊭` via `Becoming.FinitePrefixFirewall`）与动力学永不强推规范立向（`独 ⊭` via `ParamIndep.cannot_entail`）。

---

## 4. 将五月 `V4 / R0–R8` 精准嵌入为零耗散 + Beck–Chevalley 群切片（`GroupSliceDegeneration.lean`）

为何 2026 年 5 月的 `R0–R8` / `Cell256`（Klein 四群 `V4 = {id, cuo, zong, cuoZong}`）呈现干净的双射群逆，而真实开放系统却会出现不可逆塌陷与跨层涌现？

`BipolarOpenTower.GroupSlice` 联结 `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` 与 `Becoming.OplaxHistory`（`Bij`、`SpanFunctor`、`IsBijective`、`chi`、`chi_bijective_iff_bc_all`），证明了精确的**充要等价定理 `group_slice_degeneration_iff`**：

- **正向闭合（`LosslessGroupSlice` 与 `v4_klein_group_slice_witness`）：** `SpanFunctor` 下的耗散组件能够闭合为可逆宏观历史双射群（`Bij` 对自反/传递/对称闭合），**当且仅当**微观转移双射、存量严格无耗散（`outRate = inRate` / `storage x' = storage x`）且跨度比较 `chi` 双射（Beck–Chevalley 成立）。`v4_klein_group_slice_witness` 在零公理下显式构造 `V4 := Bool × Bool` 按位异或见证实现 `LosslessGroupSlice`。
- **两条尖锐断裂界：**
  1. **`unit_dissipation_breaks_group_inverse`：** 只要每步出现 `1` 单位不可逆存量损耗，前向转移即丧失单射性（两个不同初态映射到同一后态），直接摧毁群逆（试界场中 `collapse_step = 10` 归零碰撞）。
  2. **`bc_failure_breaks_macro_group_slice`：** 即使微观无损，只要跨尺度合并映射 `chi` 丧失双射性（Beck–Chevalley 失效），宏观历史依然无法闭合为可逆群。

---

## 5. 基于 `Kernel.Enriched.VSimulation` 的近似席位不变性（`ApproximateSeatInvariance.lean`）

真实系统很少严格落在零误差精确商核 `«位核»` 上。`BipolarOpenTower.ApproxSeat` 激活 `Becoming.Kernel.Enriched.VSimulation`（`OrderedScale V`），定义 `ApproxSeatSim` 并证成三条核心定理：

1. **零偏移退回精确互模拟（`approxSeat_zero_recovers_exact_bisim`）：** 当 `near s q M.zero ↔ EqRel s q` 且 `gain M.zero = M.zero` 时，零偏移双向 `VSimulation` 严格还原与 `Becoming.Grammar.«位核»` 相容的精确步进互模拟。
2. **吸收半径管保模型内 `Modal.Gfp`（`approxSeat_absorbing_preserves_gfp`）：** 只要 `∀ r ≤ radius, gain r ≤ radius`，抽象模型 `R` 上的模型内 `Modal.Gfp` 存续核即可经 `VSimulation.absorbing_radius_transfer` 抬升到具体过程 `P`（试界场中 `radius = 4` 下 `T = 40` 步始终留在席位管内；非世界永恒认证，`验 ⊭`）。
3. **超临界漂移有限步逃逸（`supercritical_drift_escapes_seat_tube`）：** 显式 `Nat` 反例（如 `gain r := 2 * r + 1` 或 `r + 1`）证明超临界增益必在有限步内逃出任何有限半径管（试界场中 `r₀ = 1, radius = 4` 于 `escape_step = 2` 逃逸）。

---

## 6. 四墙统一锥（`FourWallUnifiedCone.lean`）与试界场实测（`用 ▷`）

`BipolarOpenTower.FourWall` 在 `Nat` 上通过 `FourWallEnvelope` 将四类结构性消耗收束在同一包络中：
1. **第一墙（粗商最坏回撤）：** `coarseDraw`（对应 `Kernel.Modal` 商盲区损耗）
2. **第二墙（细界面维护代价）：** `ifaceDraw`（划分与接口探测维持消耗）
3. **第三墙（节拍/转向延迟消耗）：** `lagSteps * lagRate`，并由 `lag_window_fits_cutAt` 精确对接 `Becoming.CutAt`（`DeadlineCore`）
4. **第四墙（多体联合净赤字）：** `pooledDeficit`，对接 `Becoming.Kernel.DissipativeOpen.Network.pooled_le`

母定理 **`unified_four_wall_headroom_iff`** 证明：
$$\text{floor} + \text{coarseDraw} + \text{ifaceDraw} + \text{lagSteps}\cdot\text{lagRate} + \text{pooledDeficit} \le \text{reserve}$$
**当且仅当**四墙共同扣除后的剩余储备仍保持 `≥ floor`；进一步由 **`unified_four_wall_certifies_gfp`** 证明只要每步转移保持该余量，对应子水平集即满足 `Modal.Closed` 并落入模型内 `Modal.Gfp` 不变集（需配合 `验 ⊭` 辨识真实前提）。

四组单墙精准击穿 Lean 见证（`breach_coarse_wall_only`、`breach_interface_wall_only`、`breach_lag_wall_only`、`breach_pooled_wall_only`）以及 [`BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1`](../../../experiments/bipolar-open-tower-trial/RESULTS.json) 全 `7` 组实验（`40` 步）一致表明：**哪怕其余三墙不仅各自达标而且联合不超余量，只要剩余那一堵单墙越过余量或 `CutAt` 死线，系统照样即时跌破 `floor`。**

完整实验数据与复现命令见 [`experiments/bipolar-open-tower-trial/README.md`](../../../experiments/bipolar-open-tower-trial/README.md) 与 [`TESTS.md`](../../../TESTS.md)。

> **跨包合龙（`NX5`，`理 ⊢` + `用 ▷`）：** [`StructuralRecurrence.FullPictureBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/FullPictureBridge.lean) 在 `0` 公理下正式将 `NX2` 双墙可行锥等价嵌入本包的 `FourWallEnvelope`（`bipolarCone_iff_fourWall_zeroLag_zeroPooled`：`lagSteps = 0 ∧ pooledDeficit = 0` 下的精确特例），并通过 `fourWall_cutAt_turnaround_controls_bipolarCone_recurrence` 把 `CutAt` 滞后界接入全载体复起；配套 [`tools/daoli.py`](../../../tools/daoli.py) `nexus check / audit-real / monitor / intervene` 实现四墙包的精确有理数离线审计与流式在线闭环护轨。
