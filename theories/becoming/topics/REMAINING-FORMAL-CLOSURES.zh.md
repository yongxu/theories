# 其余局部形式化开放项闭合专题（`08-METHOD.md` Items 2, 8, 9, 10, 11）（`I2891011`）

[形式内核](../KERNEL.zh.md) · [08-METHOD](../chapters/08-METHOD.md#open-items-ranked) · [检验总账](../../../TESTS.md) · [English](REMAINING-FORMAL-CLOSURES.md) · **中文**

*看板条目 `I2891011` · 2026 年 12 月 7 日（`Seeing the Way / 见道`：`理 ⊢ · 验 ⊭ · 独 ⊭`）。*
*校验状态：**Lean `v4.30.0-rc2` 纯 `Init` 零公理内核已验证通过**（[`remaining-formal-closures-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/remaining-formal-closures-verification.json)：共 `6` 个模块、`176` 条自作者定理、`502` 条自作者声明（`176` 条定理 + `326` 个定义/类型）、`777` 个环境常量、**`authored_axioms: []`**、全模块 **`compiler_helpers_with_axioms: {}`**、零 Mathlib 依赖、`14/14` 项现场篡改测试在 `-B -O -W error` 下全部通过，回执 SHA-256 为 `8ae5a768d7577be8f3065b0e6aa1ff8b2e60e1aad7510e5e0f54f90b5c06b346`）。*

> **工作树隔离与延后登记说明：** 为严守零冲突纪律——不触碰并行 Wave F2 核心 `U4B`（`Becoming.*`）、`FM4`（`records/`、`regions.json`、`tests.json`）及任何全局热点文件（`lakefile.toml`、`periphery-manifest.json`、`lean-architecture.json`、`_process/FOUNDATION-FREEZE-v1.json`、`08-METHOD.md`），本任务在独立分支 `antigravity/i2891011-remaining-formal-closures-20261207` 交付独立包代码、检查器、篡改测试、本地核验回执与本双语专题说明；三处全局登记与 `08-METHOD.md` 状态同步留待 Wave F2 落地后由 `HC1`/`CC3` 统一合入。

---

## 一、范围与认识论边界结构

[`08-METHOD.md`](../chapters/08-METHOD.md#open-items-ranked) 所列五项其余局部形式开放项（第 `2`、`8`、`9`、`10`、`11` 项），其依赖的共享内核接口（`Becoming.Kernel.Modal`、`Becoming.Relevance`、`Becoming.Direction`、`Becoming.RelationalIdentity`、`Becoming.Transmission`、`Becoming.Optimum`、`Becoming.DrawnBeyond`、`Becoming.Lifting`、`Becoming.Ranking`、`Becoming.FinitePrefixFirewall`、`Becoming.EvaluativeIndependence`）均已冻结。独立包 [`RemainingFormalClosures`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures.lean) 在严格 `L1`、纯 `Init`（`mathlib: false`）、零公理（`[]`）扩展域中完整闭合五项：

1. **已证正面刻画（`Proved`）：** 每一子项均以机器校验的当且仅当定理或构造性定理给出精确刻画，所有结构前提显式写在类型签名中。
2. **反例壁垒（`Counterexample Wall`）：** 每一条件边界均配有具名有限反例模型，严格证明放松前提即失效。
3. **双不推火墙（`验 ⊭` / `独 ⊭`）：** 每一项均同时证出有限前缀永不认证永恒延续/无分裂合并/无旁路/一致提升（`验 ⊭`），且纯动力学或结构律永不推出规范取向或风险偏好规则（`独 ⊭`）。
4. **规则 2 经验谦逊（`Open`）：** 现实生物、多主体系统或持续学习过程是否满足各条形式前提（如 `FurtherGen`、`NoSplitAt`/`NoMergeAt`、代谢耦合、上界 `hi` 或 `Unrestricted`），均超出形式证明范围，保持开放待前瞻性实证检验。

---

## 二、六模块形式化总览（`RemainingFormalClosures`）

| 开放项 / 模块 | 正面精确刻画（`Proved`） | 尖锐反例壁垒（`Wall`） | 双重不可推边界（`验 ⊭` / `独 ⊭`） |
|---|---|---|---|
| **Item 2：** [`Item2GenerativeLiving.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item2GenerativeLiving.lean)（`30` 定理，`61` 定义/类型） | `gen_livingSignificance_iff_restricted_sig`、`paths_one_object_iff_all_living`、`gen_extension_of_widens_with_gen`、`gen_narrowed_not_chosen`、`gen_grounded_widening_selected`、`lexGenMore_iff_widens_of_all_gen` | `SterileBystander.gen_living_breaks_unrestricted_converse`、`SterileBystander.widens_not_gen_extension_wall`、`SterileBystander.other_more_separates_from_widens_wall` | `item2_finite_prefix_cannot_certify_further_gen`（`验 ⊭`）、`item2_gen_living_param_indep_wall`（`独 ⊭`） |
| **Item 8：** [`Item8SplitMergeIdentity.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item8SplitMergeIdentity.lean)（`37` 定理，`92` 定义/类型） | `world_org_continuations_coset`、`world_org_fixed_iff_orbit`、`structural_drift_admits_no_reidentify`、`OrgTieBreak.org_relation_fixes_equal_standing`、`unique_forward_trajectory_iff_no_split`、`unique_backward_ancestry_iff_no_merge`、`split_daughters_inherit_closed_invariant`、`merge_target_inherits_closed_invariant` | `OrgTieBreak.org_twins_continue_as_other`、`merge_fiber_split_erases_ancestry`、`SplitWitness.split_witness_holds`、`MergeWitness.merge_witness_holds` | `item8_finite_prefix_cannot_certify_no_split_merge`（`验 ⊭`）、`item8_identity_cannot_entail_normative`（`独 ⊭`） |
| **Item 9：** [`Item9DescendantCoupling.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item9DescendantCoupling.lean)（`30` 定理，`49` 定义/类型） | `descendant_depends_on_giver_drawn_of_coupling`、`dependsOnDrawn_of_closed_carrying_pathway`、`inherits_of_closed_carrying`、`world_transmitting_of_closed_carrying`、`descendant_requires_giver_drawn_iff`、`multi_gen_coupling_preserves_dependence` | `DecouplingWalls.metabolic_bypass_decouples_wall`、`DecouplingWalls.exogenous_niche_breaks_dependsOnDrawn_wall`、`DecouplingWalls.uncoupled_transfer_wall`、`DecouplingWalls.forms_anew_from_drawing_without_giver_dependence_wall` | `item9_finite_prefix_cannot_certify_no_bypass`（`验 ⊭`）、`item9_coupling_cannot_entail_normative`（`独 ⊭`） |
| **Item 10：** [`Item10MultiStepBeyondOptima.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item10MultiStepBeyondOptima.lean)（`45` 定理，`70` 定义/类型） | `multistep_balance_identity`、`multistep_end_le_noDraw`、`multistep_valued_le_bound`、`constrained_peak_le_ceiling_bound`、`ceilingHold_valid_and_attains`、`outside_mbr_preserves_need_iff`、`open_whole_multistep_balance`、`external_replenishment_shields_beyond_iff` | `multistep_zero_draw_attains_and_beats_one_step`、`v_eq_one_indifferent_wall`、`unreachable_peak_gap_wall`、`non_mbr_long_horizon_strict_dominance`、`suboptimal_overdraw_still_breaks`、`external_cutoff_collapse_wall` | `item10_finite_prefix_cannot_certify_self_sustaining`（`验 ⊭`）、`item10_optima_cannot_entail_normative`（`独 ⊭`） |
| **Item 11：** [`Item11ConditionedLifting.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item11ConditionedLifting.lean)（`27` 定理，`50` 定义/类型） | `all_lifts_agree_on_singletons`、`unanimous_implies_hoare_and_smyth`、`cross_standpoint_unanimous_iff_liftExtension`、`unrestricted_widening_lift_iff`、`unrestricted_lifted_reason_all_standpoints`、`unrestricted_lift_coherent_excludes_narrowed` | `mixed_high_three_way_separation`、`MixedRiskUnderUnrestricted.mixed_risk_incomparable_under_unrestricted`、`dead_response_vacuity_wall` | `item11_finite_prefix_cannot_certify_unanimous_lift`（`验 ⊭`）、`item11_lifting_choice_cannot_entail_risk_rule`（`独 ⊭`） |
| **根聚合模块：** [`RemainingFormalClosures.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures.lean)（`7` 定理，`4` 定义/类型） | `remaining_formal_closures_master_synthesis` | 以 `RemainingFormalClosuresMasterWitness` 聚合五项全部构造与反例见证 | `remaining_formal_closures_dual_boundaries`（`验 ⊭` + `独 ⊭`） |

---

## 三、五项开放问题的逐项刻画与反例边界

### Item 2 — “进一步生成”分量纳入 `living` 读法及其他“更多”读法

- **已证刻画（`Proved`）：** 将生成性准入谓词 `FurtherGen` 叠加到关系型 `Living` 上定义 `GenLiving`；以当且仅当形式精确刻画受限显著性（`gen_livingSignificance_iff_restricted_sig`）、与 `Web.paths_one_object` 的相容充要条件（`paths_one_object_iff_all_living`）、带生成扩张选择（`gen_extension_of_widens_with_gen`、`gen_narrowed_not_chosen`、`gen_grounded_widening_selected`），以及按生成计数定义词典序“更多”的等价边界（`lexGenMore_iff_widens_of_all_gen`）。
- **反例壁垒（`Wall`）：** 通过 `SterileBystander` 构造显式分离无菌旁观者情形——（1）无生成性的条件带入旁观者会击穿无约束逆命题（`gen_living_breaks_unrestricted_converse`）；（2）未伴随新生成准入的纯集合扩张不构成 `GenLiving` 扩张（`widens_not_gen_extension_wall`）；（3）当旧无菌形式退场时，基于计数的 `GenerativeCountMore` 与纯集合扩张严格分离（`other_more_separates_from_widens_wall`）。

### Item 8 — 分裂与合并下的组织关系守恒与轨道唯一性

- **已证刻画（`Proved`）：**
  - *世界与组织关系：* `world_org_continuations_coset` 证明世界对称作用下的组织延续构成陪集 `g * h`；`world_org_fixed_iff_orbit` 以轨道稳定化刻画身份固定；`OrgTieBreak.org_relation_fixes_equal_standing` 证明组织关系可在等位对称分支之间定标。
  - *前向与回溯唯一性：* `unique_forward_trajectory_iff_no_split` 证明前向轨迹在 `0..n` 上唯一当且仅当每个可达点均满足 `NoSplitAt`；`unique_backward_ancestry_iff_no_merge` 证明回溯祖系唯一当且仅当回溯锥内处处满足 `NoMergeAt`。
  - *闭合不变量承袭：* `split_daughters_inherit_closed_invariant` 与 `merge_target_inherits_closed_invariant` 证明沿步闭合的状态不变量在分裂后代与合并目标中均被保持。
- **反例壁垒（`Wall`）：** `structural_drift_admits_no_reidentify`（结构漂移下不存在再认）、`OrgTieBreak.org_twins_continue_as_other`（等位对称交换）、`SplitWitness.split_witness_holds`（分裂必然产生双轨分叉）、`MergeWitness.merge_witness_holds` 与 `merge_fiber_split_erases_ancestry`（合并后读出在 `FiberSplit` 下彻底抹除合并前祖先区分）。

### Item 9 — 后代携带、代谢耦合与脱离耦合的反例壁垒

- **已证刻画（`Proved`）：** `descendant_depends_on_giver_drawn_of_coupling` 与 `descendant_requires_giver_drawn_iff` 给出后代现实延续必然依赖给与者所汲取条件的精确充要条件；`dependsOnDrawn_of_closed_carrying_pathway`、`inherits_of_closed_carrying`、`world_transmitting_of_closed_carrying` 与 `multi_gen_coupling_preserves_dependence` 将该依赖从单步耦合提升到闭合携带路径与多代传递链。
- **反例壁垒（`Wall`）：** `DecouplingWalls` 给出四组彼此独立的结构性脱离反例：（1）内部代谢旁路切断依赖（`metabolic_bypass_decouples_wall`）；（2）外源生态位补给打断 `DependsOnDrawn`（`exogenous_niche_breaks_dependsOnDrawn_wall`）；（3）仅有载体迁移而无代谢耦合（`uncoupled_transfer_wall`）；（4）脱离名义给与者、直接由自身汲取开启的 `forms_anew` 延续（`forms_anew_from_drawing_without_giver_dependence_wall`）。

### Item 10 — 跨步余量估值、受限峰值、非互为最佳响应与整体外补给

- **已证刻画（`Proved`）：**
  1. *跨步余量估值：* `multistep_balance_identity`、`multistep_end_le_noDraw` 与 `multistep_valued_le_bound` 用零汲取包络 `noDrawLevel s₀ R (n + 1)` 把 `Becoming.Optimum` 的单步回补上界推广到任意多步。
  2. *峰值不可达时的受限最优：* 当可行上界 `hi < y*` 时，`constrained_peak_le_ceiling_bound` 与 `ceilingHold_valid_and_attains` 证明并达到边界最优点 `s₀ + R s₀ + n * R hi`。
  3. *互为最佳响应之外的汲取：* `outside_mbr_preserves_need_iff` 证明平稳联合汲取 `d` 永恒维持正依赖需求 `m` 当且仅当 `d ≤ r`，与是否处于 `MutualBest` 无关。
  4. *整体之外补给：* `open_whole_multistep_balance` 给出开放整体跨步守恒律 `ds n + B n + totalLoss n = ds₀ + B₀ + totalExt n`，并据此证出精确护盾充要边界 `external_replenishment_shields_beyond_iff`。
- **反例壁垒（`Wall`）：** `multistep_zero_draw_attains_and_beats_one_step`（`v = 3` 时零汲取跨步复利以 `12 > 7` 严格击败单步回补策略）、`v_eq_one_indifferent_wall`、`unreachable_peak_gap_wall`（受限峰值 `8 < 22` 不可达缺口）、`non_mbr_long_horizon_strict_dominance`（轮替克制在超过有限视界后对双玩家严格胜出 `MutualBest`，同时因单步偏离获益 `0 < 1` 而不构成互为最佳响应）、`suboptimal_overdraw_still_breaks` 与 `external_cutoff_collapse_wall`（外源断供后 `T + 1` 步即跌破需求）。

### Item 11 — 延续条件（`Unrestricted`）下的结果提升规则与混合高风险分离

- **已证刻画（`Proved`）：**
  - *单点一致与跨立场共识：* `all_lifts_agree_on_singletons`、`unanimous_implies_hoare_and_smyth` 与 `cross_standpoint_unanimous_iff_liftExtension` 精确刻画乐观 `HoareLift`、保守 `SmythLift` 与跨立场一致 `UnanimousLift` 的包含与扩张关系。
  - *`Unrestricted` 条件下的提升结构：* `unrestricted_widening_lift_iff` 与 `unrestricted_lifted_reason_all_standpoints` 证明满足 `Unrestricted` 条件的真实扩域可在所有立场间给出相容提升理由，且 `unrestricted_lift_coherent_excludes_narrowed` 排除了狭窄化备选项。
- **反例壁垒（`Wall`）：** `mixed_high_three_way_separation` 显式构造出使 `HoareLift` 接受、`UnanimousLift` 不可比、`SmythLift` 拒绝的三路分离见证；`MixedRiskUnderUnrestricted.mixed_risk_incomparable_under_unrestricted` 证明即便处于 `Unrestricted` 扩域框架内，混合高低结果的赌博行动对安全行动仍严格不可比；`dead_response_vacuity_wall` 标出空响应集导致的空洞合法化陷阱。

---

## 四、可复现核验与开放边界（`Rule 2`）

- **轻量独立核验命令（`BO10` 快车道）：**
  ```bash
  PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 BECOMING_LEAN_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1 \
    python3 -B -O -W error experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/check_remaining_formal_closures.py --check-only --with-tampers
  ```
- **全套篡改防线（`14/14` 通过）：** [`test_remaining_formal_closures_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/test_remaining_formal_closures_tampers.py) 覆盖定理改名缺失、公理或外部符号注入、`sorry` / `admit`、`simp` / `omega`、`Mathlib` 或越权导入、越界文件读取、热点路径改动、回执哈希篡改、`Rule 2` 宣传词汇拦截及 `-B -O` 优化标志核验。
- **延后集成与开放边界（`Rule 2`）：** `lakefile.toml`、`periphery-manifest.json`、`lean-architecture.json` 三方登记及 [`08-METHOD.md`](../chapters/08-METHOD.md#open-items-ranked) 开放项更新的合入条目已预备在 [`_process/board/rows/I2891011.md`](../../../_process/board/closed/I2891011.md)，留待 Wave F2 后由 `HC1`/`CC3` 统一合入。任意真实生物谱系、多主体交互或持续学习模型是否满足上述形式前提，仍保持开放（`Rule 2`）。
