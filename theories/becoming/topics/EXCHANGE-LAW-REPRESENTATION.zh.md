# 交换律表征与模型向文法提升边界（`Row EXR1`）

> **二维坐标定位：** 核心形式化定理属于 **`理 ⊢`**（[`ExchangeLawRepresentation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation.lean)）；有限构造计算验证属于 **`用 ▷`**（[`exchange-law-representation-lab`](../../../experiments/exchange-law-representation-lab/README.md)）；显式不可推壁刻画 **`验 ⊭`**（`finite_prefix_cannot_certify_local_exchange`）与 **`独 ⊭`**（`exchange_representation_cannot_entail_normative`），将规范取向 **`向〔生〕`** 明留在 [`THEWAY.md`](../../../THEWAY.md) 而不偷渡成定理；关系化底结构通过 `RelationalUnfolding` 与 `Becoming.Grammar` 对接 **`公 ⇄`**。
>
> **状态：** Lean 4（`v4.30.0-rc2`，仅依赖 `Init`，`mathlib: false`），`0` 公理（全包 `193` 个自著声明与 `63` 个自著定理均为 `[]`；环境共 `279` 个常量），`0` `sorry`，`0` 警告；纯 Python `-B -O` 边界实验 `6/6` 测试全通过。
>
> **English:** [`EXCHANGE-LAW-REPRESENTATION.md`](./EXCHANGE-LAW-REPRESENTATION.md) · **任务看板：** [`EXR1`（见总看板）](../../../_process/BECOMING-WORKBOARD.md)

---

## 1. 所解决的核心开放问题（[`08-METHOD.md`](../chapters/08-METHOD.md#open-items-ranked) 第一项与 U4B/U4C 提升边界）

在 `Becoming.World` / `ExchangeLaw` 基础层与 U4B/U4C `117` 条声明审计（[`one-root-to-its-edge.md`](../results/records/one-root-to-its-edge.md)）之后，遗留两个相互咬合的数学基础问题：

1. **表征问题：** *是否一切“生成（becoming）”都容许具有有限历时进程（finite courses）的局部交换律（local `ExchangeLaw`）？*
2. **模型向文法提升边界：** *U4B/U4C 中“仅用 `«际»` 边推得的 `35` 条声明”与“必须保留数量账本的 `50` 条声明（`32` balance + `18` amounts）”之间的鸿沟，究竟只是工程尚未做深，还是永久性的表征边界？*

**零公理机器校验结论：** 普适有限进程 `ExchangeLaw` 表征**不成立（否）**；双层提升边界为**永久边界（非工程遗留）**。

---

## 2. 已验证制品清单

- **Lean 主入口：** [`ExchangeLawRepresentation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation.lean)
- **加固核验脚本与防篡改测试：** [`check_exchange_law_representation.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/check_exchange_law_representation.py) · [`test_exchange_law_representation_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/test_exchange_law_representation_tampers.py)
- **密封验证回执 SHA-256：** `c7c5a1f26a9a583d5cd493045cd3807df2825cf2f8a845e3880178d13a3ea533`（`authored_theorems: 63`，`authored_declarations: 193`，`total_env_constants: 279`，`authored_axioms: []`）

| 模块 | 形式化内容 | 核心已证符号 |
|---|---|---|
| [`LocalExchangeCharacterization.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation/LocalExchangeCharacterization.lean) | 守恒 `World ↔ ExchangeLaw` 精确刻画、非守恒世界的 `withRest` 吸收、有限单步闭/耗散充要条件（`=` 与 `≤`）、`Kernel.Modal.Closed` 局部性充要条件、及“历程不能唯一决定规律”欠定性 | `balanced_world_exact_exchangeLaw_representation`、`any_world_admits_open_exchangeLaw_with_rest`、`closed_step_exchange_iff_total_conserved`、`dissipative_step_exchange_iff_total_le`、`closed_and_dissipative_step_fail_on_net_gain`、`exchangeLaw_local_through_obs_iff_fiber_closed`、`fiber_split_refutes_exchangeLaw_through`、`course_history_cannot_fix_exchangeLaw` |
| [`RepresentationObstructionWalls.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation/RepresentationObstructionWalls.lean) | 针对 `ExchangeLaw` 六项结构性承诺的六个构造性 `0`-公理反例障壁 | (1) `unbounded_simultaneous_takers_no_finite_present`、(2) `no_fixed_causal_order_realizes_switch`、(3) `future_boundary_constraint_refutes_nonanticipating`、(4) `no_strict_order_embedding_dyadic_to_nat`、(5) `contextual_exchange_no_global_factorization`、(6) `diagonal_unfolding_escapes_fixed_enumeration` |
| [`GeneralizedUnfoldingSpine.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation/GeneralizedUnfoldingSpine.lean) | 位于 `ExchangeLaw` 与 `World` 之下的通用关系展开母结构 `RelationalUnfolding`，向上提升模态精确摘要、`Gfp` 存活不变量与右可消 `dyadicOrderedScale` 耗散不变量，并嵌入 `ExchangeLaw` 与全部六个障壁见证 | `RelationalUnfolding`、`unfolding_exact_summary_iff_fiber_closed`、`unfolding_fiber_split_refutes_cert`、`unfolding_gfp_viability_iff_closed_invariant`、`dyadicOrderedScale`、`dyadicOrderedScale_rightCancellative`、`orderedScale_unfolding_sublevel_invariant`、`dyadicHalving_sublevel_closed`、`exchangeLaw_embeds_into_relationalUnfolding`、`obstruction_witnesses_inhabit_relationalUnfolding` |
| [`GrammarLiftingBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation/GrammarLiftingBoundary.lean) | 借助 `ScaleTwin` 与 `SupportTwin` 证明 U4B/U4C 双层提升边界的永久性，并给出 `验 ⊭` 与 `独 ⊭` 双边界 | `SkeletonEq`、`scale_twins_identical_relational_skeleton`、`no_pure_relational_cert_decides_arithmetic_world_laws`、`WorldLawDecomposition`、`canonicalWorldLawDecomposition`、`relational_skeleton_alone_insufficient`、`scale_ledger_alone_insufficient`、`finite_prefix_cannot_certify_local_exchange`、`finite_prefix_cannot_certify_causal_order`、`exchange_representation_cannot_entail_normative`、`relational_unfolding_cannot_entail_unrestricted` |
| [`ExchangeLawRepresentation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation.lean) | 总汇见证结构与双不可推联立定理 | `ExchangeLawRepresentationMasterWitness`、`exchangeLawRepresentationMasterWitness_holds`、`exchange_law_representation_dual_boundaries` |

---

## 3. 结构总结

1. **`ExchangeLaw` 切片的精确边界：** 一个 `World` 满足可由“非预知、余部静默的局部 `ExchangeLaw`”精确表征的充要前提即 `World.Balanced`（`balanced_world_exact_exchangeLaw_representation`）；若系统敞开不守恒，则需将余部 `none` 纳入后才能表征（`any_world_admits_open_exchangeLaw_with_rest`）。有限单步迁移可被闭交换实现当且仅当总和守恒，可被耗散交换实现当且仅当总和不增。
2. **局部有限交换律普适失败的六道独立障壁：** 无限同时参与者（Wall 1）、不定因果序量子开关（Wall 2）、逆向未来边值约束对非预知性的分裂（Wall 3）、无最小量子的稠密二进尺度 `DyadicPos` 递降（Wall 4）、Specker 三角上下文无全局截面（Wall 5）与固定载体的对角逃逸（Wall 6）各自独立证伪普适可表征性。
3. **为何 `RelationalUnfolding` 真正落在更底层：** 剥离 `Nat` 时间、`Nat` 量级、有限 `present` 与定序假设后得到的 `(Carrier, edge, Summary, obs)` 不仅保留 `ExactSummary`、`Gfp` 不变量与抽象尺度持久化（现已实例化至稠密 `dyadicOrderedScale`），且同时容纳正常 `ExchangeLaw` 与全部六个反例。
4. **为何 U4B/U4C 的 `35` 对 `50` 边界永久存在：** 仅凭纯关系骨架 `SkeletonEq` 无法分辨 `Flow.Balances` 与储备阈值真伪（`ScaleTwin`，`no_pure_relational_cert_decides_arithmetic_world_laws`）；反过来，仅凭数量账本 `(level, take, give)` 也无法还原关系支承 `Web.Dependent`（`SupportTwin`，`scale_ledger_alone_insufficient`）。

---

## 4. 实验验证与非宣称边界（`用 ▷`、原则 2、`验 ⊭`、`独 ⊭`）

- **计算边界实验：** [`run_lab.py`](../../../experiments/exchange-law-representation-lab/run_lab.py) 与 [`test_exchange_law_representation_lab.py`](../../../experiments/exchange-law-representation-lab/test_exchange_law_representation_lab.py) 确定性检验世界往返、余部吸收、`(0..3)^3` 共 `4,096` 对单步转移、全部六道障壁、孪生反例分裂及 `T = 1..32` 延迟跳变前缀（`RESULTS.json` SHA-256：`88f479ed7b7cdeae2b8384fb306f4a134923d0f2a06c2b449d9168da1ea3b722`，`-B -O -W error` 下 `6/6` 测试通过）。
- **原则 2 与 `验 ⊭`：** Lean 证明与有限模型检验只保证形式前提与构造反例自身无误，**绝不**证明任何现实物理、生物或 AI 系统满足 `ExchangeLaw.Nonanticipating`、`Flow.Balances`、`dyadicOrderedScale` 或 `RelationalUnfolding`；有限历史永远不能签发永恒局部性或安全证书（`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）。
- **原则 `独 ⊭`（`向〔生〕`）：** 无论是 `ExchangeLaw` 守恒表征还是 `RelationalUnfolding` 动力学，均推不出 `countsExternal = true`（`exchange_representation_cannot_entail_normative`、`relational_unfolding_cannot_entail_unrestricted`）。规范取向作为公开立场留在 [`THEWAY.md`](../../../THEWAY.md)（`DYNAMICS_GUARDED_ORIENTATION_OPEN = True`），绝不伪装为动力学定理。
