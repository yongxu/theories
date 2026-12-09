# `SITOP1` 思想显微镜形式演算规格（`SITOP-CALCULUS-SPEC.zh.md`）

> **地位声明：** 本文档给出 [`tools/thought_microscope/calculus.py`](../../tools/thought_microscope/calculus.py) 的形式演算规格。文中所有**已证数学内核定理**均以 [`KERNEL.md`](../../theories/becoming/KERNEL.md) 及 `Becoming.Kernel.*`（零公理 `Init` 核心）中实际核验的 Lean 声明为锚；所有**可执行实现**均以纯 Python 3.11+ 标准库（零 `float`、零裸 `assert`、确定性规范 JSON + SHA-256）在 `tools/thought_microscope/` 落地；涉及真实语言与开放世界建模的经验部分严格遵守双不推边界（`验 ⊭` 与 `独 ⊭`）。

---

## 1. 核心定位与四柱锚定（`Becoming.Kernel.*`）

思想显微镜（`SITOP1`）将自然语言与思想操作形式化为**作用在有限相容情境系综（`SituationSpace`）上的可组合算子（`OperatorSpec`）**：

- **“只说了它说的，没说它没说的”**（框架保持与 `OPEN_LOCUS`）：未触及维度显式保持为 `OPEN_LOCUS`，永不静默补全或伪造“已定”。
- **前后互释与逆向消歧**（`backward_disambiguations`）：前序多义算子打开多个相容分枝（`BranchExpansion`），后序语境约束若剪枝掉某分枝全部后继世界，则通过逆向约束传播把消歧结果回溯挂钩到原分枝步。
- **表里盲区可作证**（`P1` `FiberSplit`）：仅当显式给出关系粗粒化投影 `CoarsenSpec` 及未读谓词 `unread_predicates`，且在同一商纤维像下出现真实反例对 `Agree w1 w2 ∧ P w1 ∧ ¬P w2` 时，才输出具体见证 `BlindnessWitness`；**绝不因裸名词（如“分数”“指标”“系统”）单独触发盲区警报**。

### 1.1 四柱（`P1`–`P4`）与算子五簇（`化 / 形 / 关 / 合 / 界`）映射

| 算子簇 | 对应数学支柱与 `Becoming.Kernel.*` 锚点 | 主要作用的通道与不变量 |
|---|---|---|
| **`形`（Form / Frame / Partition）** | `P1` 观与盲：[`Becoming.Kernel.Modal`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)（`FiberSplit`、`respecting_reads_alike`、`merged_reads_alike`、`quotRel_functional_iff`、`realized_quotient_exists_iff`、`agree_refutes_closed_cert`） | `boundary_cuts`、`info_loss`（`QuotientMerge` + `BlindnessWitness`）、多义分枝展开 |
| **`化`（Transform / Dissipation）** | `P2` 存与耗：[`Becoming.Kernel.DissipativeOpen`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean)（`OrderedScale`、`neutral_pair_invariant`、`DiscreteDissipative.storage_step_le`）与 [`Becoming.Kernel.FiniteCounting`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/FiniteCounting.lean)（`CutAt`、`NoReturnAt`、`reserve_margin_viable_iff`、`late_margin_breach`） | `dynamics_changes.resource_deltas`（精确有理数 `draw <= supply` 与 `storage - floor` 裕度检验） |
| **`关`（Relation / Coupling）** | `P1` + `P2` 依赖与伴随约束：[`Becoming.Kernel.Modal`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)（`Box`、`Closed`、`Closed.cannot_entail`） | `edge_deltas`、`preconditions`（含挂起义务 `Obligation`）、观察耦合 `views` |
| **`合`（Composition / Gluing）** | `P3` 合与阻：[`Becoming.Kernel.Enriched`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean)（`total_refutes_crossed_relations`、`monotone_scalar_collapse`、`BoundedRankChain.stabilizes_within_slack`） | `dynamics_changes.p3_gluing_status`（`NONE / GLUED / CONTRADICTION`）与跨语境冲突见证 `GluingWitness` |
| **`界`（Boundary / Horizon / Firewall）** | `P4` 展与开 + 双不推：[`Becoming.Kernel.Diagonal`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean)（`gap_unsaid`、`claims_incomplete`、`Unfolds`、`Unfolds.gaps_differ`）与 `ParamIndep.not_entails` / `ParamIndep.cannot_entail` | `open_residual`（`OPEN_LOCUS`、未映射词元 `unmapped_tokens`）、`Stratum` 防火墙隔离与逆向剪枝 |

---

## 2. 认识分层与不可跨越防火墙（Epistemic Strata & Firewalls）

演算定义四值认识分层 `Stratum = {S1, S2, S3, U}` 及四项硬常量：

- `CERTIFICATION_FIREWALL = "NEVER_CERTIFIED_BY_FINITE_LOGS"`（`验 ⊭`：有限观察前缀永不能签发永恒安全证书）
- `NORMATIVE_FIREWALL = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"`（`独 ⊭`：动力学定律永不推出规范“应当”）
- `ERR_FW2_BLOCK = "E_FW2_BLOCK"`
- `ERR_S1_IMMUTABLE = "E_S1_IMMUTABLE"`
- `OPEN_LOCUS = "OPEN_LOCUS"`

### 2.1 三条硬边界法则（机械强制，无旁路）

1. **`S3` / `U` 锚定与动力学隔离（`E_FW2_BLOCK`）：**
   - `S3`（规范立场）与 `U`（孤立读解注记）**禁止**携带任何 `lean_anchors`（`forbid_lean_anchors == True`）；若 `len(lean_anchors) > 0`，立即抛出 `Firewall2Error("E_FW2_BLOCK")`。
   - `S3` / `U` **禁止**声称或执行对 `S1`/`S2` 动力学状态（`entities`、`attrs`、`edges`、`resources`、`boundaries`）的推演或修改；`U` 更禁止一切状态迁移并与任何非 `U` 分层隔离（不可与 `S1`/`S2`/`S3` 混合组合）。
   - `S1` / `S2` **禁止**自动推导 `S3` 规范立场（`entails_strata` 含 `S3` 或 `derive_s3` 效果均触发 `E_FW2_BLOCK`）。
2. **`S1` 核心不可自动改写（`E_S1_IMMUTABLE`）：**
   - 任何非 `S1`（`S2` / `S3` / `U`）算子若企图修改 `S1` 核心结构（`mutates_s1=True`、`mutate_s1` / `promote_to_s1` 效果或将非 `S1` 世界升格为 `S1`），立即抛出 `S1ImmutableError("E_S1_IMMUTABLE")`。
3. **有限日志不认证（`NEVER_CERTIFIED_BY_FINITE_LOGS`）：**
   - 每个 `TraceResult` 与 `IsomorphismReport` 强制烙印 `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`；企图覆盖该字段会触发 `FiniteLogCertificationError`。

---

## 3. 核心不可变状态与算子代数

所有数据结构均为 `@dataclass(frozen=True, slots=True)`，数值严格限制为 `int | fractions.Fraction`（递归拒绝任意位置的 `float` 与 `bool` 混入整数），映射通过 `MappingProxyType` 冻结并按规范键排序。

### 3.1 `Situation` 与 `SituationSpace`

- **`Situation`：** 单个相容世界：
  - `world_id: str`
  - `entities: frozenset[str]`
  - `boundaries: Mapping[str, BoundarySpec]`（每条边界含 `inside` / `outside` / `interface` 三个 `frozenset[str]`）
  - `attrs: Mapping[str, Mapping[str, Any]]`
  - `edges: frozenset[tuple[str, str, str]]`（有向关系三元组 `(rel, src, dst)`）
  - `views: Mapping[str, Mapping[str, Any]]`（观测者商投影 `views[observer_id][view_key]`）
  - `resources: Mapping[str, ResourceBudget]`（精确 `int | Fraction` 四元组 `storage, floor, draw, supply`，导出 `margin = storage - floor`、`net_flow = supply - draw`、`draw_le_supply`、`above_floor`）
  - `commitments: Mapping[str, Any]`
  - `obligations: tuple[Obligation, ...]`（组合过程中挂起的未满足前提）
  - `stratum: Stratum`
  - `open_dimensions: frozenset[str]`（未受约束维度，保持 `OPEN_LOCUS`）
- **`SituationSpace`：** 有限相容世界系综：
  - `worlds: Mapping[str, Situation]`
  - `weights: Mapping[str, Fraction]`（精确有理权重；当原总权重为 `1/1` 且发生剪枝时，按幸存总质量精确贝叶斯重整化）
  - `branch_tags: Mapping[str, tuple[str, ...]]`
  - `open_loci: tuple[str, ...]`
  - `taint_strata: frozenset[Stratum]`
  - `pending_polymorphisms: tuple[PendingPolymorphism, ...]`（记录尚未完全消歧的历史分枝与其在当代世界中的后代谱系）

### 3.2 `OperatorSpec` 与 `IdiomDelta`

- **`OperatorSpec`：** 与表层文字无关的规范算子：
  - `op_id: str`、`skins: Mapping[str, str]`（覆盖 `"zh" | "en" | "sym"`）、`cluster ∈ {"化", "形", "关", "合", "界"}`、`stratum: Stratum`
  - `preconditions: tuple[PreconditionSpec, ...]`（支持三种求值模式：`suspend` 挂起为义务、`prune` 剪除不相容世界并触发逆向消歧、`require` 硬核验违例）
  - `touched_dimensions: frozenset[str]`（未在此集合中的维度一律留在 `open_residual.untouched_dimensions` 并标为 `OPEN_LOCUS`）
  - `branch_expansions: tuple[BranchExpansion, ...]`（多义分枝；多于 1 个分枝时分裂世界并登记 `PendingPolymorphism`）
  - `effects: tuple[EffectSpec, ...]` 与可选 `transition_fn: Callable[[Situation], Situation | Sequence[Situation]]`
  - `coarsen_spec: CoarsenSpec | None`（显式商投影 `q` 与 `unread_predicates`；仅通过真实关系状态计算 `FiberSplit`）
  - `gluing_constraints: tuple[GluingConstraint, ...]`（`P3` 跨语境兼容检查：`shared_interface_eq`、`joint_resource_balance`、`cross_context_scalar_order`、`custom`）
  - `lean_anchors: tuple[str, ...]`、`idiom_delta: IdiomDelta | None`、`unmapped_tokens: tuple[str, ...]`
- **`IdiomDelta`：** 成语/习语压缩与逐字组合之间的显式差异：
  - `(literal_op_ids, extra_conditions, dropped_structure, added_effects, provenance)`

---

## 4. 六通道 `StepDelta` 与逆向约束传播

`MicroscopeEngine.run(initial_space, operators, script="zh")` 对每一步 $t$ 输出严格包含 6 个通道的 `StepDelta`：

1. **`preconditions`（前提与挂起义务）：** `satisfied`、`suspended_obligations`、`violated`。注意：已被本步 `prune` 模式或 `filter_fn` 剪除的死世界**不产生**挂起义务，只有幸存世界上的未满足 `suspend` 前提才会记入义务账本。
2. **`info_gain`（信息增益与逆向消歧）：** `worlds_before`、`worlds_after`、`pruned_world_ids`、`narrowing_ratio`（精确 `Fraction(worlds_after, worlds_before)`）与 `backward_disambiguations`。
   - **逆向约束传播规则：** 若某历史步 $i < t$ 产生过未决多义 `PendingPolymorphism` $p$（哪怕中间又经其他步二次分裂，谱系已自动前推到当代后代世界），且第 $t$ 步剪枝后 $p$ 尚存的活跃分枝集合 $B_{\text{after}} \subsetneq B_{\text{before}}$ 严格缩小，则在 $t$ 步记录 `BackwardDisambiguation(origin_step_index=i, origin_op_id, resolved_at_step_index=t, eliminated_branches, surviving_branches, collapsed_world_ids, collapsed_to_unique)`；当 $|B_{\text{after}}| \le 1$ 时标记该多义已完全坍缩。
3. **`info_loss`（商压缩与盲区见证）：** `quotient_merges`（同一观测投影 `shared_view` 下被并合的等价世界类）与 `blindness_witnesses`（当且仅当存在某 `unread_predicate` $P$ 满足 `P(w1) = True` 且 `P(w2) = False` 时，输出 `BlindnessWitness(w1_id, w2_id, shared_view, split_predicate, observer_id)`）。
4. **`boundary_cuts`（边界切割）：** `created`、`split`、`merged`、`shifted`（结合显式边界效应与前后 `BoundarySpec` 精确差分）。
5. **`dynamics_changes`（动力学、资源耗散与粘合）：** `resource_deltas`（每项含 `P2` 判准 `draw_le_supply` 与 `above_floor` 及精确裕度 `margin_before`/`margin_after`）、`edge_deltas`、`commitment_deltas`、`p3_gluing_status`（`"NONE" | "GLUED" | "CONTRADICTION"`）及 `p3_contradiction_witnesses`。
6. **`open_residual`（开放残余）：** `untouched_dimensions`（并在 `dimension_markers` 中逐项标为 `OPEN_LOCUS`）、`unmapped_tokens`（如 Rule 2 的 `"如"`）、`idiom_delta`。

---

## 5. 跨文字同构证明（`check_script_isomorphism`）

`StepDelta.to_canonical_dict()` 与 `TraceResult.to_canonical_dict()` **严格剥离**纯展示用字段（`script`、`skin_label`、`skins`），仅对规范算子编号、簇别、认识分层、Lean 锚点与六通道规范 JSON 预象计算 `canonical_sha256`（其中 `Fraction(n, d)` 在哈希预象中编码为 `{"__fraction__": [n, d]}`，与普通字符串严格不碰撞）。

因此，`MicroscopeEngine.check_script_isomorphism(initial_space, ops_a, ops_b)` 可机检验证同一演算序列在 `"zh"`、`"en"`、`"sym"` 三种表层文字下具有**逐位一致的每步 `StepDelta.canonical_sha256` 与整链 `TraceResult.canonical_sha256`**。
