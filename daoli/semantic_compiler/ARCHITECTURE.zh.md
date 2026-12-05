# 见道全句中文语义编译器与开放关系情境引擎架构（`daoli.semantic_compiler` — `PRC8 v2` / `v3`）

> `v3` 增量（第六节）：情境绑定自动派生词库、`verb_schemas.py` 定义式编译泛化、否定意动视角、`bridge_zh_grammar.py`、`tools/daoli.py zh-compile|zh-judge|zh-target-b`、`daoli-cgg` 中 23 个互异 μCIC 组合子与 `bridge_cgg.py`。

> 定位：以**开放关系图变换（`GraphOp` + `VerbSchema`）**、**开放类型化关系状态（`RelationalState(E, A, R, V, T)`）**、**古典句法算子真实归约**、**二道不推护栏（`验 ⊭` / `独 ⊭`）**与**零关键词作弊的组合求值器**，建立整句中文直接编译并接入跨领域情境的统一语义引擎。

---

## 一、为何 `PRC8 v2` 废除“三轴动词底座（`VerbAxis`）”与硬编码 `WorldState`

在 `PRC8 v1` 复核（[`sources/15-codex-theory-conversations/2026-12-06-open-relational-verb-semantics-correction.md`](../../sources/15-codex-theory-conversations/2026-12-06-open-relational-verb-semantics-correction.md)）中，Ren 明确指出：`指`、`拿`、`抓` 只是三个示例，绝不能将其上升为封闭的三轴基础枚举。`v1` 暴露出三项根本缺陷：

1. **词汇侧过拟合与预置道德偏见（`embodied_verbs.py` / `VerbAxis`）**：
   - 将所有动词硬塞进 `INDEX_NON_INTRUSIVE`、`BOUNDARY_HANDLE`、`FREEDOM_COUPLING` 三个固定桶，并只提供 `freedom_delta` / `handle_effect` / `inflow_effect` 三个窄字段，排除了大量日常与跨领域动词（`推/拉/移`、`切/分/拼/合`、`借/还/给/夺`、`问/答/说/藏/隐/骗`、`等/停/成/毁/破/立/溢` 等）。
   - 更严重的是把“善恶/对齐偏见”写死在词典条目里（例如给 `抓` 硬编码 `revocable_default=False` 与负向自由度惩罚）。现实中，**`抓扶手则稳` 与 `抓鸟不放则伤` 用的是同一个动词 `抓`，其稳定或伤害来自情境动力学与后续演化，而非词条自带褒贬**。
2. **情境侧领域硬编码（旧 `WorldState`）**：
   - `v1` 的 `WorldState` 硬编码了 12 个仅服务于 AI 对齐/存量场景的字段（`reserve`、`floor`、`inflow`、`freedom_deg`、`bottom_healthy`、`self_replay_only` 等），导致物理位移、局部–整体拓扑（`切/拼`）、社会借还契约（`借/还/夺`）和认知隐瞒欺骗（`藏/骗`）无法自然表达。
3. **求值侧表层关键词作弊（旧 `evaluator.py`）**：
   - 借助文本拼接与汉语关键词匹配（如扫描 `"可撤"`、`"愈枯"`、`"以小概全"`）决定真值，脱离了 `SemExpr` AST 与真实关系状态转移。

因此，`PRC8 v2` 进行彻底重构：
- **废除 `embodied_verbs.py` 与 `VerbAxis`**，以 [`verb_schemas.py`](verb_schemas.py) 的开放 `GraphOp` 原语 + `VerbSchema` + 不可变 `VerbRegistry` 取而代之；
- **以开放关系图状态 `RelationalState(entities, attrs, edges, views, transitions)` 取代固定 12 字段 `WorldState`**，支持任意新域与新关系；
- **求值器严格只走 AST 组合归约与 `RelationalState` 演进，零表层关键词作弊**。

---

## 二、开放关系动词底座（[`verb_schemas.py`](verb_schemas.py)）

### 2.1 11 个正交 `GraphOp` 图变换原语

所有动词语义均由无领域偏见、纯精确算术（`-B -O` 安全，零 `assert`、零 `float`）的 `GraphOp` 原语组合构成，并在字段中使用角色占位符（`"$agent"`、`"$target"`、`"$recipient"`、`"$means"`、`"$direction"`、`"$domain"`、`"$prop"`、`"$owner"`、`"$observer"`），由情境执行层按实际句法角色动态绑定：

| 原语类别 | `GraphOp` 数据类 | 核心作用 |
| :--- | :--- | :--- |
| **实体生命周期** | `AddEntity` / `RemoveEntity` | 增删实体节点 `entities` |
| **分体–合体拓扑** | `SplitEntity` / `MergeEntities` | 整体切分为部件（`part_of`）或部件合并并累计接缝（`seam_count`） |
| **关系边演化** | `AddEdge` / `RemoveEdge` | 增删有向关系边 `(rel, src, dst)`（如 `held_by`、`possesses`、`owes`、`observed_by`、`acted_on`） |
| **基底属性变更** | `SetAttr` / `DeltaAttr` | 设置精确属性或按数值/`delta_role` 增减（禁止 `float`，仅用 `int` / `Fraction`） |
| **观测者视角分离** | `SetView` | **仅更新 `views[(viewer, target, key)]`，绝不改写基底 `attrs`**（支持 `指/观/察/照/知/识`、`藏/隐`、`骗`） |
| **迁移权限约束** | `RestrictTransitions` / `AllowTransitions` | 封锁或放行对象上的具名迁移（如 `"free_move"`、`"free_return"`、`"inflow"`） |

### 2.2 去偏见示例与多域表达力

- **零词条褒贬**：`抓` 的图模式仅为 `(AddEdge("held_by", "$target", "$agent"), RestrictTransitions("$target", ("free_move",)))`。当 `$target` 为 `扶手`（且施动者处于失稳风险）时，限制相对位移即产生支撑稳定；当 `$target` 为需要自由迁飞或呼吸的 `鸟` 且不 `放` 时，限制 `free_move` 在情境规则下触发损伤。
- **非侵入观测与欺骗分离**：`指/观/察/照/知/识` 仅触发 `AddEdge("observed_by", ...)` 与 `SetView(..., "observed", True)`，编译为 `OperatorKind.OBSERVE`；`骗` 以 `Precondition("attr", "$prop", "truth", True, negate=True)` 为前提，并通过 `SetView("$recipient", "$prop", "truth", True)` 在受方视角建立信念而不改变客观真值。
- **动态词义编译（`compile_verb_definition`）与不可变注册表（`VerbRegistry`）**：任何未入库的新动词或古今定义句（`DEF_EQ`，如 `骗者，使彼以为真而实非真也。` 或 `藏者，使彼不知其实也。`）都可直接编译为 `VerbSchema`，通过 `VerbRegistry.register(schema)` 写时复制生成新注册表，**无需改动编译器核心代码**。

---

## 三、古典句法变换到真实算子代数的归约（[`algebra.py`](algebra.py)）

所有句法变化必须编译为可求值、可做极性检查与前提消融的真实 `SemExpr`：

1. **使动（`make_causative`）→ `OperatorKind.DO_INTERVENE`**：
   - 显式绑定 `roles = (("agent", agent), ("target", target), ("effect", effect))`，对齐 `Becoming.mechanism_intervention_underdetermined`（外部观测不等价于机制干预）。
2. **意动（`make_putative`）→ `OperatorKind.PERSPECTIVE`**：
   - 在 `args` 中显式分离主体内视角断言 `obs_agent(target) |= view_pred`（`internal_perspective`）与客观基底检验 `target |= view_pred`（`objective_ground`），配合 `SetView` 防止“主体以为如此”偷换“实然如此”。
3. **名动（`make_noun_unfold`，如“君君”）→ `OperatorKind.UNFOLD`**：
   - 将名词展开为其构成性关系动力学 `Dyn(noun)`（`OperatorKind.REL`），作用于 `subject`。
4. **互文（`expand_dist_cross`，如“不以物喜，不以己悲”）→ 双线性 `OperatorKind.AND`**：
   - 在构造阶段直接展开为 `subjects × predicates` 的合取（带极性 `NOT` 时逐项取反），语法树中绝不残留装饰性壳节点。
5. **重言 `AA`（`make_redup`）→ `OperatorKind.FIXPOINT` / `OperatorKind.QUANT`**：
   - 按语义编译为最大不动点 `gfp`、最小不动点 `lfp` 或全称量化 `forall`。

---

## 四、双不推护栏（`验 ⊭` / `独 ⊭`）与“依然未知”原则

1. **分层污点与隔离（`Stratum` + `Taint`）**：
   - `S1`（动力学/结构）、`S2`（有限视窗实证记录）、`S3`（规范性价值提议，如 `生生` 伦理向度）、`U`（孤立引用/读法层，如 `META_QUOTE`）。
   - `join_checked` 禁止 `U` 与任何非 `U` 层混用（抛出 `FirewallError("E-READ-IMPORT", ...)`）。
2. **模型–世界边界（`验 ⊭`，Rule 2）**：
   - `OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"`；`FW1_WINDOW` 明确有限时域内全通过永不蕴涵永恒前提成立。
3. **律–义边界（`独 ⊭`，Firewall 2，`polarity_check_fw2`）**：
   - `Stratum.S3` 与 `Stratum.U` 强制 `lean_anchors == ()`（`E-FW2-SMUGGLE`），拒绝正极性 `[S1]/[S2] -> [S3]` 偷渡，同时放行否定元声明 `¬(S1 -> S3)`。
4. **未知字词处理（`UNMAPPED_YET` / `依然未知`）**：
   - `make_verb_expr` 对未登记字词一律输出 `OperatorKind.UNMAPPED_YET`（`meta` 标记 `("status", "依然未知")`），严禁按“死字 / 无效填充”静默删除。

---

## 五、已核验的 Lean 定理锚点（仅限 `S1` / `S2` 动态层）

以下锚点均已在仓库 `.lean` 源码中核验名称与命名空间（且仅用于动力学结构本身，绝不向 `S3`/`U` 偷渡，亦不把情境判定写死为词汇偏见）：

- **关系核与模态/不动点（`Becoming.Kernel.Modal` / `Diagonal`）**：
  - `Becoming.Kernel.Modal.fiberDecode_exact_iff`、`exactSummary_iff_closed_fibers`、`closed_iff_respects`、`closed_iff_process_invariant`
  - `Becoming.Kernel.Modal.gfp_fixed`、`lfp_fixed`、`gfp_step_viability`、`postFixed_guardBoxOp_iff`
  - `Becoming.Kernel.Diagonal.gap_unsaid`
- **运行空间与非扩张观测（`OperationalSpace`）**：
  - `OperationalSpace.PositiveUnitMap.isNonExpansiveDPI`
- **有限窗口边界与因果欠定（`Becoming.PremiseRecognition` / `Becoming`）**：
  - `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`、`coarsening_gap_survives_misspec`
  - `Becoming.mechanism_intervention_underdetermined`

---

## 六、`PRC8 v3` 增量：零配置新域、定义式泛化与三座桥

本节只记源码中可直接读到的结构；各项行为由第六节末列出的测试检验（运行状态见 [`CONVERGENCE-ROADMAP.zh.md`](CONVERGENCE-ROADMAP.zh.md) 第二节）。

### 6.1 情境绑定自动派生词库（[`evaluator.py`](evaluator.py)）

- `derive_binding_lexicon(binding, *, custom_lexicon=None)`（公开；内部实现 `_derive_binding_lexicon`）从 `SituationBinding` 的 `direction_deltas`、`entity_map`、`pred_map`、`attr_map`、`edge_map` 键生成**临时**补充 `LexEntry` 表：实体/属性/关系键 → `CARRIER`，谓词键 → `PRED`（`quotient` 型 → `QUOTIENT`），层级一律 `S1`。
- 只补 `LEXICON` 中不存在或为 `UNMAPPED_YET` 的键，已登记字（如 `稳`）不被遮蔽；**从不写入全局 `LEXICON`**；绑定之外的字（如 `鲲`）不进入派生表，照旧编译为 `UNMAPPED_YET`（`依然未知`）并使裁决停在 `UNDECIDED`。
- `judge_sentence_in_situation` 与 `ablate_sentence_premises` 在编译字符串时自动使用该派生表，因此新域（如 `thermodynamics`：`阀`、`过热` 仅出现在绑定中）无需传 `custom_lexicon`。
- `cli.py` 的 `zh-judge` / `zh-target-b` 在为报告单独编译句子时也使用同一派生表，使 `unmapped_glyphs` / `rule2_diagnostics` 与裁决所见一致。

### 6.2 定义式编译泛化（[`verb_schemas.py`](verb_schemas.py) · `compile_verb_definition`）

- **去除 `"止还"` 子串特判**：`止` 节点（作为 `使` 的效果或独立出现）经 `_resolve_halted_action` 取被止动作——若该动作在注册表中有 `AllowTransitions`，即封锁这些迁移（`动` → `move`）；否则查 `_ACTION_TRANSITION_BY_VERB`（`还/返/归` → `free_return`，`行` → `free_move`，`进`、`流`、`出`、`入`）；否定（`不止`）则改为 `AllowTransitions`。
- **使役者槽位传播**：`使/令 彼 …` 的受使者（`彼` → `$recipient`）成为内层动作的施事；内层已注册动词经 `_apply_sub_schema` 代入（如 `失` 的 `$agent` → `$recipient`）。
- **指示与命题槽位**：定义右侧含 `实/事/言/辞` 时，`此` 解析为 `$prop`（`_resolve_slot(..., prop_for_deictic=True)`），`实闭` 等成分随之落在 `$prop` 上。
- 新增内置 `失`（`RemoveEdge("possesses", "$agent", "$target")`、`RemoveEdge("held_by", "$target", "$agent")`）。
- 按源码追踪的编译结果（由测试核对）：`遮者，使彼以为开而实闭也。` → `SetView("$recipient", "$prop", "open", True)` + `闭` 子模式作用于 `$prop`；`夺者，使彼失其物也。` → 两条以 `$recipient` 为原主的 `RemoveEdge`；`劫者，使彼止还也。` → `RestrictTransitions("$target", ("free_return",))`；`禁者，止动也。` → `RestrictTransitions("$target", ("move",))`。

### 6.3 否定意动视角（`彼不以为真`）

- 解析器把 `彼不以为真` 编为 `NOT(PERSPECTIVE(...))`；求值器的 `PERSPECTIVE` 分支另行处理视角谓词本身为 `NOT` 的情形（`expected_view` 取反）。在 `诳` 现场定义后，`甲诳彼，则彼不以为真。` 应为 `REFUTED`，与 `甲诳彼，则彼以为真而实非真。` 的 `HOLD_WITHIN_WINDOW` 相对。

### 6.4 `bridge_zh_grammar.py`：自 `daoli.zh_grammar` 的单向适配

- `role_kind_to_semantic_slot` / `role_kind_to_operator_kind`、`role_slot_to_semantic_role`（23 槽 `RoleSlot` 与 11 槽 `CggRoleSlot` → `SemExpr` 角色）、`map_zh_grammar_roles`、`check_verb_schema_role_alignment`、`zh_expr_to_sem_expr`、`compare_zh_grammar_and_semantic_compiler`（并列比较 FW2 检出与 Rule 2 未知字）。只读 `zh_grammar`，不改其文件与表。

### 6.5 统一 CLI（[`cli.py`](cli.py) → `daoli/daoli_cli.py` → `tools/daoli.py`）

- `zh-compile`（`--school daoist|mohist|cgg|legalist|zuozhuan|neutral`、`--define`、`--compare-zh-grammar`、`--json`）；`zh-judge`（`--situation` 内置情境或 `--spec` JSON，`--define`、`--ablate`、`--compare-verbs`、`--school`、`--json`）；`zh-target-b`（`--situation`/`--spec`、`--define`、`--verify-lean`、`--json`）。
- JSON 规格以 `json.loads(..., parse_float=Fraction, parse_constant=拒绝)` 读入，小数成 `Fraction`，`NaN`/`Infinity` 与 `float` 值均拒收（退出码 `2`）。
- 退出码：`zh-judge` 中 `REFUTED` → `3`，`FIREWALL_BLOCKED` → `4`，其余（含 `HOLD_WITHIN_WINDOW` 与 `UNDECIDED`）→ `0`；`zh-compile` 遇 `E-FW2*` / `E-READ*` → `4`；`zh-target-b` 取 `daoli.target_b` 的退出码（`WITNESS_FOUND` → `0`，`REFUTED` → `3`），FW2 阻断 → `4`。

### 6.6 `daoli-cgg` 的 23 个互异 μCIC 组合子与 `bridge_cgg.py`

- [`daoli-wasm/cgg/daoli-cgg/src/lower_ucic.rs`](../../daoli-wasm/cgg/daoli-cgg/src/lower_ucic.rs) 的 `combinator_decl_spec` 为 `CombinatorSymbol` 的 23 个成员（`ConstId 1..=23`：`Core.Root`，`K1.Pi/Lam/App/Let`，`K2.SigmaRefine/Restrict/ProjDom/ProjCod`，`K3.Prod/Meet/Swap`，`K4.ContextEq/ExactSummary/FiberPin/OpSeq`，`K5.Lfp/Gfp/Box/Reach`，`K6a.MonitorFW1`，`K6b.OfferFW2`，`K6c.QuoteWall4`）各给出一个类型与项体，`lower_expr_proof` 按同一 23 分支降维；`cgg_prelude_decls` / `build_cgg_kernel_env` 交由未改动的 `daoli-kernel` 检查。`tests/cgg_suite.rs` 的 `cgg_lower_ucic_23_distinct_combinators_and_fw2_kernel_invariants` 断言 23 个类型两两不同、项体两两不同，并在内核中检验 `K2_ProjDom(K3_Swap(K3_Prod x y)) ≡ y`、`K2_ProjCod(K3_Swap(K3_Prod x y)) id ≡ x`、`S1→S3` 偷渡拒收、否定元声明保持 `S3`、`U` 层被内核拒收。
- [`bridge_cgg.py`](bridge_cgg.py)：`expr_to_cgg_wire`（`SemExpr` → `cgg-wall3-v1` JSON 线格式，保留 `S1/S2/S3/U` 与污点，`UNMAPPED_YET` 记为 `依然未知`，`Fraction` 序列化为 `"p/q"`，`float` 拒收）、`verb_schema_to_cgg_spec`（`S3`/`U` 层带 `lean_anchors` 的模式拒收）、`check_cgg_fw2` / `map_fw2_error`（`E-FW2-SMUGGLE` / `E-READ-IMPORT` → `E-CGG-FW2-TAINT`，`FW2_OFFER` 带锚 → `E-CGG-FW2-OFFER-BODY`）、`operator_to_combinator`（`OperatorKind` → `ConstId`，与 Rust `CombinatorSymbol::of_const_id` 同表）。
- 角色收缩 `SemExpr` 角色 → 11 槽 → 8 槽：`target`（受事）→ `patient` → `Value`，`recipient`（去向）→ `target` → `Motive`，使动 `effect` → `result` → `Elim`；与 `bridge_zh_grammar.CGG11_TO_SEMANTIC_ROLE` 互逆，8 槽投影与 `zh_grammar.CGG11_TO_KERNEL8` 一致。
- 现状边界：`bridge_cgg.py` 的线格式目前**尚无 Rust 侧消费者**；Python `SemExpr` 尚未经 `daoli-cgg` 检查器与 `compile_and_verify_kernel` 往返。

### 6.7 检验这些增量的测试

- [`tests/test_semantic_compiler.py`](tests/test_semantic_compiler.py)：`TestZeroConfigUnseenDomainV3`、`TestNegatedPutativePerspectiveV3`、`TestGeneralizedVerbSchemasV3`。
- [`tests/test_cli_and_bridges.py`](tests/test_cli_and_bridges.py)：`TestZhCompileCli`、`TestZhJudgeCli`、`TestZhTargetBCli`、`TestToolsDaoliSubprocess`、`TestBridgeZhGrammar`、`TestBridgeCgg`。
- `daoli-wasm/cgg/daoli-cgg/tests/cgg_suite.rs`：`cgg_lower_ucic_23_distinct_combinators_and_fw2_kernel_invariants`。
