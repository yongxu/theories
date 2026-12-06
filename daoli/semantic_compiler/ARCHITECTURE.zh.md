# 见道全句中文语义编译器与开放关系情境引擎架构（`daoli.semantic_compiler` — `PRC8 v2`–`v6`）

> `v3` 增量（第六节）：情境绑定自动派生词库、`verb_schemas.py` 定义式编译泛化、否定意动视角、`bridge_zh_grammar.py`、`tools/daoli.py zh-compile|zh-judge|zh-target-b`、`daoli-cgg` 中 23 个互异 μCIC 组合子与 `bridge_cgg.py`。
>
> `v4` 增量（6.2、6.3、6.6 更新与第七节）：`劫` 的显式受使者 `$recipient`、内层否定意动 `彼以为不真`、`daoli-cgg` `wire_v1.rs` Op `12` 经 `daoli_cgg_wasm.wasm` 的内核往返（`bridge_cgg.verify_expr_via_cgg_wasm` / `differential_check_cgg_wasm`、`zh-compile --verify-kernel`），以及 `daoli/lsp.py` JSON-RPC 2.0 语言服务器（`daoli lsp --stdio`）。
>
> `v5` 增量（第八节）：`daoli-cgg` Op `13`（`VerbSchema` 规格 → 内核）、Op `12` 一元 `cgg_checker` 修正，以及 `daoli-elab` 的 `M5.3`（`引` 多模块、`构/类/例`、`算`、`化/得/链`）。
>
> `v6` 增量（第九节）：`M5.4` Stage 2 自举追平；`M5.5` 本地 VS Code 插件 `tools/vscode-daoli/` 与离线 `见道` IDE v2（`语 · Semantic CGG` 标签、`M5.3` 多模块信封）。各版本的落地提交与实测台账见 [`CONVERGENCE-ROADMAP.zh.md`](CONVERGENCE-ROADMAP.zh.md)。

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
- 按源码追踪的编译结果（由测试核对）：`遮者，使彼以为开而实闭也。` → `SetView("$recipient", "$prop", "open", True)` + `闭` 子模式作用于 `$prop`；`夺者，使彼失其物也。` → 两条以 `$recipient` 为原主的 `RemoveEdge`；`劫者，使彼止还也。` → `RestrictTransitions("$recipient", ("free_return",))`（`v4`，见下）；`禁者，止动也。` → `RestrictTransitions("$target", ("move",))`。
- **`v4`：被止动作归于显式受使者**。`止` 分支取 `halt_default`：外层使动若带显式受使者（`_CAUSEE_ACTOR_SLOTS = {"$recipient", "$observer"}`，如 `使彼` → `$recipient`），被封锁的是该受使者自己的迁移——受使者才是“还”的潜在执行者；无受使者的裸 `止 + V`（如 `禁者，止动也。`）仍落在 `$target`。故 `劫` 的模式为 `RestrictTransitions("$recipient", ("free_return",))`，角色含 `agent` 与 `recipient`。多实体情境（`active_target="璧"`、`active_recipient="彼"`，二者初始都允许 `free_return`）中，`劫` 只封锁 `彼` 的 `free_return`，`璧` 的 `free_return` 保持放行。

### 6.3 否定意动视角（外层 `彼不以为真` 与内层 `彼以为不真`）

- **外层否定**：解析器把 `彼不以为真` 编为 `NOT(PERSPECTIVE(...))`。在 `诳` 现场定义后，`甲诳彼，则彼不以为真。` 应为 `REFUTED`，与 `甲诳彼，则彼以为真而实非真。` 的 `HOLD_WITHIN_WINDOW` 相对。
- **内层否定（`v4`）**：`彼以为不真` 的否定落在视角槽内——`PERSPECTIVE` 的 `view` 角色本身是 `NOT(真)`。求值器 `PERSPECTIVE` 分支逐层剥开 `view` 上的 `NOT`（可嵌套，每层翻转一次极性），取到被看的谓词（`真` → `attr_key = "truth"`）；布尔视角的 `expected_view` 精确取反，非布尔视角保留正值而翻转比较。语义上，这是“彼认为（实）不真”，而不是“彼不认为（实）真”：前者要求 `views[(彼, 实, truth)] == False`，后者只否定一个正视角。
- 由测试核对的裁决：`诳` 定义后在 `epistemic_deception_inquiry` 上 `甲诳彼，则彼以为不真。` → `REFUTED`（`诳` 使 `彼` 对 `实.truth` 的视角为 `True`）；在一个 `彼` 对 `实.truth` 视角已为 `False` 的自定义 `RelationalState` 上，`彼以为不真。` → `HOLD_WITHIN_WINDOW`，`彼以为真。` → `REFUTED`（同一绑定）。

### 6.4 `bridge_zh_grammar.py`：自 `daoli.zh_grammar` 的单向适配

- `role_kind_to_semantic_slot` / `role_kind_to_operator_kind`、`role_slot_to_semantic_role`（23 槽 `RoleSlot` 与 11 槽 `CggRoleSlot` → `SemExpr` 角色）、`map_zh_grammar_roles`、`check_verb_schema_role_alignment`、`zh_expr_to_sem_expr`、`compare_zh_grammar_and_semantic_compiler`（并列比较 FW2 检出与 Rule 2 未知字）。只读 `zh_grammar`，不改其文件与表。

### 6.5 统一 CLI（[`cli.py`](cli.py) → `daoli/daoli_cli.py` → `tools/daoli.py`）

- `zh-compile`（`--school daoist|mohist|cgg|legalist|zuozhuan|neutral`、`--define`、`--compare-zh-grammar`、`--json`）；`zh-judge`（`--situation` 内置情境或 `--spec` JSON，`--define`、`--ablate`、`--compare-verbs`、`--school`、`--json`）；`zh-target-b`（`--situation`/`--spec`、`--define`、`--verify-lean`、`--json`）。
- JSON 规格以 `json.loads(..., parse_float=Fraction, parse_constant=拒绝)` 读入，小数成 `Fraction`，`NaN`/`Infinity` 与 `float` 值均拒收（退出码 `2`）。
- 退出码：`zh-judge` 中 `REFUTED` → `3`，`FIREWALL_BLOCKED` → `4`，其余（含 `HOLD_WITHIN_WINDOW` 与 `UNDECIDED`）→ `0`；`zh-compile` 遇 `E-FW2*` / `E-READ*` → `4`；`zh-target-b` 取 `daoli.target_b` 的退出码（`WITNESS_FOUND` → `0`，`REFUTED` → `3`），FW2 阻断 → `4`。
- `v4`：`zh-compile --verify-kernel` 把编译所得 `SemExpr` 的未过滤线格式送入 `daoli-cgg` WASM Op `12`，并与 Python 裁决做差分（`cli._run_kernel_verification` → `differential_check_cgg_wasm`），结果写入 JSON 的 `kernel_verification`（含 `status`、`kernel_verified`、`python_agree`、`differential_mismatches`、`python_verdict`）。退出码只在编译本身为 `0` 时被它改写：报告 `ok == False` 或 Python/Rust 不一致 → `4`（`verdict = "KERNEL_VERIFICATION_FAILED"`）；WASM 或 Node 不可用（`WASM_UNAVAILABLE` / `BRIDGE_ERROR`）→ `2`（环境失败，不是裁决）。编译已因 FW2 失败时仍为 `4`。
- `v4`：`daoli lsp --stdio`（见第七节）由 `daoli/daoli_cli.py` 注册，惰性导入 `daoli.lsp.run_lsp_stdio`。

### 6.6 `daoli-cgg` 的 23 个互异 μCIC 组合子与 `bridge_cgg.py`

- [`daoli-wasm/cgg/daoli-cgg/src/lower_ucic.rs`](../../daoli-wasm/cgg/daoli-cgg/src/lower_ucic.rs) 的 `combinator_decl_spec` 为 `CombinatorSymbol` 的 23 个成员（`ConstId 1..=23`：`Core.Root`，`K1.Pi/Lam/App/Let`，`K2.SigmaRefine/Restrict/ProjDom/ProjCod`，`K3.Prod/Meet/Swap`，`K4.ContextEq/ExactSummary/FiberPin/OpSeq`，`K5.Lfp/Gfp/Box/Reach`，`K6a.MonitorFW1`，`K6b.OfferFW2`，`K6c.QuoteWall4`）各给出一个类型与项体，`lower_expr_proof` 按同一 23 分支降维；`cgg_prelude_decls` / `build_cgg_kernel_env` 交由未改动的 `daoli-kernel` 检查。`tests/cgg_suite.rs` 的 `cgg_lower_ucic_23_distinct_combinators_and_fw2_kernel_invariants` 断言 23 个类型两两不同、项体两两不同，并在内核中检验 `K2_ProjDom(K3_Swap(K3_Prod x y)) ≡ y`、`K2_ProjCod(K3_Swap(K3_Prod x y)) id ≡ x`、`S1→S3` 偷渡拒收、否定元声明保持 `S3`、`U` 层被内核拒收。
- [`bridge_cgg.py`](bridge_cgg.py)：`expr_to_cgg_wire`（`SemExpr` → `cgg-wall3-v1` JSON 线格式，保留 `S1/S2/S3/U` 与污点，`UNMAPPED_YET` 记为 `依然未知`，`Fraction` 序列化为 `"p/q"`，`float` 拒收）、`verb_schema_to_cgg_spec`（`S3`/`U` 层带 `lean_anchors` 的模式拒收）、`check_cgg_fw2` / `map_fw2_error`（`E-FW2-SMUGGLE` / `E-READ-IMPORT` → `E-CGG-FW2-TAINT`，`FW2_OFFER` 带锚 → `E-CGG-FW2-OFFER-BODY`）、`operator_to_combinator`（`OperatorKind` → `ConstId`，与 Rust `CombinatorSymbol::of_const_id` 同表）。
- 角色收缩 `SemExpr` 角色 → 11 槽 → 8 槽：`target`（受事）→ `patient` → `Value`，`recipient`（去向）→ `target` → `Motive`，使动 `effect` → `result` → `Elim`；与 `bridge_zh_grammar.CGG11_TO_SEMANTIC_ROLE` 互逆，8 槽投影与 `zh_grammar.CGG11_TO_KERNEL8` 一致。
- **`v4`：线格式的 Rust 消费者与内核往返**（取代 `v3` 的“尚无 Rust 侧消费者”边界）。[`daoli-wasm/cgg/daoli-cgg/src/wire_v1.rs`](../../daoli-wasm/cgg/daoli-cgg/src/wire_v1.rs) 的 `execute_wire_op` 在 `lib.rs` 中注册为 Op `12`，读入 `expr_to_cgg_wire` 产出的 `cgg-wall3-v1` JSON，依次：
  1. 校验树形（`schema_version`、`ConstId 1..=23`、`S1/S2/S3/U`）；
  2. **独立重跑 Firewall 2**（先锚点预检，再按 `polarity_check_fw2` 的极性遍历；线格式中的 `role_order` 使 Rust 以与 Python 相同的顺序走角色），失败 → `REJECTED_FW2`（`E-CGG-FW2-TAINT` / `E-CGG-FW2-OFFER-BODY`）；
  3. Rule 2：凡含 `UNMAPPED_YET`（`依然未知`）节点 → `UNDECIDED_UNMAPPED_YET`，附 `unmapped_glyphs`，既不送内核认证、也不删除；
  4. 孤立读法 `[U]` 根 → `REJECTED_READING_U`；
  5. 其余经 `lower_ucic::expr_to_ucic_term` 降到 23 个 prelude 组合子，编码 `"DCERT\x01"` 并由 `daoli_kernel::verify_dcert_against_goal_bundle` 独立检验 → `KERNEL_VERIFIED`（附 `dcert_len`、`sha256`、`const_ids`、`kernel_stratum`），内核拒收 → `KERNEL_REJECTED`。

  内核通过只检验降维后的项，从不认证句子所说的世界（`overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`）。
- **Python 侧入口**（[`bridge_cgg.py`](bridge_cgg.py)，均由 `daoli.semantic_compiler` 包顶层导出）：
  - `cgg_wasm_path` 指向 `daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm`；`invoke_cgg_wasm_op` 以内联 Node 运行器加载模块，**先 `WebAssembly.validate` 并确认零导入**再实例化，用户数据以 base64 不透明传入，结果以 `json.loads(..., parse_float=Fraction)` 精确解析。
  - `verify_expr_via_cgg_wasm(expr_or_wire, *, repo_root=None, export_lean=False, node_bin=None, raise_on_fw2=False)`：默认送**未过滤**线格式，使 Rust 独立于 Python 重判 FW2；`raise_on_fw2=True` 时 Python 侧先抛 `FirewallError`。返回 Op 12 JSON，另附 `engine = "daoli-cgg-wasm op 12"` 与 `python_wire_ok`；WASM 未构建 → `WASM_UNAVAILABLE`，Node/模块拒绝 → `BRIDGE_ERROR`，畸形线格式 → `WIRE_ERROR`。
  - `python_cgg_verdict`（FW2 → Rule 2 → `[U]` 的同序 Python 裁决；`KERNEL_ADMISSIBLE` 期望在内核中成为 `KERNEL_VERIFIED`）与 `differential_check_cgg_wasm`：逐项比对 `status`、`ok`、错误码集合、FW2 通过时的 `fw2_meta_denial`、Rule 2 时的 `unmapped_glyphs`，给出 `agree`、`checks`、`mismatches`、`wasm_available`。
- 命令行入口：`tools/daoli.py zh-compile <句> --verify-kernel [--json]`（见 6.5）。

### 6.7 检验这些增量的测试

- [`tests/test_semantic_compiler.py`](tests/test_semantic_compiler.py)：`TestZeroConfigUnseenDomainV3`、`TestNegatedPutativePerspectiveV3`（`v4` 加 `test_inner_negated_putative_yiwei_bu_zhen`）、`TestGeneralizedVerbSchemasV3`（`v4` 更新 `test_jie_halts_return_and_jin_halts_motion` 为 `$recipient` 并加多实体检查）。
- [`tests/test_cli_and_bridges.py`](tests/test_cli_and_bridges.py)：`TestZhCompileCli`、`TestZhJudgeCli`、`TestZhTargetBCli`、`TestToolsDaoliSubprocess`、`TestBridgeZhGrammar`、`TestBridgeCgg`。
- [`tests/test_v4_roundtrip_and_lsp.py`](tests/test_v4_roundtrip_and_lsp.py)（`v4`）：`TestV4CggWasmOp12Roundtrip`、`TestV4DaoliLspJsonRpc`、`TestV4CodeHygiene`。
- `daoli-wasm/cgg/daoli-cgg/tests/cgg_suite.rs`：`cgg_lower_ucic_23_distinct_combinators_and_fw2_kernel_invariants`；`v4` 的 Op 12 用例 `op12_wire_s1_s2_verify_in_daoli_kernel`、`op12_wire_s3_denial_verifies_and_smuggle_rejected`、`op12_wire_reading_u_rejected_and_unmapped_yet_preserved`、`op12_wire_syntax_errors`。

---

## 七、`v4`：`daoli lsp` 语言服务器与验证入口

### 7.1 `daoli/lsp.py`：JSON-RPC 2.0（LSP 分帧）

- 入口：`python3 -B -O tools/daoli.py lsp --stdio`（`daoli_cli.py` 注册 `lsp` 子命令，`--stdio` 为默认且唯一传输）；程序内为 `DaoliLspServer(instream, outstream).serve()` 或 `run_lsp_stdio()`。纯标准库，零 `assert`、零 `float` 字面量。
- 分帧：`read_lsp_message` / `write_lsp_message` 读写 `Content-Length` 头 + UTF-8 JSON 体；头部或 JSON 体畸形 → `-32700`（`PARSE_ERROR`，`id` 为 `null`），服务继续读下一帧。
- 生命周期：`initialize` 之前的请求 → `-32002`（`SERVER_NOT_INITIALIZED`），之前的通知被忽略；`initialize` 返回能力 `positionEncoding: "utf-16"`、`textDocumentSync: 1`（全量同步）、`hoverProvider`、`documentSymbolProvider` 与 `serverInfo.name = "daoli-lsp"`；`shutdown` 返回 `null`，其后的请求 → `-32600`；`exit` 结束服务，`serve()` 在 `shutdown` 先到时返回 `0`，否则 `1`；未知方法 → `-32601`；处理器内部异常 → `-32603` 且服务不中断。
- 位置：列按 LSP 默认的 UTF-16 码元计（`TextDocument.offset_to_position` / `position_to_offset`；BMP 之外的字计 2 个码元）。

### 7.2 诊断（`textDocument/publishDiagnostics`）

- `split_sentences` 按 `。！？；!?;` 与换行切句（句末标点留在句内）；`analyze_document` 自上而下用**文档局部** `VerbRegistry` 逐句 `compile_chinese_sentence`，遇 `X者，Y也` 定义（`DEF_EQ`）即经 `define_verb_from_chinese` 扩展注册表，所以同一文档中先定义的 `遮` 在后文不再是未知字，定义句自身也不把被定义字报为未知。
- 严重度：编译与 Firewall 2 错误（`E-FW2-DUAL-BARE`、`E-FW2-SMUGGLE`、`E-READ-IMPORT`、线格式的 `E-CGG-*` 等）为 Error（`1`），尽量落在出错字的跨度上；Rule 2 未映射字为 Information（`3`，代码 `RULE2-UNMAPPED-YET`），措辞为 `Rule 2 依然未知 (…)`：有限检查保持 `UNDECIDED`，直到映射或经 `X者，Y也` 定义——从不称其为死字；`X者，Y也` 无法编译为动词模式（`ValueError` / `TypeError` / `KeyError`）→ Hint（`4`，`I-DEF-NOT-VERB`），编译出的模式既无效果也无前提时不注册。
- `didOpen` / `didChange`（全量或区间替换）后重发诊断并带 `version`；`didClose` 发空诊断 `[]`。

### 7.3 悬停与文档符号

- `textDocument/hover`（Markdown）：光标处字所在最小 AST 节点（标点处取整句根）分四段——① 节点与整句的层级与寄存器（`S1 理 ⊢`、`S2 用 ▷`、`S3 向〔生〕`、`U 公 ⇄`）、Firewall 2 污点、`lean_anchors`（`S3`/`U`/`FW2_OFFER` 恒为空）、CGG 线格式 `ok` / `kernel_admissible` / `fw2_meta_denial` 与 `NEVER_CERTIFIED_BY_FINITE_LOGS`；② `OperatorKind` → `ConstId` 组合子（`kernel_decl`、生成元组）与角色收缩 `SemExpr / zh-23 → cgg-11 → kernel-8`；③ 匹配的 `VerbSchema`（含文档局部定义，注明 `definition X者，Y也 at line N`）、前提与效果；④ Rule 2 状态（`依然未知`）、字义 gloss、节点与整句的中文复述及句式结构。
- `textDocument/documentSymbol`：一句一符号；有效 `X者，Y也` 动词定义为 `Function`（`12`），其余断言为 `Variable`（`13`，详情含 `[层级]` 与句式结构）。

### 7.4 `v4` 验证入口一览

| 入口 | 作用 |
| :--- | :--- |
| `bridge_cgg.verify_expr_via_cgg_wasm(expr)` | 单次 Op 12：Rust FW2 重判、Rule 2、`[U]` 隔离、`daoli-kernel` DCERT |
| `bridge_cgg.differential_check_cgg_wasm(expr)` | Python 裁决与 Op 12 的逐项差分（`agree` / `mismatches`） |
| `tools/daoli.py zh-compile <句> --verify-kernel --json` | 命令行内核往返；`0` 通过且一致，`4` 拒收或不一致，`2` 环境不可用 |
| `tools/daoli.py lsp --stdio` | 编辑器侧实时诊断、悬停、文档符号 |
| `tests/test_v4_roundtrip_and_lsp.py` | 上述入口的单元与子进程测试（运行状态见 [`CONVERGENCE-ROADMAP.zh.md`](CONVERGENCE-ROADMAP.zh.md)） |
| `bridge_cgg.verify_verb_schema_via_cgg_wasm` / `differential_check_verb_schema_wasm`（`v5`） | `VerbSchema` 经 Op 13 的内核往返与 Python 差分 |
| `tools/vscode-daoli/`（`v6`） | VS Code 中驱动同一 `lsp --stdio` 的本地客户端（第九节） |
| `daoli-wasm/web/` `语 · Semantic CGG`（`v6`） | 浏览器内离线调用 Op 12 / Op 13（第九节） |

- 边界：Op 12 的 `KERNEL_VERIFIED` 只说明降维后的项通过内核检查；它不认证任何经验前提（`验 ⊭`），也不让 `S1/S2` 推出 `S3`（`独 ⊭`）。语言服务器只是同一编译器的编辑器前端，不另立裁决。

---

## 八、`v5`：`VerbSchema` 进入内核（Op `13`）与 `M5.3`

### 8.1 `daoli-cgg` Op `13`：`VerbSchema` 规格 → `daoli-kernel`

[`wire_v1.rs`](../../daoli-wasm/cgg/daoli-cgg/src/wire_v1.rs) 的 `execute_verb_schema_wire_op` 在 `lib.rs` 中注册为 Op `13`，读入 `bridge_cgg.verb_schema_to_cgg_spec` 的规格（裸规格，或 `{"spec": {...}, "export_lean": bool}`），顺序与 Op 12 相同：

1. 语法：`schema_version == "cgg-wall3-v1"`；`effects` 只能是 11 个 `GraphOp`（字段表与 `_serialize_graph_op` 一一对应）；`Precondition.kind ∈ {attr, edge, entity, view}`；`delta` 只收整数或精确 `"p/q"`（`q > 0`），浮点一律 `E-CGG-SYNTAX`；声明的 `operator_kind` / `const_id` / `combinator_symbol` 须与效果推出的一致（纯观测 `set_view` / `observed_by` → `OBSERVE` → `K4.ContextEq`，`ConstId 13`；否则 `VERB_ACTION` → `K1.App`，`ConstId 4`）。
2. Firewall 2：`S3` / `U` 规格带 `lean_anchors` → `REJECTED_FW2`（`E-CGG-FW2-TAINT`，`python_code = E-FW2-SMUGGLE`），先于 Rule 2。
3. Rule 2：`status`/`verb`/角色/字段为 `依然未知` 或空、或既无前提也无效果 → `UNDECIDED_UNMAPPED_YET`，附 `unmapped_slots`；不认证、不删除。
4. `[U]` 规格 → `REJECTED_READING_U`。
5. 其余把签名 `roles ∧ (preconditions ⇒ effects)` 降到 `CGGExpr`（`S2` 包在有限 `K6a` 窗口内，`S3` 用规格自身的 offer），经 `checker::check` 与 `daoli-kernel` DCERT 检验 → `KERNEL_VERIFIED`。内核检验的是签名的形状与层级，不检验动词名或数值。

内置中性动词（如 `抓`：`add_edge held_by` + `restrict_transitions free_move`）在 `S1`/`S2`/无锚 `S3` 均通过；同一词条不带褒贬，稳定或伤害仍由情境动力学决定（第二节）。

### 8.2 Op `12` 的一元应用修正

一元/零元应用（`PRED`、`VERB_ACTION`、`DO_INTERVENE` 等至多一个操作数）原先降为 `Unfold`，要求 ≥1 阶的 reify 操作数，使 `若开，则流` 这类句子在 `cgg_checker` 报 `E-CGG-ILL-TYPED`、却在内核通过。现降为 `K1.App` 的 `RoleApp`（`patient` 槽，内核绑定 `Value`），两侧一致；显式 `UNFOLD` 作用于 0 阶载体仍是真正的类型错误。

### 8.3 `M5.3`：`daoli-elab` 的模块、结构与委托

- [`module_graph.rs`](../../daoli-wasm/crates/daoli-elab/src/module_graph.rs)：`{ entry, modules, cache?, guitu? }` 按 `引` / `import` 建拓扑 DAG 逐模块繁饰；每模块的 `.dcert` 按摘要缓存（篡改 → `E-CACHE-CORRUPT`），环 → `E-MODULE-CYCLE`，读法模块被导入 → `E-READ-IMPORT`，导入时降低污点 → `E-FW2-TAINT-DROP`（须如实写 `引 X [S3@7]`）。入口证明的目标为繁饰所得陈述（`goal_origin = "elaborated-statement"`），再由独立 `daoli-kernel` 重放。
- `构` / `类` / `例`（`struct` / `class` / `instance`）：实例解析有歧义墙 `WALL_INSTANCE_AMBIGUOUS` 与深度墙 `WALL_INSTANCE_DEPTH`。
- [`smt_bridge.rs`](../../daoli-wasm/crates/daoli-elab/src/smt_bridge.rs)：`算` / `smt` 把闭合目标委托给不受信的 `daoli-smt`，其答案仍须作为证明项被内核接受；有反模型或开放 `DNat` 量化 → `WALL_UNDECIDABLE_DELEGATE`。`化` / `得` / `链`（`simp` / `have` / `calc`）为繁饰期战术。

---

## 九、`v6`：`M5.4` 与 `M5.5` 的收束

### 9.1 `M5.4`：Stage 2 自举追平

`daoli-wasm/wen-compiler/` 的自举编译器要求 Stage 2 与 Stage 3 产物逐位一致（`wen-stage2.wasm == wen-stage3.wasm`），合同见 [`DAOLI-WEN-FULL-MAP.md`](../../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md) §5.2。该项由 `v6` 并行通道交付，本页不另记其实现细节；实测见路线图台账。

### 9.2 `M5.5`：本地 VS Code 插件（[`tools/vscode-daoli/`](../../tools/vscode-daoli/README.md)）

- **零依赖**：`extension.js` 只 `require('vscode')`、`child_process`、`path`，无 npm、无打包步骤；本地以符号链接装入 `~/.vscode/extensions/`。
- **传输**：以 `<daoli.pythonPath> -B -O <daoli.cliPath> lsp --stdio` 启动第七节的服务器，按字节计的 `Content-Length` 分帧读写 JSON-RPC 2.0；请求带超时，进程退出时拒绝所有挂起请求。
- **能力对应**：`initialize`（声明 `positionEncodings: ["utf-16"]`，与服务器及 VS Code 列单位一致）→ `initialized`；全量 `didOpen` / `didChange` / `didClose`（`textDocumentSync: 1`）；`textDocument/hover` → `MarkdownString`（不受信、无 HTML）；`textDocument/documentSymbol` → `DocumentSymbol`（LSP 从 1 起的 `SymbolKind` 换为 VS Code 从 0 起，`12 → Function`、`13 → Variable`）；`publishDiagnostics` 严重度 `1/2/3/4` → `Error/Warning/Information/Hint`，Rule 2 `依然未知` 保持 Information；`daoli.restartLsp` 与配置变更时重启；停用时 `shutdown` → `exit` → 必要时 `SIGTERM`。
- **语法高亮**：`source.daoli` TextMate 语法覆盖 `[S1]/[S2]/[S3@n]/[U]/[理]/[用]/[向]/[读]`、`文`/中文/EN 声明与战术（含 `M5.3`）、古典虚词 `若 则 故 必 诚 未 已 虽 然 而 以 为 者 也 彼 己 不 非`、整数与 `p/q`、字符串（`"…"`、`「…」`、`『…』`）与注释。
- **已知缝**：`daoli.school` 经 `initializationOptions.school` 与 `DAOLI_SCHOOL` 转发，但 `daoli/lsp.py` 0.1.0 尚未读取。

### 9.3 `M5.5`：离线 `见道` IDE v2（[`daoli-wasm/web/`](../../daoli-wasm/web/README.md)）

- **`语 · Semantic CGG` 标签**：请求为 `{ op, payload }`，或扁平载荷——`"kind": "cgg-wall3-v1"`（或含 `ast` / `node` / `wire`）选 Op `12`，`"kind": "cgg-verb-schema-v1"`、`"mode": "verb_schema"`、`spec` 或 `verb`+`effects` 选 Op `13`；`worker.mjs` 剥去信封键后调用零导入的 `daoli_cgg_wasm`，返回原样裁决（`status` / `verdict`、`kernel_verified`、`cgg_checker`、`dcert_len`、`steps_used`、`unmapped_glyphs` / `unmapped_slots`、`errors`）并恒附 `NEVER_CERTIFIED_BY_FINITE_LOGS`。内置五例取自 `cgg_suite.rs` 已通过的用例：`若开，则流`（`KERNEL_VERIFIED`）、`S1→S3` 偷渡（`REJECTED_FW2`）、`鲲`（`UNDECIDED_UNMAPPED_YET`）、中性 `抓`（Op 13 `KERNEL_VERIFIED`）、`S3` 带锚 `指`（Op 13 `REJECTED_FW2`）。
- **`证` 标签的 `M5.3`**：单源 `算`、`构/类/例` 照旧走“`daoli-elab` 繁饰 + 独立 `daoli-kernel` 重放”；`{ entry, modules, cache?, guitu? }` 信封（对象或以 `{` 开头的 JSON 文本）走 Op 1/2 的多模块路径，返回 `module_order`、`modules`、`goal_origin`、`kernel`、`lean4` 与可直接回传的 `cache`。
- **三表层投影**：新增 `构/结构/struct`、`类/型类/class`、`例/实例/instance`、`算/机算/smt`、`化/化简/simp`、`得/既得/have`、`链/等链/calc`；`引` 按位置读——任何 `{ … }` 之外为模块导入（`导入` / `import`），之内为 `intro` 战术。中文骨架中 `型类`、`机算`、`既得`、`等链` 只是显示用词（`daoli-elab` 词法认 `类型类`、`算`、`得`、`链`，前者亦作为输入接受）；可重新证明的是 `文` 与 EN 表层。
- **离线与 CSP**：`copy_wasm.mjs` 现要求全部 6 个 release 模块（含 `daoli_cgg_wasm`）；页面 `<meta>` 与 `serve_local.mjs` 响应头同为 `default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; …; object-src 'none'`，零外部字体、CDN 或脚本。
- **检验**：`daoli-wasm/tests/test_web_ide_v1.mjs`（`run_all.mjs` 第 22 段）保留全部 v1 断言，并新增 `M5.3` 单源与多模块（含缓存命中）、`语` 标签 Op 12 三例与 Op 13 两例、`M5.3` 投影往返、页面与服务器 CSP 断言。

### 9.4 仍开放

真人冷读盲评为 **`awaiting_human_run`**：`3/3` 模型家族 `15` 轮已完成（[`BLIND-EVAL-REPORT.md`](../../experiments/prc-phase3-eval/BLIND-EVAL-REPORT.md)），真人计时与错误率须按 [`HUMAN-BLIND-PACKET.md`](../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) 实测后才记。其余开放项见 [`CONVERGENCE-ROADMAP.zh.md`](CONVERGENCE-ROADMAP.zh.md) 第五节。
