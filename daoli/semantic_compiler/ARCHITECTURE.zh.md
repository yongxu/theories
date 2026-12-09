# 见道全句中文语义编译器与开放关系情境引擎架构（`daoli.semantic_compiler` — `PRC8 v2`–`PRC10`，含 `PRC11` 在途指针）

> `v3` 增量（第六节）：情境绑定自动派生词库、`verb_schemas.py` 定义式编译泛化、否定意动视角、`bridge_zh_grammar.py`、`tools/daoli.py zh-compile|zh-judge|zh-target-b`、`daoli-cgg` 中 23 个互异 μCIC 组合子与 `bridge_cgg.py`。
>
> `v4` 增量（6.2、6.3、6.6 更新与第七节）：`劫` 的显式受使者 `$recipient`、内层否定意动 `彼以为不真`、`daoli-cgg` `wire_v1.rs` Op `12` 经 `daoli_cgg_wasm.wasm` 的内核往返（`bridge_cgg.verify_expr_via_cgg_wasm` / `differential_check_cgg_wasm`、`zh-compile --verify-kernel`），以及 `daoli/lsp.py` JSON-RPC 2.0 语言服务器（`daoli lsp --stdio`）。
>
> `v5` 增量（第八节）：`daoli-cgg` Op `13`（`VerbSchema` 规格 → 内核）、Op `12` 一元 `cgg_checker` 修正，以及 `daoli-elab` 的 `M5.3`（`引` 多模块、`构/类/例`、`算`、`化/得/链`）。
>
> `v6` 增量（第九节）：`M5.4` Stage 2 自举追平；`M5.5` 本地 VS Code 插件 `tools/vscode-daoli/` 与离线 `见道` IDE v2（`语 · Semantic CGG` 标签、`M5.3` 多模块信封）。
>
> `v7` 深度统一增量（第十节，`PRC9`）：`daoli/canonical_lexicon.py` 单一权威词脊（8 展开模式 + `名动/意动/使动` 位置特化）、`UnfoldingState` + 内生 `Coupling`（无神目 `views` 侧表，无损双向投影回 5 域 `RelationalState`）、细粒度分支污点与深层中文句法（`否则 → 不·然·则`、嵌套否定、非布尔耦合比较、`常@恒/频/纲` + 28 个 `F5_TEMPORAL_LEXICON`）、`daoli-elab` 三表层 14 个中文骨架词补齐、`daoli/lsp.py` `0.2.0`（流派动态切换 + `daoli/verifyKernel`）、`daoli-cgg` Op `14`（4 条见道动力学定理在冻结 `daoli-kernel` 内核证明 + `QNode.rec` 有穷终止 + Lean 4 文本导出）、`daoli zh-judge --verify-kernel` 与离线 IDE v2 `Op 14` 可视化。各版本落地提交与实测台账见 [`CONVERGENCE-ROADMAP.zh.md`](CONVERGENCE-ROADMAP.zh.md)。
>
> `PRC10` 统一文核增量（第十一节，Checkpoint B + Track 2B 已落地 `main`）：[`FIBER-CHART-SPEC.md`](FIBER-CHART-SPEC.md) + `Op 15` `#![no_std]` SPPF 四态四律纤维格图引擎、[`parser.py`](parser.py) 瘦身为无状态 `Op 15` WASM 客户端与 AST 水化器、`Op 14` 独立目标加固（`build_independent_goal_bundle` + `verify_cert_against_goal_bytes`）、`spec/` 单一真相源（SSOT）+ `daoli_spec_gen.py --check` + `daoli-spec`、`daoli_host.mjs` + `daoli/wasm_client.py` 持久 WASM 宿主、冻结 `daoli-kernel` 升级至 v1.1（`178,251 B`），以及 `Rule 4` 减法切流（[`unified_compiler.py`](../unified_compiler.py) 全量走 `daoli_cgg_wasm` `Op 1..15`，正式退役 `cgg_reference.py` 等旧解析器）。另有 `PRC10` Track 2A+2C（`07e09017`）与 `_process/board/rows/PRC11.md`（Wave 1 在途）持续推进中。

> 定位：以**单一权威词脊（[`canonical_lexicon.py`](../canonical_lexicon.py)）**、**内生因果展开模型（`UnfoldingState` + `Coupling`）**、**开放关系图变换（`GraphOp` + `VerbSchema`）**、**古典句法算子真实归约**、**二道不推护栏（`验 ⊭` / `独 ⊭`）**与**零关键词作弊的组合求值器**，在 `EXACT_LEAN=0` 纪律下建立整句中文直接编译、内核机械核验与跨表层协作的统一语义引擎。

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
3. **律–义边界（`独 ⊭`，Firewall 2，`polarity_check_fw2`）与零词禁多纤维原则**：
   - `Stratum.S3` 与 `Stratum.U` 强制 `lean_anchors == ()`（`E-FW2-SMUGGLE`），拒绝正极性 `[S1]/[S2] -> [S3]` 偷渡，同时放行否定元声明 `¬(S1 -> S3)`。
   - 在已收敛的 SSOT 规范（[`spec/daoli_lexicon.json`](../../spec/daoli_lexicon.json)、[`spec/wen_atoms.json`](../../spec/wen_atoms.json)、[`spec/wenli_naming_tree.json`](../../spec/wenli_naming_tree.json)）与 `daoli-elab`/`daoli-goal` 中，高频算子（`当、常、欲、敢、应、宜、勿、莫` 及 `则、为、故、上、而、以、可、必、宁、微、诚、信`）一律按 `S1` / `S2` / 显式 `Val` `法` / `S3` 多纤维坐标上表，废除词法封禁（`莫` 已从 `banned_nicknames` 释放，仅留 `13` 枚西方音译绰号 `克凯厄吕康斯泡洛箭铃阿马鸽`），上下文闭合用法（如 `当且仅当`=`Sym::Iff`、`甲欲X`、`知危而敢行`、`相应/应对`、`器宜其境`、`既欲V，宜A勿B`、`莫不/莫能`）直接解为 `定`，真正裸歧义发 `缺 / MetaFork / OPEN_LOCUS`（`OPEN-LOCUS-MULTI-FIBER`；`daoli-elab` 未绑定裸 `当` 报 `E-ELAB-UNKNOWN-IDENT`）。（注：历史 `PRC8`–`PRC10` 段落记有当时之 `E-FW2-DUAL-BARE` 诊断实现，仅作阶段溯源保留。）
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
- **语法高亮**：`source.daoli` TextMate 语法覆盖 `[S1]/[S2]/[S3@n]/[U]/[理]/[用]/[向]/[读]`、`文`/中文/EN 声明与战术（含 `M5.3`）、古典结构算子（域无关结构算子 `而、以、于、为、之、其` 与 `若 则 故 必 诚 未 已 虽 然 者 也 彼 己 不 非`）、整数与 `p/q`、字符串（`"…"`、`「…」`、`『…』`）与注释。
- **已知缝（已在 `v7a` 修复）**：`daoli.school` 经 `initializationOptions.school` 与 `DAOLI_SCHOOL` 转发；`daoli/lsp.py` `0.1.0` 曾尚未读取，已于 `v7a` 升级至 `0.2.0` 并打通流派热切换与 `daoli/verifyKernel`（见第十节 10.4）。

### 9.3 `M5.5`：离线 `见道` IDE v2（[`daoli-wasm/web/`](../../daoli-wasm/web/README.md)）

- **`语 · Semantic CGG` 标签**：请求为 `{ op, payload }`，或扁平载荷——`"kind": "cgg-wall3-v1"`（或含 `ast` / `node` / `wire`）选 Op `12`，`"kind": "cgg-verb-schema-v1"`、`"mode": "verb_schema"`、`spec` 或 `verb`+`effects` 选 Op `13`；`worker.mjs` 剥去信封键后调用零导入的 `daoli_cgg_wasm`，返回原样裁决（`status` / `verdict`、`kernel_verified`、`cgg_checker`、`dcert_len`、`steps_used`、`unmapped_glyphs` / `unmapped_slots`、`errors`）并恒附 `NEVER_CERTIFIED_BY_FINITE_LOGS`。内置五例取自 `cgg_suite.rs` 已通过的用例：`若开，则流`（`KERNEL_VERIFIED`）、`S1→S3` 偷渡（`REJECTED_FW2`）、`鲲`（`UNDECIDED_UNMAPPED_YET`）、中性 `抓`（Op 13 `KERNEL_VERIFIED`）、`S3` 带锚 `指`（Op 13 `REJECTED_FW2`）。
- **`证` 标签的 `M5.3`**：单源 `算`、`构/类/例` 照旧走“`daoli-elab` 繁饰 + 独立 `daoli-kernel` 重放”；`{ entry, modules, cache?, guitu? }` 信封（对象或以 `{` 开头的 JSON 文本）走 Op 1/2 的多模块路径，返回 `module_order`、`modules`、`goal_origin`、`kernel`、`lean4` 与可直接回传的 `cache`。
- **三表层投影**：新增 `构/结构/struct`、`类/型类/class`、`例/实例/instance`、`算/机算/smt`、`化/化简/simp`、`得/既得/have`、`链/等链/calc`；`引` 按位置读——任何 `{ … }` 之外为模块导入（`导入` / `import`），之内为 `intro` 战术。中文骨架中 `型类`、`机算`、`既得`、`等链` 只是显示用词（`daoli-elab` 词法认 `类型类`、`算`、`得`、`链`，前者亦作为输入接受）；可重新证明的是 `文` 与 EN 表层。
- **离线与 CSP**：`copy_wasm.mjs` 现要求全部 6 个 release 模块（含 `daoli_cgg_wasm`）；页面 `<meta>` 与 `serve_local.mjs` 响应头同为 `default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; …; object-src 'none'`，零外部字体、CDN 或脚本。
- **检验**：`daoli-wasm/tests/test_web_ide_v1.mjs`（`run_all.mjs` 第 22 段）保留全部 v1 断言，并新增 `M5.3` 单源与多模块（含缓存命中）、`语` 标签 Op 12 三例与 Op 13 两例、`M5.3` 投影往返、页面与服务器 CSP 断言。

### 9.4 仍开放

真人冷读盲评为 **`awaiting_human_run`**：`3/3` 模型家族 `15` 轮已完成（[`BLIND-EVAL-REPORT.md`](../../experiments/prc-phase3-eval/BLIND-EVAL-REPORT.md)），真人计时与错误率须按 [`HUMAN-BLIND-PACKET.md`](../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) 实测后才记。其余开放项与 `v8+` 演进路线见 [`CONVERGENCE-ROADMAP.zh.md`](CONVERGENCE-ROADMAP.zh.md) 第五节。

---

## 十、`PRC9 v7` 深度统一（`v7a` + `v7b` 四大支柱）

依据 [`08-METHOD.md` §1](../../theories/becoming/chapters/08-METHOD.md#beginning-within-the-one-unfolding)（一体因果展开）与 `2026-12-02` 贯通原则，`v7` 深度统一在保持 `EXACT_LEAN=0`、冻结 `PRC9` v1.0 `daoli-kernel`（`155,753 B`，零改动；注：该内核已在 `PRC10` 升级并冻结为 `daoli-kernel` v1.1 `178,251 B`，见第十一节）与双不推护栏（`验 ⊭` / `独 ⊭`）的前提下，将词脊、情境本体、深层句法、三表层繁饰、LSP 与动力学内核证明收束为单一架构。

### 10.1 支柱一：`canonical_lexicon.py` 单一词脊与 `UnfoldingState` 内生耦合模型

1. **单一权威词脊（[`daoli/canonical_lexicon.py`](../canonical_lexicon.py)）**：
   - 纯 Python 3.11+ 标准库（`-B -O` 安全，零 `assert`，零 `float`）。
   - 定义 **8 个关系展开模式（`UnfoldingMode`）**：`COUPLING_BEARING`（缘承系）、`HALTING_CLOSING`（止闭塞）、`OPENING_PASSTHROUGH`（开通贯）、`SPLITTING_MERGING`（分合归）、`FEEDBACK_FIXPOINT`（复常循）、`PROJECTING_NAMING`（名指观）、`TURNING_REVERSING`（反化返）、`SUSTAINING_DISSIPATING`（养损竭），分别锚定 `K1..K5`（`ConstId 1..23`）。
   - **古典位置特化（`PositionalShiftMode`）**：将 `名动`（`MING_DONG`）、`意动`（`YI_DONG`）与 `使动`（`SHI_DONG`）统一为同一关系词项在谓位、观位或使役位上的位置展开特化（`specialize_positional_unfolding`），而非外挂的印欧词性转换补丁。
   - 统一托管双不推拆分与规则 2 词表：`DANG_THREE_WAY_SPLIT`（`当@即/今/应`）、`CHANG_THREE_WAY_SPLIT`（`常@恒/频/纲`）、全部 `28` 个 `F5_TEMPORAL_LEXICON` 时序/体貌词条、`IDIOM_DRIFT_LEXICON`、`UNMAPPED_YET_GLYPHS` / `UNMAPPED_YET_FRAMES`（Rule 2 `依然未知`，绝不视作死字）、`CLASSICAL_REDUCTIONS_WALL3`（含 `否则 → 不·然·则` `fouze_iff_not_then`），以及 `23 RoleSlot → 11 CggRoleSlot → 8 KernelRoleSlot` 角色收缩与 `normalize_school_name`（打通 VS Code `daodejing`/`mozi`/`zhidao`、CLI `daoist`/`mohist`/`cgg`/`legalist`/`zuozhuan`/`neutral` 与词库 `shengsheng` 别名）。
   - [`daoli/zh_grammar.py`](../zh_grammar.py) 保留全部 `115/115` 公开符号及 4 个源文本枚举定义（供 `verify_wall3_fixed_point.py` 静态扫描），其余共享词表与映射全部改为从 `canonical_lexicon.py` 导出；[`lexicon.py`](lexicon.py) 与 [`bridge_zh_grammar.py`](bridge_zh_grammar.py) 继承同一词脊。

2. **内生因果展开模型（[`situation.py`](situation.py) · [`verb_schemas.py`](verb_schemas.py) · [`evaluator.py`](evaluator.py)）**：
   - 以五个冻结、精确算术（仅 `int` / `Fraction`）数据类构成 `UnfoldingState`：
     - `Locus`（`locus_id`、`kind`、`attrs`、`allowed_transitions`、`blocked_transitions`、`extra_transitions`）：将“实体”视为因果展开中相对稳固的局域闭纤维；
     - `Coupling(observer_locus, observed_locus, fiber_map, disturbance)`：将“观测/指称/以为”收归同一因果流中的**内生耦合**（`disturbance == ()` 仅表示零反冲古典情形，非零 `disturbance` 显式记录测量/表述反冲），取代脱离世界的“上帝视角” `views` 侧表；
     - `TransitionStep` 与 `SupportFlow`：显式记录步进前提、激活耦合与精确有理数支撑流变化。
   - **双向无损投影**：`UnfoldingState.to_relational_state()`、`UnfoldingState.from_relational_state()` 与 `relational_states_equivalent()` 确保与旧有 5 域 `RelationalState` 测试（`69/69`）完全语义等价且可逆。
   - **新增原语与求值纪律**：在 11 个既有 `GraphOp` 之上增加 `BindCoupling` 与 `UpdateSupport`，配套 `apply_graph_ops_unfolding` / `apply_verb_unfolding` / `apply_state_rules_unfolding`；`evaluator.py` 维持 **0 个非 docstring CJK 字面量** 与 **0 个 `_collect_text`**。

### 10.2 支柱四：深层中文句法与细粒度子表达式污点（[`algebra.py`](algebra.py) · [`parser.py`](parser.py)）

- **细粒度分支污点（`BranchTaint` / `_analyze_fw2_with_branches`）**：复用既有 `OperatorKind.OR`（不额外引入 `COND_ALT`），在复合句 AST 上精确定位 `S3` 偷渡或 `[U]` 污染所在分支，避免误染干净兄弟分支。
- **句法增强**：`parser.py` 将 `否则` 真实归约为 `(IMPLIES P A) AND (IMPLIES (NOT P) B)`（`fouze_iff_not_then`）；支持多层否定（`彼不以为不真`、`非不稳`）与耦合纤维上的非布尔精确数值/序比较（`>` / `>=` / `<` / `<=` / `!=` / `==`）；将 `常@恒/频/纲` 与 `28` 个 `F5_TEMPORAL_LEXICON` 接入 Firewall 1（`S2` 有限窗口监测永不蕴涵 `S1` 永恒定律，`验 ⊭`）；按 `PositionalShiftMode` 合成 `名动/意动/使动`；覆盖 `M5.3` 模块污点与全句中文 `S1/S2/S3/U` 对抗样本（`E-FW2-TAINT-DROP`、`E-FW2-SMUGGLE`、`E-READ-IMPORT`）。

### 10.3 支柱三：三表层 100% 骨架对齐与 `daoli lsp` `0.2.0`

- **三表层全量对齐（[`daoli-elab/src/surface.rs`](../../daoli-wasm/crates/daoli-elab/src/surface.rs)）**：`keyword_of` 补齐与 `SURFACE_ENTRIES` 一一对应的 14 个中文骨架词（`愿景`、`解读`、`形式锚`、`其中`、`命题`、`施用`、`同反`、`重写`、`统一`、`设`、`型类`、`机算`、`既得`、`等链`），**对冻结的 `daoli-goal` 零改动**；`daoli-wasm/tests/run_all.mjs` 第 22 段补入 `"cgg"` 标签，[`test_elab_wasm.mjs`](../../daoli-wasm/tests/test_elab_wasm.mjs) 与 [`test_web_ide_v1.mjs`](../../daoli-wasm/tests/test_web_ide_v1.mjs) 独立验证 `文` / `中文骨架` / `EN ASCII` 三表层的解析、繁饰与内核重放。
- **`daoli/lsp.py` `0.2.0` 与 [`tools/vscode-daoli/`](../../tools/vscode-daoli/extension.js)**：保留全部 13 个 `__all__` 导出与既有能力，读取 `initializationOptions.school` / `DAOLI_SCHOOL`（经 `normalize_school_name` 统一映射），支持 `workspace/didChangeConfiguration` 动态流派切换并重发全文档诊断；`textDocument/hover` 显示当前流派、`Op 13` 动词模式与 `Op 14` 展开定理摘要；新增自定义请求 `daoli/verifyKernel` 接入光标处内核实时核验并绑定至 VS Code 命令 `daoli.verifyKernel`。

### 10.4 支柱二：`daoli-cgg` Op `14`（见道动力学四定理）与端到端联动（`Stage v7b`）

在不改动彼时冻结的 `PRC9` v1.0 `daoli-kernel`（`155,753 B`；注：`PRC10` 已升级并冻结为 v1.1 `178,251 B`，见第十一节）任何一字节的前提下，[`daoli-wasm/cgg/daoli-cgg/src/unfolding_cert/mod.rs`](../../daoli-wasm/cgg/daoli-cgg/src/unfolding_cert/mod.rs) 实现并在 `lib.rs` 注册 **`Op 14`（`execute_verb_transition_cert_op`）**（`daoli-cgg-wasm/src/lib.rs` 零改动）：

1. **前置护栏顺序（同 Op 12/13）**：
   - `cgg-wall3-v1` 语法与资源有界校验（节点 `<= 64`、耦合 `<= 128`、轨迹边 `<= 256`，全精确整数/有理数）；
   - **Firewall 2（`REJECTED_FW2`）**：`S3`/`U` 携带非空 `lean_anchors` 在入核前即拒收；
   - **Rule 2（`UNDECIDED_UNMAPPED_YET`）**：存在 `unmapped_slots` 或 `依然未知` 槽位时保持开放不认证；
   - **Wall 4 不可判定边界（`WALL_UNDECIDABLE_DELEGATE`）**：遇 `unbounded: true`、无界量词或超限图，返回 `delegate_to: "host_lean_only"`；
   - **`[U]` 读法隔离（`REJECTED_READING_U`）**。
2. **复用 `cgg_prelude_decls`（`ConstId 1..=34`）+ `id >= 100` 构造 `"DCERT\x01"` 并在 `daoli-kernel` 中机械核验四条见道定理**：
   - `thm_unfolding_step`：有穷展开步进在满足前提时给出 `And PreHold (StepWitness s_pre s_post)`（`admissible`），前提不满足时给出 `PreHold -> Empty`（`precondition_blocked`）；
   - `thm_uncoupled_invariance`：在显式分离且无因果路径前提下证明未耦合局域保持不变（`uncoupled_invariant`）；重叠或耦合输入在内核前/内核中拒收（`REJECTED_COUPLED_LOCUS`）；
   - `thm_conditional_non_disturbance`：仅当 `Coupling.disturbance == []` 时证明零反冲不变性（`zero_disturbance`）；若存在反冲却声明 `claim_non_disturbance: true`，则以 `CGGEq.rec + UBool.rec` 构造反例见证并拒收（`REJECTED_BACKACTION_PRESENT`）；否则输出建设性扰动见证（`performative_backaction`）；
   - `thm_open_future_or_capture`：以 **`QNode.rec` 有穷构造子逐一分案策略**避开有环轨迹（如 `q2 -> q2`）上的结构递归终止拒绝，在分支 A 证明 `open_future`（`AG EF` 可达存活节点见证），或在分支 B 复用 `CONST_CLOSED`（`CGGClosed`）证明 `post_fixed_capture`（`自盲吸锁` 封闭陷阱与 `Disjoint InBasin Viable`）。
3. **Python 差分、CLI 与离线 IDE v2**：
   - [`bridge_cgg.py`](bridge_cgg.py) 提供纯 Python oracle（`oracle_verify_verb_transition_op14`）、`OP14_THEOREM_TARGETS`、`unfolding_trajectory_to_cgg_spec`、`verify_verb_transition_via_cgg_wasm` 与 `differential_check_verb_transition_wasm`；`daoli/wasm_dispatch.py` 注册 `CGG_VERB_TRANSITION_OP = 14` 与 `call_cgg_verb_transition_cert`；
   - [`bridge_target_b.py`](bridge_target_b.py) 新增 `inspect_unfolding_couplings`、`situation_to_unfolding_trajectory` 与 `export_unfolding_correspondence`（接入 `export_to_target_b_claim`）；
   - [`cli.py`](cli.py) / `daoli/daoli_cli.py` 打通 `daoli zh-judge --verify-kernel`（支持 `--situation`/`--spec`/`--trajectory`/`--export-lean`/`--claim-non-disturbance`/`--json`）与 `daoli zh-verify-transition`；[`daoli/lsp.py`](../lsp.py) `0.2.0` 的悬停（`SentenceAnalysis.op14_summary`）与 `daoli/verifyKernel` 同步接入 `Op 14` 摘要与 `lean4`；
   - 离线 `见道` IDE v2（[`daoli-wasm/web/`](../../daoli-wasm/web/README.md)）：`worker.mjs` 自动识别 `Op 14` 载荷并汇总 `lean4` 导出，`examples.mjs` 新增 3 个可直证中文骨架示例与 3 个 `Op 14` 轨迹示例（`AG EF`、`自盲吸锁`、反冲拒收），`viz.mjs` 绘制 `UnfoldingState` 局域与内生耦合 SVG、`QNode` 可达/吸锁轨迹 SVG、4 定理台账与 0-公理 Lean 4 预览/复制/下载。所有裁决恒带 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`（`验 ⊭`）。

---

## 十一、`PRC10` 统一文核、`Op 15` 纤维格图代数与 `Rule 4` 减法切流

> 下列 11.1–11.6 仅记录已落地 `main` 的 `PRC10` Checkpoint B（`HC-TRAIN-81` `@ 4828a95945f4`）与 Track 2B（`HC-TRAIN-86` `@ 684a21849627`，`_process/board/rows/PRC10.md` 审计台账，`audit-opus` Consultation #3 `CLEAN [approved-for-seal]`）实存结构；11.7 为并行在途工作指针。

### 11.1 代数 SPPF 纤维格图规格与语料

- [`FIBER-CHART-SPEC.md`](FIBER-CHART-SPEC.md) 与 157 例黄金/对抗样本语料 [`fiber_chart_157.json`](../../daoli-wasm/cgg/tests/fiber_chart_157.json)（`3,377,474 B`，零浮点，SHA-256 `474993dcd773c60eda346d9d7fda08d25abcfd491b0198cf1045e1869ec8c15d`）正式固化 **四态四律（4-Fate Lattice & 4 Laws）** 与 5 道硬化护栏：
  1. **`INTACT`（通 / 合）**：纤维交 `F(A) ⊓ F(B)` 与 `K_1..K_5` 组合，保持角色非对称性（`A ▷ B ≠ B ▷ A`，如 `蜂蜜` vs `蜜蜂`）与中性载体不误杀（`我把蛋糕分成两份，计算分数` 中 `分数` 保持 `INTACT`）；
  2. **`PROJECTED`（影 / 盲）**：`K_4.ExactSummary`（`ConstId 14` / `QuotPack`）加 `BlindnessObligation`，**仅由关系性粗粒化/排他算子（`只看`、`仅指`、`以X概全`、`偏取`、`独观`）触发**，绝不因出现中性名词（`分数`、`指标`、`系统`）静态触发；升级为 `界盲` 须伴随 `UnfoldingState` 纤维碰撞见证（`Agree s₁ s₂ ∧ P s₁ ∧ ¬ P s₂`）；
  3. **`SEVERED`（断 / 流变）**：历时固化词组（如 `应当`、`不高兴`、`东西`、`马上`、`左右`）整体绑定至 `Core.Root`（`meta.idiom_drift = true`），防止按字拆分误判为裸 `当` 或误组合为 `东 ⊗ 西`；
  4. **`OPEN_LOCUS`（开穴 / 依然未知）**：Rule 2 `如`（`假如`/`如果`/`如何`）及未登记字词保持 `OperatorKind.UNMAPPED_YET`（`has_open_locus = true`），通过布尔锁存单调向上传播，使根停在 `UNDECIDED_UNMAPPED_YET`（`kernel_verified = false`），绝不作死字删去。

### 11.2 `Op 15` 纤维格图引擎

- [`daoli-wasm/cgg/daoli-cgg/src/fiber_chart/mod.rs`](../../daoli-wasm/cgg/daoli-cgg/src/fiber_chart/mod.rs) 与 [`lower_sem_expr.rs`](../../daoli-wasm/cgg/daoli-cgg/src/fiber_chart/lower_sem_expr.rs) 实现 `#![no_std]`、`#![forbid(unsafe_code)]`、零浮点、零外部导入的 SPPF 纤维格图引擎：
  - 资源与安全硬上界：`MAX_SENTENCES = 64`、`MAX_CLAUSE_TOKENS = 128`、`MAX_AST_DEPTH = 64`、`MAX_STATES_PER_SPAN = 256`（超出第 257 态显式锁存 `UNDECIDED_BUDGET_OVERFLOW`，不静默剪枝）；
  - 多根歧义保留与饱和计数：`parse_count` 与 `parse_count_saturated` + 4-Fate `OR` 分支，保留竞争读法（如 `AMBIGUOUS_MULTI_PARSE`）；
  - 古典句法与查表：`者...也`（`DEF_EQ`）、`互文`、`DANG_SAFE_WORDS` / 多纤维 `当` 查表（`PRC10` 锁期原报 `E-FW2-DUAL-BARE`，已随 SSOT 零词禁多纤维规范定标为 `OPEN_LOCUS` / `OPEN-LOCUS-MULTI-FIBER`）、平衡树折叠与结构 `AstHash` 去重；
  - `PRC10` 落地审计台账：`157/157` 黄金用例 + `256` 捕获上界 + Consultation #3 触发矩阵全过（`< 50 ms`）。

### 11.3 `parser.py` 瘦身重构

- [`parser.py`](parser.py) 切换为无状态的 `Op 15` WASM 客户端与 AST 水化器：序列化词表叠加层并调用 `daoli_cgg_wasm` Op `15`，将返回 JSON 水化为不可变 `SemExpr` 与结构化 `ParseDiagnostic`。
- `ParseResult` 显式暴露 `status`、`kernel_admissible`、`has_open_locus`、`projected_triggered`、`severed_present`、`parse_count` 与 `parse_count_saturated`。

### 11.4 `Op 14` 独立目标加固

- [`daoli-wasm/cgg/daoli-cgg/src/unfolding_cert/goals.rs`](../../daoli-wasm/cgg/daoli-cgg/src/unfolding_cert/goals.rs) 新增证明无关的 `build_independent_goal_bundle`（`GOAL_ROOT_ID = 10_000`）；
- `verify_cert_against_goal_bytes` 即使在调用方提供 `goal_dcert` / `goal_sha256` 时也恒定对照独立降维目标进行核验，阻断目标掉包或降级；
- 加固 `CGGEq.rec` 非空传输与 Theorem 3 中 `ULocus.rec` 的局域敏感性（Rule 1 按 `preCheck` / `Or` 析取范围校准）；[`op14_kernel_proofs.rs`](../../daoli-wasm/cgg/daoli-cgg/tests/op14_kernel_proofs.rs) 覆盖 `7/7` 负向篡改/掉包/伪造 `Eq.refl` 测试（引自 `PRC10` 落地审计台账）。

### 11.5 SSOT、持久宿主与冻结 TCB 升级

- **SSOT 与不重叠编码**：[`spec/`](../../spec/daoli_lexicon.json) 作为单一真相源，由 [`tools/daoli_spec_gen.py`](../../tools/daoli_spec_gen.py) `--check` 守护与 `#![no_std]` crate [`daoli-spec`](../../daoli-wasm/crates/daoli-spec/Cargo.toml) 及不重叠三段 `ConstId` Band 0/1/2 的一致生成。
- **持久 WASM 宿主**：[`daoli-wasm/runtime/daoli_host.mjs`](../../daoli-wasm/runtime/daoli_host.mjs) + [`daoli/wasm_client.py`](../wasm_client.py) 提供零外部导入、零浮点、NDJSON stdio 持久实例与批量模式。
- **冻结 `daoli-kernel` v1.1 升级**：由 `PRC9` v1.0（`155,753 B`）升级并重新冻结为 **`daoli-kernel` v1.1（实测 `178,251 B`，`0` 导入、`0` 浮点，SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`）**，包含 K-out/eta-out、传递锥 FW2 `S1` 干净导出门、`level_eq` 快路径、迭代式惰性 delta（+ PI-before-App + `E-LIMIT` 传播）、`128 MiB` arena（`op 5`/`op 6` `1 GiB` 上限）；`PRC10` 台账记录 [`dcert_referee.py`](../../daoli-wasm/referee-py/dcert_referee.py) 在 `wasm32` 上对齐 `516/519` L0 定理 + `774/774` 定义。
- **`daoli_cgg_wasm.wasm` 与自举制品**：当前 `main` 实测 `daoli_cgg_wasm.wasm` 为 **`1,306,054 B`**（SHA-256 `77b1fa02a85b29f9771a23714c924d183e20ba1a33fa9beef34662f1aaf5e592`，`0` 导入、`0` 浮点）；`PRC10` 台账记录 `wen-stage2.wasm == wen-stage3.wasm == 92,012 B`。

### 11.6 `Rule 4` 减法与切流

- [`daoli/unified_compiler.py`](../unified_compiler.py) 的 `parse_surface`、`check_expr`、`print_surface` 等入口全部切由 `daoli_cgg_wasm`（`Op 1..15`）直接支撑，消除了全部活体 `cgg_reference` 导入。
- 按 `AGENTS.md` Rule 4 正式退役 `cgg_reference.py`、`projection_audit.py`、`unified_reverify_cgg4.py` 及其垫片，以及 5 个旧 `unify` 子命令（`audit-prose`、`boundary-words`、`boundary-check`、`trace-audit`、`reverify-cgg4`）；退役源码完整保留于 `refs/salvage/prc10-retired-parsers-20261206`（`af391f1ac9df`）。

### 11.7 接续指针（在途，非本节已落地内容）

- **`PRC10` Track 2A+2C（`07e09017`）**：`DaoliDSL` `MetadataExt`/中文战术、带外 `Lean -> DCERT` 三级普查（`tools/lean_to_dcert/`）、VS Code `0.3.0` `.wen` 侧伴与对齐信号总线（`daoli/alignment_bus.py` `daoli-obs-v1`）/离线 IDE v2 `[op15_live]` 正随合并列车合流。
- **`PRC11` Wave 1（`_process/board/rows/PRC11.md`）**：Living Wen（`OPEN_LOCUS` 交互式分层安全 `OverlayLexicon` 与 `daoli/lsp.py` `codeAction`）、`Op 14` 真实 `support_flows`/`fiber_map` 与分支分离证成、`daoli_core_wasm` `op 7` 统一步进器并退役 `daoli/prc_runtime.py`，以及生产 WASM 矩阵与 `Dump.lean` 覆盖闭环。
- **SSOT / `daoli-elab` / `daoli-goal` 零词禁多纤维同步**：`spec/{daoli_lexicon,wen_atoms,wenli_naming_tree}.json`、`daoli-glyph-dag.json`、`daoli-elab` 与 `daoli-goal` 已落地零词禁多纤维映射（`当且仅当` → `Sym::Iff`、`莫` 释放出 `banned_nicknames`、裸歧义走 `缺 / MetaFork / OPEN_LOCUS` 或 `E-ELAB-UNKNOWN-IDENT`、FW2 仅在语义/污点层拦截），全链路统一朝向同一 SSOT 消除词禁。
