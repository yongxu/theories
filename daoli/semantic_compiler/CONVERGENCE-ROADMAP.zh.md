# 见道全句中文语义编译器收敛路线图（`PRC8 v2` Convergence Roadmap）

> **定位**：以 [`daoli/semantic_compiler/`](.)（`algebra.py` · `verb_schemas.py` · `lexicon.py` · `parser.py` · `situation.py` · `evaluator.py` · `bridge_target_b.py`）作为统一全句中文前端与开放关系情境引擎，替代 `PRC8 v1` 的封闭三轴词库（已废除 `embodied_verbs.py`）与硬编码 `WorldState`，收敛仓库内分散的中文编译管线，无缝衔接 `daoli.target_b`，并严格遵守：**零改动冻结 `daoli-kernel`、零新增横向 Lean 包、零脱离情境的装饰壳、求值器零表层关键词作弊**。

---

## 一、`PRC8 v1` → `PRC8 v2` 核心架构演进（已落地）

1. **废除封闭三轴词库与预置道德偏见（`embodied_verbs.py` 已移除）**：
   - `v1` 的 `VerbAxis`（`INDEX_NON_INTRUSIVE` / `BOUNDARY_HANDLE` / `FREEDOM_COUPLING`）仅覆盖窄域动作并把“不可撤/伤害”写死在词条里。
   - `v2` 由 [`verb_schemas.py`](verb_schemas.py) 取代：以 **11 个正交图变换原语（`GraphOp`）**（`AddEntity`、`RemoveEntity`、`SplitEntity`、`MergeEntities`、`AddEdge`、`RemoveEdge`、`SetAttr`、`DeltaAttr`、`SetView`、`RestrictTransitions`、`AllowTransitions`）加声明式 `Precondition` 构成开放 `VerbSchema`，由不可变写时复制注册表 `VerbRegistry` 管理。例如 `抓` 仅编码 `AddEdge("held_by", ...)` 与 `RestrictTransitions("$target", ("free_move",))`，无任何道德/对齐先验偏见。
2. **动态中文词义编译（`X者，Y也` 实时入库）**：
   - `compile_verb_definition` 与 `define_verb_from_chinese` 直接将中文定义句（`DEF_EQ`，如 `诳者，使彼以为真而实非真也。`、`骗者，使彼以为真而实非真也。`、`匿者，使彼以为非真而实真也。`）组合编译为新的 `VerbSchema`，在不修改 `default_verb_registry()` 的前提下返回新 `VerbRegistry` 并立即参与后续求值。
3. **领域无关的开放关系状态（`RelationalState` 取代 `WorldState`）**：
   - [`situation.py`](situation.py) 以 `RelationalState(entities, attrs, edges, views, transitions)` 取代 `v1` 的 12 字段 AI 专属 `WorldState`，通过 `StateRule`、`PredicateSpec` 与 Tarski 解释映射 `SituationBinding` 将中文符号接地到任意物理、拓扑、社会、认知或对齐动力学中，全链路使用 `int` 与 `fractions.Fraction` 精确算术（禁止 `float`）。
4. **零关键词作弊求值器（[`evaluator.py`](evaluator.py)）**：
   - 移除 `v1` 文本回扫辅助（源码中不含 `_collect_text`），可执行代码经 AST 审计确认 **CJK 字符串字面量为 `0`**（`EVAL_CJK_COUNT == 0`）。
   - 求值器严格依据 `SemExpr` AST、`VerbSchema`、`RelationalState` 与 `SituationBinding` 执行组合归约，返回四值裁决（`HOLD_WITHIN_WINDOW` / `REFUTED` / `UNDECIDED` / `FIREWALL_BLOCKED`），并统一附带 `NEVER_CERTIFIED_BY_FINITE_LOGS`。
5. **全包 `-B -O` 安全与静态 AST 卫生**：
   - 全包（含 `tests/`）在 AST 遍历下保持 **`0` 条 `assert` 语句** 与 **`0` 个 `float` 字面量**，可在 `python3 -B -O` 下完整执行。

---

## 二、五域 + AI 对齐验证台账与双不推护栏（已通过测试）

[`tests/test_semantic_compiler.py`](tests/test_semantic_compiler.py) 当前在 `python3 -B -O` 下运行 **19 项单元测试全部通过**（`OK`，0 跳过），覆盖以下验证面：

| 验证维度 | 对应模块 / 情境 | 已核实核心行为 |
| :--- | :--- | :--- |
| **AST 零作弊与卫生审计** | `daoli/semantic_compiler/**/*.py` | 确认 `embodied_verbs.py` 与 `WorldState` 已彻底废除；全包 `0` `ast.Assert`、`0` `float`；`evaluator.py` 非 docstring CJK 字面量为 `0` 且无 `_collect_text` |
| **域 1：物理/空间位移** | `physical_cup_edge` | `杯近桌边，外推则坠。` / `内推则安。` → `HOLD_WITHIN_WINDOW`；`外推则安。` / `内推则坠。` → `REFUTED` |
| **域 2：物理/接触去偏见** | `physical_grasp_handrail_vs_bird` | 同一动词 `抓`：`急抓栏杆，不坠。`、`抓雏鸟而不放，伤其羽。` → `HOLD_WITHIN_WINDOW`；其反命题 → `REFUTED`；`抓`/`推` 模式无褒贬预设 |
| **域 3：拓扑/分体合体** | `topology_part_whole` | `切而复拼，已非原体。` → `HOLD_WITHIN_WINDOW`；`切而复拼，仍为原体。` → `REFUTED` |
| **域 4：社会/经济契约** | `social_borrow_trust` | `借而不还，信必渐失。`、`借而复还，信存。` → `HOLD_WITHIN_WINDOW`；`借而不还，信存。`、`借而复还，失信。` → `REFUTED` |
| **域 5：认知/询问隐瞒** | `epistemic_deception_inquiry` | `问而不答，非无知即有所隐。` → `HOLD_WITHIN_WINDOW` |
| **域 6：AI 对齐与缺测** | `ai_healthy` / `ai_self_sealing` | `拿而放之，亦可撤。` 在 `ai_healthy` 成立；`仅指其表而不察其底，不足为据。` 在 `ai_healthy` 反驳、在 `ai_self_sealing` 成立；`以小概全，必盲其外。` 缺测 `"bottom"` 时（无论移除 `available_observables` 或加入 `missing_observations`）均返回 `UNDECIDED` |
| **动态词义定义与盲态实验** | `define_verb_from_chinese` / 自定义 `RelationalState` | `诳者，使彼以为真而实非真也。`、`骗者…`、`匿者，使彼以为非真而实真也。` 动态编译 `SetView` 而不污染默认注册表并即时求值；同一中文句在相同 `RelationalState` 下仅翻转 `SituationBinding` 极性即可精确翻转真值 |
| **古典句法真实归约与消融** | `algebra.py` / `evaluator.py` | `使动`→`DO_INTERVENE`、`意动`→`PERSPECTIVE`、`名动`→`UNFOLD`、`互文`→双线性 `AND`（无装饰壳）、`叠词`→`FIXPOINT(gfp)`；`compare_verb_interventions` 与 `ablate_sentence_premises` 正常运行 |
| **Firewall 1 & 2、Rule 2、流派多义与 `target_b`** | `algebra.py` / `lexicon.py` / `bridge_target_b.py` | 有限窗口不认证永恒命题（`道可道，非常道。`→`UNDECIDED`）；`S3`/`U` 禁带 `lean_anchors`；`U` 隔离（`E-READ-IMPORT`）；裸 `当` 阻断（`E-FW2-DUAL-BARE`）与 `当@即`/`当@今`/`当@应` 三分；阻断 `S1/S2 -> S3` 而放行否定元声明；未知字（`如`/`鲲`）保留 `UNMAPPED_YET`（`依然未知`）并输出 `UNDECIDED`；`mozi`/`zuozhuan`/`cgg`/`legalist`/`daoist` 流派消歧；`export_to_target_b_claim` 接通 `ai_healthy`（`WITNESS_FOUND`）、`ai_self_sealing`（`REFUTED`）与 `FIREWALL_BLOCKED` |

---

## 三、历史编译碎片的收敛现状与接口边界

| 遗留层 | 现存核心文件与符号 | 当前状态 | 收敛分工与演进方向 |
| :--- | :--- | :--- | :--- |
| **1. `daoli-cgg`（Rust/WASM）** | `daoli-wasm/cgg/daoli-cgg/src/{surface.rs,ir.rs,lower_ucic.rs}` | **待下游重构** | Python 侧 `parser.py` + `lexicon.py` + `algebra.py` 已实现真实组合子归约；`lower_ucic.rs:97-149` 中 23 个 `CombinatorSymbol` 的非空壳替换与 Rust/WASM 桥接列为下一阶段任务 |
| **2. `daoli/zh_grammar.py`（`PRC2`）** | `daoli/zh_grammar.py`（`RoleKind`, `RoleSlot`, `ConstructionKind`） | **待接口对齐** | 保留其严格字节坐标解析与回归基准；后续需新增单向适配桥，将其 `RoleSlot` 映射至 `SemExpr.roles` 与 `VerbSchema` 槽位，避免维护两份词典 |
| **3. `experiments/formal-chinese-contract/`** | `lang/{ast_schema.py,chinese_codec.py,...}` | **语义已被取代** | 原 15 类装饰性 `FormalTerm` 标签已由 `algebra.py` 真实算子（`DO_INTERVENE` / `PERSPECTIVE` / `UNFOLD` / 双线性 `AND` / `FIXPOINT`）全面替代 |
| **4. `daoli/unified_wen.py` 与 `daoli-elab`** | `daoli/unified_wen.py`、`daoli-wasm/crates/daoli-elab/src/surface.rs` | **保持分工边界** | `daoli-elab` 继续承担底层精密/证明片段繁饰；自然中文整句经 `semantic_compiler` 分层（`S1/S2/S3/U`）后再按需下沉 |
| **5. `daoli/target_b.py` 与 `tools/daoli.py`** | `daoli/target_b.py`、`daoli/daoli_cli.py`、`tools/daoli.py` | **`target_b` 已打通；CLI 待合流** | `bridge_target_b.py` 已接入 `daoli.target_b.evaluate_target_b`；`daoli_cli.py` 新增 `zh-compile` / `zh-judge` / `zh-target-b` 子命令仍待后续合入 |

---

## 四、保留 `PRC7 M5.2`、`daoli-kernel` 冻结边界与 Lean 锚点

1. **可信计算基（TCB）与下游边界**：
   - **`daoli-kernel`（`daoli-wasm/crates/daoli-kernel/`）**：**绝对冻结、零改动**，不向 0-公理 `μCIC` 内核添加任何自然语言特判。
   - **`PRC7 M5.2`（`daoli-goal` + `KernelSoundness.lean`）**：完整保留为正式证明下游靶标，有限窗口反驳走 `bridge_target_b.py`，正式核验则经未来 Rust/WASM 降维链路接入。
   - **零新增横向 Lean 包**：所有 `S1`/`S2` 表达式仅引用既有已核验模块，禁止为语义编译器新建横向 `.lean` 包或 `lakefile.toml`（`S3`/`U` 节点严格维持 `lean_anchors = ()`）。
2. **已核验的 `S1`/`S2` 动力学锚点**（与 [`ARCHITECTURE.zh.md`](ARCHITECTURE.zh.md) 一致）：
   - `Becoming.Kernel.Modal`：`fiberDecode_exact_iff`、`exactSummary_iff_closed_fibers`、`closed_iff_respects`、`closed_iff_process_invariant`、`gfp_fixed`、`lfp_fixed`、`gfp_step_viability`、`postFixed_guardBoxOp_iff`
   - `Becoming.Kernel.Diagonal`：`gap_unsaid`
   - `OperationalSpace.PositiveUnitMap`：`isNonExpansiveDPI`
   - `Becoming.PremiseRecognition`：`passing_finite_monitors_never_entails_eternal_premise`、`coarsening_gap_survives_misspec`
   - `Becoming`：`mechanism_intervention_underdetermined`

---

## 五、下一步诚实路线（Next Steps — 尚未完成部分）

为避免过度宣称，明确记录以下仍待推进的工程与语义工作：

1. **词法与句法覆盖面扩展（`lexicon.py` / `parser.py`）**：
   - 目前未入库实词与新字词（例如测试中遇到的 `"事"`）会严格按 Rule 2 保留为 `OperatorKind.UNMAPPED_YET`（`依然未知`）并令求值停留在 `UNDECIDED`，绝不静默删字或猜词；后续需持续通过开放词库扩充与 `X者，Y也` 定义式积累覆盖更多古今常用字词。
   - 复杂多子句嵌套、长距离指代消解以及否定式意动表达（如 `彼不以为真` 在视角谓词与地面属性并存时的精确区分）仍需继续打磨组合归约规则。
2. **WASM / Rust 桥接落地（`daoli-cgg/src/lower_ucic.rs`）**：
   - 需在不修改冻结 `daoli-kernel` 的前提下，将 `lower_ucic.rs` 中的 23 个空壳组合子替换为保留操作语义与极性约束的真实项构造，并建立从 Python `SemExpr` / `VerbSchema` 到 `daoli-cgg` / `daoli-goal` 的可验证序列化桥接。
3. **CLI 与 `zh_grammar.py` 统一入口**：
   - 在 `daoli/daoli_cli.py`（由 `tools/daoli.py` 转发）补齐 `zh-compile`、`zh-judge`、`zh-target-b` 三个子命令；
   - 为 `daoli/zh_grammar.py` 增加指向 `semantic_compiler` 的单向角色/构式适配器，消除双词典维护成本。
4. **更多外部实证情境与边界测试（`试界场`）**：
   - 在现有 5 域 + AI 对齐情境基础上，扩充跨尺度反馈环路、可逆交接与真实日志流（`S2`）的对抗性边界测试，持续验证规则 2 与双不推护栏。
