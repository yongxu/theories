# 见道全句中文语义编译器收敛路线图（`PRC8 v2` → `v3` Convergence Roadmap）

> **定位**：以 [`daoli/semantic_compiler/`](.)（`algebra.py` · `verb_schemas.py` · `lexicon.py` · `parser.py` · `situation.py` · `evaluator.py` · `bridge_target_b.py` · `bridge_zh_grammar.py` · `bridge_cgg.py` · `cli.py`）作为统一全句中文前端与开放关系情境引擎，替代 `PRC8 v1` 的封闭三轴词库（已废除 `embodied_verbs.py`）与硬编码 `WorldState`，收敛仓库内分散的中文编译管线，无缝衔接 `daoli.target_b`，并严格遵守：**零改动冻结 `daoli-kernel`、零新增横向 Lean 包、零脱离情境的装饰壳、求值器零表层关键词作弊**。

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

## 一·补、`PRC8 v3` 增量（分支 `antigravity/prc8-chinese-semantic-compiler-20261206`）

源码层面的结构说明见 [`ARCHITECTURE.zh.md`](ARCHITECTURE.zh.md) 第六节。按提交：

| 提交 | 内容 |
| :--- | :--- |
| `7072b44c93`（cli-bridge） | `bridge_zh_grammar.py`（自 `daoli.zh_grammar` 的单向角色/构式适配与并列比较）；`cli.py` 三个子命令 `zh-compile` / `zh-judge` / `zh-target-b`，注册进 `daoli/daoli_cli.py`，经 `tools/daoli.py` 转发 |
| `4bf61047dc`（core-polish） | `SituationBinding` 键自动派生临时词库（不改全局 `LEXICON`，绑定外的字仍为 `UNMAPPED_YET`）；`compile_verb_definition` 去除 `"止还"` 特判，泛化 `止 + 动作` 与使役者槽位传播；否定意动视角；新增内置 `失` |
| `edbd2d5ab8`（cgg-lower） | `daoli-cgg/src/lower_ucic.rs` 23 个占位组合子换为互异的 μCIC 类型与项体（`ConstId 1..=23`，`daoli-kernel` 零改动）及 `cgg_suite.rs` 新测试；`bridge_cgg.py` |
| 本轮复核（Claude） | 修正四处衔接缺口：① 包根 `__init__.py` 未导出 `bridge_cgg`；② `zh-judge` / `zh-target-b` 报告用的二次编译未用绑定派生词库（自定义 `--spec` 域的已绑定字被误报为 `依然未知`，`zh-target-b` 所见与 `zh-judge` 不一致）——新增公开 `derive_binding_lexicon` 并接入 CLI；③ `bridge_cgg` 与 `bridge_zh_grammar` 的 11 槽角色映射互相颠倒（`target`/`recipient`），使动 `effect` 落入 `body`——改为互逆并补 `effect → result`；④ `map_fw2_error` 误判 `"[CODE] …"` 形式的异常文本，`check_cgg_fw2` 对带锚 `FW2_OFFER` 直接抛错而非报告——均已修正。新增测试见第二节 |

---

## 二、五域 + AI 对齐验证台账与双不推护栏

**运行台账（只记实际观测）**：

| 测试集 | 定义数 | 最近一次实测 |
| :--- | :--- | :--- |
| `tests/test_semantic_compiler.py`：`v2` 原有部分 | 19 | `19/19 OK`（`python3 -B -O`，`HC-TRAIN-41` 复核，见 `_process/board/rows/PRC8.md`） |
| `tests/test_semantic_compiler.py`：`v3` 新增（`TestZeroConfigUnseenDomainV3` 4、`TestNegatedPutativePerspectiveV3` 1、`TestGeneralizedVerbSchemasV3` 4） | 9 | **尚未运行**（编写会话无执行权限；期望值按源码追踪得出，首次运行可能暴露追踪误差） |
| `tests/test_cli_and_bridges.py`（CLI 11、`bridge_zh_grammar` 3、`bridge_cgg` 6） | 20 | **尚未运行**（同上） |
| `daoli-cgg/tests/cgg_suite.rs`（含 `cgg_lower_ucic_23_distinct_combinators_and_fw2_kernel_invariants`） | 18 个 `#[test]` | 本轮**未运行** `cargo test -p daoli-cgg` |

复现命令：`python3 -B -O -m unittest discover -s daoli/semantic_compiler/tests -v`；`python3 -B -O -m unittest discover -s experiments/guarded-alignment-runtime/tests -p "test_zh_grammar.py" -v`；`cargo test --manifest-path daoli-wasm/Cargo.toml -p daoli-cgg`。

`v2` 的 19 项覆盖以下验证面：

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

`v3` 新增 29 项（未运行）的待验面：

| 验证维度 | 对应测试 | 期望行为 |
| :--- | :--- | :--- |
| **零配置第 6 域 `thermodynamics`** | `TestZeroConfigUnseenDomainV3` | 不传 `custom_lexicon`：`闭阀，则过热。`、`开阀，则稳。` → `HOLD_WITHIN_WINDOW`；`闭阀，则稳。`、`开阀，则过热。` → `REFUTED`；全局 `LEXICON` 前后相等；`鲲。`、`闭鲲，则稳。` → `UNDECIDED` 且含 `unmapped_yet:鲲`；全包及 `daoli_cli.py`、`tools/daoli.py` `0` `assert` / `0` `float`；`evaluator.py` `0` 非 docstring CJK、`0` `_collect_text`；包根导出 `bridge_cgg` / `bridge_zh_grammar` / `cli` 与 `derive_binding_lexicon` |
| **否定意动** | `TestNegatedPutativePerspectiveV3` | 定义 `诳` 后 `甲诳彼，则彼不以为真。` → `REFUTED`，`甲诳彼，则彼以为真而实非真。` → `HOLD_WITHIN_WINDOW`；未定义时 `诳` 为 `依然未知` → `UNDECIDED` |
| **定义式泛化** | `TestGeneralizedVerbSchemasV3` | `verb_schemas.py` 不含 `止还`；`遮`、`夺`、`劫`、`禁`（及否定 `纵者，不止动也。` → `AllowTransitions`）的编译效果与 `apply_verb` 后的关系状态 |
| **CLI** | `TestZhCompileCli` / `TestZhJudgeCli` / `TestZhTargetBCli` / `TestToolsDaoliSubprocess` | 三流派结构；`--define`；`--compare-zh-grammar`；内置情境与 `Fraction` JSON 规格（`2.5` → `5/2`）；`--ablate`（`observable:bottom` 为必要前提）；`--compare-verbs`；退出码 `0`/`3`/`4`/`2`；`-B -O` 子进程经 `tools/daoli.py` |
| **`bridge_zh_grammar`** | `TestBridgeZhGrammar` | 角色投影、`map_zh_grammar_roles`、`check_verb_schema_role_alignment`、经典句并列比较；`daoli/zh_grammar.py` 文件哈希与映射表前后不变 |
| **`bridge_cgg`** | `TestBridgeCgg` | `ConstId 1..23` 与 Rust `of_const_id` 表逐一对应；`S1/S2/S3/U` 线格式；`S3`/`U` 节点 `lean_anchors == []`；FW2 偷渡 / 否定元声明 / `U` 导入的错误码；`依然未知` 保留；`Fraction` 精确序列化与 `float` 拒收；角色收缩与 `bridge_zh_grammar` 互逆 |

---

## 三、历史编译碎片的收敛现状与接口边界

| 遗留层 | 现存核心文件与符号 | 当前状态 | 收敛分工与演进方向 |
| :--- | :--- | :--- | :--- |
| **1. `daoli-cgg`（Rust/WASM）** | `daoli-wasm/cgg/daoli-cgg/src/{surface.rs,ir.rs,lower_ucic.rs}` | **23 个组合子已换为互异 μCIC 项（`edbd2d5ab8`）；Python→Rust 往返未接通** | `bridge_cgg.py` 产出 `cgg-wall3-v1` 线格式并与 Rust `ConstId` 表对齐，但 Rust 侧尚无读取该线格式的入口，Python `SemExpr` 未经 `compile_and_verify_kernel` 往返 |
| **2. `daoli/zh_grammar.py`（`PRC2`）** | `daoli/zh_grammar.py`（`RoleKind`, `RoleSlot`, `ConstructionKind`） | **单向适配已建（`bridge_zh_grammar.py`）** | `zh_grammar.py` 零改动；其 `RoleSlot`/`CggRoleSlot` 经适配桥映射至 `SemExpr.roles` 与 `VerbSchema` 槽位；两份词典并存的问题尚未消除（适配而非合并） |
| **3. `experiments/formal-chinese-contract/`** | `lang/{ast_schema.py,chinese_codec.py,...}` | **语义已被取代** | 原 15 类装饰性 `FormalTerm` 标签已由 `algebra.py` 真实算子（`DO_INTERVENE` / `PERSPECTIVE` / `UNFOLD` / 双线性 `AND` / `FIXPOINT`）全面替代 |
| **4. `daoli/unified_wen.py` 与 `daoli-elab`** | `daoli/unified_wen.py`、`daoli-wasm/crates/daoli-elab/src/surface.rs` | **保持分工边界** | `daoli-elab` 继续承担底层精密/证明片段繁饰；自然中文整句经 `semantic_compiler` 分层（`S1/S2/S3/U`）后再按需下沉 |
| **5. `daoli/target_b.py` 与 `tools/daoli.py`** | `daoli/target_b.py`、`daoli/daoli_cli.py`、`tools/daoli.py` | **`target_b` 已打通；CLI 已在本分支合流（未落主）** | `bridge_target_b.py` 接入 `daoli.target_b.evaluate_target_b`；`zh-compile` / `zh-judge` / `zh-target-b` 已注册进 `daoli_cli.py`。注意 `export_to_target_b_claim` 只用句子选择 `open_future` / `quotient` 模式，判定对象是整个情境；单状态情境一律 `UNDECIDED` |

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

0. **先跑一次 `v3` 验证**：第二节台账中 29 项新 Python 测试与 `cargo test -p daoli-cgg` 均未运行；任何红项先单独重跑区分负载超时，再判断是实现缺口还是测试期望的追踪误差。
1. **词法与句法覆盖面扩展（`lexicon.py` / `parser.py`）**：
   - 目前未入库实词与新字词（例如测试中遇到的 `"事"`）会严格按 Rule 2 保留为 `OperatorKind.UNMAPPED_YET`（`依然未知`）并令求值停留在 `UNDECIDED`，绝不静默删字或猜词；后续需持续通过开放词库扩充与 `X者，Y也` 定义式积累覆盖更多古今常用字词。绑定派生词库只解决“情境里已绑定的字”，不替代词库本身。
   - 复杂多子句嵌套与长距离指代消解仍需继续打磨。否定意动的单句形式（`彼不以为真`）已有测试，但 `彼以为不真`（视角谓词内否定）与地面属性并存时的区分尚无测试。
   - 待定语义：`劫者，使彼止还也。` 现编为封锁 `$target` 的 `free_return`（与内置 `夺` 同形）；“彼止还”的受止者是否应为受使者 `$recipient`，需要一个能区分两者的情境来裁定。
2. **Python → Rust 往返（`bridge_cgg.py` ⇄ `daoli-cgg`）**：
   - 为 `cgg-wall3-v1` 线格式在 `daoli-cgg` 增加读取入口，使 Python `SemExpr` / `VerbSchema` 经 `lower_ucic.rs` 与 `compile_and_verify_kernel` 由冻结 `daoli-kernel` 检查，并以差分测试对照 Python 侧 FW2 / Rule 2 判定。
3. **`PRC7` 移交的 `M5.3`–`M5.5`（定义见 [`DAOLI-WEN-FULL-MAP.md`](../../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md) §5.2，本分支均未触及）**：
   - `M5.3`：`daoli-elab` 多文件模块 `引`（拓扑 DAG、`.dcert` 缓存、跨模块污点单调）、`构/类/例`、经 `daoli-smt` 的 `算` 及 `化/得/链`；
   - `M5.4`：`daoli-wasm/wen-compiler/` Stage 2 自举追平（`wen-stage2.wasm == wen-stage3.wasm`）；
   - `M5.5`：`daoli lsp`、本地 VS Code 插件、离线 `见道` IDE v2 与真人盲读（未实测不记分）。
   - 与本编译器的接缝待定：`semantic_compiler` 的 `S1/S2/S3/U` 分层与 `bridge_cgg` 线格式如何进入 `M5.3` 的模块污点与 `M5.5` 的悬停信息。
4. **更多外部实证情境与边界测试（`试界场`）**：
   - 在现有 5 域 + AI 对齐 + `thermodynamics` 情境基础上，扩充跨尺度反馈环路、可逆交接与真实日志流（`S2`）的对抗性边界测试，持续验证规则 2 与双不推护栏。
