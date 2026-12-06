# 见道全句中文语义编译器收敛路线图（`PRC8 v2` → `v6` Convergence Roadmap）

> **收敛状态（`PRC8 v6`）**：`v2`（`d9b8e71955`，`HC-TRAIN-41`）、`v3`（`9dd4eea06e`，`HC-TRAIN-45`）、`v4`（`b4257dd64b`，`HC-TRAIN-48`）与 `v5`（`8e57c04446`，`HC-TRAIN-51`，独立审计 `4d71e334` PASS）已落本地 `main`。`v6` 收束 `PRC7` 移交的最后两项：`M5.4`（Stage 2 自举追平）与 `M5.5`（本地 VS Code 插件 [`tools/vscode-daoli/`](../../tools/vscode-daoli/README.md) 与离线 `见道` IDE v2 [`daoli-wasm/web/`](../../daoli-wasm/web/README.md)）。`v6` 的实测台账在合并后由协调者记入第二节；本页不预记任何未实测的数字。真人冷读盲评仍为 **`awaiting_human_run`**（见第五节第 5 条）。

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

## 一·补二、`PRC8 v4` 增量（已落地：`b4257dd64b`，`HC-TRAIN-48`；下表“本分支”指当时的工作分支）

源码层面的结构说明见 [`ARCHITECTURE.zh.md`](ARCHITECTURE.zh.md) 6.2、6.3、6.5、6.6 与第七节。按部件：

| 部件 | 内容 | 状态 |
| :--- | :--- | :--- |
| `verb_schemas.py` · `compile_verb_definition` | `止` 的被止动作归于显式受使者（`_CAUSEE_ACTOR_SLOTS`）：`劫者，使彼止还也。` → `RestrictTransitions("$recipient", ("free_return",))`；无受使者的 `禁者，止动也。` 仍为 `$target`。裁定了 `v3` 第五节记下的待定语义 | 已在本分支实现 |
| `evaluator.py` · `PERSPECTIVE` | 内层否定视角 `彼以为不真`：逐层剥开 `view` 槽内的 `NOT` 并翻转 `expected_view` | 已在本分支实现 |
| **Rust `cgg-wall3-v1` 消费者** | `daoli-cgg/src/wire_v1.rs::execute_wire_op`，在 `lib.rs` 注册为 Op `12`：校验 → 独立 FW2 重判 → Rule 2 → `[U]` 隔离 → `lower_ucic` → `"DCERT\x01"` → `daoli_kernel::verify_dcert_against_goal_bundle`（`daoli-kernel` 零改动）；`cgg_suite.rs` 新增 4 个 `op12_wire_*` 用例 | **已在本分支交付**（取代 `v3` 的“Rust 侧尚无读取入口”） |
| `bridge_cgg.py` 往返入口 | `invoke_cgg_wasm_op`（零导入校验、`parse_float=Fraction`）、`verify_expr_via_cgg_wasm`、`python_cgg_verdict`、`differential_check_cgg_wasm` | 已在本分支交付 |
| `cli.py` / `daoli_cli.py` | `zh-compile --verify-kernel`（`kernel_verification` 报告；`0` 通过且一致、`4` 拒收或不一致、`2` 环境不可用）；`lsp` 子命令 | 已在本分支交付 |
| **`daoli lsp` 基础实现** | `daoli/lsp.py`：JSON-RPC 2.0 + LSP 分帧，生命周期与错误码，UTF-16 位置，文档局部 `X者，Y也` 注册表下的诊断（FW2 → Error，Rule 2 `依然未知` → Information），四段 Markdown 悬停，文档符号（定义 `Function 12`，断言 `Variable 13`） | **已在本分支交付**（仅服务器本身；编辑器插件见第五节） |
| 测试 | `tests/test_semantic_compiler.py`：更新 `test_jie_halts_return_and_jin_halts_motion`（`$recipient` + 多实体），新增 `test_inner_negated_putative_yiwei_bu_zhen`；新文件 `tests/test_v4_roundtrip_and_lsp.py`（13 项：`TestV4CggWasmOp12Roundtrip` 7、`TestV4DaoliLspJsonRpc` 4、`TestV4CodeHygiene` 2） | **已在 `-B -O` / Cargo / WASM 下实测全通**（见第二节台账） |

---

## 一·补三、`PRC8 v5` 增量（已落地：`8e57c04446`，`HC-TRAIN-51`，独立审计 `4d71e334` PASS）

源码层面的结构说明见 [`ARCHITECTURE.zh.md`](ARCHITECTURE.zh.md) 第八节。

| 部件 | 内容 | 状态 |
| :--- | :--- | :--- |
| **`daoli-cgg` Op `13`** | [`wire_v1.rs`](../../daoli-wasm/cgg/daoli-cgg/src/wire_v1.rs)`::execute_verb_schema_wire_op` 读取 `verb_schema_to_cgg_spec` 规格：语法（11 个 `GraphOp`、`Precondition`、精确 `"p/q"` 有理数）→ FW2（`S3`/`U` 带 `lean_anchors` → `REJECTED_FW2`）→ Rule 2（未知或空槽 → `UNDECIDED_UNMAPPED_YET`）→ `[U]` 隔离 → 义务/效果签名降到 `CGGExpr` → `cgg_checker` → `daoli-kernel` DCERT；`bridge_cgg.py` 新增 `verify_verb_schema_via_cgg_wasm` / `differential_check_verb_schema_wasm` | 已落地（取代 `v4` 的“`VerbSchema` 尚无 Rust 侧消费者”） |
| **Op `12` `cgg_checker` 一元修正** | 一元/零元应用（`PRED`、`VERB_ACTION`、`DO_INTERVENE` 至多一个操作数）改降为 `K1.App` 的 `RoleApp`（`patient` 槽），不再降为 `Unfold`；`若开，则流` 等句在 `cgg_checker` 与内核两侧一致通过，显式 `UNFOLD` 作用于 0 阶载体仍报 `E-CGG-ILL-TYPED` | 已落地 |
| **`M5.3`（`daoli-elab` / `daoli-elab-wasm`）** | [`module_graph.rs`](../../daoli-wasm/crates/daoli-elab/src/module_graph.rs) 多文件 `引` 拓扑 DAG 与 `.dcert` 摘要缓存（篡改 → `E-CACHE-CORRUPT`，环 → `E-MODULE-CYCLE`，跨模块污点单调 → `E-FW2-TAINT-DROP` / `E-READ-IMPORT`）；`构`/`类`/`例`（实例歧义与深度墙）；[`smt_bridge.rs`](../../daoli-wasm/crates/daoli-elab/src/smt_bridge.rs) 经不受信 `daoli-smt` 的 `算`（反模型与开放 `DNat` → `WALL_UNDECIDABLE_DELEGATE`）；`化`/`得`/`链`；`daoli prove --entry/--cache-file/--emit-cache/--guitu` | 已落地 |
| 实测（照录 `HC-TRAIN-51` 与 `4d71e334` 审计） | Cargo `101/101`（`daoli-kernel`/`daoli-goal`/`daoli-smt`/`daoli-elab`/`daoli-cgg`）；`run_all.mjs --only 12,14,21,21b` PASS（elab/内核重放 `56/56`、SMT `13/13`、CGG `6/6`）；`daoli/semantic_compiler/tests` `69/69` OK；`test_zh_grammar.py` `24/24` OK；`verify_wall3_fixed_point.py --census-only` `passed` | 列车内与本地 `main` 均通过 |

---

## 一·补四、`PRC8 v6` 增量（`M5.4` + `M5.5`，收敛轮）

| 部件 | 内容 | 状态 |
| :--- | :--- | :--- |
| **`M5.4`：Stage 2 自举追平** | `daoli-wasm/wen-compiler/` 的 Stage 2 与 Stage 3 产物逐位一致（`wen-stage2.wasm == wen-stage3.wasm`），见 [`DAOLI-WEN-FULL-MAP.md`](../../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md) §5.2 | `v6` 并行通道交付；实测回执由 `v6` 合并台账记录 |
| **`M5.5`：本地 VS Code 插件** | [`tools/vscode-daoli/`](../../tools/vscode-daoli/README.md)：零 npm、只用内置 `vscode` / `child_process` / `path` 的 `extension.js`，以 `Content-Length` 分帧的 JSON-RPC 2.0 驱动 `<python> -B -O tools/daoli.py lsp --stdio`（`initialize`/`initialized`、全量 `didOpen`/`didChange`/`didClose`、`hover` → `MarkdownString`、`documentSymbol` → `DocumentSymbol`、`publishDiagnostics` 严重度 `1/2/3/4` → `Error/Warning/Information/Hint`、`daoli.restartLsp`、`shutdown`/`exit` 清理）；TextMate 语法覆盖 `[S1]…[读]` 层级标签、`文`/中文/EN 声明与战术（含 `M5.3`）、古典虚词、整数与 `p/q`、字符串与注释；本地安装为符号链接 | `v6` 本通道交付；`node --check` 与编辑器实测待合并台账 |
| **`M5.5`：离线 `见道` IDE v2** | [`daoli-wasm/web/`](../../daoli-wasm/web/README.md)：新标签 `语 · Semantic CGG`（Op `12` / Op `13`，扁平载荷按 `kind` 或形状自动选 op，或 `{ op, payload }`）；`证` 标签接受 `M5.3` 单源与 `{ entry, modules, cache?, guitu? }` 多模块 `引` 信封（`module_order`、`goal_origin`、可复用 `cache`，入口 DCERT 由独立 `daoli-kernel` 重放）；三表层投影加 `M5.3` 关键词，`引` 按位置区分顶层 `import`/`导入` 与块内 `intro`；`copy_wasm.mjs` 将 `daoli_cgg_wasm` 改为必需；页面 `<meta>` 与服务头同为 `default-src 'self'`；`tests/test_web_ide_v1.mjs` 保留全部 v1 断言并加 v2 断言 | `v6` 本通道交付；`run_all.mjs` 第 22 段实测待合并台账 |

---

## 二、五域 + AI 对齐验证台账与双不推护栏

**运行台账（只记实际观测）**：

| 测试集 | 定义数 | 最近一次实测 |
| :--- | :--- | :--- |
| `tests/test_semantic_compiler.py`（`v2` 19 项 + `v3` 新增 9 项） | 28 | **`28/28 OK`**（`python3 -B -O -m unittest discover -s daoli/semantic_compiler/tests -v`，共 48 项全过，`0` skipped） |
| `tests/test_cli_and_bridges.py`（CLI 11、`bridge_zh_grammar` 3、`bridge_cgg` 6） | 20 | **`20/20 OK`**（同上，`48/48 OK`，`1.221s`） |
| `experiments/guarded-alignment-runtime/tests/test_zh_grammar.py` | 24 | **`24/24 OK`**（`python3 -B -O -m unittest ...`，`1.423s`） |
| `daoli-cgg/tests/cgg_suite.rs`（含 `cgg_lower_ucic_23_distinct_combinators_and_fw2_kernel_invariants`） | 18 个 `#[test]` | **`18/18 passed`**（`cargo test --manifest-path daoli-wasm/Cargo.toml -p daoli-cgg`，`0.37s`） |

以下为 `v4` 最终合并编辑后协调者实测通过的完整运行台账（严格 `-B -O` / `EXACT_LEAN=0`）：

| 测试集（`v4`） | 定义数 | 最近一次实测 |
| :--- | :--- | :--- |
| `tests/test_semantic_compiler.py`（`v3` 28 项 + `v4` 1 项并更新 `劫`） | 29 | **`29/29 OK`**（与下两项合并发现共 `62/62 OK`，`3.447s`，`0` skipped） |
| `tests/test_cli_and_bridges.py` | 20 | **`20/20 OK`**（合并发现 `62/62 OK`） |
| `tests/test_v4_roundtrip_and_lsp.py`（含 `daoli_cgg_wasm.wasm` Op 12 与 `daoli lsp` stdio） | 13 | **`13/13 OK`**（合并发现 `62/62 OK`） |
| `experiments/guarded-alignment-runtime/tests/test_zh_grammar.py` | 24 | **`24/24 OK`**（`1.384s`） |
| `daoli-cgg/tests/cgg_suite.rs`（含 4 个 `op12_wire_*`） | 22 个 `#[test]` | **`22/22 passed`**（`cargo test -p daoli-cgg`，`0.33s`） |
| `daoli-wasm/tests/run_all.mjs --only 21,21b`（`daoli_cgg_wasm.wasm` + `test_cgg.py`） | Stage 21 + 21b | **`PASS`**（`926,591 B`，`0` imports，`0` floats；`test_cgg.py` `6/6 OK`） |

复现命令：`python3 -B -O -m unittest discover -s daoli/semantic_compiler/tests -v`；`python3 -B -O -m unittest daoli.semantic_compiler.tests.test_v4_roundtrip_and_lsp -v`（Op 12 用例需先构建 `daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm`；不可用时报告为环境失败而非裁决）；`python3 -B -O -m unittest discover -s experiments/guarded-alignment-runtime/tests -p "test_zh_grammar.py" -v`；`cargo test --manifest-path daoli-wasm/Cargo.toml -p daoli-cgg`。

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

`v3` 新增 29 项（均已实测通过）的验证面：

| 验证维度 | 对应测试 | 期望行为 |
| :--- | :--- | :--- |
| **零配置第 6 域 `thermodynamics`** | `TestZeroConfigUnseenDomainV3` | 不传 `custom_lexicon`：`闭阀，则过热。`、`开阀，则稳。` → `HOLD_WITHIN_WINDOW`；`闭阀，则稳。`、`开阀，则过热。` → `REFUTED`；全局 `LEXICON` 前后相等；`鲲。`、`闭鲲，则稳。` → `UNDECIDED` 且含 `unmapped_yet:鲲`；全包及 `daoli_cli.py`、`tools/daoli.py` `0` `assert` / `0` `float`；`evaluator.py` `0` 非 docstring CJK、`0` `_collect_text`；包根导出 `bridge_cgg` / `bridge_zh_grammar` / `cli` 与 `derive_binding_lexicon` |
| **否定意动** | `TestNegatedPutativePerspectiveV3` | 定义 `诳` 后 `甲诳彼，则彼不以为真。` → `REFUTED`，`甲诳彼，则彼以为真而实非真。` → `HOLD_WITHIN_WINDOW`；未定义时 `诳` 为 `依然未知` → `UNDECIDED` |
| **定义式泛化** | `TestGeneralizedVerbSchemasV3` | `verb_schemas.py` 不含 `止还`；`遮`、`夺`、`劫`、`禁`（及否定 `纵者，不止动也。` → `AllowTransitions`）的编译效果与 `apply_verb` 后的关系状态 |
| **CLI** | `TestZhCompileCli` / `TestZhJudgeCli` / `TestZhTargetBCli` / `TestToolsDaoliSubprocess` | 三流派结构；`--define`；`--compare-zh-grammar`；内置情境与 `Fraction` JSON 规格（`2.5` → `5/2`）；`--ablate`（`observable:bottom` 为必要前提）；`--compare-verbs`；退出码 `0`/`3`/`4`/`2`；`-B -O` 子进程经 `tools/daoli.py` |
| **`bridge_zh_grammar`** | `TestBridgeZhGrammar` | 角色投影、`map_zh_grammar_roles`、`check_verb_schema_role_alignment`、经典句并列比较；`daoli/zh_grammar.py` 文件哈希与映射表前后不变 |
| **`bridge_cgg`** | `TestBridgeCgg` | `ConstId 1..23` 与 Rust `of_const_id` 表逐一对应；`S1/S2/S3/U` 线格式；`S3`/`U` 节点 `lean_anchors == []`；FW2 偷渡 / 否定元声明 / `U` 导入的错误码；`依然未知` 保留；`Fraction` 精确序列化与 `float` 拒收；角色收缩与 `bridge_zh_grammar` 互逆 |

`v4` 新增与更新的验证面（**均已实测通过**）：

| 验证维度 | 对应测试 | 期望行为 |
| :--- | :--- | :--- |
| **`劫` 的受使者** | `TestGeneralizedVerbSchemasV3.test_jie_halts_return_and_jin_halts_motion` | `劫` 效果为 `RestrictTransitions("$recipient", ("free_return",))`，角色含 `recipient`；`active_target="璧"`、`active_recipient="彼"` 时只封锁 `彼` 的 `free_return`，`璧` 仍放行 |
| **内层否定意动** | `TestNegatedPutativePerspectiveV3.test_inner_negated_putative_yiwei_bu_zhen` | 定义 `诳` 后 `甲诳彼，则彼以为不真。` → `REFUTED`；`彼` 对 `实.truth` 视角为 `False` 的自定义状态上 `彼以为不真。` → `HOLD_WITHIN_WINDOW`、`彼以为真。` → `REFUTED` |
| **Op 12 内核往返** | `TestV4CggWasmOp12Roundtrip` | `外推则坠。`（`S1`）与 `道可道，非常道。`（`S2`）→ `KERNEL_VERIFIED`、`dcert_len > 0`、`const_ids` 非空；`S3` 否定元声明与 Python 期望一致；`S1→S3` 偷渡（合并污点与 `S1` 内）→ `REJECTED_FW2` / `E-CGG-FW2-TAINT`；`[U]` 根 → `REJECTED_READING_U`，`S1` 内导入 `U` → `REJECTED_FW2`；`如。`、`如是观之。` → `UNDECIDED_UNMAPPED_YET` 且 `如` 在 `unmapped_glyphs`；每例 `differential_check_cgg_wasm` 的 `agree is True`；`tools/daoli.py zh-compile 外推则坠。 --verify-kernel --json` 退出码 `0`、`python_agree is True`，`律推义。` 退出码 `4` |
| **`daoli lsp`** | `TestV4DaoliLspJsonRpc` | 内存流与 `tools/daoli.py lsp --stdio` 子进程同一会话：初始化前 `-32002`；能力含 `hoverProvider`、`documentSymbolProvider`、`positionEncoding: "utf-16"`；`当。` → Error `E-FW2-DUAL-BARE`，`鲲。` → Information（`依然未知`、`Rule 2`），同文档定义的 `遮` 不被误报；悬停含层级 `S1`、`OperatorKind`、`ConstId`、`VerbSchema`（定义行号）与 Rule 2 段；符号 `[12, 13, 13, 13]`；`didChange` 重发、`didClose` 清空；`-32601`、`-32700`；`shutdown` 后 `-32600`；`exit` 返回码 `0`；UTF-16 位置换算 |
| **卫生** | `TestV4CodeHygiene` | `daoli/lsp.py`、`bridge_cgg.py`、`cli.py`、`evaluator.py` 与该测试文件 `0` `assert` / `0` `float`；`evaluator.py` `0` 非 docstring CJK、`0` `_collect_text` |

---

## 三、历史编译碎片的收敛现状与接口边界

| 遗留层 | 现存核心文件与符号 | 当前状态 | 收敛分工与演进方向 |
| :--- | :--- | :--- | :--- |
| **1. `daoli-cgg`（Rust/WASM）** | `daoli-wasm/cgg/daoli-cgg/src/{surface.rs,ir.rs,lower_ucic.rs,wire_v1.rs}` | **23 个组合子已换为互异 μCIC 项（`edbd2d5ab8`）；`v4` 打通 `SemExpr` 往返（Op `12`），`v5` 打通 `VerbSchema` 往返（Op `13`）并修正一元 `cgg_checker`；`v6` 在离线 IDE 的 `语` 标签中直接调用两者** | `bridge_cgg.py` 产出 `cgg-wall3-v1` 线格式与 `VerbSchema` 规格；`wire_v1.rs` Op `12` / Op `13` 读取它们、独立重判 FW2 / Rule 2 / `[U]`，再经 `lower_ucic` 与 DCERT 由冻结的 `daoli-kernel` 检验；`differential_check_cgg_wasm` / `differential_check_verb_schema_wasm` 逐项对照 Python 判定 |
| **2. `daoli/zh_grammar.py`（`PRC2`）** | `daoli/zh_grammar.py`（`RoleKind`, `RoleSlot`, `ConstructionKind`） | **单向适配已建（`bridge_zh_grammar.py`）** | `zh_grammar.py` 零改动；其 `RoleSlot`/`CggRoleSlot` 经适配桥映射至 `SemExpr.roles` 与 `VerbSchema` 槽位；两份词典并存的问题尚未消除（适配而非合并） |
| **3. `experiments/formal-chinese-contract/`** | `lang/{ast_schema.py,chinese_codec.py,...}` | **语义已被取代** | 原 15 类装饰性 `FormalTerm` 标签已由 `algebra.py` 真实算子（`DO_INTERVENE` / `PERSPECTIVE` / `UNFOLD` / 双线性 `AND` / `FIXPOINT`）全面替代 |
| **4. `daoli/unified_wen.py` 与 `daoli-elab`** | `daoli/unified_wen.py`、`daoli-wasm/crates/daoli-elab/src/surface.rs` | **保持分工边界；`M5.3` 已落地（`v5`）** | `daoli-elab` 继续承担底层精密/证明片段繁饰（含 `引` 多模块、`构/类/例`、`算`、`化/得/链`）；自然中文整句经 `semantic_compiler` 分层（`S1/S2/S3/U`）后再按需下沉 |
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

1. **词法与句法覆盖面扩展（`lexicon.py` / `parser.py`）**：
   - 目前未入库实词与新字词（例如测试中遇到的 `"事"`）会严格按 Rule 2 保留为 `OperatorKind.UNMAPPED_YET`（`依然未知`）并令求值停留在 `UNDECIDED`，绝不静默删字或猜词；后续需持续通过开放词库扩充与 `X者，Y也` 定义式积累覆盖更多古今常用字词。绑定派生词库只解决“情境里已绑定的字”，不替代词库本身。
   - 复杂多子句嵌套与长距离指代消解仍需继续打磨。外层否定意动 `彼不以为真` 与内层否定 `彼以为不真` 均已有测试（后者为 `v4` 新增，已随 `v4` 实测通过）；多层嵌套否定（如 `彼不以为不真`）与非布尔视角的翻转比较尚无专门测试。
   - `v4` 已裁定 `劫者，使彼止还也。` 的受止者为受使者 `$recipient`，并以 `璧`/`彼` 分属两实体的情境区分（已随 `v4` 实测通过）。
2. **Python → Rust 往返（`bridge_cgg.py` ⇄ `daoli-cgg`）**：`SemExpr` 线格式（Op `12`，`v4`）与 `VerbSchema` 规格（Op `13`，`v5`）的 Rust 消费者、差分测试与一元 `cgg_checker` 修正均已落地（见第一·补二、一·补三节）。仍开放的是：
   - 内核检验的是降维后的项的形状与层级，不检验动词名或数值本身；把 `VerbSchema` 的效果语义（而不只是签名）带进内核，尚无设计；
   - `daoli_cgg_wasm.wasm` 每次按当前 `wire_v1.rs` 重建后，仍需重跑差分复核（`run_all.mjs` 第 21/21b 段；离线 IDE 第 22 段现亦依赖它）。
3. **`PRC7` 移交的 `M5.3`–`M5.5`（定义见 [`DAOLI-WEN-FULL-MAP.md`](../../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md) §5.2）**：
   - `M5.3`（**已落地，`v5`**）：`daoli-elab` 多文件模块 `引`（拓扑 DAG、`.dcert` 缓存、跨模块污点单调）、`构/类/例`、经 `daoli-smt` 的 `算` 及 `化/得/链`（见第一·补三节）；
   - `M5.4`（**`v6` 并行通道**）：`daoli-wasm/wen-compiler/` Stage 2 自举追平（`wen-stage2.wasm == wen-stage3.wasm`）；实测回执由 `v6` 合并台账记录；
   - `M5.5`（**`v6` 交付**）：`daoli lsp` 服务器（`v4`，[`daoli/lsp.py`](../lsp.py)）、本地 VS Code 插件 [`tools/vscode-daoli/`](../../tools/vscode-daoli/README.md) 与离线 `见道` IDE v2 [`daoli-wasm/web/`](../../daoli-wasm/web/README.md)（见第一·补四节）；插件与 IDE v2 的实测待合并台账；真人盲读见第 5 条；
   - 与本编译器的接缝：`S1/S2/S3/U` 分层已进入 `daoli lsp` 悬停与 IDE `语` 标签；`daoli.school`（流派）已由插件经 `initializationOptions.school` / `DAOLI_SCHOOL` 转发，但 `daoli/lsp.py` 0.1.0 尚未读取；`M5.3` 模块污点与整句中文层级如何对接仍待定。
   - 已知工程缝：`run_all.mjs` 第 22 段的标签为 `stage0/elab/smt/web`，不含 `cgg`；`copy_wasm.mjs` 现要求 `daoli_cgg_wasm`，按路径选段跑第 22 段前须先构建该模块（`run_all.mjs` 由其属主调整）。
   - 中文骨架表层：IDE 投影中 `型类`、`机算`、`既得`、`等链` 与旧有的 `愿景`、`解读`、`命题` 一样只是显示骨架，`daoli-elab` 词法只认 `类型类`、`算`、`得`、`链`；能重新证明的是 `文` 与 EN 表层。
4. **更多外部实证情境与边界测试（`试界场`，开放）**：
   - 在现有 5 域 + AI 对齐 + `thermodynamics` 情境基础上，扩充跨尺度反馈环路、可逆交接与真实日志流（`S2`）的对抗性边界测试，持续验证规则 2 与双不推护栏。
5. **真人冷读盲评（状态：`awaiting_human_run`）**：
   - 多模型盲评已完成：`3/3` 本地模型家族共 `15` 轮（`7` Gemini、`4` Codex、`4` Claude Opus），结果见 [`BLIND-EVAL-REPORT.md`](../../experiments/prc-phase3-eval/BLIND-EVAL-REPORT.md)。
   - 真人冷读的计时与错误率**尚未测量**，需由 Ren 或另一位真人读者按 [`HUMAN-BLIND-PACKET.md`](../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) 完成；在此之前本页不记任何真人数字，模型结果也不代替真人结果。
