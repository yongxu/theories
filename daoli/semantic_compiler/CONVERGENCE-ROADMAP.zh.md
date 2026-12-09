# 见道全句中文语义编译器收敛路线图（`PRC8 v2` → `PRC9` → `PRC10` & `PRC11` Convergence Roadmap）

> **收敛状态（`PRC9` 已结项 · `PRC10` Checkpoint B + Track 2B 已落地 · `PRC11` Wave 1 在途 · SSOT/`elab`/`goal` 零词禁多纤维同步已落地）**：
> 1. **`PRC9` 已完结闭环**（`_process/board/closed/PRC9.md`，`HC-TRAIN-58/59/60`：`e0ba2554b07a` / `d2ca24a64f` / `7a2fb294de87`）：`v7a`、`v7b` 与有界 `v8+` 第一波（`19/19` 试界场 [`boundary_trials.py`](boundary_trials.py)、多步组合 [`trajectory_composer.py`](trajectory_composer.py)、Rust [`trajectory_ir.rs`](../../daoli-wasm/cgg/daoli-cgg/src/trajectory_ir.rs)、[`V8-NATIVE-LOWERING-DESIGN.md`](V8-NATIVE-LOWERING-DESIGN.md)、[`human_eval_harness.py`](human_eval_harness.py) 与 [`human_blind_eval_manifest.json`](../../experiments/wall3-fixed-point/human_blind_eval_manifest.json)）均已落入 `main`；结项台账 `148/148` + `24/24` Python、`54/54` Cargo、`16/16` 非 Lean WASM 段、独立审计 `4d71e334` PASS。
> 2. **`PRC10` Checkpoint B 与 Track 2B 已落地 `main`**（`_process/board/rows/PRC10.md`，`HC-TRAIN-81` `@ 4828a95945f4` 与 `HC-TRAIN-86` `@ 684a21849627`，跨模型三轮审阅 `Fable 5.2` + `audit-opus` Consultation #3 `CLEAN [approved-for-seal]`）：交付 [`FIBER-CHART-SPEC.md`](FIBER-CHART-SPEC.md) + `Op 15` Fiber-Chart（`157` 例黄金/对抗样本）、`spec/` SSOT + `daoli-spec`、[`daoli_host.mjs`](../../daoli-wasm/runtime/daoli_host.mjs) 持久宿主、冻结升级的 `daoli-kernel` v1.1（`178,251 B`）、`Op 14` 独立目标加固与 `Rule 4` 旧解析器退役；Track 2A+2C 由 `07e09017` 并行完成并入队 `HC-TRAIN-94`。
> 3. **`PRC11` 已在 `Wave 1` 活跃推进**（7 Dec，`_process/board/rows/PRC11.md`）。
> 4. **真人冷读盲评诚实保持 `awaiting_human_run`**（`completed_sessions: 0`，`fabricated_data: false`，见第五节第 3 条）。

> **定位**：以 [`daoli/canonical_lexicon.py`](../canonical_lexicon.py) 为单一权威词脊、[`spec/daoli_lexicon.json`](../../spec/daoli_lexicon.json) 等 `spec/` 为单一真相源（SSOT）、[`daoli/semantic_compiler/`](.)（`algebra.py` · `verb_schemas.py` · `lexicon.py` · `parser.py`（无状态 `Op 15` 水化器）· `situation.py`（`UnfoldingState` + `Coupling`）· `evaluator.py` · `bridge_target_b.py` · `bridge_zh_grammar.py` · `bridge_cgg.py` · `cli.py`）作为统一全句中文前端与内生因果展开引擎，接通 `daoli-cgg` Op `12/13/14/15`、[`daoli_host.mjs`](../../daoli-wasm/runtime/daoli_host.mjs)、`daoli-elab` 三表层与 `daoli/lsp.py` `0.2.0`，并严格遵守：**`EXACT_LEAN=0`、零改动冻结 `daoli-kernel` v1.1（`178,251 B`）、零新增横向 Lean 包、`验 ⊭`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）、`独 ⊭`（`S3`/`U` 零锚点）、求值器零非 docstring CJK 与零 `_collect_text`**。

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
| **`M5.5`：本地 VS Code 插件** | [`tools/vscode-daoli/`](../../tools/vscode-daoli/README.md)：零 npm、只用内置 `vscode` / `child_process` / `path` 的 `extension.js`，以 `Content-Length` 分帧的 JSON-RPC 2.0 驱动 `<python> -B -O tools/daoli.py lsp --stdio`（`initialize`/`initialized`、全量 `didOpen`/`didChange`/`didClose`、`hover` → `MarkdownString`、`documentSymbol` → `DocumentSymbol`、`publishDiagnostics` 严重度 `1/2/3/4` → `Error/Warning/Information/Hint`、`daoli.restartLsp`、`shutdown`/`exit` 清理）；TextMate 语法覆盖 `[S1]…[读]` 层级标签、`文`/中文/EN 声明与战术（含 `M5.3`）、古典结构算子（含域无关结构算子 `而、以、于、为、之、其`）、整数与 `p/q`、字符串与注释；本地安装为符号链接 | `v6` 本通道交付；`node --check` 与编辑器实测待合并台账 |
| **`M5.5`：离线 `见道` IDE v2** | [`daoli-wasm/web/`](../../daoli-wasm/web/README.md)：新标签 `语 · Semantic CGG`（Op `12` / Op `13`，扁平载荷按 `kind` 或形状自动选 op，或 `{ op, payload }`）；`证` 标签接受 `M5.3` 单源与 `{ entry, modules, cache?, guitu? }` 多模块 `引` 信封（`module_order`、`goal_origin`、可复用 `cache`，入口 DCERT 由独立 `daoli-kernel` 重放）；三表层投影加 `M5.3` 关键词，`引` 按位置区分顶层 `import`/`导入` 与块内 `intro`；`copy_wasm.mjs` 将 `daoli_cgg_wasm` 改为必需；页面 `<meta>` 与服务头同为 `default-src 'self'`；`tests/test_web_ide_v1.mjs` 保留全部 v1 断言并加 v2 断言 | 已落地并随 `v7a` Gate 1 实测通过 |

---

## 一·补五、`PRC9` 已完结闭环（`v7a` `e0ba2554b07a` · `v7b` `d2ca24a64f` · 有界 `v8+` 第一波 `7a2fb294de87`）

源码层面的结构说明见 [`ARCHITECTURE.zh.md`](ARCHITECTURE.zh.md) 第十节，结项台账归档于 `_process/board/closed/PRC9.md`。

### `Stage v7a`（支柱一、三、四 — 已落地 `HC-TRAIN-58` `@ e0ba2554b07a`）

| 里程碑 | 内容 | 状态 |
| :--- | :--- | :--- |
| **`M7a-1`：单一权威词脊** | 新增 [`daoli/canonical_lexicon.py`](../canonical_lexicon.py)（8 个 `UnfoldingMode`、4 个 `PositionalShiftMode` `名动/意动/使动`、`当@即/今/应`、`常@恒/频/纲`、28 个 `F5_TEMPORAL_LEXICON`、`IDIOM_DRIFT_LEXICON`、`UNMAPPED_YET_*`、`CLASSICAL_REDUCTIONS_WALL3` `否则 → 不·然·则`、`23→11→8` 角色收缩、`normalize_school_name`）；[`daoli/zh_grammar.py`](../zh_grammar.py) 改由同一词脊导出并保活 `115/115` 符号与 4 个源码枚举；刷新 `wall3_census.json`；新增 `test_canonical_lexicon.py` 锁定 `zh_grammar × semantic_compiler × daoli-cgg (ConstId 1..23) × wall3_glyph_algebra.json` 零漂移 | **已落地**（`v7a` Gate 1 实测通过） |
| **`M7a-2`：`UnfoldingState` 与内生 `Coupling`** | [`situation.py`](situation.py) / [`verb_schemas.py`](verb_schemas.py) / [`evaluator.py`](evaluator.py) 实现 `Locus`、`Coupling(observer_locus, observed_locus, fiber_map, disturbance)`、`TransitionStep`、`SupportFlow`、`UnfoldingState` 及无损双向投影 `to_relational_state` / `from_relational_state` / `relational_states_equivalent`，新增 `BindCoupling` 与 `UpdateSupport`；保持 `evaluator.py` `0` 非 docstring CJK 与 `0` `_collect_text`；新增 `test_unfolding_state.py` | **已落地**（`v7a` Gate 1 实测通过） |
| **`M7a-3`：深层中文句法与细粒度污点** | [`algebra.py`](algebra.py) 引入 `BranchTaint`（复用既有 `OperatorKind.OR`）；[`parser.py`](parser.py) 实装 `否则 → 不·然·则`、嵌套否定（`彼不以为不真`、`非不稳`）、耦合纤维非布尔比较、`常@恒/频/纲` + 28 个 `F5_TEMPORAL_LEXICON` 接入 FW1、`名动/意动/使动`位置展开；新增 `test_deep_semantics_and_m53_taint.py` 与 `test_v7a_adversarial_regressions.py` | **已落地**（`v7a` Gate 1 实测通过） |
| **`M7a-4`：三表层 100% 骨架对齐** | [`daoli-elab/src/surface.rs`](../../daoli-wasm/crates/daoli-elab/src/surface.rs) 补齐全部 14 个中文骨架词（`daoli-goal` 零改动）；[`run_all.mjs`](../../daoli-wasm/tests/run_all.mjs) 第 22 段加 `"cgg"` 标签；[`test_elab_wasm.mjs`](../../daoli-wasm/tests/test_elab_wasm.mjs) 与 [`test_web_ide_v1.mjs`](../../daoli-wasm/tests/test_web_ide_v1.mjs) 独立验证 `文` / `中文骨架` / `EN ASCII` 三表层往返 | **已落地**（`v7a` Gate 1 实测通过） |
| **`M7a-5`：`daoli/lsp.py` `0.2.0` 与 VS Code** | [`daoli/lsp.py`](../lsp.py) 升至 `0.2.0`（保留全部 13 个 `__all__` 导出）：读取 `initializationOptions.school` / `DAOLI_SCHOOL`、支持 `workspace/didChangeConfiguration` 动态流派切换与重诊断、悬停含流派与 `Op 13` 摘要、新增 `daoli/verifyKernel` 光标内核核验；接入 [`tools/vscode-daoli/`](../../tools/vscode-daoli/extension.js)；新增 `test_lsp_v020.py` | **已落地**（`v7a` Gate 1 实测通过） |

### `Stage v7b`（支柱二：`Op 14` + `zh-judge --verify-kernel` + IDE v2 `Op 14` — 已落地 `HC-TRAIN-59` `@ d2ca24a64f`）

| 里程碑 | 内容 | 状态 |
| :--- | :--- | :--- |
| **`M7b-1`：`daoli-cgg` Op `14`** | [`unfolding_cert/mod.rs`](../../daoli-wasm/cgg/daoli-cgg/src/unfolding_cert/mod.rs) + `lib.rs` 注册 `Op 14`（`execute_verb_transition_cert_op`），复用 `cgg_prelude_decls` `1..=34` + `id >= 100` 在冻结 `daoli-kernel`（彼时 v1.0 `155,753 B`）证明 `thm_unfolding_step`、`thm_uncoupled_invariance`、`thm_conditional_non_disturbance`、`thm_open_future_or_capture`，并执行 FW2 / Rule 2 / `[U]` / Wall 4 | **已落地闭环**（`HC-TRAIN-59`） |
| **`M7b-2`：Python Oracle、CLI 与 LSP 衔接** | [`bridge_cgg.py`](bridge_cgg.py)、[`bridge_target_b.py`](bridge_target_b.py)、`daoli/wasm_dispatch.py`、`daoli zh-judge --verify-kernel`、`daoli zh-verify-transition`、[`daoli/lsp.py`](../lsp.py) `Op 14` 悬停与 `daoli/verifyKernel`、`test_op14_bridge_and_cli.py` | **已落地闭环**（`HC-TRAIN-59`） |
| **`M7b-3`：离线 IDE v2 `Op 14` 与文档** | [`daoli-wasm/web/`](../../daoli-wasm/web/) 接入 `Op 14` 四定理、0-公理 Lean 4 导出与 SVG 可视化；[`test_web_ide_v1.mjs`](../../daoli-wasm/tests/test_web_ide_v1.mjs) 增补 E2E 断言；更新架构与路线图 | **已落地闭环**（`HC-TRAIN-59`） |

### 有界 `v8+` 第一波（已落地 `HC-TRAIN-60` `@ 7a2fb294de87`）

- 交付 [`boundary_trials.py`](boundary_trials.py)（`19/19` 试界场，`NEVER_CERTIFIED_BY_FINITE_LOGS`）、多步组合 [`trajectory_composer.py`](trajectory_composer.py)、Rust [`trajectory_ir.rs`](../../daoli-wasm/cgg/daoli-cgg/src/trajectory_ir.rs)、[`V8-NATIVE-LOWERING-DESIGN.md`](V8-NATIVE-LOWERING-DESIGN.md)、[`human_eval_harness.py`](human_eval_harness.py) 与盲评清单 [`human_blind_eval_manifest.json`](../../experiments/wall3-fixed-point/human_blind_eval_manifest.json)（严格保持 `awaiting_human_run`）。

---

## 一·补六、`PRC10` 统一文核（Checkpoint B + Track 2B 已落地）与 `PRC11` 接棒

源码层面的结构说明见 [`ARCHITECTURE.zh.md`](ARCHITECTURE.zh.md) 第十一节。

| 阶段 / 轨道 | 内容 | 状态 |
| :--- | :--- | :--- |
| **`PRC10` Checkpoint B**（`HC-TRAIN-81` `@ 4828a95945f4`） | Phase 0 [`FIBER-CHART-SPEC.md`](FIBER-CHART-SPEC.md) + [`fiber_chart_157.json`](../../daoli-wasm/cgg/tests/fiber_chart_157.json)（`157` 例，SHA-256 `474993dc...`）；[`spec/`](../../spec/daoli_lexicon.json) SSOT + [`daoli_spec_gen.py`](../../tools/daoli_spec_gen.py) `--check` + `daoli-spec`（Band 0/1/2）；[`daoli_host.mjs`](../../daoli-wasm/runtime/daoli_host.mjs) + [`wasm_client.py`](../wasm_client.py) 持久宿主；冻结 `daoli-kernel` 升级至 **v1.1（`178,251 B`）** | **已落地 `main`** |
| **`PRC10` Track 2B**（`HC-TRAIN-86` `@ 684a21849627`） | `Op 15` SPPF 四态四律引擎（[`fiber_chart/mod.rs`](../../daoli-wasm/cgg/daoli-cgg/src/fiber_chart/mod.rs)）；[`parser.py`](parser.py) 重构为无状态 `Op 15` WASM 客户端与 AST 水化器；`Op 14` 独立目标加固（`build_independent_goal_bundle` / `verify_cert_against_goal_bytes`）；`Rule 4` 减法切流（[`unified_compiler.py`](../unified_compiler.py) 走 `daoli_cgg_wasm`，退役 `cgg_reference.py` 等至 `refs/salvage/prc10-retired-parsers-20261206`）；重编 `daoli_cgg_wasm.wasm`（`1,306,054 B`） | **已落地 `main`**（`audit-opus` Consultation #3 `CLEAN [approved-for-seal]`） |
| **`PRC10` Track 2A+2C**（`07e09017`） | `DaoliDSL` `MetadataExt`/中文战术、带外 `Lean -> DCERT` 普查（`tools/lean_to_dcert/`）、VS Code `0.3.0` `.wen` 侧伴、对齐信号总线（`daoli/alignment_bus.py`）与离线 IDE v2 `[op15_live]` | **已完成并入队 `HC-TRAIN-94`** |
| **`PRC11` Wave 1**（`_process/board/rows/PRC11.md`） | Living Wen `OPEN_LOCUS` 交互式 `OverlayLexicon` 与 LSP `codeAction`、`Op 14` 真实 `support_flows`/`fiber_map`/分支分离证成、`daoli_core_wasm` `op 7` 统一步进器退役 `prc_runtime.py`、生产 WASM 矩阵与 `Dump.lean` 覆盖闭环 | **Wave 1 活跃推进中**（7 Dec） |

---

## 二、五域 + AI 对齐验证台账与双不推护栏

**运行台账（只记实际观测；`v2`/`v4` 表中 `E-FW2-DUAL-BARE` 等条目录自当时历史实测，当前 SSOT 与 `daoli-elab`/`daoli-goal` 已升至零词禁多纤维路由，详见第五节第 2 条）**：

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

以下为 `Stage v7a` Gate 1 实际观测台账（`e0ba2554b0`，严格 `-B -O` / `EXACT_LEAN=0`）：

| 测试集 / 检查项（`v7a`） | 规模 | 最近一次实测 |
| :--- | :--- | :--- |
| `daoli/semantic_compiler/tests`（含 `test_canonical_lexicon`、`test_unfolding_state`、`test_deep_semantics_and_m53_taint`、`test_lsp_v020`、`test_v7a_adversarial_regressions`） | `117` 项 | **`117/117 OK`**（`19.670s`，`0` skipped） |
| `experiments/guarded-alignment-runtime/tests/test_zh_grammar.py` | `24` 项 | **`24/24 OK`**（`5.818s`） |
| Python `-B -O` 静态卫生与 `daoli.zh_grammar` 符号一致性 | `26` 文件 / `115` 符号 | **`0` `__pycache__` · `0` `assert` · `0` `float` · `evaluator.py` `0` 非 docstring CJK 与 `_collect_text` · `115/115` 符号一致** |
| `verify_wall3_fixed_point.py --fixed-point` | `97` 模块 / `13` crate | **`passed`**（`18` 冻结内核文件干净，`daoli_kernel_wasm.wasm == 155,753 B`，3 对 golden JSON 逐字节一致） |
| `cargo test --locked -p daoli-cgg -p daoli-elab` | `25 + 18` | **`43/43 passed`** |
| `run_all.mjs --only cgg,22` 与全非 Lean 集 `--only 1,2,2b,3,5,7,8,9,12,14,17,18,20,21,21b,22` | `6` 段 / `16` 段 | **`6/6 PASS`**；**`16/16 PASS`**（`Stage 12` 84/84，`Stage 22` IDE v1+v2 & 3 表层全通） |
| CLI 实测（`zh-compile --verify-kernel` / `zh-judge --situation ai_healthy`）与 `node --check tools/vscode-daoli/extension.js` | `3` 项 | **全部 `exit 0`**（`KERNEL_VERIFIED`、`UNDECIDED` 依然未知、`NEVER_CERTIFIED_BY_FINITE_LOGS`） |

> **`PRC9` 结项完整台账**（引自 `_process/board/closed/PRC9.md`，`HC-TRAIN-58/59/60`）：`148/148` `daoli/semantic_compiler/tests` + `24/24` `test_zh_grammar.py`、`54/54` locked Cargo（`daoli-cgg` + `daoli-elab`）、`16/16` 非 Lean WASM 段、`19/19` Boundary Trials（`NEVER_CERTIFIED_BY_FINITE_LOGS`）、冷读独立审计 `4d71e334` 全通；结项时 `daoli_kernel_wasm.wasm`（v1.0 `155,753 B`，SHA-256 `ed668410...`）未改动。
>
> **`PRC10` Checkpoint B & Track 2B 落地审计台账**（引自 `_process/board/rows/PRC10.md`，`HC-TRAIN-81` `@ 4828a95945f4` + `HC-TRAIN-86` `@ 684a21849627`）：`Op 15` 覆盖 `157/157` 黄金用例 + `256` 捕获上界 + Consultation #3 触发矩阵（`< 50 ms`）；`Op 14` 新增 `7/7` 负向篡改/掉包/伪造 `Eq.refl` 测试；[`dcert_referee.py`](../../daoli-wasm/referee-py/dcert_referee.py) 在 `wasm32` 上对齐 `516/519` L0 定理 + `774/774` 定义；`wen-stage2.wasm == wen-stage3.wasm == 92,012 B`；跨模型三轮审阅（`Fable 5.2` + `audit-opus` Consultation #3 `CLEAN [approved-for-seal]`）通过。
>
> **当前 worktree（`main @ d08441d77b` 分支）实跑复核台账**（`EXACT_LEAN=0`）：
> - `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s daoli/semantic_compiler/tests`：**`155/155 OK`**（`7.659s`，`0` skipped）；
> - `daoli-wasm/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm`：**`178,251 B`**（SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`）；
> - `daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm`：**`1,306,054 B`**（SHA-256 `77b1fa02a85b29f9771a23714c924d183e20ba1a33fa9beef34662f1aaf5e592`）；
> - `daoli-wasm/cgg/tests/fiber_chart_157.json`：**`3,377,474 B`**（SHA-256 `474993dcd773c60eda346d9d7fda08d25abcfd491b0198cf1045e1869ec8c15d`）。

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
| **1. `daoli-cgg`（Rust/WASM）** | `daoli-wasm/cgg/daoli-cgg/src/{surface.rs,ir.rs,lower_ucic.rs,wire_v1.rs,unfolding_cert.rs,fiber_chart/mod.rs}` | **23 个组合子已换为互异 μCIC 项（`edbd2d5ab8`）；`Op 12/13/14` + `PRC10` `Op 15` Fiber-Chart 与 `Op 14` 独立目标加固已落地；`daoli_cgg_wasm.wasm` `1,306,054 B` 接入 [`daoli_host.mjs`](../../daoli-wasm/runtime/daoli_host.mjs)** | `bridge_cgg.py` 产出 `cgg-wall3-v1` 线格式、`VerbSchema` 规格与 `UnfoldingState` 轨迹束；`wire_v1.rs`（Op `12/13`）、`unfolding_cert.rs`（Op `14`，`build_independent_goal_bundle` + `verify_cert_against_goal_bytes`）与 `fiber_chart/mod.rs`（Op `15`）重判 FW2 / Rule 2 / `[U]` / Wall 4，再由冻结 `daoli-kernel` v1.1 独立核验 |
| **2. `daoli/zh_grammar.py` 与词库** | `daoli/canonical_lexicon.py`、`daoli/zh_grammar.py`、`lexicon.py`、`bridge_zh_grammar.py` | **已在 `v7a`（`M7a-1`）收敛至单一权威词脊，并在 `PRC10` 纳入 `spec/` SSOT 校验** | `canonical_lexicon.py` 托管 8 个 `UnfoldingMode`、4 个 `PositionalShiftMode`、`23→11→8` 角色收缩、双不推拆分与 `依然未知` 列表；`zh_grammar.py` 无损重导出全部 `115/115` 符号且与 `daoli_spec_gen.py --check` / `daoli-spec` 对齐 |
| **3. `experiments/formal-chinese-contract/`** | `lang/{ast_schema.py,chinese_codec.py,...}` | **语义已被取代** | 原 15 类装饰性 `FormalTerm` 标签已由 `algebra.py` 与 `Op 15` 真实算子全面替代 |
| **4. `daoli/unified_wen.py`、`unified_compiler.py` 与 `daoli-elab`** | `daoli/unified_wen.py`、[`daoli/unified_compiler.py`](../unified_compiler.py)、[`parser.py`](parser.py)、`daoli-wasm/crates/daoli-elab/src/surface.rs` | **`M5.3`、`v7a` 三表层对齐及 `PRC10` `Rule 4` 减法切流已落地** | [`parser.py`](parser.py) 切换为无状态 `Op 15` WASM 客户端与 AST 水化器；[`unified_compiler.py`](../unified_compiler.py) 由 `daoli_cgg_wasm`（`Op 1..15`）直接支撑，消除全部活体 `cgg_reference` 导入；旧 `cgg_reference.py`、`projection_audit.py`、`unified_reverify_cgg4.py` 及其垫片与 5 个旧 `unify` 子命令正式退役并归档至 `refs/salvage/prc10-retired-parsers-20261206` |
| **5. `daoli/target_b.py`、`tools/daoli.py` 与 `lsp.py`** | `daoli/target_b.py`、`daoli/daoli_cli.py`、`tools/daoli.py`、`daoli/lsp.py` | **`target_b`、`zh-compile --verify-kernel`、`zh-judge --verify-kernel` 与 `lsp.py 0.2.0` 已落地** | `lsp.py 0.2.0` 支持 `initializationOptions.school` / `DAOLI_SCHOOL`、动态配置重载、`daoli/verifyKernel` 与 VS Code 联动；`PRC11` Wave 1 正推进 `OPEN_LOCUS` `codeAction` 与 `daoli_core_wasm` `op 7` 统一步进 |

---

## 四、保留 `PRC7 M5.2`、`daoli-kernel` 冻结边界与 Lean 锚点

1. **可信计算基（TCB）与下游边界**：
   - **`daoli-kernel`（`daoli-wasm/crates/daoli-kernel/`）**：在 `PRC10` 经跨模型审计一次合规升级并重新冻结为 **v1.1（`178,251 B`，SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`）**，此后继续保持**绝对冻结、零改动**，不向 0-公理 `μCIC` 内核添加任何自然语言特判（`daoli-elab` 与 `daoli-goal` 同步保持维护冻结）。
   - **`PRC7 M5.2`（`daoli-goal` + `KernelSoundness.lean`）**：完整保留为正式证明下游靶标，有限窗口反驳走 `bridge_target_b.py`，正式核验则经 Rust/WASM 降维链路接入。
   - **零新增横向 Lean 包**：所有 `S1`/`S2` 表达式仅引用既有已核验模块，禁止为语义编译器新建横向 `.lean` 包或 `lakefile.toml`（`S3`/`U` 节点严格维持 `lean_anchors = ()`）。
2. **已核验的 `S1`/`S2` 动力学锚点**（与 [`ARCHITECTURE.zh.md`](ARCHITECTURE.zh.md) 一致）：
   - `Becoming.Kernel.Modal`：`fiberDecode_exact_iff`、`exactSummary_iff_closed_fibers`、`closed_iff_respects`、`closed_iff_process_invariant`、`gfp_fixed`、`lfp_fixed`、`gfp_step_viability`、`postFixed_guardBoxOp_iff`
   - `Becoming.Kernel.Diagonal`：`gap_unsaid`
   - `OperationalSpace.PositiveUnitMap`：`isNonExpansiveDPI`
   - `Becoming.PremiseRecognition`：`passing_finite_monitors_never_entails_eternal_premise`、`coarsening_gap_survives_misspec`
   - `Becoming`：`mechanism_intervention_underdetermined`

---

## 五、演进消化情况与下一步诚实路线（`PRC9`–`PRC10` 已消化项、`PRC11` 接管项与盲评状态）

1. **已随 `PRC9` 结项与 `PRC10`（Checkpoint B + Track 2B）消化落地**：
   - **`v8+` 第一波（`7a2fb294de87`）**：[`boundary_trials.py`](boundary_trials.py)（`19/19` 试界场，`NEVER_CERTIFIED_BY_FINITE_LOGS`）、[`trajectory_composer.py`](trajectory_composer.py)、Rust [`trajectory_ir.rs`](../../daoli-wasm/cgg/daoli-cgg/src/trajectory_ir.rs)、[`V8-NATIVE-LOWERING-DESIGN.md`](V8-NATIVE-LOWERING-DESIGN.md) 与盲评脚手架 [`human_eval_harness.py`](human_eval_harness.py) / [`human_blind_eval_manifest.json`](../../experiments/wall3-fixed-point/human_blind_eval_manifest.json)。
   - **SPPF 纤维格图与四态四律（`Op 15`）**：解决贪心分词吞没歧义、`应当`/`不高兴` 等固化词误触与中性载体词误杀，保留无损 `parse_count` 与 `OPEN_LOCUS`（`依然未知`）单调传播；`parser.py` 重构为无状态 `Op 15` WASM 客户端与 AST 水化器。
   - **SSOT、持久宿主与 `Rule 4` 减法**：[`spec/`](../../spec/daoli_lexicon.json) + `daoli-spec`、[`daoli_host.mjs`](../../daoli-wasm/runtime/daoli_host.mjs) + [`wasm_client.py`](../wasm_client.py)、`Op 14` 独立目标加固，以及 `cgg_reference.py`/`projection_audit.py`/`unified_reverify_cgg4.py` 正式退役。
2. **正由 `PRC10` Track 2A+2C（`07e09017`）与 `PRC11` Wave 1（`_process/board/rows/PRC11.md`）接管推进**：
   - `PRC10` Track 2A+2C（已入队 `HC-TRAIN-94`）：`DaoliDSL` `MetadataExt`/中文战术、带外 `Lean -> DCERT` 三级普查、VS Code `0.3.0` `.wen` 侧伴、对齐信号总线（`daoli-obs-v1`）与离线 IDE v2 `[op15_live]`。
   - **`PRC11` Wave 1/2**：Living Wen `OPEN_LOCUS` 交互式分层安全 `OverlayLexicon` 与 `daoli/lsp.py` `codeAction`、`Op 14` 真实 `support_flows`/`fiber_map` 与分支分离证成、`daoli_core_wasm` `op 7` 统一步进器并退役 [`daoli/prc_runtime.py`](../prc_runtime.py)，以及生产 WASM 矩阵与 `Dump.lean` 覆盖闭环。
   - **零词禁多纤维同步（SSOT + `daoli-glyph-dag.json` + `daoli-elab` + `daoli-goal` 已落地，并按统一 SSOT 贯通编译器链路）**：[`spec/daoli_lexicon.json`](../../spec/daoli_lexicon.json)、[`spec/wen_atoms.json`](../../spec/wen_atoms.json)、[`spec/wenli_naming_tree.json`](../../spec/wenli_naming_tree.json)、[`daoli-glyph-dag.json`](../../theories/becoming/results/data/daoli-glyph-dag.json)、[`daoli-elab/src/surface.rs`](../../daoli-wasm/crates/daoli-elab/src/surface.rs) 与 [`daoli-goal/src/lex.rs`](../../daoli-wasm/crates/daoli-goal/src/lex.rs) 已全面废除整词词法禁令，将 `当、常、欲、敢、应、宜、勿、莫`（连同 `则、为、故、上、而、以、可、必、宁、微、诚、信`）按 `S1` / `S2` / 显式 `Val` `法` / `S3` 多纤维坐标上表（`当且仅当`=`Sym::Iff`、`甲欲X`=`Val(agent)`、`知危而敢行`、`相应/应对`、`器宜其境`、`既欲V，宜A勿B`、`莫不/莫能`；古典 `莫` 已从 `banned_nicknames` 释放，仅余 `13` 枚西方音译绰号 `克凯厄吕康斯泡洛箭铃阿马鸽`），真正裸歧义发 `缺 / MetaFork / OPEN_LOCUS`（`OPEN-LOCUS-MULTI-FIBER`；`daoli-elab` 未绑定裸 `当` 报 `E-ELAB-UNKNOWN-IDENT`），FW2（`独 ⊭`）纯在语义/污点层拦截；历史 `PRC8`–`PRC10` 台账仍按当时快照诚实保留 `E-FW2-DUAL-BARE` 实测记录。
   - 语义长距离跨句指代与尚未入库古今实词继续严格按 Rule 2 保留为 `UNMAPPED_YET`（`依然未知`），绝不静默删改。
3. **真人冷读盲评（状态：`awaiting_human_run`）**：
   - 多模型盲评已完成：`3/3` 本地模型家族共 `15` 轮（`7` Gemini、`4` Codex、`4` Claude Opus），结果见 [`BLIND-EVAL-REPORT.md`](../../experiments/prc-phase3-eval/BLIND-EVAL-REPORT.md)；清单 [`human_blind_eval_manifest.json`](../../experiments/wall3-fixed-point/human_blind_eval_manifest.json) 严格保持 `status: "awaiting_human_run"`（`completed_sessions: 0`，`fabricated_data: false`）。
   - 真人冷读的计时与错误率**尚未测量**，需由 Ren 或另一位真人读者按 [`HUMAN-BLIND-PACKET.md`](../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) 完成；在此之前本页绝不记任何虚假真人分数、计时或时间戳，模型结果亦不代替真人结果。
