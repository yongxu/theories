# 见道全句中文语义编译器收敛路线图（`PRC8` Convergence Roadmap）

> **定位**：将仓库内分散演化的 5 条历史编译器管线与语义片段，统一收敛至 [`daoli/semantic_compiler/`](.)（`algebra.py` · `embodied_verbs.py` · `lexicon.py` · `parser.py` · `situation.py` · `evaluator.py` · `bridge_target_b.py`），彻底替换 `daoli-cgg` 中的 23 个空壳组合子，无缝衔接 `tools/daoli.py`、`daoli/zh_grammar.py` 与 `PRC7` `M5.2`（`daoli-goal`），并严格遵守：**零改动冻结 `daoli-kernel`（`155,753 B` WASM 基线）、零新增横向 Lean 包、零脱离情境的装饰壳**。

---

## 一、五条遗留编译碎片向 `daoli/semantic_compiler/` 的收敛映射

仓库中此前并存五套各自侧重局部目标的中文/形式编译层，彼此语义断层且部分陷入“硬编码词形 + 装饰标签 + 恒等空壳”漂移：

| 遗留层 | 现存核心文件与符号 | 主要历史贡献 | 当前结构性漂移 / 断层 | 收敛至 `daoli/semantic_compiler/` 的去向与分工 |
| :--- | :--- | :--- | :--- | :--- |
| **1. `daoli-cgg`（Rust/WASM + Python 参考）** | `daoli-wasm/cgg/daoli-cgg/src/{surface.rs,ir.rs,lower_ucic.rs}`、`daoli/cgg_reference.py` | 4 轴报告、`Stratum` 污点格、`Op 1..9` WASM ABI、`AB/BA` 构造唯一性 | `surface.rs:529-631`（`expand_zh_morphology`）存在 20 余条硬编码词形特判与括号化表层；`lower_ucic.rs:97-149` 将 23 个 `CombinatorSymbol` 降级为同一恒等壳 | 由 `parser.py` + `lexicon.py` 取代硬编码表层，仅保留 `cgg` 的 `Op 6`/`Op 7`/`Op 9` 后端协议与 `bridge` 接口，并按本文第二节重构 `lower_ucic.rs` 23 组合子 |
| **2. `daoli/zh_grammar.py`（`PRC2` 构式文法）** | `daoli/zh_grammar.py`（`RoleKind`, `RoleSlot`, `ConstructionKind`, `ParticleKind`, `ErrorCode`） | 3,054 行严格 UTF-8 字节坐标解析、三表面映射、`audit_everyday_temporal_mix` | 止步于构式/角色表层归类，未绑定跨尺度具身动词物理增量，也未接入 `WorldState` 情境求值 | 保留其字节坐标与 `AB/BA` 歧义校验能力作为前置回归基准；槽位与构式语义统一由 `embodied_verbs.py` 三轴与 `parser.py` 产出 `SemExpr` |
| **3. `experiments/formal-chinese-contract/`（`CGG6`/`CGG7`）** | `lang/{ast_schema.py,chinese_codec.py,contract_vm.py,general_translator.py}` | 照妖镜诊断、精确 `Fraction` 校验、`【令】` 宏化可读导出 | 将 `名动`/`意动`/`使动`/`互文`/`释界` 等 15 类变换封入 30 个 `FormalTerm` 装饰标签，缺乏真实语义归约 | 由 `algebra.py` 真实组合子替代装饰标签：`使动→DO_INTERVENE`、`意动→PERSPECTIVE`、`名动→UNFOLD(Dyn)`、`互文→双线性 AND`、`叠词→FIXPOINT/QUANT` |
| **4. `daoli/unified_wen.py` 与 `daoli-elab`** | `daoli/unified_wen.py`（`UNIFIED_WEN_1_0_KEYWORDS`）、`daoli-wasm/crates/daoli-elab/src/surface.rs` | `CP1`（`FiberContextDisjoint`）字元纤维正交校验、可执行段/证明段路由 | 面向程序设计关键字与策略段，无法直接编译自然古今整句中文（《道德经》《墨子》及日常裁决） | 保持 `daoli-elab` 作为底层证明/精密片段繁饰器；自然中文整句先经 `semantic_compiler` 编译并做 `S1/S2/S3/U` 分层后，再按需下沉到 `daoli-elab` |
| **5. `daoli/unified_compiler.py` 与 `tools/daoli.py`** | `daoli/unified_compiler.py`、`tools/daoli.py`、`daoli/daoli_cli.py`、`daoli/target_b.py` | 统一 CLI 调度（`check`, `diagnose`, `ir`, `contract`）、`target_b` 反例引擎、`NEVER_CERTIFIED_BY_FINITE_LOGS` | 自然中文句式与 `WorldState`/`Situation` 实况评估之间缺乏直接桥梁 | 通过 `situation.py` + `evaluator.py` + `bridge_target_b.py` 接通“整句中文 → `SemExpr` → 3 域情境裁决 / `PrcBundle` → `daoli.target_b`”，并合入 `tools/daoli.py` CLI |

---

## 二、替换 `daoli-cgg/src/lower_ucic.rs:97-149` 中 23 个空壳组合子的具体方案

### 2.1 现状诊断（已核实源码）

在 `daoli-wasm/cgg/daoli-cgg/src/ir.rs:1010-1061` 中定义了 `ConstId 1..=23` 的 23 个 `CombinatorSymbol`（分属 `Wall3Generator` 的 `Leaf`、`K1`–`K5`、`K6a`/`K6b`/`K6c`）。然而在 `daoli-wasm/cgg/daoli-cgg/src/lower_ucic.rs:97-149` 的 `cgg_prelude_decls()` 中：

- 所有 `sym.is_binary()` 符号（第 102–122 行）均被定义为：
  `λ (D : Prop) (w : D) (p : D), w`（`Term::Lam(..., Term::Var(1))`）；
- 所有一元符号（第 123–136 行）均被定义为：
  `λ (D : Prop) (w : D), w`（`Term::Lam(..., Term::Var(0))`）。

这意味着不同算子（如 `K3Prod`、`K3Meet`、`K4ExactSummary`、`K5Lfp`、`K5Gfp`、`K6aMonitorFW1`、`K6bOfferFW2`）在 `daoli-kernel` 类型检查器看来**完全可互换**，丢失了操作语义、自由度约束与方向极性。

### 2.2 对应 `daoli/semantic_compiler` 的真组合子替换方案

不修改冻结的 `daoli-kernel`，仅在 `daoli-cgg/src/lower_ucic.rs` 的前奏（prelude）与降维（lowering）逻辑中，将 23 个 `CombinatorSymbol` 替换为保留结构差异的真实定义或受控归纳消除子（复用同文件 `28-38` 行已预留的 `CONST_EQ`、`CONST_DYN_OBJ`、`CONST_REIFY_DYN`、`CONST_UNFOLD_DYN`、`CONST_REL`、`CONST_CLOSED`）：

| `Wall3Generator` 分组 | `CombinatorSymbol` (`ConstId`) | `semantic_compiler` 真实代数对应 | `lower_ucic.rs` 替换后的非空壳语义实现 |
| :--- | :--- | :--- | :--- |
| **`Leaf`** | `CoreRoot (1)` | `CARRIER` / `UNMAPPED_YET` | 绑定为带显式源字标识与 `Rule 2` 状态标签的 `CONST_DYN_OBJ` 载体归约项，不再与 `K1–K6` 混同为通用投影壳 |
| **`K1`（逻辑与绑定）** | `K1Pi (2)`, `K1Lam (3)`, `K1App (4)`, `K1Let (5)` | `QUANT` / `IMPLIES` / `PRED` / 局部绑定 | `K1Pi` 降为真实的依赖 `Term::Pi(KRole::Domain, ...)`；`K1Lam`/`K1App` 真实构造并应用 `Term::Lam`/`Term::App`；`K1Let` 执行替换或保留带证明义务的显式依赖，绝不丢弃第二个参数 `Term::Var(0)` |
| **`K2`（限制与投影）** | `K2SigmaRefine (6)`, `K2Restrict (7)`, `K2ProjDom (8)`, `K2ProjCod (9)` | `PERSPECTIVE` / `RESTRICT` / `DomProj` / `CodProj` | `K2SigmaRefine` 编码为含“内视角 `internal_perspective`”与“客观基底 `objective_ground`”双见证槽的 `Σ`-类型对；`K2Restrict` 编码子域前提合取；`K2ProjDom`/`K2ProjCod` 分别真正投影左/右分量 |
| **`K3`（积、交与互文）** | `K3Prod (10)`, `K3Meet (11)`, `K3Swap (12)` | `PRODUCT` / `MEET` / 双线性 `AND`（消除 `DistCross` 壳） | 乘积 `K3Prod` 与交会 `K3Meet` 必须同时消费左右两支（使用 `And` 构造子而非丢弃右参的 `Var(1)`）；`K3Swap` 对二元关系实施真正的参数交换 `(b, a) ↦ R a b`；互文 `DistCross` 在 `lower_ucic` 前即展开为 `K3Meet` 合取树 |
| **`K4`（关系展开与干预）** | `K4ContextEq (13)`, `K4ExactSummary (14)`, `K4FiberPin (15)`, `K4OpSeq (16)` | `REL` / `UNFOLD` / `OBSERVE` / `VERB_ACTION` / `DO_INTERVENE` | 接入 `lower_ucic.rs:28-38` 已有的 `CONST_REIFY_DYN`/`CONST_UNFOLD_DYN`/`CONST_REL`/`CONST_CLOSED` 与 `CONST_EQ`：`K4ExactSummary` 对应纤维封闭判定；`K4OpSeq` 编码状态步进与因果干预序列，区分 `指`（`freedom_delta=0`）、`拿`（`revocable=True`）与 `抓`/`锁`（`freedom_delta=-1`） |
| **`K5`（不动点与模态）** | `K5Lfp (17)`, `K5Gfp (18)`, `K5Box (19)`, `K5Reach (20)` | `FIXPOINT(lfp)` / `FIXPOINT(gfp)` / `Box` / 可达性 | 显式区分 `K5Lfp`（最小可达不动点）与 `K5Gfp`（最大存续不变量，如“生生”），以不同的前/后不动点归纳规则编码；`K5Box` 绑定护轨步进保持性；`K5Reach` 编码有限步路径存在性 |
| **`K6a/K6b/K6c`（三道边界门）** | `K6aMonitorFW1 (21)`, `K6bOfferFW2 (22)`, `K6cQuoteWall4 (23)` | `FW1_WINDOW` / `FW2_OFFER` / `META_QUOTE` | `K6aMonitorFW1` 仅作用于有界窗口 `S2`，保留 `horizon` 参数；`K6bOfferFW2` 强制 `Stratum::S3` 且在 `polarity_check_fw2` 负号校验外禁止 `S1/S2 -> S3`；`K6cQuoteWall4` 强制 `Stratum::U` 隔离，禁止跨入 `S1/S2`（`E-READ-IMPORT`） |

---

## 三、`daoli/zh_grammar.py` 与 `tools/daoli.py` 的具体收敛步骤

1. **阶段 A — `daoli/zh_grammar.py` 与 `daoli/semantic_compiler` 的词汇/角色对齐**：
   - 保持 `daoli/zh_grammar.py` 的现有外部导入接口与 `zh_grammar_golden_v1.json` 回归测试不被破坏。
   - 新增单向适配桥（在后续收敛阶段引入）：将 `zh_grammar.py` 的 `RoleSlot`（`agent`, `patient`, `means`, `target`, `domain`, `ctx`）与 `ConstructionKind` 直接映射至 `semantic_compiler.algebra.SemExpr.roles` 与 `embodied_verbs.make_verb_expr`，使两者的 `AB/BA` 结构与古典词义消歧不再各自维护两份词典。
   - `zh_grammar.py` 的 `audit_everyday_temporal_mix` 继续复用 `lexicon.py` 中的 `当@即` / `当@今` / `当@应` 三分规则与 `E-FW2-DUAL-BARE` 阻断。
2. **阶段 B — `tools/daoli.py`（`daoli/daoli_cli.py`）CLI 统一入口合流**：
   - [`tools/daoli.py`](../../tools/daoli.py) 本身是转发至 [`daoli/daoli_cli.py`](../daoli_cli.py) 的薄入口。
   - 在 `daoli/daoli_cli.py` 中新增面向整句中文的三个子命令（不破坏既有 `check` / `diagnose` / `ir` / `contract`）：
     1. `zh-compile <句子或文件> [--school mozi|zuozhuan|...] [--json]`：调用 `compile_chinese_sentence` 输出 `SemExpr` AST、`natural_zh`（零括号）、`unmapped_glyphs`（`依然未知`）与 `E-FW2-*` 诊断。
     2. `zh-judge <句子> --situation <demo名或json> [--ablate] [--json]`：调用 `judge_sentence_in_situation`（及可选 `ablate_sentence_premises`、`compare_verb_interventions`）输出四值裁决与 `NEVER_CERTIFIED_BY_FINITE_LOGS`。
     3. `zh-target-b <句子> --situation <demo名或json>`：调用 `bridge_target_b.export_to_target_b_claim` 直接并入 `daoli.target_b.evaluate_target_b` 流水线输出反例见证。

---

## 四、与 `PRC7` `M5.2`（`daoli-goal`）的边界划分与零新横向 Lean 包约束

### 4.1 保留与止偏边界

| 组件 | 所属队列 | 处置策略 | 原因与分工 |
| :--- | :--- | :--- | :--- |
| **`daoli-kernel`（`daoli-wasm/crates/daoli-kernel/` & `155,753 B` WASM）** | 冻结可信计算基（TCB） | **绝对冻结、零改动** | 保持 0-公理 `μCIC` 独立核验权威，不向其中塞入自然语言启发式或特殊语法节点 |
| **`PRC7` `M5.1` 漂移路线（`daoli/wen2_morphology.py`、括号表面、装饰壳）** | 已由 `PRC8` 替代 | **停止并逐步归档** | 不再扩充硬编码词形或 Lisp/Lean 换皮表面 |
| **`PRC7` `M5.2`（`daoli-goal` + `KernelSoundness.lean`）** | `PRC7` 保留成果 | **完整保留并作为下游证明靶** | `semantic_compiler` 生成 `SemExpr` 与 `PrcBundle`；当需要正式内核证明（而非有限反驳）时，经 `lower_ucic` / `daoli-elab` 编译为 `daoli-goal` 目标结构，由 `M5.2` + 冻结 `daoli-kernel` 检证 |
| **`daoli/semantic_compiler/`** | `PRC8`（本包） | **统一中文前端与情境裁决引擎** | 承担自然整句编译、三轴具身动词、`FW1/FW2` 检验、3 域情境裁决与 `target_b` 桥接 |

### 4.2 零新增横向 Lean 包：直接复用现有 0-公理内核锚点

`daoli/semantic_compiler/` 严禁新建横向 `.lean` 包或新增 `lakefile.toml`。所有 `S1`/`S2` 表达式仅引用仓库中已核验的现有模块（`S3`/`U` 节点强制 `lean_anchors = ()`）：

1. **关系核与模态/不动点（`0`-公理 `Init` 核心）**：
   - `Becoming.Kernel.Modal`（`fiberDecode_exact_iff`、`exactSummary_iff_closed_fibers`、`closed_iff_respects`、`closed_iff_process_invariant`、`gfp_fixed`、`lfp_fixed`、`gfp_step_viability`、`postFixed_guardBoxOp_iff`）
   - `Becoming.Kernel.Diagonal`（`gap_unsaid`）
   - `Becoming.Kernel.DissipativeOpen`（`DiscreteDissipative.storage_step_le`、`storage_trace_le`、`neutral_pair_gfp_viability`、`Network.pooled_le`、`cyclic_pair_dissipative_invariant`）
   - `Becoming.Kernel.Enriched`（`dpi_scale_comp`、`VSimulation.trace_sim`、`VSimulation.absorbing_radius_transfer`、`BoundedRankChain.stabilizes`）
2. **结构基底与边界演算（已落地 0-公理包）**：
   - [`experiments/integrated-correction/general-framework/generative-basis/lean/structural-basis/StructuralBasis.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-basis/StructuralBasis.lean)
   - [`experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/BoundaryCalculusCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/BoundaryCalculusCore.lean)（对应 `Becoming.Boundary.closure` / `Becoming.Boundary.only_whole`）
3. **运行空间、有限视窗与自反吸锁（既有扩展/构造域）**：
   - `OperationalSpace.{PositiveUnitMap,OperationalChannel}`
   - `Becoming.PremiseRecognition.{passing_finite_monitors_never_entails_eternal_premise,coarsening_gap_survives_misspec}`
   - `Becoming.{mechanism_intervention_underdetermined,causal_underdetermined_of_untaken,exactCausalMap_exists_iff,share_rises}`、`Becoming.CaptureWorlds`、`Becoming.BalancedRuin`
   - `ConstructiveSynthesis.ReflectiveCapture.{stateful_turn_locked,self_blinding_coarsening_irreversible,self_blinding_trap_core,openFuture_lost_under_irreversible_coupling,openFuture_invariant,openFuture_strictly_stronger_than_safety,openFuture_preserved_under_revocable_handoff,revocableCoupled_return_anchor,revocable_coupling_preserves_openFuture}`

---

## 五、Wave 2 对抗性红队审计发现（待协调者后续修复的既有 Wave-1 缺陷）

在保持 Wave-1 源文件只读的前提下，本轮 `-B -O` 对抗性测试发现以下 4 处真实边界缺陷，记录于此供后续迭代精确修复：

1. **`evaluator.py`（`_unwrap_compiled_expr` 第 53–63 行）未校验 `ParseResult.ok` / `diagnostics`**：当输入触发编译期诊断（如裸 `当` 在 `"律当守之。"` 报 `E-FW2-DUAL-BARE` 并置 `ok=False`）时，`judge_sentence_in_situation` 仍提取残余 `compiled.expr` 并给出 `HOLD_WITHIN_WINDOW`，而非返回 `FIREWALL_BLOCKED`。
2. **`evaluator.py`（`_eval_node` 第 744–745 行）未递归传播嵌套 `UNMAPPED_YET` 子节点**：单字 `"如。"` / `"鲲。"` 可正确返回 `UNDECIDED`，但复合句（如 `"如是观之。"`、`"鲲游于溟。"`）中 `UNMAPPED_YET` 位于 `VERB_ACTION` 的 `args`/`roles` 内部时，求值器未将其传播为 `UNDECIDED`，而是径直给出 `HOLD_WITHIN_WINDOW`。
3. **`evaluator.py`（`_extract_verbs` 第 341–369 行与 `IMPLIES` 第 972–977 行）未感知前件否定极性**：在 `"若外察不闭，则底可守。"` 中，`_extract_verbs` 从原始文本扫出 `"闭"` 并忽略了否定修饰，导致求值器在初始健康态上反向模拟“关闭外察”，进而误判 `physical_healthy` / `ai_healthy` 为 `REFUTED`。
4. **`evaluator.py`（`AND` 缺测优先级）与 `parser.py`（副词后置）细部问题**：
   - 当 `missing_observations=("bottom",)` 缺测 `"bottom"` 时，`"以小概全，表同底同。"` 因左支 `VERB_ACTION(概)` 走通用存量退化回落报 `REFUTED` 并覆盖右支 `UNDECIDED`（而单句 `"表同底同。"` 与 `"仅指其表而不察其底。"` 能正确返回 `UNDECIDED`）；
   - `parser.py` 的 `render_natural_zh` 处理前置副词（如 `"拿而放之，亦可撤。"`）时会将 `"亦"`/`"尚"` 排在 `"可撤"` 之后（`"拿，放之，可撤亦"`），且 `FW1_WINDOW` 节点在 `parser.py` 中直接构造而未复用 `algebra.make_fw1_window` 附带 `overall_certification` 元数据。
