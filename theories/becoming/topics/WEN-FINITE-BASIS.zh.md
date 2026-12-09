# 文之有限基底、组合情境精化与三分系统（`WFB1` / `WFB2`）

[English](WEN-FINITE-BASIS.md) · **中文版** · [工作总纲](../../../AGENTS.md) · [术语对照](../../../TERMINOLOGY.md) · [形式内核](../KERNEL.zh.md) · [经纬活镜](../LIVING-LENSES.zh.md) · [公开立场 `THEWAY`](../../../THEWAY.md) · [检验总账](../../../TESTS.md) · [文理总纲 `WENLI1`](../daoli/WENLI-CORE.zh.md) · [原话存证](../../../sources/15-codex-theory-conversations/2026-12-08-wen-finite-basis-and-compositional-refinement.md)

> **认识论地位与双不推硬界（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2；[`TERMINOLOGY.md`](../../../TERMINOLOGY.md)）：**
> 本文按 `Seeing the Way / 见道` 坐标明确区分每一结论的核验地位：
> - **`理 ⊢`（形式化理论 · `0` 公理 `Init`-only Lean 4 + 双镜自证）：**
>   1. [`DaoliGrammar.FiniteBasisRefinement`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FiniteBasisRefinement.lean)（`WFB1` Phase 1B 落地于 `main`，Lean `v4.30.0-rc2`，`mathlib: false`）：**`54` 条定理、`150` 条声明、`653` 个模块常量、`0` 公理（`[]`）、`0` `sorry`、`0` 警告**；所属 `DaoliGrammar` 包共 **`30` 个自有模块、`481` 条定理、`1,144` 条声明、`16` 项篡改检测全拦**（见 [`daoli-grammar-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)）。
>   2. `WFB2` Track B（`Unified Wen 3.0` 独立自述与 `↔` 等价桥，commit `d58a7b751c`）：`daoli-wasm/wen-becoming/文基自述.wen`（`1,030` 行、`54,727` B，standalone `序。` `compress-v2`，`goal_origin=daoli-goal`，`stratum=S1`，`safely_omitted=1578`，`root_name=FiniteBasisRefinement_all`，`root_id=309`）经由冻结 Rust 内核 `daoli_kernel_wasm.wasm`（`178,251` B，SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9` 零改动）与自举 `wen-kernel.wasm`（`194,449` B，`0` 导入）双内核 `op 1` + `op 2` 逐字节一致核验（`verify_wfb1.py` 剪枝 `dcert=271,973` B，`sha256=69096aadb11bba6d...`；`wen3_repl.mjs --file` `steps=50794`、`rust alloc=14,825,870` B、`wen alloc=18,202,806` B、`sha256=766c81dd3c440352...`），导出 `daoli-wasm/wen-equivalence/WenExport/FiniteBasisRefinementExport.lean`（`554` 行、`242,920` B、`49` 条导出定理），并在 `daoli-wasm/wen-equivalence/WenEquivalence/FiniteBasisRefinementEquiv.lean`（`2,948` 行、`179,538` B，纯 `Init`）完成 **`wen_witness=29/29`、`becoming_witness=29/29`、`equiv=29/29`、`88` 次 `#print axioms` 全为 `[]`、`bad_refs=0`**，实时 Lean `4.30` `-DwarningAsError=true` `-j 1` 通过，[`run_all.mjs`](../../../daoli-wasm/tests/run_all.mjs) `--tier inner` `17/17` 阶段全过（含 `24k` `--audit-m5` `20/20` 模块与 `24u`/`25i`）。
> - **`用 ▷`（实证与对齐工程 · 纯 Python `-B -O -W error` 零浮点原型与盲测墙）：**
>   [`refinement.py`](../../../daoli/semantic_compiler/refinement.py) 与 `experiments/wen-finite-basis-lab/`（`WFB2` Track A，commit `0ca20ad47f`，`0` `ast.Assert`、`0` `float` 字面量）：**`12/12` 预注册场景 `PASS`**、**`17/17` 实验室单测 `OK`**、`freeze_and_verify.py verify` 通过、以及覆盖 `7` 个 `semantic_compiler` 测试套件（含 `test_refinement_tripartition` `17/17`）与 `TestZhJudgeCli` 的 **`131/131` 单元测试 `OK`**。
> - **`验 ⊭`（模世之界）：** 一切有限日志、前缀追踪与局部场景通过均标定为 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（`MonitorVerdict.undecided`），永不签发永恒安全证书（`b0_open_world_incompleteness_boundary`、`monotone_guidance_resolution_respects_fw1`）。
> - **`独 ⊭`（律义之界）与 `向〔生〕 ∅_dyn`：** 纯动力学定律永不推出规范立向（`b0_dynamics_never_entails_s3_stance`）；**`生`、`愿`、`义[S3]` 严格保持 `lean_anchors = []`（`forbid_lean_anchors = true`）**，`U` 隔离层 **`读` 亦保持 `lean_anchors = []`**。
> - **`依然未知`（`unmapped_yet`）：** 零命中或未闭合类比算子 **`如`**（含 `假如`、`如果`、`如何`）严格保留在 `unmapped_yet`（`依然未知`）并路由至 `NeedsGuidance` / `OPEN_LOCUS`，绝不按“死字”删禁（`unmapped_yet_routes_strictly_to_open_locus`）。

---

## 一、核心洞见：文本作为情境精化筛子、差分条件损失与三分系统

依据 [Ren 于 2026 年 12 月 8 日的源提问](../../../sources/15-codex-theory-conversations/2026-12-08-wen-finite-basis-and-compositional-refinement.md) 与权威规范 [`WEN-FINITE-BASIS-SPEC.zh.md`](../../../drafts/2026-12-08-wen-finite-basis/WEN-FINITE-BASIS-SPEC.zh.md)：

1. **文本是逐步收紧的情境筛子（`S₁ ⊓ S₂`）：** 单个词条只是粗糙的投影，多条子句组合即在可能情境空间 $\Sigma$ 上做交集精化 $\llbracket c_1 \mathbin{\text{而}} c_2 \rrbracket = \llbracket c_1 \rrbracket \sqcap \llbracket c_2 \rrbracket \sqsubseteq \llbracket c_i \rrbracket$。在相同观测范围 `obs` 下，合取精化满足 `no_emergent_split_under_shared_scope`（不会凭空裂纤）；只有当两条分别在单通道 `obsFirstChan`、`obsSecondChan` 上精确的子句被组合时，才必须升级为联合作用域 `(obs₁, obs₂)`（`composition_requires_scope_join`）。而相互排斥的条件堆叠则触发过约束空交集 `FalseSpecificity`（`⊥`，`false_specificity_detects_empty_meet`），不是“更精确”，而是自相矛盾。
2. **语言压缩下的三类差分条件损失：** 有限表达必然舍弃部分因果条件，但不同条件去向截然不同：
   - **可省可组合类 → `略`（`SafelyOmitted`）：** 在当前情境框 `境(σ)` 下对判定性质 $P$ 呈纤维常值（`FiberConstInScope`），省略它只压缩维度（`trackedDimCount` 由 $n+1$ 降至 $n$，`safe_omission_sound_and_compresses`）而不损失真值；但必须携带 `ScopeGuard`（`境`），一旦发生情境迁移 $\sigma \to \sigma'$ 且缺失不变性见证或触发裂纤（如从「固定扶手」迁至「可逆性」或两湖耦合 `S03`/`S04`），`revalidateOnShift` 立即将其升格为 `缺`（`situation_shift_elevates_omitted_to_guidance`）。
   - **活索引与结构欠规约类 → `缺`（`NeedsGuidance` / `OPEN_LOCUS`）：** 即使句子里的每个字都是已知字（如「抓则稳」中的 `抓`、`则`、`稳`），只要抽空了必需结构槽（`抓之体` `grasped_object` 与 `动之余` `motion_freedom`），在裸语境下就存在 `FiberSplitInScope`（固定扶手 vs 活鸟），任何稳健的非 `Preserved` 判定都必须输出 `NeedsGuidance`（`underspecified_known_glyphs_require_guidance`），绝不可放行为 `INTACT`。
   - **未映之字与习语漂移类 → `缺` / `OPEN_LOCUS`：** `如` 保持 `unmapped_yet`（`依然未知`）；多字习语漂移（如 `东西`、`马上`、`左右`、`所以`、`自然`、`众生`、`燃可燃`、`五阴`）走原子路由 `atomicIdiom(calibrated)`，未校准时保持 `NeedsGuidance`，强行以 `之`/`而` 拆字则直接拦截 `E_IDIOM_SPLIT`（`idiom_drift_atomic_rejects_compositional_split`）。
3. **为什么三分系统不能塌缩为二值 `(Keep | Drop)`：** 定理 `binary_collapse_loses_soundness_compression_or_certainty` 证明：任何将 `TriState`（`定 | 略 | 缺`）静默压成二值 `{keep, drop}` 的映射，必定混淆两个不同认知态，至少失守其一——稳健性（`定=drop` 或 `缺=drop`）、安全压缩（`略=keep`）或确定性区分（`定=缺`）。只有通过 `探`（`applyProbe`）单调消解 `缺`（`TriOrder`：`needsGuidance ≤ preserved / safelyOmitted`），才既不漏检也不破坏有效压缩，且受 `Firewall 1` 约束（`monotone_guidance_resolution_respects_fw1`）。

| 文本显隐 \ 情境结构地位 | 纤维分裂 / 承重必保（Load-Bearing in $\sigma$） | 纤维常值 / 可归约（Fiber-Constant in $\sigma$） | 不可共存（$\llbracket S_1 \sqcap S_2 \rrbracket = \emptyset$） |
| :--- | :--- | :--- | :--- |
| **文本显式给出（Explicit）** | **象限 I · `定`（`Preserved`）** | 可依 `FiberConstInScope` 归约为 `略` | **象限 IV · `⊥`（`CONFLICT_BOTTOM`）** — 假性精确矛盾 |
| **文本省略或未知（Omitted / Unknown）** | **象限 III · `缺`（`NeedsGuidance`）** — 含已知字欠规约（`抓则稳`）、`如`（`依然未知`）与未校准 `idiom_drift` | **象限 II · `略`（`SafelyOmitted`）** — 绑定 `ScopeGuard(境)`；`σ → σ'` 裂纤即升格为 `缺` | （须经 `探` 补全后再验一致性） |

---

## 二、`34` 元极小基底 `B_0`（`公 ⇄`）与全表收缩

[`basis_table.json`](../../../drafts/2026-12-08-wen-finite-basis/basis_table.json)（`schema_version = "wen-finite-basis-v1"`）与 [`DaoliGrammar.FiniteBasisRefinement`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FiniteBasisRefinement.lean)（`Basis34`、`basis34_count : basis34List.length = 34`）确立 **`34`** 个不可约原语，组织为 **4 个正交簇**（彻底废除旧式“对象中心”填充词标签）：

| 簇 ID | 簇名 | 计数 | 原语列表 | 对应结构与核心边界 |
| :--- | :--- | :---: | :--- | :--- |
| **`C1_he`** | **合 · 结构组合与精化算子** | `11` | `不 而 或 凡 之 者 以 同 分 迭 量` | `Wall 3 (K_1..K_5)` + `MinGen11`；`B0Term` 6 构造子 + `SpanB0` 元数/角色校验，完整翻译 `Wall3AST`（`translateWall3AST_preserves_evalWall3`）、`MinGen11` 与 `UCICTerm` 7 构造子（`spanB0_translateUCIC`） |
| **`C2_dong`** | **动 · 四柱极小过程原语与流中坐标** | `14` | `体 际 观 使 储 耗 补 合 化 展` + `此 彼 今 己` | 对齐 [`KERNEL.zh.md`](../KERNEL.zh.md) / [`LIVING-LENSES.zh.md`](../LIVING-LENSES.zh.md) 一动生四柱：`P1(观/使; 盲=宏)` · `P2(储/耗/补; 存=宏)` · `P3(合; 阻/和=宏)` · `P4(化/展; 开=宏)` + `G4` 流中四坐标 |
| **`C3_mingque`** | **明缺 · 一等自反三分与指导原语** | `5` | `定 境 略 缺 探` | 一等 `(Preserved=定 \| SafelyOmitted=略 \| NeedsGuidance=缺)` + 作用域 `境`（`ScopeGuard`）+ 单调探针 `探`（`applyProbe`） |
| **`C4_shoujie`** | **守界 · 二不推、分层与读隔闸门** | `4` | `验 愿 称 读` | `验`（`K_6a` / `S2`，`验 ⊭`）、`愿`（`K_6b` / `S3` `∅_dyn`，**硬锁 `lean_anchors = []`**，`独 ⊭`）、`称`（`K_6c` / `Wall 4` 严格降层引用）、`读`（`U` 隔离阅读层，**硬锁 `lean_anchors = []`**） |

- **既有体系收缩（`basis_table.json` + [`WEN-FINITE-BASIS-SPEC.zh.md`](../../../drafts/2026-12-08-wen-finite-basis/WEN-FINITE-BASIS-SPEC.zh.md) §2.2）：**
  - `431` 闭合词表（`162` 底词 + `30` 词根 + `239` 衍生词）实现 **`431/431` 全量收缩**：`Basis=31`、`Macro=331`、`OpenAnchor=68`、`UnmappedYet=1`（**`如`**）；`B_0` 中仅 `["境", "称", "缺"]` 3 字居于旧 431 词表之外。
  - `30` 词根中 `10` 个直映 `B_0`（`8` `S1` + `验` `S2` + `读` `U`）、`14` 个收缩为 `Macro`、`6` 个归 `OpenAnchor`（含 `S1` 域桩 `正/距/率/熵` 与 **`S3` 零锚点 `生/义`**，`10+14+6=30`）。
  - 含 `12` 个机器可读 `macro_expansions` 示例（`抓则稳`、`盲`、`存`、`阻`、`和`、`蜂蜜/蜜蜂`、`爱情[S1] vs [S3]`、`生生[∅_dyn]`、`储耗`、`否则`、`假如`、`东西`），以及完全用 `B_0` `34` 原语与标点书写的 8 句《文之基底自述》。
- **公开的开放边界（`理 ⊢` 内部亦不掩盖）：**
  - `b0_pairwise_padoa_minimal` 在 `B0Term` 上证成了自由原子无关性与 4 簇间独立性，并将 `Wall 3` 全部 `8` 个正交生成元（`K_1..K_6c`）的 Padoa 语义分离见证无损迁移至 `B0Term`；针对全部 `34` 个原语的逐元语义分离见证明确标定为 Phase 2 工作，同时 Group 5 路由引理（`unmapped_yet_routes_strictly_to_open_locus`、`idiom_drift_atomic_rejects_compositional_split`）属抽象路由规格定理，不替代 Python 词库的运行时实测。

---

## 三、`WFB2` 三轨完整落地与精确核验结果

在 `WFB1`（`_process/board/closed/WFB1.md`，`order: 317`）以 bounded Phase 1B 优雅结案之后，`WFB2`（`_process/board/rows/WFB2.md`，`order: 370`）分三条严格隔离的轨道完成全部遗留收口与双镜自证：

| 轨道 | 负责主体与工作界 | 核心改动与机制落地 | 实测 / 核验指标（100% 实测观察值） |
| :--- | :--- | :--- | :--- |
| **Track A (`用 ▷`)** | `py-fixer` (`0ca20ad47f`)<br>[`refinement.py`](../../../daoli/semantic_compiler/refinement.py)、[`test_refinement_tripartition.py`](../../../daoli/semantic_compiler/tests/test_refinement_tripartition.py)、[`experiments/wen-finite-basis-lab/`](../../../experiments/wen-finite-basis-lab/RESULTS.md) | 清零 `#43` 审阅全部遗留问题：<br>• **P1**：`check_fiber` 在 cue 分组均无裂纤时直接返回 `CONTEXT_EQ`，不再穿透至全局 `FIBER_SPLIT`；<br>• **P2**：忽略已废弃的 `GuidanceInput.mark_resolved_unmapped`，仅凭带溯源的显式 `verified_replacements` 才可将 `unmapped_yet:如` 转为 `VERIFIED_REPLACEMENT`；<br>• **P3**：`resolve_guidance` 同时核验 `C_new <= C_old` 与桶单调性（禁止 `略 -> 缺` 或 `-> ⊥` 退化），修正 `S09` `idiom_domain`；<br>• **P4**：`inspect_sem_expr_underspecification` 逐槽检查必选参数，并兼容 `Op 15` 水合 `SemExpr` AST（`抓` 的 `restrict_transitions:free_move`、`推` 的定向 `外/内/向外/向内`）；<br>• **M5** + **6 项 Minor**：`transition_situation` 禁止移境时静默将 `缺` 降格为 `略`；`FieldConstraint.is_empty` 检查单点被 `excluded` 排除（`[3,3] \ {3} == ⊥`）；收紧 `refines`；删除死分支；`needs_guidance:` 前缀与未附 `invariance_witnesses` 的 `redundant_premises` 保留在 `NeedsGuidance`；标注 `_detect_emergent_split` 前提文档 | • 纯标准库 Python `-B -O -W error`，`0` `assert`，`0` `float`<br>• `experiments/wen-finite-basis-lab` 单测：**`17/17 OK`**（含 6 项新增回归测试）<br>• `freeze_and_verify.py verify`：**`VERIFY_OK`**（4 份冻结 SHA-256 校验通过，**`12/12` 预注册场景 `PASS`**，`certification=NEVER_CERTIFIED_BY_FINITE_LOGS`）<br>• 经主仓已编译 `daoli_cgg_wasm.wasm` 跑通 7 个 `semantic_compiler` 套件 + `TestZhJudgeCli`：**`131/131 OK`** |
| **Track B (`理 ⊢`)** | `wen-selfhost` (`d58a7b751c`)<br>`文基自述.wen`、`verify_wfb1.py`、`FiniteBasisRefinementExport.lean`、`FiniteBasisRefinementEquiv.lean`、[`run_all.mjs`](../../../daoli-wasm/tests/run_all.mjs) | 将 `DaoliGrammar.FiniteBasisRefinement` 核心定理主干在独立 `序。` Unified Wen 3.0 `compress-v2` 中复现（情境精化半格、三分不可塌缩与 `抓则稳` 见证、`ScopeGuard`/`TriOrder`/移境失效与 `探`-only 单调消解、原子路由与 `idiom_drift`），编译 `.dcert` + `.goal.dcert` 并与双内核互校、导出 Lean 4 并证成双向 `↔` 等价桥，接入 `run_all.mjs` Stage `24u` & `25i` | • `文基自述.wen`：`1,030` 行、`54,727` B，`goal_origin=daoli-goal`，`stratum=S1`，`safely_omitted=1578`，`root_id=309`<br>• 双内核一致：冻结 `daoli_kernel_wasm.wasm`（SHA-256 `18a4c3069ffa82d0...` 未改）× `wen-kernel.wasm`（`194,449` B，`0` 导入）`op 1`/`op 2` 一致（剪枝 `dcert=271,973` B，`sha256=69096aadb11bba6d...`；`wen3_repl.mjs` `steps=50794`，`sha256=766c81dd3c440352...`）<br>• `FiniteBasisRefinementExport.lean`：`554` 行、`242,920` B、`49` 条定理<br>• `FiniteBasisRefinementEquiv.lean`：`2,948` 行、`179,538` B，`Init`-only **`wen_witness=29/29`、`becoming_witness=29/29`、`equiv=29/29`**，**`88` 次 `#print axioms` 全 `[]`**，`0` `sorry`，`-DwarningAsError=true` `-j 1` 通过<br>• `run_all.mjs --tier inner`：**`17/17` 阶段 `PASS`**（含 `--audit-m5` `20/20`） |
| **Track C (`公 ⇄`)** | `topics-writer`（本页与英文版 + `_process/board/rows/WFB2.md`） | 统一双语专题叙事、跨专题衔接、认识论状态标定与 `WFB2` 看板行 | `zh_fronts.py --check`、`board.py check`、`research.py links --base main` 全绿 |

---

## 四、实证壁垒与向 `WEN6`–`WEN9` / `WENLI1` 的架构演化脉络（`用 ▷` · `公 ⇄`）

1. **强单字盲测壁垒（[`experiments/strong-character-blind-trial/RESULTS.md`](../../../experiments/strong-character-blind-trial/RESULTS.md) & [`experiments/wen-finite-basis-lab/RESULTS.md`](../../../experiments/wen-finite-basis-lab/RESULTS.md)）：**
   - 在 `1,885` 条零泄漏盲测句（`29,291` 汉字）上，盲测模型遇上了四道不可靠静态词典抹平的真壁垒：繁体未归一（`53.67%`）、无语境锚定裸多义字弃权（`66.53%`）、古典习语漂移（`idiom_drift` 原召回 `3/42`）、以及自然古文 `S1/S3` 混用偷渡（`22.07%`）。
   - `如` 在盲测集中 `129/129` 全部保持 `unmapped_yet`（`OPEN_LOCUS`），`ZL-10-001`、`WZ5-0459`、`ZL-10-008`、`ZL-10-012`、`ZL-10-032`（`S10–S12`）在加载完整 `34` 原语 / `455` 收缩词表的 `basis_table.json` 后，仅将 `ZL-10-001` 开放洞位从 `14` 减至 `8`，却仍诚实保留 `如`、`燃可燃`/`五阴`、`兔/角/龟/毛` 及 `FW2` 规范模态 `当`/`应` 于 `OPEN_LOCUS`，绝不强行编造闭合解析。
2. **在全仓演化谱系中的精确位置：**
   - **`WEN6`（[`WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md`](../../../daoli-wasm/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md)）：** 确立 `Unified Wen 3.0` 双镜编译栈与异构三角互验（冻结 Rust `daoli_kernel_wasm.wasm` × 自举 `wen-kernel.wasm` × 原生 Lean 4）及 Wall-4 `wen-meta/` 分层自证；`WFB2` Track B 即以 `文基自述.wen` 接入此双镜三角。
   - **`WEN7`（[`GENERATIVE-COMPRESSION-SPEC.zh.md`](../../../daoli-wasm/wen-core/GENERATIVE-COMPRESSION-SPEC.zh.md) · [`WEN-CORE-COMPRESSION-REPORT.md`](../../../daoli-wasm/wen-core/WEN-CORE-COMPRESSION-REPORT.md)）：** 将核心「文」压缩为 `45` 条不可约母律与 `8` 导域折叠（`15` 个模块化 `.wen` 文件，`220` 条 `WenCoreEquiv` 桥）。
   - **`WFB1` → `WFB2`（[研究工作板](../../../_process/BECOMING-WORKBOARD.md) · [`WEN-FINITE-BASIS-SPEC.zh.md`](../../../drafts/2026-12-08-wen-finite-basis/WEN-FINITE-BASIS-SPEC.zh.md)）：** 提出 `34` 元正交基底 `B_0` 与一等 `(定 | 略 | 缺)` 三分系统，将 `OpenAnchor`、`unmapped_yet`（`如`）与 `idiom_drift` 写入内核与编译前端契约。
   - **`WEN8` & `WEN9`（[`IDEAL-WEN-ARCHITECTURE.zh.md`](../../../daoli-wasm/wen-ideal/IDEAL-WEN-ARCHITECTURE.zh.md) · [`缝环简篇.wen`](../../../daoli-wasm/wen-ideal/篇章/缝环简篇.wen)）：** 把 `WFB1` `34` 原语 `B_0` 零冲突映入 `surface_keywords.json` / `daoli-goal` / `daoli-elab`，落地 MDL 凝字机、`P4` `SeamLoop` 开放生长探针与 `e.field` / 隐式宇宙 / `归图` 外部域隔离。
   - **`WENLI1`（[`WENLI-CORE.zh.md`](../daoli/WENLI-CORE.zh.md)）：** 沿 [`AGENTS.md`](../../../AGENTS.md)「顺道做减法」进一步将组合与表里几何收束至纯化四律（`境 · 衡 · 迭 · 格`）与反 Cyc 双边构名树，同时在其 `WenLi/Pillars.lean` 中零公理证成 `epistemic_triState_bijection`——与本文的 `TriState`（`定 | 略 | 缺`）保持精确 `1-to-1` 双射连续性。
