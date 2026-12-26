# 理想「文」表面架构与开放生长（P4）压测规范

> **状态声明（诚实边界）**：本文档区分两类工作状态：
> - **Wave 1C 已验证产物**：`34` 原语 `B_0` 零冲突映射表（[b0_surface_mapping.json](b0_surface_mapping.json)）与针对未见 `0`-axiom `Init`-only 模块 [SeamLoop.lean](../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean) 的 `P4` 开放生长探针（[open_growth_probe.wen](open_growth_probe.wen)、[OpenGrowthSeamLoopExport.lean](../wen-equivalence/WenIdealExport/OpenGrowthSeamLoopExport.lean)、[OpenGrowthSeamLoopEquiv.lean](../wen-equivalence/WenIdealEquiv/OpenGrowthSeamLoopEquiv.lean)）。
> - **Wave 2 待实现规范**：隐式宇宙多态泛化、`推`/`化` 自动投影与等式输运、以及 `daoli_elab_wasm` 的 `(定 | 略 | 缺)` 结构化 `omission_report` 与 `E-OPEN-LOCUS` 诊断；本工作流（`EXACT_LEAN=0`）仅冻结构造规范，不修改 `daoli-wasm/crates/` 与冻结内核 `daoli_kernel_wasm.wasm`。

---

## 一、`WFB1` 34 原语 `B_0` 与 `(定|略|缺|探)` 零冲突表面映射

将 [basis_table.json](../../../../drafts/2026-12-08-wen-finite-basis/basis_table.json) 中的 `34` 个有限基原语（`B0_01`–`B0_34`，分属 `C1_he` 逻辑结构、`C2_dong` 动力学坐标、`C3_mingque` 明确/省略三态、`C4_shoujie` 四壁守界）精准落入 [surface_keywords.json](../../../../spec/surface_keywords.json) 与 [daoli-goal 词法器](../../../../history/wen-legacy-archive-20261226/crates/daoli-goal/src/lex.rs) / [daoli-elab 表面语法](../../../../history/wen-legacy-archive-20261226/crates/daoli-elab/src/surface.rs)，必须保持既有核心算子零破坏。完整机器可读映射见 [b0_surface_mapping.json](b0_surface_mapping.json)。

### 1.1 词法/语法零冲突证明要点

对 [surface_keywords.json](../../../../spec/surface_keywords.json)（`53` 个 `unified_wen_keywords` 与 `elab_keywords`）、[daoli-goal/src/lex.rs](../../../../history/wen-legacy-archive-20261226/crates/daoli-goal/src/lex.rs) 及 [daoli-goal/src/types.rs](../../../../history/wen-legacy-archive-20261226/crates/daoli-goal/src/types.rs) 的交叉审计显示，冲突风险集中在**单字切分边界**与**位置多义词**，按三条规则完全消除：

1. **既定战术词与禁字完全隔离**：
   - `daoli-elab` 既有战术关键字 `{入, 施, 拆, 立, 推, 反, 引, 用, 证, 改写, 重写, 自反, 得, 链, 算}` 在 `34` 原语及 `探` 中 **0 次出现**（严格不交）。
   - **零词禁多纤维原则（代替词法禁词）：** [`daoli-elab/src/surface.rs`](../../../../history/wen-legacy-archive-20261226/crates/daoli-elab/src/surface.rs)、[`daoli-goal/src/lex.rs`](../../../../history/wen-legacy-archive-20261226/crates/daoli-goal/src/lex.rs) 与 [b0_surface_mapping.json](b0_surface_mapping.json) **不再封杀裸字 `当`**（已清零 `forbidden_bare_tokens` 与 `FW2-DANG-LEAK` 词禁）：`当且仅当` 与 `即且仅即` 同映至 `Sym::Iff`（`↔`），`当下/当今/担当/稳当` 及含 `当/欲/敢/应/宜/勿/莫` 的语境闭合词组正常作为完整标识符/算子分词，绑定态 `(当 : 命)` 合法通过；真正未绑定的裸 `当` 报 `E-ELAB-UNKNOWN-IDENT`（绝不静默猜填），显式洞位 `缺`/`如`/`_`/`待证` 发 `E-OPEN-LOCUS`。条件蕴涵 `B0_04 凡` 仍以 `∀` / `凡` 与 `→` / `即` 为主，Firewall 2（`独 ⊭`）纯由语义与污点层强制（`S3` 零 `lean_anchors`，禁止 `S1` 引入 `S3`/`U`）。
   - 为避免破坏复合标识符切分（如 `数之归`、`然否之归`、`不透明`、`偏定`），`之`、`不`、`而` 不得注册为 `lex.rs` 单字断词符（仅 `或` 与既有的 `则/即/且/非` 维持断词角色）。

2. **6 个重叠字位按语法位置严格消歧（Role-Disjoint）**：
   - `B0_26 定`：**声明首（DeclHead）** 维持 `Kw::Def`（`decl.fn`，兼容 `偏定`），**作用域标注（OmissionTag）** 中作为 `Keep` 标签放入 `境`/`omission_report` 元数据；声明首与标注位语法不交。
   - `B0_05 之`：词法上保留在 `数之归` 等复合名内不拆字；细化型 `(B ▷ P)` 在表面层降低为单构造子 `构`（载体字段 `val : B` 与不变式见证字段 `ok : P val`）。
   - `B0_09 分` 与 `B0_20 化`：`分`（`Kw::Cases`）与 `化`（`Kw::Simp`）在 `daoli-elab` 中仅于 `证 ... 终` 战术块内生效（`TacticHead`）；其在 `B_0` 中的语义角色（商纤分裂 `FiberViabilitySplit` 与跨载体态射 `A → B`）在表达式/声明层降低为 `FiberViabilitySplit` / `映`（`decl.map`）与 `函`（`decl.fn`）。
   - `B0_04 凡`、`B0_03 或`、`B0_32 愿`、`B0_33 称`、`B0_34 读`：与既有 `expr.forall`、`Tok::Or`、`decl.offer`（`S3`，`forbid_lean_anchors = true`）、`wall4.quote`（`META`）及 `decl.reading`（`U`）一一对应。

3. **代表性表面映射摘要**：

| `B_0` 族 | 原语 | `daoli-goal` / `daoli-elab` 落点 | 消歧/降低规则 |
| :--- | :--- | :--- | :--- |
| `C1_he` | `凡` (`B0_04`) / `不` (`B0_01`) / `而` (`B0_02`) / `或` (`B0_03`) | `∀` / `¬`/`非` / `∧`/`×` / `∨`/`或` | 条件箭号走 `→`/`即`；`当且仅当` 走 `↔`（零词禁：未绑定裸 `当` 报 `E-ELAB-UNKNOWN-IDENT`） |
| `C1_he` | `之` (`B0_05`) / `同` (`B0_08`) / `分` (`B0_09`) / `迭` (`B0_10`) / `量` (`B0_11`) | `构` 细化载体 / `=` (`DEq`) / `FiberViabilitySplit` / `型`+`*_之归` / `数`+`Le` | `之` 保持复合名完整；`分` 战术位专属 |
| `C2_dong` | `体/际/观/使/储/耗/补/合/化/展` + `此/彼/今/己` | `域/系/映/函/构` + `数之归` 轨道展开 + 作用域坐标绑定 | `化` 战术位专属 `Simp`，态射走 `映`/`函` |
| `C3_mingque` | `境` (`B0_27`) + `(定 \| 略 \| 缺 \| 探)` | `域...曰{...}出域` + `Keep` / `Omit` / `E-OPEN-LOCUS` / 单调探索 | 禁止对 `缺` 静默填默认项 |
| `C4_shoujie` | `验` (`B0_31`) / `愿` (`B0_32`) / `称` (`B0_33`) / `读` (`B0_34`) | `测/监` (`S2`, `.u`/`.f`) / `愿` (`S3`) / `称` (`META`) / `读` (`U`) | 四壁层防火墙由内核级 `stratum` 强制 |

4. **多纤维语境坐标摘要（[b0_surface_mapping.json](b0_surface_mapping.json) `multi_fiber_context_disambiguation`）：** 高频算子（`当、常、欲、敢、应、宜、勿、莫` 等）均按上下文纤维落位——`S1`（`当且仅当`=`IFF`、`甲欲X`、`知危而敢行`、`相应/应对`、`器宜其境`、`莫不/莫能`）、`S2`（经验观测/频度 `[用]`）、`法`（显式 `Val` 条件策略 `既欲V，宜A勿B`）与 `S3`（无条件规范立向 `[愿]`/`[应]`，`lean_anchors = []`）。

---

## 二、Wave 2 零 TCB（Zero-TCB）精化规范

Wave 2 的一切表面便利必须**完全驻留在 `daoli-elab` / `daoli-goal` 前端**：微内核（冻结 `daoli_kernel_wasm.wasm` 与自举 `wen-kernel.wasm`）不新增任何启发式推导、自动展开或隐式规则，始终只验证显式 `.dcert` 项，保持 `goal_origin === "daoli-goal"`。

### 2.1 隐式宇宙多态自动泛化（消除手写 `.{u,v}`）

- **现状痛点**：在当前 `P4` 探针 [open_growth_probe.wen](open_growth_probe.wen) 中，每个多态递归器与结构构造必须手写宇宙层级，例如 `数之归.{1}`、`然否之归.{1}`、`List.{0}`、`@Prod.mk.{0,0}`、`DEq.{1}`。
- **Wave 2 零 TCB 规范**：
  1. 在 [daoli-elab/src/elab.rs](../../../../history/wen-legacy-archive-20261226/crates/daoli-elab/src/elab.rs) 的应用/声明精化阶段收集未标注宇宙元变量 `?u_k`；对类型应用节点上的已声明宇宙参量自动实例化 `?u_k`，对定义体内部自由出现的宇宙变量，在局部声明收敛时按拓扑顺序提升为显式 `.{u0, u1, ...}` 形参。
  2. 多态归纳消去器（如 `数之归`、`List之归`）的消除宇宙依据目标命题 `P` 的推导出 `Sort L` 自动解出（`Prop -> 0`，`Type k -> k + 1`，`imax` 自动合成），并全量物化到导出的 `.dcert` 与 `Lean 4` 代码中。
  3. **TCB 约束**：若宇宙约束存在不可解环或歧义无法唯一收缩，拒绝静默固定为 `0`，改抛结构化精化错误（或关联 `E-OPEN-LOCUS`）。

### 2.2 `推` / `化` 中的自动投影与等式输运（保持 `goal_origin === "daoli-goal"`）

- **现状痛点**：在 `P4` 探针证明中，结构体投影（如 `PlantState.sub`、`LoopState.switched`、`MonitorControlledPlant.res`）与等式改写链需手工展开 `eq_subst` / `eq_symm` / `eq_trans` / `congrArg`（如 `monitorControlledOrbit_before_refute` 与 `recognition_backedge_early_saves_vs_late_collapses`）。
- **Wave 2 零 TCB 规范**：
  1. **自动字段投影与构造展开**：当目标或前提出现 `s.field` 形式，[daoli-elab/src/tactic.rs](../../../../history/wen-legacy-archive-20261226/crates/daoli-elab/src/tactic.rs) 根据已知结构记录声明在上下文中直接合成为 `@Struct.field Arg...`，并支持 `推` 自动对单构造子结构执行 `η`/字段投影归约。
  2. **定向等式输运（`推`/`化`）**：当局部上下文存在 `h : lhs = rhs` 时，`推` 与 `化` 基于已有局部定理生成显式微内核项序列（`eq_symm` + `eq_subst` + `congrArg`），而非依赖内核规则或 `propext`/`funext`。
  3. **来源不变量**：所有展开项均写入 `dcert` 凭证，前端通道标识严格维持 `goal_origin === "daoli-goal"`，并保留双内核（`daoli_kernel_wasm.wasm` 与 `wen-kernel.wasm`）逐字节一致 `op 2` 导出能力。

### 2.3 结构化 `(定 | 略 | 缺)` `omission_report` 与 `E-OPEN-LOCUS` 诊断

针对 `daoli_elab_wasm`（[daoli-elab-wasm/src/lib.rs](../../../../history/wen-legacy-archive-20261226/crates/daoli-elab-wasm/src/lib.rs)）的 JSON 输出，Wave 2 增加**不进入 `.dcert` 可信核**的三态省略审计字段与未定洞位诊断：

```json
{
  "ok": false,
  "goal_origin": "daoli-goal",
  "omission_report": {
    "scope": "域_name",
    "kept": [
      { "tag": "定", "symbol": "hExt", "reason": "fiber_splitting_required" }
    ],
    "omitted": [
      { "tag": "略", "condition": "no_hidden_universe_shift", "guard": "境_invariant_v1", "invalidated_on_shift": true }
    ],
    "open_loci": [
      {
        "tag": "缺",
        "code": "E-OPEN-LOCUS",
        "locus_kind": "NeedsGuidance",
        "span": { "byte_start": 1240, "byte_end": 1243 },
        "expected_sort": "MonitorSound Premise2 obs2 m2",
        "probe_hint": "探: 补充定态假设或提供显式证项"
      }
    ]
  }
}
```

- **铁律（反静默默认）**：遇到未知字符/词素、缺省前提或作用域迁移导致 `略` 失效时，`daoli_elab_wasm` **不得静默填补默认值或假定外部前提**，必须发射 `E-OPEN-LOCUS`（对应 `B0_29 缺`），`ok` 置为 `false`（或在显式分步交互模式返回 `NeedsGuidance`），直到经 `B0_30 探` 单调补充为 `定`、`略`（带有效 `境` 守卫）或显式证明项后方可编译为完整 `.dcert`。

---

## 三、`P4` 开放生长压测报告（`Becoming.SeamLoop`）

### 3.1 测试对象与工作边界

选择 `WEN6` 既有 9 个 L0 模块之外的**完全未见 `0`-axiom `Init`-only 模块** [Becoming/SeamLoop.lean](../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)（及其直接依赖的 `PremiseRecognition`、`PerformativeRecognition` 核心类型/定理），在 [open_growth_probe.wen](open_growth_probe.wen) 中以现行 `compress-v2` 表面语法（`goal_origin === "daoli-goal"`）无公理复现其完整主干（含双时钟 `sharedFacadePlant` 与折叠目击 `facade_collapse_witness`）。

### 3.2 双内核实测指标（`EXACT_LEAN=0` 实测）

| 检查阶段 / 内核 | 状态 | 关键实测指标 |
| :--- | :--- | :--- |
| `daoli_elab_wasm.wasm`（`op 1`） | `ok: true` | `goal_origin === "daoli-goal"`, `root_id = 176` (`SeamLoop_spine_all`), `steps = 48767` |
| 冻结参考内核 `daoli_kernel_wasm.wasm`（`178,251 B`） | `ok: true` | `stratum = "S1"`, `steps = 48767`, `level_branches = 9`, `traversals = 1334691`, `alloc_bytes = 15267488`, `arena_used = 5691544` |
| 自举内核 `wen-kernel.wasm`（`194,449 B`, `0` imports） | `ok: true` | `stratum = "S1"`, `steps = 48767`, `level_branches = 424`, `traversals = 1171398`, `alloc_bytes = 16138280` |
| 双内核根哈希对齐（`op 1`） | 完全一致 | `sha256 = "6a0c126070c7b0644b6605d37d2bda79470ef4115b6b9f76360aa5a318f22aea"` |
| `Lean 4` 导出对齐（`op 2`） | 逐字节一致 | `165,212 B` → [OpenGrowthSeamLoopExport.lean](../wen-equivalence/WenIdealExport/OpenGrowthSeamLoopExport.lean) |
| 纯 `Init`-only 结构 `↔` 桥接 | 静态审计通过 | `13` 条主干定理（`39` 条 `#print axioms`），`0` 公理/`sorry`/`propext`/`funext`/`simp`/`Mathlib`（[OpenGrowthSeamLoopEquiv.lean](../wen-equivalence/WenIdealEquiv/OpenGrowthSeamLoopEquiv.lean)；实时 `lean` 类型检查待 `EXACT_LEAN=1` 阶段执行） |

`13` 条已导出并在桥接文件中配对的主干定理：
1. `agree_refutes_factorizing_cert`
2. `fiberSplit_via_agree_bus`
3. `premiseMonitor_via_agree_bus`
4. `no_green_light_from_agreement`
5. `steps_append_last`
6. `list_map_append`
7. `tracePrefix_succ`
8. `stepViolationMonitor_sound`
9. `monitorControlledOrbit_before_refute`
10. `monitorControlledOrbit_post_safe`
11. `monitorControlledOrbit_switched_persists`
12. `recognition_backedge_early_saves_vs_late_collapses`
13. `facade_collapse_witness`（复现 `sharedFacadePlant` 在 `t=3` 原生耗竭归零、分支监测在 `t=2` 切换为安全态以及 `obsPrefix 3` 上的 `FiberViabilitySplit`）

### 3.3 实测暴露的 `P4` 开放生长硬上限与 Wave 2 动因

1. **`KernelBudget::default()` 的 `16 MiB` 单模块天花板**：[daoli-elab/src/bundle.rs](../../../../history/wen-legacy-archive-20261226/crates/daoli-elab/src/bundle.rs) 硬编码 `KernelBudget::default()`（`max_alloc_bytes = 16,777,216 B`，`200,000` 步，`2,000,000` 次遍历）。当强行将上游 4 个 Lean 模块（`PremiseRecognition` + `CausalConeDownstream` 约 `7.2 MB` + `PerformativeRecognition` + `SeamLoop` 21 参量 `recognition_backedge_witness` 实例化约 `4.5 MB`）全部扁平展开进单一 `.wen` 文件时，内核分配超过 `16 MiB`（`~25 MiB`）。将结构从嵌套 `Prod` 改为单构造子 `LoopState` 后，单次展开从 `>42k` 步（`>16.7 MB`）降至 `~25k` 步（`~7.5 MB`），最终全主干落在 `15,267,488 B`（`91.0%` 预算水位）。这为 Wave 2 引入**多模块 `.dcert` 增量引用**与可配置 `KernelBudget` 提供了直接的定量依据。
2. **非外延迹谓词的无 `funext` 桥接边界**：`SeamLoop` 中的通用定理对 `Premise : (Nat → S) → Prop` 做全称量化；在零 `funext` 的直觉类型论下，`Premise (fun n => tr (natOfDn (dnOfNat n)))` 与 `Premise tr` 需要点态外延封闭性条件 `hExt : ∀ f g, (∀ t, f t = g t) → Premise f → Premise g` 才可构成双向等价。因此在 [OpenGrowthSeamLoopEquiv.lean](../wen-equivalence/WenIdealEquiv/OpenGrowthSeamLoopEquiv.lean) 中，仅对泛化 `Premise` 的三条定理显式标出 `hExt`（`_wen_witness` 与 `_becoming_witness` 均直接无公理归约到各自原定理），其余 `10` 条具体谓词与闭命题定理均在零附加假设、零 `funext` 下完成结构双射。

---

## 四、可复现验证入口

```bash
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-ideal/verify_open_growth.py --no-lean
PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/research.py links --paths daoli-wasm/wen-ideal/IDEAL-WEN-ARCHITECTURE.zh.md
```

* 第 5 轮：`OP 5`/`OP 6` 自检与 Wave 2 完结锚点见 [verify_open_growth.py](verify_open_growth.py) 与 [verify_ideal_essays.py](verify_ideal_essays.py)。

---

## WEN9 Wave 2 完结收口（2026-12-09 已落地）

在保持冻结内核 [daoli_kernel_wasm.wasm](../../../../history/wen-legacy-archive-20261226/web/dist/daoli_kernel_wasm.wasm)（`178,251 B`，SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`）**零字节修改**的前提下，Wave 2 全部 6 项收口已实证合入：

1. **零 TCB 详尽器语法与自动推演升级（`daoli-elab` + `daoli-goal`）：** 支持记录后缀投影 `e.field`、递归子与构造子免 `.{...}` 隐式宇宙泛化、以及更强的 `推` / `化`（等式链与逆等式、`congrArg` 全等提升、记录投影归约）。
2. **`6/6` 零噪声示范篇章实证通过 Lean 4.30（`0` 公理）：** 新增第 6 篇 [缝环简篇.wen](篇章/缝环简篇.wen) 与 0 公理等价桥 [SeamLoopIdealEquiv.lean](../wen-equivalence/WenIdealEquiv/SeamLoopIdealEquiv.lean)，`verify_ideal_essays.py` 经双核重放及实机 Lean `v4.30.0-rc2`（`-DwarningAsError=true`）全数 `6/6` 通过。
3. **安全突破 `16 MiB` 单束上限（`op 5` / `op 6`，最高 `128 MiB`）：** 在 `daoli-elab` / `daoli-elab-wasm`、Python 双核桥与 Node 检验套中打通可配置 `KernelBudget`；[test_wen9_budget_and_guitu.mjs](../../../../history/wen-legacy-archive-20261226/tests/test_wen9_budget_and_guitu.mjs) 实测 `36,587,095 B`（`> 32 MiB`）多模块包在默认 `op 1` 触发 `E-LIMIT`，并在 `64 MiB` `op 5` + `op 6` 下与 `wen-kernel.wasm` 及冻结内核字节一致导出（`215,110 B`）。
4. **开放经典／自然中文交互工作台（`tools/daoli.py wen-refine`）：** 扩充繁体→简体正则化（严格保持 `如` 不改写）与古典惯用偏移词表（如 `无为`、`万物`、`因果`、`缘起` 等），支持任意文本 → `(定 | 略 | 缺)` 三分 → 多轮 `探` 交互消解 → 动态生成严格 `.wen` 并通过双核实时校验（`S3`/`U` 坚守 `lean_anchors = []` 与 `NEVER_CERTIFIED_BY_FINITE_LOGS`）。
5. **Wall-3 之外 `归图` 注册表与反模型（`spec/guitu_registry.json` + `tools/daoli.py guitu`）：** 注册 `OperationalSpace` KL-DPI、`QuantumOperatorLayer` Kraus、`StatisticalLearningBounds` NTK、`CatClosure` SheafGluing、`Physics` EntropyProduction、`MMB` ExpressiveMinimality 6 个宿主域（全部核对在盘 Lean 定理锚点、显式公理清单、可执行精确有理数反模型及双核 WASM 存根编译）。

