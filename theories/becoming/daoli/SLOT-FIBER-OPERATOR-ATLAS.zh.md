# 《多纤算子图谱》—— 28 字正交句法槽位多纤算子图谱、`如` 字四槽与古典「文」表层人体工学（`WENLI5`）

[文理总纲](WENLI-CORE.zh.md) · [工作总纲](../../../AGENTS.md) · [公开立场 `THEWAY`](../../../THEWAY.md) · [实证与败绩 `TESTS`](../../../TESTS.md) · [图谱 SSOT `slot_fiber_atlas.json`](../../../spec/slot_fiber_atlas.json) · [Lean 形式化 `SlotFiberAtlas.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/SlotFiberAtlas.lean) · [古典「文」`文理多纤.wen`](../../../daoli-wasm/wen-li/文理多纤.wen) · [Rust 槽位调度 `slot_dispatch.rs`](../../../daoli-wasm/crates/daoli-elab/src/slot_dispatch.rs) · [Python 调度器 `slot_fiber_dispatch.py`](../../../daoli/semantic_compiler/slot_fiber_dispatch.py) · [预注册协议 `PROTOCOL.md`](../../../experiments/slot-fiber-atlas-eval/PROTOCOL.md) · [实证与诚实撞墙 `RESULTS.md`](../../../experiments/slot-fiber-atlas-eval/RESULTS.md)

> **地位、四方一致性与硬界声明（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2）：**
> - **四方单源一致（4-Way SSOT Parity）**：[`spec/slot_fiber_atlas.json`](../../../spec/slot_fiber_atlas.json)（`schema_version: "wenli-slot-fiber-atlas-v1"`，**`28` 个核心多义汉字 × `19` 个正交句法槽位 × `83` 条义项**，零浮点）在 Lean [`WenLi.SlotFiberAtlas`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/SlotFiberAtlas.lean)、Rust [`daoli-elab::slot_dispatch`](../../../daoli-wasm/crates/daoli-elab/src/slot_dispatch.rs)（`daoli-elab-wasm` `op = 8`）与 Python [`slot_fiber_dispatch.py`](../../../daoli/semantic_compiler/slot_fiber_dispatch.py) 之间严格 1-to-1 对齐。
> - **`[proved]`（0-公理 Lean 4.30.0-rc2 `Init`-only）**：`WenLi.SlotFiberAtlas` 新增至 `WenLi` 10 模块包（全包 **`230` 条定理、`190` 个定义、`76` 个类型，共 `496` 声明、`420` 次 `#print axioms == []`、`-DwarningAsError=true` 零警告、`20/20` 负向篡改全拦**，含槽位互斥刻画 `slotDecoder_exact_iff_disjoint` / `sameSlot_collision_refutes_decoder`、裸 `如` 忘槽成缺 `bare_ru_forgetting_slot_creates_queV`、`当/常` FW2 `dangChang_s1_slot_not_entails_s3` 与四组新解锁算子定理）。
> - **`[verified: dual-kernel WASM, EXACT_LEAN=0]`**：古典「文」[`文理多纤.wen`](../../../daoli-wasm/wen-li/文理多纤.wen)（`12` 源码 `律` / `17` 导出 0-ax 定理）并入 `daoli-wasm/wen-li/` 自证（**`6/6` 模块 `daoli-goal` `S1` 洁净、`146` 源码定理 / `222` 导出 0-ax Lean 4 定理、`37/37` 篡改双核全拦、`wen-stage2 == stage3` 不动点、`6/6` 悬崖态全绿**）。
> - **`[tested]`**：Rust `#![no_std]` `#![forbid(unsafe_code)]` 零浮点、**`daoli-kernel` 与 `daoli-goal` 0 字节改动**（`cargo test -p daoli-elab -p daoli-elab-wasm` **`47/47`** 绿，`wasm32` `1,312,845 B` 0 导入 0 浮点）；Python `-B -O`（`51/52` 无 live WASM / **`52/52`** 接 live `op=8` 全绿）及预注册语料实测（见第七节）。
> - **双不推硬界**：**`验 ⊭`**（`overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`，有限样本测试绝不签发永恒语义安全证书）· **`独 ⊭`**（[`THEWAY.md`](../../../THEWAY.md)，所有 `S3/U` 词条硬锁 `forbid_lean_anchors = true` 与 `lean_anchors = []`，绝不偷渡为纯动力学定理）。

---

## 一、核心原理：以「正交句法槽位」替代无结构单字猜词

古汉语与「文」的真实多义性并非靠“静态词典硬钦定唯一义项”或“全量穷举枚举”就能消解。沿着 [`WENLI-CORE.zh.md`](WENLI-CORE.zh.md)「表 $p : \text{里} \to \text{表}$」的投影几何：

1. **槽位即是表层坐标（`SlotSpec.slotView`）**：当把单字出现的**句法位置（`SyntacticSlot`，共 `19` 个正交槽位）**显式纳入投影坐标时，原本在同一字形上混叠的多个算子（如 `如` 兼有条件假设、关系同态、举例见证、忠实修饰四义）分别落入互不相交的槽位纤维；
2. **充要刻画定理（`slotDecoder_exact_iff_disjoint`、`[proved]`）**：只要且仅当同一活跃 `(字形, 槽位)` 内不含互斥算子（`SlotFiberDisjoint`），基于槽位的确定性解码器就是精确的（`SlotDecoderExact`）；反之若强行在同槽内混并不同算子（`sameSlot_collision_refutes_decoder`），不存在任何精确解码器；
3. **诚实退避（`MetaFork` 与 Rule 2 `?op_如`）**：
   - 若同一 `(字形, 槽位)` 确存在跨界分叉（本图谱仅 **`当`、`常`** 标记 `same_slot_meta_fork: true`，在同一 `AdverbMod` 槽位下分叉出 `S1` 描述义与 `S3` 规范义），调度器**绝不二选一硬猜**，而显式吐出 `MetaFork`（`NEEDS_PROBE`），且 Lean 证成 `dangChang_s1_slot_not_entails_s3`（同槽 `S1` 永不蕴涵 `S3`）；
   - 若上下文不足以确定槽位，非 `当/常` 字一律诚实退回 `unmapped_yet:?op_<字>`——对保护字 **`如`** 尤严格遵守 Rule 2 **`?op_如`**（详见第三节）。

---

## 二、19 个正交句法槽位与 28 字多纤图谱总览

### 2.1 `19` 个正交句法槽位（[`spec/slot_fiber_atlas.json`](../../../spec/slot_fiber_atlas.json)）

| 槽位枚举 (`SyntacticSlot`) | 中文称谓 | 展开/脱糖语义角色 |
| :--- | :--- | :--- |
| `CondHead` | 假设条件头 | 假设域或条件境前提绑定（`SupposeHorizon` / `WhenAtHorizon`） |
| `RelPred` | 关系谓词槽 | 二元关系谓词、序比较或跨境同态（`HorizonMorphism`） |
| `ExemplarHead` | 举例见证头 | 存在性例证或见证引出（`ExemplarWitness`） |
| `AdverbMod` | 状语修饰槽 | 方式、忠实度或跨层模态限定（如实、当然/常） |
| `TypeAnn` | 型注归属槽 | 型归属、定义等同或定语细化（`为`/`之`/`即`/`乃`） |
| `TransformTarget` | 化转目标槽 | 状态转变的目标形态（`化 A 为 B`） |
| `BearerSlot` | 承载工具槽 | 工具、立足境域或起止载体（`以`/`于`/`自`） |
| `ProjField` | 投影字段槽 | 结构投影或字段访问（`x 之 f`） |
| `AnaphorObj` | 回指宾语槽 | 约束变量回指宾语（`抓之`、`观之`） |
| `SubjPredNom` | 名物化定界槽 | 理解子集与存在像（`所` `SuoImage`、`者` `ZheSlice`） |
| `ClauseJoin` | 句间连结槽 | 句间构造合取、因果与递推（`而`/`则`/`即`/`乃`/`故`/`以`） |
| `ReflexiveSource` | 反身源起槽 | 反身对角自指与起点（`自强`、`自证`） |
| `DeclHead` | 声明领衔槽 | 模块与顶层声明头（`定`/`引`/`行`） |
| `TacticHead` | 策略证明头 | LCF 证明策略头（`引`/`化`/`反` 等） |
| `RegisterTag` | 语域标尺槽 | 认识分层或不可信引用隔离标尺（`用 [S2]` / `引 [U]`） |
| `ActionVerb` | 能动谓词槽 | 能动干预、构造施加、观测与量度（`生`/`观`/`度`/`量`/`节`/`衡`/`界`/`化`/`行`/`为`/`以`/`用`/`引`/`反`） |
| `CarrierNoun` | 载体名词槽 | 维续载体、界限、刻度与律则（`生`/`观`/`度`/`量`/`节`/`衡`/`界`/`化`/`行`/`故`/`常`/`用`） |
| `DomainOp` | 域算子槽 | 域内形式算子与闸门组合子（`定`/`之`/`所`/`观`/`度`/`节`/`衡`/`界`/`反`） |
| `NormativeHead` | 规范立向头 | `S3` 规范立向头（**硬禁 Lean 锚点**：`生[生生]`/`当`/`常`） |

### 2.2 `28` 个核心多义字分栏与跨层义项（共 `83` 条义项）

1. **13 个结构虚词（`structural_13`，全部 `S1`）**：
   - **`如`**（4 槽）：`CondHead`（`SupposeHorizon`）、`RelPred`（`HorizonMorphism`）、`ExemplarHead`（`ExemplarWitness`）、`AdverbMod`（`FidelityMatch`）；裸位守恒 `?op_如`。
   - **`以`**（4 槽）：`BearerSlot`（`InstrumentMap`）、`CondHead`（`PremiseGround`）、`ActionVerb`（`SelectCarrier`）、`ClauseJoin`（`GoalPurposeJoin`）。
   - **`为`**（4 槽）：`TransformTarget`（`TransitionTarget`）、`TypeAnn`（`TypeAscription`）、`ActionVerb`（`DoIntervene`）、`RelPred`（`RoleAsRel`）。
   - **`之`**（4 槽）：`ProjField`（`FieldProjection`）、`AnaphorObj`（`AnaphorRef`）、`TypeAnn`（`GenitiveRefine`）、`DomainOp`（`StepTransitionTo`）。
   - **`而`**（3 槽）：`ClauseJoin`（`SeqConjunction`）、`AdverbMod`（`AdverbialLink`）、`CondHead`（`ConcessiveCond`）。
   - **`所`**（2 槽）：`SubjPredNom`（`SuoImage`）、`DomainOp`（`FiberLocus`）。
   - **`者`**（2 槽）：`SubjPredNom`（`ZheSlice`）、`CondHead`（`TopicFrame`）。
   - **`于`**（2 槽）：`BearerSlot`（`ContextLoc`）、`RelPred`（`OrderCompare`）。
   - **`自`**（3 槽）：`ReflexiveSource`（`ReflexiveDiag`）、`BearerSlot`（`SourceOrigin`）、`AdverbMod`（`AutonomousStep`）。
   - **`则`**（2 槽）：`ClauseJoin`（`ImpliesThen`）、`RelPred`（`LawPattern`）。
   - **`即`**（2 槽）：`ClauseJoin`（`DirectImplies`）、`TypeAnn`（`DefinitionalEq`）。
   - **`乃`**（2 槽）：`ClauseJoin`（`NecessaryConsequent`）、`TypeAnn`（`CopulaIdentify`）。
   - **`故`**（2 槽）：`ClauseJoin`（`ThereforeEntail`）、`CarrierNoun`（`CausalPremise`）。
2. **10 个内容与名动两栖算子（`content_10`）**：
   - **`生`**（`ActionVerb` `S1:GfpGenerate`、`CarrierNoun` `S1:ViabilityCarrier`、`NormativeHead` `S3:ShengShengOrientation [forbid_lean_anchors=true]`）；
   - **`定`**（`DomainOp` `S1:DingVJudgment`、`ActionVerb` `S1:DischargeProbe`、`DeclHead` `S1:DefDecl`）；
   - **`观`**（`ActionVerb` `S1:ObserveProj`、`CarrierNoun` `S1:HorizonView`、`DomainOp` `S2:EmpiricalInspect`）；
   - **`度`**（`CarrierNoun` `S1:HorizonScale`、`ActionVerb` `S1:MeasureTransfer`、`DomainOp` `S2:CalibratedGauge`）；
   - **`量`**（`CarrierNoun` `S1:MeasureCarrier`、`ActionVerb` `S1:QuantifyDebt`）；
   - **`节`**（`CarrierNoun` `S1:CycleSegment`、`ActionVerb` `S1:RestrictStep`、`DomainOp` `S1:StepClamp`）；
   - **`衡`**（`DomainOp` `S1:AdjointClamp`、`CarrierNoun` `S1:BalanceInvariant`、`ActionVerb` `S1:AdjudicateFiber`）；
   - **`界`**（`CarrierNoun` `S1:BoundarySurface`、`ActionVerb` `S1:PartitionHorizon`、`DomainOp` `S1:FirewallBoundary`）；
   - **`化`**（`ActionVerb` `S1:StateTransform`、`TacticHead` `S1:SimpTactic`、`CarrierNoun` `S1:TransformCarrier`）；
   - **`行`**（`ActionVerb` `S2:ExecuteBoundedRun`、`CarrierNoun` `S1:TraceCarrier`、`DeclHead` `S1:ExecBlockHead`）。
3. **5 个 `CP1 / FW2` 边界词（`cp1_fw2_5`）**：
   - **`当`**（`same_slot_meta_fork: true`）：`CondHead`（`S1:WhenAtHorizon`）、`AdverbMod`（`S1:HorizonMatch` vs **`S3:NormativeOughtMod`**）、`NormativeHead`（**`S3:NormativeOught`**）。
   - **`常`**（`same_slot_meta_fork: true`）：`CarrierNoun`（`S1:DynamicInvariant`）、`AdverbMod`（`S1:AlwaysInvariant` vs **`S3:PrescriptiveNormMod`**）、`NormativeHead`（**`S3:NormativeConstant`**）。
   - **`用`**（3 槽）：`RegisterTag`（`S2:RegisterContact`）、`ActionVerb`（`S1:ApplyOperator`）、`CarrierNoun`（`S1:OperationalUse`）。
   - **`引`**（4 槽）：`DeclHead`（`S1:ModuleImport`）、`TacticHead`（`S1:IntroTactic`）、`ActionVerb`（`S1:InduceWitness`）、`RegisterTag`（**`U:UntrustedReadingQuote`**，Wall 3 强隔离 `E-WALL3-DU-ISOLATED` / `E-READ-IMPORT`）。
   - **`反`**（3 槽）：`TacticHead`（`S1:ContradictionTactic`）、`DomainOp`（`S1:BoolNotConverse`）、`ActionVerb`（`S1:ReflectReverse`）。

---

## 三、`如` 字四槽消歧与 Rule 2 保护（`?op_如`）

`如` 曾被视为必须全局冻结为 `unmapped_yet` 的危险多义字。本图谱将其拆解为**「条件满足即精细展开、无槽位即绝对保底」**的两段契约：

| 槽位 / 复合守卫 | 典型形式 | 分派算子（`S1`） | 展开/形式意义 |
| :--- | :--- | :--- | :--- |
| **`CondHead`** | `如 P 则 Q` / `如 P 而 Q 则 R` | `SupposeHorizon` | 构造前提受限子视野 `supposeView v H`，满足 `suppose_horizon_discharge_iff` |
| **`RelPred`** | `甲 如[p] 乙` | `HorizonMorphism` | 在投影 `p` 下展开为 `p 甲 = p 乙`（`ViewAgree`），支撑 `sim_morphism_preserves_{lueV,gfpViable}` |
| **`ExemplarHead`** | `如证 w 曰 pf` / 举例引证位 | `ExemplarWitness` | 构造存在见证对 `Exists.mk w pf` |
| **`AdverbMod`** | 原子复合词 `如实` / `如是` | `FidelityMatch` | 保守原子匹配，绝不拆裂双字习语 |
| **裸 `如` / `假如`（Rule 2）** | 无槽位裸 `如`、`假如抓鐵索則穩。` | **`unmapped_yet:?op_如`** | Lean 证成 `bare_ru_forgetting_slot_creates_queV`；编译器与 `daoli-elab` 一律报错 `E-OPEN-LOCUS` / `E-SEAL-UNMAPPED-RU`，绝不猜测或吞字 |

---

## 四、古典「文」表层人体工学落地（`daoli-elab/src/surface.rs` & `tactic.rs`）

Track 2 在保持冻结微核 [`daoli-kernel`](../../../daoli-wasm/crates/daoli-kernel/src/term.rs)（v1.1）与 [`daoli-goal`](../../../daoli-wasm/crates/daoli-goal/src/lib.rs) **0 字节改动**的前提下，直接在 [`surface.rs`](../../../daoli-wasm/crates/daoli-elab/src/surface.rs) 与 [`tactic.rs`](../../../daoli-wasm/crates/daoli-elab/src/tactic.rs) 将上述高频槽位做成一等古典「文」语法糖（全部生成核心 μCIC 项，最终经 `daoli-goal` + `DCERT\x01` 独立核验）：

- **`如 P 则 Q`（`CondHead`）** 与 **`如 P1 而 P2 则 Q`**：自动脱糖为依值蕴涵链 `P1 -> P2 -> Q`；
- **`甲 如[p] 乙`（`RelPred`）**：展开为投影一致等式 `p 甲 = p 乙`（`ViewAgree`）；
- **`如证 w 曰 pf`（`ExemplarHead`）**：展开为匿名存在构造子对；
- **裸 `如`（Rule 2）**：无论处于表达式位或策略位，均保留为命名洞位 `SExpr::Hole(Some("如"))`，触发诚实 `E-OPEN-LOCUS`；
- **`x 之 f`（`ProjField`）**：直接等价于字段投影 `SExpr::Proj(x, f)`；
- **`有 (x : A), B` / `有 x : A, B`**：存在量词绑定 `Exists (fun x : A => B)`；
- **`A 而 B`（`ClauseJoin`）**：逻辑合取 `SExpr::And(A, B)`；
- **新增一等中文策略**：`证有 args`（构造子见证引入）、`对称` / `对称 arg`（等式对称）、`传递 mid`（等式传递）。

所有新增古典「文」用法在 [`slot_dispatch_suite.rs`](../../../daoli-wasm/crates/daoli-elab/tests/slot_dispatch_suite.rs) 实测通过并生成 `goal_origin == "daoli-goal"` 且 `S1` 洁净的 `DCERT\x01` 与 0-ax Lean 4，且既有的 `文理四律/七子/名树/合阻/总纲` 与 `06_wenli_self_statement.wen` 全数无回退通过。

---

## 五、新解锁的一等算子语义（`[proved]` 0-ax Lean 4 & 古典「文」）

在 [`WenLi/SlotFiberAtlas.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/SlotFiberAtlas.lean) 与 [`文理多纤.wen`](../../../daoli-wasm/wen-li/文理多纤.wen) 中，四组长期受阻的多义算子现已证明为 `境 · 衡 · 迭 · 格` 的直接推论：

1. **境同态（`HorizonMorphism` ← `如` `RelPred`）**：`sim_morphism_preserves_lueV` 证成跨境同态保持局境安全省略 `LueV` 的拉回；`sim_morphism_preserves_gfpViable` 证成前向模拟保持余归纳维续 `GfpViable`；
2. **条件前提子视野（`SupposeHorizon` / `supposeView` ← `如` `CondHead`）**：`suppose_horizon_discharge_iff` 证成条件视野上的 `DingV` 等价于局纤存在 `SigmaV v H b` 配全纤条件不变性 `PiV v (SupposeHorizon H P) b`；
3. **`所 ⊣ 之` 理解伴随（`ZheSlice` / `SuoImage` ← `所`、`者`、`之`）**：`suo_image_adj_pullback` 证成存在像 `SuoImage v A` 与理解子型 `ZheSlice A` 上拉回的精确伴随等价；
4. **`为` vs `观` 干预裂纤（`InterveneVsObserve`）**：`intervene_vs_observe_fiber_split` 证成被动观测 `obsView` 不可区分但主动干预 `doAct` 分叉时，被动视野必成 `QueV` 裂纤且否决任何仅靠被动观测的完备证书。

---

## 六、WASM `op = 8` 与 Python 双端调度契约（`[tested]`）

- **Rust WASM `op = 8`**（[`daoli-elab-wasm/src/lib.rs`](../../../daoli-wasm/crates/daoli-elab-wasm/src/lib.rs)，`1,312,845 B`、`0` imports、`0` floats）：支持 `audit_atlas`、`resolve_slot`、`analyze_clause`、`desugar_and_verify` 四个 JSON 动作，自动生成 `wenli-slot-dispatch-v1` 报告、`fw2_taint` 与 `fiber_ir`，并在 `desugar_and_verify` 中直通冻结 `daoli-goal` + `DCERT\x01` 验证。
- **Python 调度与桥接**（[`slot_fiber_dispatch.py`](../../../daoli/semantic_compiler/slot_fiber_dispatch.py)）：纯标准库 `-B -O` 安全、零浮点，已接入 [`wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py)（`evaluate_wenli` 附带 `slot_dispatches`）与 [`fiber_ir_bridge.py`](../../../daoli/semantic_compiler/fiber_ir_bridge.py)（`to_fiber_ir` 同步携带槽位分派结果，保留原生 `SealGate` 封存门控不重复造轮）。

---

## 七、预注册盲测结果与诚实撞墙记录（[`RESULTS.md`](../../../experiments/slot-fiber-atlas-eval/RESULTS.md)）

严格遵循 [`AGENTS.md`](../../../AGENTS.md) 规则 2，评估协议在跑分前冻结于 [`PROTOCOL.md`](../../../experiments/slot-fiber-atlas-eval/PROTOCOL.md)（`SEED = 20261208`，全整数计数与基点 `bps`，`10000 bps = 100.00%`），所有未达标处公开留存于 [`RESULTS.md`](../../../experiments/slot-fiber-atlas-eval/RESULTS.md) 与 [`slot_eval_receipt.json`](../../../experiments/slot-fiber-atlas-eval/results/slot_eval_receipt.json)：

| 评测切片 | 基线（无槽位） | 图谱调度后（`slot_fiber_dispatch`） | 预注册门槛 | 诚实裁定 |
| :--- | ---: | ---: | :--- | :--- |
| **A1 `如` (`24` 探针) Rule 2 完整性** | `24/24` (`10000 bps`) | **`24/24` (`10000 bps`)** | `== 10000 bps` | **`PASS`**（6 例诚实退回 `?op_如`） |
| **A1 `如` (`24` 探针) 严格准确率** | `0/24` (`0 bps`) | `14/24` (`5833 bps`)；已解 `14/18` (`7778 bps`) | `>= 6500 bps` | **`DEFEATED_RU_PROSE_WALL`**（无严格句法框的自由散文 `如其序`/`如其愿` 撞墙，4 例误判 + 6 例诚实弃权全数原文留存） |
| **A2 域外控制 (`241` 探针)** | `—` | **`241/241` (`10000 bps`)** | `== 10000 bps` | **`PASS`**（0 域外越界幻觉） |
| **A2 域内 `生` (`24` 探针)** | `8/24` (`3333 bps`) | `5/24` (`2083 bps`)，15 例诚实弃权 | — | 公开记录：`生` 在 `raw_nascent_scholar`（如 `先生`）及无槽位散文中大量退避，不冒充全域词典 |
| **B1 留出古文 `如` (`129` 次) Rule 2** | `0` 消歧 | **`129/129` (`10000 bps`)**（`63` 槽/守卫 + `66` `?op_如`） | `== 10000 bps` | **`PASS`** |
| **B2 `SCH1` L2b `{当,生,用}` (`78` 题)** | `15/78` (`1923 bps`) | **`61/78` (`7821 bps`)** | `>= 7500 bps` & `+2000` | **`PASS`**（相对无槽位基线提升 **`+5898 bps`**） |
| **B2 留出全局裸同形字 `{当,常,生,用}`** | `0/416` (`0 bps`) | `243/416` (`5841 bps`) 诚实弃权 | `< 1500 bps` 否则撞墙 | **`DEFEATED_BARE_HOMOGRAPH_WALL`**（古文无显式框架时 58.41% 诚实弃权，拒绝幻觉猜词） |
| **B3 `FW2` `forbid_lean_anchors`** | 朴素串匹配误标 `220` 条 | **`0` 锚点泄漏 (`10000 bps`)** | `== 10000 bps` | **`PASS`**（且正确救回 `105` 例安全 `S1` 复合词如 `定义`/`非常`/`生命`） |

---

## 八、可复现一键校验命令

```bash
# 1. 0-公理 Lean 10 模块包与 20/20 负向篡改
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/check_wen_li.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/test_wen_li_tampers.py

# 2. 古典「文」6 模块双镜自证（EXACT_LEAN=0，37/37 篡改全拦）
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-li/verify_wen_li_self.py

# 3. Rust slot_dispatch / daoli-elab-wasm（CARGO_TARGET_DIR 隔离出工作树）
PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR=/tmp/wenli5-shepherd-cargo cargo test --manifest-path daoli-wasm/Cargo.toml -p daoli-elab -p daoli-elab-wasm

# 4. Python -B -O 单元测试 + 预注册盲测复核
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest daoli/semantic_compiler/tests/test_wenli_kernel.py daoli/semantic_compiler/tests/test_wenli_growth.py daoli/semantic_compiler/tests/test_fiber_ir_bridge.py daoli/semantic_compiler/tests/test_slot_fiber_dispatch.py
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/slot-fiber-atlas-eval/run_eval.py --check
```
