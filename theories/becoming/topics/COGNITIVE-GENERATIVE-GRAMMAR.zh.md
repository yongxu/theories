# 认知生成文法统一版（`CGG v3.0` — Cognitive-Generative Grammar）

[English](COGNITIVE-GENERATIVE-GRAMMAR.md) · [形式内核](../KERNEL.md) · [`CGG2` v3.0 总成](../../../experiments/cognitive-grammar-dissection/COMPLETE-COGNITIVE-GRAMMAR-V3.zh.md) · [跨会话协作契约](../../../experiments/cognitive-grammar-dissection/CROSS-SESSION-HANDOFF.md) · [`CGG3` 对齐套件](../../../experiments/cognitive-grammar-alignment/README.md) · [`daoli-cgg` 集成契约](../../../daoli-wasm/cgg/INTEGRATION-CONTRACT.md) · [原始对话记录](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md)

**核心立意。** 传统语法中的“名词、动词、形容词、介词”分类，描述的是词汇在表层句法中的静态分工，而非人类与智能体认知组织现实的深层操作。基于 [Ren 2026 年 12 月 4 日的论述](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md) 并接入 [01-ROOT.md](../chapters/01-ROOT.md) 的内在因果流体系，**`CGG v3.0`**（由 `CGG1 × CGG2 × CGG3` 三线零冲突合流构成）将表层词性升级为一体化的**“统一基底 · 活认知演化 · 语用交互 · 双防火墙编译”演算**：

1. **结构（Structure）与动力学（Dynamics）不是两类先天实体。** 山、流动、河流（水分子不断更替而宏观形态借由持续演化维持稳定）、生命，均是同一条因果流在不同观察尺度与不变性下的呈现（`续` / `核`）。
2. **“把动力学抽象成结构”必须拆分为两种性质截然不同的操作**：
   - **抽象 I · 粗粒化 / 商化凝结（`凝化 / Quot`、`类 / Class`、`续 / Cont`）：** 通过等价类或投影映射 $\pi : X \to S$ 将微态折叠为可操作的对象。这一步必然损失信息（`LossTag = coarsened`），并自动生成强制的**盲区义务（`BlindnessObligation`）**——已证明定理 `coarsening_blindness` 与 `surprise_witnesses_blindness`。
   - **抽象 II · 高阶对象化 / 反射提升（`物化 / Reify`、`展开 / Unfold`、`递升 / MetaLift`）：** 将变化映射 $f : \alpha \to \beta$ 本身提升为高阶载体 $\mathrm{DynObj}\;\alpha\;\beta$，**不损失信息**（`LossTag = exact`，且严格满足 `reify_unfold_id : unfoldDyn (reifyDyn f) = f`），从而可递归构造任意阶认知塔（`OrderTower n α`），其绝对自全边界由 Lawvere 对角线定理（`self_reification_diagonal_wall`）给出。
3. **同一因果网内的活认知与语用贯通：** 单一 8 字段极小生成基底 `ValueBase V` 经四条必然相变劈裂展开九大代数纤维；活认知层 $\Gamma \xrightarrow{e} \Gamma'$ 支持意外驱动的可撤销 `破界`（`Op 6`）；真实语用层 $\Gamma_{\text{shared}} \xrightarrow{\text{act}} \Gamma'_{\text{shared}}$（`Op 7`）处理共享背景留白、`止戈` 修复、`私探` 破伪与 `VDPI` 度量原型；全链路受**双防火墙**严密护持（Firewall 1 禁绝有限窗永证；Firewall 2 隔离 `S1` 动力学与无体 `S3` 愿景及 `[U]` 污点）。

---

## 一、四维一体的统一文法架构（`CGG v3.0`）

1. **八族正交组合子 + `U1..U8` + `CGG3` 溯源保护：** 保留 [`Syntax.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Syntax.lean) 与 [`ir.rs`](../../../daoli-wasm/cgg/daoli-cgg/src/ir.rs) 的 8 个正交组合子族（`substrate_dyn`, `compose_coupling`, `boundary_qual`, `projection_role`, `coarse_package`, `higher_reify`, `iter_modal_fixed`, `immanent_firewall`），并内建 `U1..U8`（`几 / ClockGate`、`屡 / InfOften`、`步步[k] / CatalyticStride`、`序读 / FreshRead`、`陈读 / StaleRead`、`见证[T]`、`显束[...]`、`合包[...]`）与 `LiveHandle`（`活柄`）/ `FrozenSymbol`（`冻符`）双防篡改规则（拦截 `E-CGG-SILENT-NOMINALIZATION` 与 `E-CGG-VALENCE-HIJACK`）。
2. **九大参数代数纤维（`FiberKind`，对齐 `ValueBase V`、`CB`/`CFP` 与 `W_OTHER` 前瞻接口）：**
   `bool_and`、`nat_add`、`nat_max`、`mat2_noncomm`、`prod_multi`、`cost_cb`、`metric_cfp`、`field_wother`（`域纤维`）、`comp_wother`（`算纤维`），统一输出 `(idempotent, cancellative, commutative, total)` 相变旗标、`ProjectionStage`（5 阶投影阶段）与 6 条反洗白义务账本 `OBL_*`。
3. **五阶递归认知塔与古汉语 `AB/BA` 非对称组合：**
   `生 → 生长 → 生长规律 → 规律的演化 → 演化规律` 保持严格升阶 `[0, 1, 2, 3, 4]`；古汉语构式 `能生` / `所生` / `相生` / `生生` / `化生` / `生化` 与 `蜜蜂`（中心=`蜂`）vs `蜂蜜`（中心=`蜜`）、`牛奶` vs `奶牛` 严格遵守构式唯一性（`|parses| = 1`）。
4. **活认知演化（`Op 6`）与共享语境语用引擎（`Op 7`）：**
   - `Op 6`（[`live_ctx.rs`](../../../daoli-wasm/cgg/daoli-cgg/src/live_ctx.rs)）：支持基于意外见证的盲区纤维劈裂与 `cgg-rb-v1:` 自足令牌回滚，强制保留 `OBL_FIREWALL1_NO_ETERNAL` 与 `OBL_FIREWALL2_NO_ENTAILS`。
   - `Op 7`（[`pragmatics.rs`](../../../daoli-wasm/cgg/daoli-cgg/src/pragmatics.rs)）：在纯 `#![no_std]` 无浮点有理数算术 `Rat` 上实现 `SharedContext` 7 类言语行为（`Assert`/`Ask`/`Commit`/`Warn`/`RepairZhige`/`Challenge`/`OfferS5`）、语境漂移检测、冷酷触发 vs `止戈` 恢复、`私探` 破伪、`MetricConcept` `VDPI` 运输校验与双防火墙硬门禁。

---

## 二、机器核验总账（已落地 `main` 的三线实证收据）

### 2.1 Lean 4 零公理形式化（`Init`-Only，三线合计 `425` 条定理）

1. **`CGG1` · [`CognitiveGrammar`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean)**（收据：[`cognitive-grammar-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)）：
   - 覆盖 7 个模块（`Syntax`, `Semantics`, `Metatheory`, `UCICLowering`, `ParametricFiber`, `LiveCognition`, 根模块），共 **`252` 条定理**（`51` 条旗舰、`985` 条声明）——**全部 `0` 公理 `[]`**（零 `propext`、`Classical.choice`、`Quot.sound`）。
2. **`CGG2` · [`CognitiveSubstrate`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Substrate.lean)**（总成：[`COMPLETE-COGNITIVE-GRAMMAR-V3.zh.md`](../../../experiments/cognitive-grammar-dissection/COMPLETE-COGNITIVE-GRAMMAR-V3.zh.md)）：
   - 覆盖 5 个模块（`ValueBase`, `PhaseSplits`, `UniversalCombinators`, `LiveCognition`, `Pragmatics`），共 **`118` 条定理**（`42` 条旗舰、`420` 条声明）——**全部 `0` 公理 `[]`**；并完成 [`live_cognition_lab.py`](../../../experiments/cognitive-grammar-dissection/live_cognition_lab.py)（`9/9 OK`）、[`pragmatics_engine.py`](../../../experiments/cognitive-grammar-dissection/pragmatics_engine.py)（`6/6 PASS`, `10/10 OK`）与 **`125/125` Ring 1–3 全集证伪**（`70` 直接吸收、`26` Mathlib 桥、诚实记录 `29` 条残余硬墙）。
3. **`CGG3` · [`CognitiveGrammarAlignment`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Core.lean)**（导览：[`experiments/cognitive-grammar-alignment/README.md`](../../../experiments/cognitive-grammar-alignment/README.md)）：
   - 覆盖 4 元组溯源守恒与防静默名物化/效价劫持定理，共 **`55` 条定理**（`113` 条声明）——**全部 `0` 公理 `[]`**，配套 7 体制 CRN 压力实验室。

> **合计（已落地 `main`）：`252 + 118 + 55 = 425` 条严格 `0` 公理 `Init`-only Lean 4 定理。** （并行中的同伴会话 `CGG2` 当前正进一步推进 Lean 底座大一统、`W_OTHER` 半环/计算纤维证明及 Mathlib 自动宿主桥。）

### 2.2 纯 Rust、零导入 `wasm32`（直连 `daoli-kernel`）与 Python 差分预言机

- **Rust + `daoli-kernel` 引擎（[`daoli-wasm/cgg/`](../../../daoli-wasm/cgg/daoli-cgg/src/lib.rs)）：**
  - `cargo test`（[`cgg_suite.rs`](../../../daoli-wasm/cgg/daoli-cgg/tests/cgg_suite.rs)）：**`10/10` 测试全绿**（`0` 警告）。
  - 纯 `wasm32-unknown-unknown` 发行产物（`daoli_cgg_wasm.wasm`）：**`394,753` 字节**，**`0` 宿主/WASI 导入**，导出 `memory`、`daoli_alloc`、`daoli_reset`、`daoli_invoke`（**Ops `1..8`**）。
  - Node 23 无头验证（[`test_cgg_wasm.mjs`](../../../daoli-wasm/cgg/test_cgg_wasm.mjs)）：**Ops `1..8` 全部通过**，包含 WASM 内实时执行 `daoli_kernel::verify_dcert_against_goal_bundle`（`"DCERT\x01"`）、`daoli_kernel::export_env_to_lean4`、`Op 6` 活认知、`Op 7` 语用 `6/6` 场景与双防火墙拦截、以及 `Op 8` 编译器桥接清单。
- **Python 参考与差分语料库（`experiments/guarded-alignment-runtime/`）：**
  - [`unified_compiler.py`](../../../daoli/unified_compiler.py)（接替已退役并经 `daoli_cgg_wasm` 承载的 `cgg_reference.py`，存档于 `refs/salvage/prc10-retired-parsers-20261206`）、[`cgg_golden_v1.json`](../../../daoli/cgg_golden_v1.json)（**`92` 项黄金用例 `G01–G92`**）、[`test_cgg.py`](../../../experiments/guarded-alignment-runtime/tests/test_cgg.py)：在 `python3 -B -O` 下 **`3/3` 测试全绿（`0.290s`）**，实现 Python、纯 `wasm32` 与 Lean 4 零公理收据的 100% 差分一致。

---

## 三、下游主编译器接入手册（[`INTEGRATION-CONTRACT.md`](../../../daoli-wasm/cgg/INTEGRATION-CONTRACT.md)）

待并行的主编译器分支（`daoli-compiler-walls`、`tw/m1-prc12`）与 `CGG2` Option B 合流 `main` 后，下游只需按契约零冲突接入：
1. 在 `daoli-wasm/Cargo.toml` 加入 `"cgg/daoli-cgg"` 与 `"cgg/daoli-cgg-wasm"` 成员，通过 **`Op 8`** 机器读取 9 纤维、7 类言语行为、防火墙错误码与 `daoli_elab_hooks`；
2. **`PRC2`（[`zh_grammar.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/zh_grammar.py)）与 `daoli-core`**：按 `Op 4` `migration_summary` 将静态 `RoleKind` 迁移为 CGG 8 族组合子；
3. **`daoli-elab` 与 `wen-compiler`**：挂载 `Op 3`（`.dcert` 核验）、`Op 6`（活 `破界`/回滚）与 `Op 7`（共享语境 `止戈`/`私探`/`VDPI`/`OfferS5` 防火墙隔离）；
4. **数学前沿联攻：** 与 `CGG2` 正在攻关的 `W_OTHER`（`SemiringFieldFiber` / `ComputationFiber`）及 Mathlib 宿主桥双向对齐，保持 `0`-公理微核与 `wasm32` 的纯净边界。
