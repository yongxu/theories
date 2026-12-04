# 认知生成文法完整版（`CGG v1.0` — Cognitive-Generative Grammar）

[English](COGNITIVE-GENERATIVE-GRAMMAR.md) · [形式内核](KERNEL.md) · [L2 无损规范](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [原生字数内核](DAOLI-NATIVE-KERNEL.zh.md) · [原始对话记录](../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md)

**核心立意。** 传统语法中的“名词、动词、形容词、介词”分类，描述的是词汇在表层句法中的静态分工，而非人类与智能体认知组织现实的深层操作。基于 [Ren 2026 年 12 月 4 日的论述](../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md) 并接入 [01-ROOT.md](chapters/01-ROOT.md) 的内在因果流体系，**`CGG v1.0`** 建立了一套可直接驱动编译器的**“结构 · 动力学 · 递归抽象”统一演算**：

1. **结构（Structure）与动力学（Dynamics）不是两类先天实体。** 山、流动、河流（水分子不断更替而宏观形态借由持续演化维持稳定）、生命，均是同一条因果流在不同观察尺度与不变性下的呈现（`续` / `核`）。
2. **“把动力学抽象成结构”必须拆分为两种性质截然不同的操作**：
   - **抽象 I · 粗粒化 / 商化凝结（`凝化 / Quot`、`类 / Class`、`续 / Cont`）：** 通过等价类或投影映射 $\pi : X \to S$ 将微态折叠为可操作的对象。这一步必然损失信息（`LossTag = coarsened`），并自动生成强制的**盲区义务（`BlindnessObligation`）**——已证明定理 `coarsening_blindness`：凡经 $\pi$ 分解的谓词均无法分离被合并的微态纤维。
   - **抽象 II · 高阶对象化 / 反射提升（`物化 / Reify`、`展开 / Unfold`、`递升 / MetaLift`）：** 将变化映射 $f : \alpha \to \beta$ 本身提升为高阶载体 $\mathrm{DynObj}\;\alpha\;\beta$，**不损失信息**（`LossTag = exact`，且严格满足 `reify_unfold_id : unfoldDyn (reifyDyn f) = f`），从而可递归构造任意阶认知塔（`OrderTower n α`），其绝对自全边界由 Lawvere 对角线定理（`self_reification_diagonal_wall`）给出。
3. **同一因果网内的三层贯通：** 现实因果演化（`缘 / 及`） $\to$ 内部有界子系统的粗粒化与高阶重入 $\to$ 跨人机对齐的公共三表语言（`Zh ⇄ Math ⇄ Ascii`），并由**双防火墙**严密护持：**Firewall 1**（有限窗监视器永不可认证永恒成立）与 **Firewall 2**（`S1` 动力学永不蕴涵无体 `S3` 愿景/规范，且 `[U]` 读数永不渗入逻辑项）。

---

## 一、八族正交组合子代数（`CGG-IR v1`）

每一条 CGG 表达式均落入以下 8 个正交族之一（对应 Lean [`Syntax.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/CognitiveGrammar/Syntax.lean) 与 Rust [`ir.rs`](../../daoli-wasm/cgg/daoli-cgg/src/ir.rs)）：

| # | 组合子族 | 核心构造子（`CGGExpr`） | 三表记法（`中文` / `数学` / `ASCII`） | 认知功能与阶层 |
|---:|---|---|---|---|
| 1 | **基底与动力学**（`substrate_dyn`） | `Var`, `Root(name, taint)` | `元(x)` / `var(x)` / `var(x)`；`生` / `生` / `生` | 基底载体与裸过程/裸关系（`0` 阶） |
| 2 | **复合与耦合**（`compose_coupling`） | `Seq`, `Meet`, `Prod`, `Converse`, `Mutual` | `而` / `;` / `seq`；`且` / `⊓` / `meet`；`与` / `×` / `prod`；`逆` / `˘` / `converse`；`相(R)` / `Mutual(R)` / `mutual(R)` | 串行复合、交汇、并联、逆向与循环互耦 |
| 3 | **边界与限定**（`boundary_qual`） | `Guard`, `Restrict`, `Not`, `Implies` | `护(P, B)` / `Guard(P, B)` / `guard`；`限(D, B)` / `Restrict(D, B)` / `restrict`；`非` / `¬` / `not`；`若…则…` / `→` / `imp` | 性质约束、定义域限定、否定与蕴涵 |
| 4 | **端投影与角色**（`projection_role`） | `DomProj`（`能`）, `CodProj`（`所`）, `Bearer`（`者`）, `RoleApp`（`施`） | `能(R)`（`能生`） / `Dom(R)` / `dom`；`所(R)`（`所生`） / `Cod(R)` / `cod`；`者(P)` / `Bearer(P)` / `bearer`；`施[r](F, A)` / `Role[r](F, A)` / `app[r]` | 古汉语组合子显式化：从关系两端投射出施事端、受事端与承载者 |
| 5 | **粗粒化与打包**（`coarse_package`） | `ClassPack`（`类`）, `ContPack`（`续`）, `ClosedPack`（`闭`）, `QuotPack`（`凝化`） | `类(E)` / `Class(E)` / `class`；`续(R, C)` / `Cont(R, C)` / `cont`；`闭(R, P)` / `Closed(R, P)` / `closed`；`凝化[π](E)` / `Quot[π](E)` / `quot[π]` | **抽象 I**：等价类、相对类续存、闭不变集与商打包（自动标为 `coarsened` 并产生盲区义务） |
| 6 | **高阶对象化**（`higher_reify`） | `Reify`（`物化`）, `Unfold`（`展开`）, `MetaLift`（`递升`）, `SelfCompleteClaim`（必拒） | `物化(E)` / `Reify(E)` / `reify`；`展开(E)` / `Unfold(E)` / `unfold`；`递升(F, B)` / `Lift(F, B)` / `lift`；`自全(T)`（报错） | **抽象 II**：无损升阶（`+1`）、还原展开（`-1`，`0` 阶禁展）、Lawvere 自全禁令（`E-CGG-DIAGONAL-SELF`） |
| 7 | **迭代、模态与不动点**（`iter_modal_fixed`） | `Reach`（`及`）, `BoxModal`（`必`）, `DiaModal`（`可`）, `Lfp`（`始`）, `Gfp`（`核`）, `Redup`（`叠`）, `Forall`, `Exists` | `及` / `Reach`；`必` / `Box`；`可` / `Dia`；`始` / `Lfp`；`核` / `Gfp`；`叠[mode]`（`生生/步步/层层/人人/试试`） / `Redup`；`凡` / `∀`；`有` / `∃` | 可达闭包、必然/可能模态、最小/最大不动点、五态叠字规律 |
| 8 | **内在语境与双防火墙**（`immanent_firewall`） | `AtCtx`（`位`）, `Monitor`（`验`）, `OfferNode`（`愿`）, `EternalCertClaim`（必拒） | `位[ctx](E)` / `At[ctx](E)`；`验[M, T](E)` / `Monitor[M, T](E)`；`愿[id, label]` / `Offer[id, label]`；`永证[M, T]`（报错） | 因果网内在视角、Firewall 1 有限窗检核（`S2`, `FiniteWindow`）、Firewall 2 无体 `S3` 愿景 |

### 递归认知塔与古汉语组合律

- **五阶递归认知塔（`生 → 生长 → 生长规律 → 规律的演化 → 演化规律`）：** 在 Lean（`ShengTowerWitness` 与 `OrderTower : Nat → Type u → Type u`）与 Rust/WASM（Op 5）及 Python 中均验证严格升阶 `[0, 1, 2, 3, 4]`。
- **古汉语组合子构词律：** 实字不预先锁定“名词/动词”，而作为裸关系与算子直接组合：
  - `能生` $\equiv \mathrm{Dom}(\text{生})$、 `所生` $\equiv \mathrm{Cod}(\text{生})$、 `相生` $\equiv \mathrm{Mutual}(\text{生})$、 `生生` $\equiv \mathrm{Redup}[\text{gfp\_renewal}](\text{生})$；
  - `化生` $\equiv \text{化} ; \mathrm{Cod}(\text{生})$（结果式：经变化而生成）对比 `生化` $\equiv \text{生} \times \text{化}$（并列式：生成与变化并行耦合）。
- **汉语 `AB` 与 `BA` 非对称组合唯一性（`prc2_bridge.rs`）：** 严格检查构式唯一性（`|parses| = 1`），精确区分 `蜜蜂`（中心=`蜂`）与 `蜂蜜`（中心=`蜜`）、`牛奶`（中心=`奶`）与 `奶牛`（中心=`牛`），无合法构式报 `E-CGG-ILL-TYPED`，多重竞争报 `E-CGG-AMBIG`。

---

## 二、机器核验与交叉验证收据

### 2.1 Lean 4 形式化与零公理证明（`Init`-Only）

位于 [`experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/CognitiveGrammar.lean)，经 `verify_cognitive_grammar.py`（`lake +leanprover/lean4:v4.30.0-rc2 --wfail build CognitiveGrammar` 与独立进程 `Lean.collectAxioms` 审计）核验：

- **验证收据：** [`cognitive-grammar-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/cognitive-grammar-verification.json)
- **规模与公理轮廓：** 共 `158` 条定理（`676` 条声明），覆盖 `CognitiveGrammar.{Syntax, Semantics, Metatheory, UCICLowering}` 四模块——**全部 `0` 公理（`[]`，零 `propext`、零 `Classical.choice`、零 `Quot.sound`）**。
- **33 条旗舰元定理（全部 `axioms == []`）：**
  - **T1 · 无损高阶对象化：** `reify_unfold_id`、`unfold_reify_id`、`metaApply_reify`、`orderTower_lift_unfold`、`shengTower_roundtrip`
  - **T2 · 粗粒化盲区与精确名物化：** `coarsening_blindness`、`exact_nominalization_iff_fiber_constant`、`coarsening_loss_monotone_left`、`coarsening_loss_monotone_right`
  - **T3 · 动即结构（河流定理）：** `closed_along_reach`、`gfp_greatest_invariant`、`gfp_fixed`、`river_persists_while_parts_always_change`、`river_cont_gfp`
  - **T4 · Lawvere 自指对角线边界：** `self_reification_diagonal_wall`、`prop_self_reification_incomplete`
  - **T5 · 双防火墙与污点格律：** `taint_le_refl`、`taint_le_trans`、`taint_join_le_left`、`taint_join_le_right`、`cleanS1_comb_seq`、`firewall2_param_indep_not_entails`、`firewall1_finite_prefix_cannot_certify_eternal`
  - **T6 · 古汉语组合子代数：** `dom_converse_iff_cod`、`cod_converse_iff_dom`、`mutual_symm`、`mutual_iff_meet_converse`、`gfp_renewal_fixed`
  - **T7 · `PRC2` 忠实嵌入：** `prc2_embed_preserves_cleanS1`、`prc2_embed_preserves_loss`、`prc2_embed_family_exact`
  - **T8 · 保污点 `μCIC` 降维：** `lowering_preserves_taint`、`lowering_preserves_cleanS1`

### 2.2 纯 Rust、零导入 `wasm32`（直连 `daoli-kernel`）与 Python 差分预言机

- **Rust + `daoli-kernel` 引擎（`daoli-wasm/cgg/`）：**
  - `cargo test`（`daoli-cgg/tests/cgg_suite.rs`）：`6/6` 测试全绿（`0` 警告）。
  - 纯 `wasm32-unknown-unknown` 发行产物（`daoli_cgg_wasm.wasm`）：`289,389` 字节，**`0` 宿主/WASI 导入**，完整导出 `memory`、`daoli_alloc`、`daoli_reset`、`daoli_invoke`（Op 1–5）。
  - Node 23 无头验证（`test_cgg_wasm.mjs`）：Op 1–5 全部通过，包含 WASM 内实时执行 `daoli_kernel::verify_dcert_against_goal_bundle`（`"DCERT\x01"`）与 `daoli_kernel::export_env_to_lean4`。
- **Python 参考与差分语料库（`experiments/guarded-alignment-runtime/`）：**
  - [`cgg_reference.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/cgg_reference.py)、[`cgg_golden_v1.json`](../../experiments/guarded-alignment-runtime/guarded_alignment/cgg_golden_v1.json)（`54` 项黄金用例 `G01–G54`）、[`test_cgg.py`](../../experiments/guarded-alignment-runtime/tests/test_cgg.py)：在 `python3 -B -O` 下 `3/3` 测试全绿（`0.159s`），实现 Python、纯 `wasm32` 与 Lean 4 零公理收据的三端 100% 一致。

---

## 三、编译器与理论迭代路线图（工程演化规划）

> *本节阐述基于 `CGG v1.0` 对既有编译器与理论体系进行下一阶段迭代的工程路线，待各并行 worktree 合流后按序实施，并非对既有同伴目录的已完成修改。*

1. **迭代 `PRC2`（[`zh_grammar.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/zh_grammar.py)）与 `daoli-core/tri_surface`：**
   - 用分层的 `CGGType`（`Carrier` / `Dyn` / `Quot` / `Reified` / `Tower`）取代原先静态 9 分 `RoleKind`（不再把“实体/动作/状态”当作先天隔绝的词性）；对照关系已由 `prc2_bridge.rs` 固化。
   - 用 `CGGExpr` 组合子（`Guard`、`RoleApp`、`Seq`、`Prod`、`CodProj`）统一原先 5 条表层构式，并完整保留 `AB/BA` 构式唯一性检查。
2. **迭代 `daoli-elab`（`daoli-wasm/crates/daoli-elab/`）：**
   - 增加从 `Reify`/`Unfold`/`MetaLift` 到 `daoli_kernel::Term` 宇宙分层定义的直接繁化规则，以及 `QuotPack`/`ContPack` 携带显式 `BlindnessObligation` 见证入核的编译路径。
3. **迭代 `wen-compiler`（`daoli-wasm/wen-compiler/`）：**
   - 将 `CGG` 认知组合子（`能`/`所`/`相`/`物化`/`凝化`/`续`/`核`）升级为自举 `文` 语言的原生前端原语，使 `LossTag` 与 `anf_eff` 在编译期同步追踪“信息折叠损失”与“防火墙污点”。
4. **迭代《道理通译》/《生生字经》与对齐理论：**
   - **先定文法组合子，再定字集：** 先锁定 `CGG` 极简闭集组合子（`能/所/相/而/且/与/逆/护/限/类/续/闭/凝化/物化/展开/递升/及/必/可/核/位/验/愿`），实字仅作为纯关系与动力学原语进入组合，彻底摆脱英语静态词性偏见。
   - **对齐双壁合一：** 在同一套认知语法中，清晰分离**粗粒化盲区**（抽象 I：奖励/代理指标合并纤维导致不可分，与 Firewall 1 同源）与**高阶自指锁死**（抽象 II：规则改写规则撞上 Lawvere 对角线边界与 `RuleCapture` 自锁）。
