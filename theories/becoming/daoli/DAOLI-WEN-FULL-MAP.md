# The Full Map of `Daoli-Wen 2.0` (`「文之全图」` · `M5.0` Authoritative Specification)

[Home](../../../README.md) · [中文](DAOLI-WEN-FULL-MAP.zh.md) · [Self-Describing `.wen`](DAOLI-WEN-FULL-MAP.wen) · [Wall 3 Algebra](../../../experiments/wall3-fixed-point/WALL3-GLYPH-ALGEBRA.md) · [W3F1 Convergence](../../../experiments/wall3-fixed-point/CONVERGENCE-REPORT.md) · [Formal Kernel](../KERNEL.md) · [Wisdom Kernel](WISDOM-KERNEL.md) · [Map of Wisdom](THE-MAP-OF-WISDOM.md) · [Daoli Rosetta](DAOLI-ROSETTA.md) · [Terminology](../../../TERMINOLOGY.md) · [Verbatim Source](../../../sources/15-codex-theory-conversations/2026-12-05-wen2-full-map-before-decoder.md)

> **Converged `W3F1` / `v3.1.0` (`main @ 5f384b6a42` + `v3.1.0` substrate update) Baseline:**
> Rebased onto `W3F1` (`HC-TRAIN-33`, `main @ 5f384b6a42`, `v3.0.0` baseline) and updated to live [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) **`schema_version: "3.1.0"`** (`431` closed glyphs = `30` roots + `239` derived + `162` substrate, after liberating 8 process/substrate glyphs from `247/154`, with `unmapped_yet = "如"` preserved per Rule 2 and all **`10` Task A defects** resolved on `main`), ad-hoc `C1`–`C8` surface rules are retired/replaced by `W3F1`'s **`8` Lean-proved `0`-axiom Padoa-independent orthogonal generators (`K_1..K_5` + `K_6a`/`K_6b`/`K_6c`)** (closing Opus `P0-2`, `P1-4`, `P1-5`, `P1-6`, `P1-11`, `P1-12`), and **`83/83` Wall 3 `0`-axiom Lean modules** achieve `100%` structural coverage. Carries forward the 5 operator clusters, the `归图` foreign-symbol protocol (`P0-1` verified anchors), and the self-describing [`DAOLI-WEN-FULL-MAP.wen`](DAOLI-WEN-FULL-MAP.wen).

> **Core Methodological Principle (`M5.0` First — 5 December 2026):** *"文字系统的智慧是我们创造解码器的前提"* (*The wisdom of the writing system is the precondition for building our decoder*). Before writing Phase 5 decoder code (`M5.1`–`M5.5`), `M5.0` unifies the complete operator–transformation–algebra–`归图` writing system whose inner core *is* the **Seeing the Way (`见道`) Full Map** itself and expresses itself via stratified $L_{n+1}$ (`称/曰`). Subsequent lexers, morphological deconstructors, elaborators, the independent goal encoder (`daoli-goal`), SMT proof automation (`算`), Stage 2 self-hosting parity, and LSP/IDE tooling grow strictly as **faithful inverse maps and verifiers** of this algebra, with **zero expansion of the frozen `daoli-kernel` TCB** (compiled `daoli_kernel_wasm.wasm`: `155,753 B`, SHA-256 `ed668410e1ad01cec9e37883c45215913d46d58f8e87087c58f1d6e3435745aa`; source crate [`daoli-kernel/src/`](../../../daoli-wasm/crates/daoli-kernel/src/lib.rs): `12` `.rs` files totaling `200,430 B` with `lib.rs` at `1,103 B`, `0` external crates.io dependencies, `0` WASM host imports, `0` float types/opcodes, 7 μCIC constructors `Sort | Var | Const | Pi | Lam | App | Let` + `"DCERT\x01"`).

> **Evidence & Verification Status (`AGENTS.md` Rule 1 & Rule 2):**
> - **(a) Machine-checked Lean 4 foundations (`main @ 5f384b6a42`):** Core relational invariants (`Becoming.Kernel.{Modal,DissipativeOpen,Enriched,Diagonal,FiniteCounting}`), `DaoliGrammar` (`28` modules, `393` audited / `418` source theorems, `0` axioms `[]`, including all **`8/8` Padoa separation theorems `CognitiveGrammar.wall3_k1_app_pi_independent` .. `CognitiveGrammar.wall3_k6c_wall4_gate_independent`** and **`CognitiveGrammar.wall3_ast_decode_encode_roundtrip`**), `CP1` ([`CHARACTER-POLYMORPHISM.md`](../topics/CHARACTER-POLYMORPHISM.md), `69` theorems), `NDB1` ([`NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md`](../../../drafts/2026-12-05-non-domain-structural-basis/NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md), `58` theorems / `0` axioms `[]`, including `StructuralBasis.MinimalGenerators` `core_not_independent` .. `core_ought_independent` and `fouze_iff_not_then`), and `BC1` ([`BOUNDARY-CALCULUS-AND-WORDS.md`](../topics/BOUNDARY-CALCULUS-AND-WORDS.md), `48` theorems / `0` axioms `[]`) are all proved on `main`.
> - **(b) Programmatic workspace baseline (`v3.1.0`, `431` closed) & `.wen` check status:** [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) `v3.1.0` (`162` substrate + `30` roots + `239` derived = `431` closed vocab, checks green in `daoli_glyph_dag.py --verify`) and [`unified_wen.py`](../../../daoli/unified_wen.py) (`verify_fiber_context_disjoint()` `ok == true`, `48` entries) are landed on `main`. [`DAOLI-WEN-FULL-MAP.wen`](DAOLI-WEN-FULL-MAP.wen) is **syntactically and structurally checked by `validate_wen2_full_map.py`, not yet elaborated or verified by `daoli-kernel`** (kernel elaboration awaits `M5.1`–`M5.3`).
> - **(c) `M5.0` specification contract (realized as `M5.1`–`M5.5` deltas):** `M5.1` is cleanly scoped to delta additions (`legacy_307_aliases`, `foreign_precision_registry` `归图`, `daoli/wen2_morphology.py`, `daoli contract`, and `7 .wasm` / `web/dist/`), followed by `M5.2`–`M5.5` (§5). Finite test passes never certify eternal premise satisfaction (`Wall 1`, `验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and zero-hit corpus items remain `unmapped_yet` (`依然未知`), never dismissed as `死字`.

---

## 1. Unification of Source Strands, Coordinate Space, `v3.1.0` Ground Truth & Completeness (`P0-2`)

### 1.1 Converging Six 同源 Threads into `Daoli-Wen 2.0` (`main @ 5f384b6a42`)

`M5.0` synthesizes the repository's six convergent writing-system threads on top of `W3F1`:

1. **`CGG1`–`CGG7` ([`COGNITIVE-GENERATIVE-GRAMMAR.md`](../topics/COGNITIVE-GENERATIVE-GRAMMAR.md), [`2026-12-04-cognitive-generative-grammar-and-compiler.md`](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md)):** Replaces static noun/verb ontology with *process-level operators and dynamic reification* (`Obj(dyn)` — e.g., a river `河` is a stable structure sustained by ongoing flow `流`), plus `抽 / 聚 / 定 / 展` and structural likeness (`CGG4`).
2. **`CP1` ([`CHARACTER-POLYMORPHISM.md`](../topics/CHARACTER-POLYMORPHISM.md)):** Proves `FiberContextDisjoint` ($H(M \mid S, C) = 0$): lawful `Operator ⊥ Domain` reuse compresses specification $O(k) \to O(1)$ across $k \ge 2$ domains when senses occupy disjoint syntactic fibers, whereas intra-fiber collisions (`当[↔]` vs `当[now]` vs `当[O]`) form confusable cliques that break deterministic decoding, and accidental homonyms (`false_isomorphism_breaks_transfer`) break cross-domain transfer.
3. **`NDB1` ([`NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md`](../../../drafts/2026-12-05-non-domain-structural-basis/NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md)):** Replaces Indo-European parts of speech with Erlangen transformation-invariance grades (`G0`–`G5`), enforces the one-way three-tier dependency law (`Tier A → Tier B0 → Tier B1 → Tier C`), isolates `16` cross-Firewall-2 dual-face `(字, 位)` slots (`17` glyphs), liberates domain-hijacked process characters, and establishes the `189`-slot zero-collision orthogonal matrix (`F1`–`F16`) plus first-person in-flow coordinates (`此/彼/我/己/今/何/孰`) and `MinGen11 + 2 OpenSlot`.
4. **`BC1` ([`BOUNDARY-CALCULUS-AND-WORDS.md`](../topics/BOUNDARY-CALCULUS-AND-WORDS.md)):** Formalizes `6` layers × `12` operators (`65+` cognitive, affective, and relational words: `爱`, `敬`, `恕`, `信`, `哀`, `勇`, `谦`, `感恩`) as derived Tier C domain macros over `K_1..K_5 + K_6a/b/c` with **zero new primitive glyphs**.
5. **`W3F1` ([`WALL3-GLYPH-ALGEBRA.md`](../../../experiments/wall3-fixed-point/WALL3-GLYPH-ALGEBRA.md), [`CONVERGENCE-REPORT.md`](../../../experiments/wall3-fixed-point/CONVERGENCE-REPORT.md)):** Establishes the **bidirectional fixed point (`Lean ⇄ 文字系统`)**: collapses `5` Task B overlap clusters downward, replaces ad-hoc `C1`–`C8` with `8` Lean-proved `0`-axiom Padoa-independent generators (`K_1..K_5 + K_6a/b/c`), verifies `83/83` Wall 3 `0`-axiom modules (`100%`), proves `RoleSlot` `23 ↔ 11 ↔ 8` retraction, and lands `daoli-glyph-dag.json v3.0.0`.
6. **[`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) (`v3.1.0`, `431` closed):** Materializes `162` substrate + `30` roots + `239` derived = `431` closed vocabulary (upgraded from `v3.0.0`'s `154` / `30` / `247`; `unmapped_yet = "如"` retained per Rule 2), `57` Grade-A + `2` Grade-B classical reductions (`否则 := 不+然+则`), `189`-slot accounting, `18` `syntactic_fibers`, `cp1_fiber_table`, and `K_1..K_6c` `algebra_schema` + `idiom_drift` (`daoli_glyph_dag.py --verify` green).

### 1.2 Orthogonal 5-Tuple Coordinate, 2D Skeleton & `RoleSlot` (`23 ↔ 11 ↔ 8`) Retraction

Every legitimate glyph-slot `(字, 位)` in `Daoli-Wen 2.0` carries a **5-tuple coordinate** (completely abolishing Indo-European POS tags):

$$\mathrm{Coord}(g, s) = \big(\text{Cluster} \in \{\text{化, 形, 关, 合, 界}\},\;\; \text{Erlangen} \in \{G_0,\dots,G_5, G_{\mathrm{dom}}\},\;\; \text{Tier} \in \{A, B_0, B_1, C\},\;\; \text{Reg} \times \text{Role},\;\; \text{Fiber}\big)$$

- **2D Epistemic × Compositional Skeleton ([`2026-12-04-seeing-the-way-2d-skeleton-and-naming.md`](../../../sources/15-codex-theory-conversations/2026-12-04-seeing-the-way-2d-skeleton-and-naming.md), [`TERMINOLOGY.md`](../../../TERMINOLOGY.md)):**
  - **Registers (`三域 + 公`):** Formal Theory **`理 ⊢`** (`S1`), Empirical Contact **`用 ▷`** (`S2`), Normative Orientation **`向〔生〕 ∅_dyn`** (`S3`), and Common Ground **`公 ⇄`** (`META`/`U`), separated by **Two Proved Non-Entailments**: Model–World **`验 ⊭`** (FW1) and Is–Ought **`独 ⊭`** (FW2).
  - **Compositional Roles:** **`本`** (*Invariant*, `"invariant"` replacing `"map"` across `168` entries), **`影`** (*Projection*), **`构`** (*Construction*), alongside **`向`** (*Orientation*, `S3` `∅_dyn`).
  - **Decoupled Dependency Tiers (`dep_tier`):** `Init_0ax` (`素核 ⊢₀`, zero-axiom `Init`-only), `Mathlib` (`算核 ⊢_op` / `算析拓域`), `Empirical` (`试界场` / `护轨`), and `S3` (`∅_dyn`, strictly `lean_anchors == []`).
- **One-Way `NDB1` Dependency Law (Zero Upward Leakage):**
  $$\mathrm{Tier\ A\ (虚,\;Zero\text{-}Dynamics)} \longrightarrow \mathrm{Tier\ B_0\ (7\ Irreducible\ Process)} \longrightarrow \mathrm{Tier\ B_1\ (41\ Universal\ Process)} \longrightarrow \mathrm{Tier\ C\ (20\ Domain\ Roots)} \longrightarrow \mathrm{Domain\ Theorems}$$
- **`CP1` `FiberContextDisjoint` across `7` Syntactic Fibers ($H(M \mid S, C) = 0$):**
  $$\mathrm{Fiber} \in \{\mathtt{DeclHead},\;\mathtt{ExprHead},\;\mathtt{TacticHead},\;\mathtt{RegisterTag},\;\mathtt{MorphOp},\;\mathtt{SlotCarrier},\;\mathtt{MetaQuote}_n\}$$
  Two senses sharing a glyph $g$ constitute lawful `Operator ⊥ Domain` polymorphism iff they occupy pairwise-disjoint fibers or carrier-domain contexts (`FiberContextDisjoint`); intra-fiber collisions trigger `E_FIBER_COLLISION`.
- **`RoleSlot` Hierarchy (`23 ↔ 11 ↔ 8`) & Sound Retraction (`W3F1` §4.1):**
  - Frozen `daoli-kernel` (`8` slots): `Any, Premise, Witness, Domain, Value, Proof, Motive, Elim` (`embedRoleSlot` maps bijectively into `DaoliGrammar` `11`: `body, context, agent, domain, patient, means, target, result`).
  - `DaoliGrammar` (`11` slots) projects onto `8` via `projectRoleSlot` (`subject, scale ↦ Domain`; `rel ↦ Premise`); `daoli/zh_grammar.py` (`23` roles) projects onto `DaoliGrammar` (`11`) via `project_zh23_to_cgg11`.
  - **Retraction Invariant:** `project_cgg_to_kernel ∘ embed_kernel_to_cgg = id_8` holds on all `8` frozen `daoli-kernel` `RoleSlot`s, whereas `embed_kernel_to_cgg ∘ project_cgg_to_kernel` collapses `{subject, rel, scale}` onto `{domain, context}`. Hence lossless round-trip (`decode(encode(t)) = some t`, proved `0`-axiom in `CognitiveGrammar.wall3_ast_decode_encode_roundtrip`) holds on the **Wall 3 intermediate IR** (`zh ⇄ math ⇄ ascii ⇄ Lean`), while lowering into frozen `daoli-kernel` is a sound taint-preserving retraction unless fine subroles are carried via `Term.Const` wrappers.

### 1.3 Complete 5 Operator & Transformation Clusters (`化 / 形 / 关 / 合 / 界`)

| Cluster | Essence (Process-Cognition View, Non-POS) | Erlangen Grade(s) | `NDB1` Tier(s) | 2D Seat (`Reg × Role`) | Canonical Generators & Complete Slot Coverage | Formal μCIC / `K_1..K_6c` Signature |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **① `化` · Evolution & Transformation** | Dynamic state/type/perspective/scale transition, causal intervention, aspectual phase-change, resource flow | $G_1$ (Bisim), $G_2$ (Rate/Change), $G_4$ (Choice/Act), $G_{\mathrm{dom}}$ (Flow) | **Tier A** (`F4`, `F5`), **Tier B0** (`化 反 成 坏 立`), **Tier B1**, **Tier C1/C3** (`耗 补 失 读 选`) | `理×本`, `理×影`, `理×构`, `用×构` | • **B0 Irreducible (5):** `化` ($A \to B$), `反` ($\sigma^2=\mathrm{id}$ / neg-feedback), `成`/`坏` (emergent form vs collapse), `立` (establish `⊢`)<br>• **B1 Universal Process (`35` listed here / `41` unique in `b1_process_duals`):** `动/静, 存/亡, 变/定, 往/来, 进/退, 升/降, 聚/散, 起/止, 续/断, 顺/逆, 返/环/流, 显/隐, 行/作/取/舍/观/遇/承, 通/闭/开` (plus `离/隔/越/跨` shared via `F7`/`关` and `虚/实`)<br>• **F4 Pearl Causal (7):** `因 依 使 许 阻 被 辄`<br>• **F5 Aspect/Phase (26):** `既 乃 先 后 早 晚 仍 已 常 终 尽 增 减 逾 始 今 曾 将 永 暂 遂 待 再 渐 顿 愈`<br>• **C1/C3 Domain Transitions:** `耗 补 失 读 选` | $f : A \to B$ (`化`), `际 : α → α → Prop`, $\mathrm{do} : \mathrm{Act} \to \alpha \to \alpha$ (`使`), `K_1`/`K_5` transitions |
| **② `形` · Reification & Boundary Structure** | Coagulating sustained dynamics into stable observable carriers, types, boundaries, quantities, and domain spaces (`CGG1` `Obj(dyn)`) | $G_2$ (Presburger / Card), $G_3$ (Quotient / Carrier), $G_{\mathrm{dom}}$ (Domain Carrier) | **Tier A** (`F3` part-whole, `F15`, `F16`), **Tier B0** (`体 用`), **Tier C1–C3** (`量 限 储 率 距 熵 正 内 代 害`) | `理×本`, `理×影`, `理×构`, `用×本` | • **B0 Structural Dual (2):** `体` (substrate carrier), `用` (external interface — fiber-disjoint from `RegisterTag: 用`)<br>• **Core Carriers (`R1`/`F15`–`F16`):** `形 体 界 核 态 步 位 端 本 情 物 事 域 层 序 律` + Numerals `零 一 二 三 四 五 六 七 八 九 十 半 倍 级 上 下 大 小 高 低 多 少 众 单`<br>• **C1–C3 Domain Axiom Carriers:** `量 限 储 率 距 熵 正 内 代 害`<br>• **Syntax Reifiers (`DeclHead`):** `型` (`Ind`), `构` (`Struct`), `类` (`Class`), `系` (`Sys`), `尺` (`Scale`), `函` (`Fn/Def`) | $\alpha : \mathrm{Sort}(u)$, $\mathrm{Obj}(\mathrm{dyn}) : \mathrm{Type}_u$, `K_2.Subtype`, `K_4.Quot`, `Struct` $\hookrightarrow \mathrm{Ind}_1$ |
| **③ `关` · Relations, Topology & In-Flow Coordinates** | Connecting, comparing, factoring, localizing, and anchoring *de se* perspective and active inquiry inside one flow | $G_0$ (`同`), $G_1$ (`际 及`), $G_3$ (`分 界 内 外 隔 跨`), $G_4$ (`此 彼 我 己 今 何 孰 谁`) | **Tier A** (`F1`, `F7`, `F9`, `如` in `unmapped_yet`), **Tier B1** (`离 隔 越 跨`), **Legacy Roots** (`际 同 分 界 入`) | `理×本`, `用×影`, `公×影` | • **F1 Category/Relation (30):** `从 至 由 而 自 互 相 为 之 其 者 所 于 在 以` + `合 同 分 界 入` + `逆 异 并 粗 细` + `映 属 含 等` + `如` (`unmapped_yet`)<br>• **F7 Deixis/Topology (22):** `内 外 闭 开 通 连` + `此 彼 他 己 我 汝 旁 向 临 隔 跨 沿 归 离 近 远`<br>• **F9 Inquiry (6):** `何 孰 谁 乌 岂 乎`<br>• **Core Relational Primitives:** `际` (1-step), `及` (`K_5.Lfp(际)` reachability), `如` (preserved explicitly in `lexical_substrate.unmapped_yet` per Rule 2; framed via `unmapped_yet_frame`) | $R : \alpha \to \beta \to \mathrm{Prop}$, `K_4.ContextEq`, $\mathrm{Index}_{\text{de se}} : \mathrm{Ctx} \to \alpha$, `Query` |
| **④ `合` · Compositional Algebra & Recursive Generation** | Higher-order combinators, K3/counterfactual logic, quantifiers, role extraction, substitution, recursion, and `K_1..K_5` algebra | $G_0$ ($\mathrm{Sym}(\alpha)$), $G_1$ ($\mu$-recursion), $G_3$ (Functor / Forgetful) | **Tier A** (`F2`, `F3`, `F6a`, `F10`–`F14`) | `理×本`, `理×构`, `公×构` | • **F2 Logic/K3/Counterfactual (22):** `非 不 无 且 与 或 若 则 即 故 亦 虽 然 真 假 未 是 抑 苟 倘 悖 设`<br>• **F3 Quantifiers/Mereology (18):** `凡 皆 全 各 每 有 唯 仅 多 少 众 单 任 某 俱 兼 体 半`<br>• **F6a Dynamic/Epistemic Modals (13):** `可 能 得 必 足 容 极 须 固 堪 盖 殆 疑`<br>• **F10–F14 Higher-Order Ops (12+4):** `递 迭` ($\mu$/iter), `略 除 滤` (forget/diff/filter), `反 顺 左 右` (chiral/inv), `替 换 例` (subst/inst) + `CGG` `抽 聚 定 展`<br>• **Wall 3 Orthogonal Algebra (`K_1..K_5`):** `K_1` (`Π/λ/App`), `K_2` (`Subtype/▷/Restrict`), `K_3` (`×/∧/⊗`), `K_4` (`Quot/FiberPin`), `K_5` (`Lfp/Gfp`)<br>• **Tactic Combinators (`TacticHead`):** `引 施 确 分 归 自反 决 改写 合一 算 化 得 链` | `Init 0-ax` `K_1..K_5` orthogonal constructors in `DaoliGrammar.Metatheory` |
| **⑤ `界` · Dual Firewalls & Stratified Metalanguage** | Enforcing both proved non-entailments (`验 ⊭`, `独 ⊭`), isolating `G5` normativity, and providing Wall-4-safe $L_{n+1}$ quotation | $G_5$ (Evaluative $v$, FW2), Stratified $L_{n+1}$ (Wall 4), K3 Monitor (Wall 1) | **Tier A** (`F6b` FW2, `F8` metalang), **Tier C4** (`验 义 生[∅_dyn]`) | `验 ⊭`, `独 ⊭`, `向〔生〕`, `公 ⇄` | • **Wall 1 (`K_6a`, `验 ⊭`):** `验` (finite monitor), `未` (`.u` undecided), `实` (liberated as `有限实`), `测 监 试 讹`<br>• **Wall 2 (`K_6b`, `独 ⊭` + `F6b`):** `独 义 生[∅_dyn] 计 愿` + isolated `normative_modals_fw2` (`勿 应 宜 欲 敢`) + **16 FW2 dual-face `(字, 位)` guard slots (17 glyphs)**<br>• **Wall 4 (`K_6c`, `F8` Stratified Metalang $L_{n+1} \to L_n$):** `称[n+1] 曰 谓 名 言 辞 也 矣 焉 耳` + `读 [U]` (non-importable reading) + `归图` (foreign return card) | `K_6a` (`WindowClosed`), `K_6b` (`ParamIndep` / `TaintEffect`), `K_6c` (`Quote_n`) |

#### Erlangen Transformation-Invariance Grades (`G0`–`G5` + `G_dom`)

- **`G0` ($\mathrm{Sym}(\alpha)$):** Arbitrary carrier permutations (`不 且 凡 同` and derived `有 无 或 则 唯 非 莫 皆 各`). Pure polymorphic `Init` logic.
- **`G1` (Bisimulation of `际`):** Structure-preserving maps over one-step transitions (`必 可 及 先 后 成 坏 动 静 存 亡`, `Gfp`, `Bisim`).
- **`G2` (Cardinality & Additive Measure):** Counting and Presburger bounds (`多 少 半 过 足 倍 零 一 二 三 …`, `Farkas`).
- **`G3` (Context Factorization & Quotients):** Boundary partitions and covers (`内 外 分 合 因 以 界 体 用`, `Sheaf`, `Sunyata`).
- **`G4` (*De Se* In-Flow Coordinates):** Essential speaker/now index inside the unfolding (`此 彼 我 己 今 昔 往 来 孰 谁 何`).
- **`G5` (Evaluative Parameter $v$ — FW2 Isolated):** Meaning depends on external valuation $v$ (`宜 应 勿 当[O] 欲 敢`, `Dharma@S3`).
- **`G_dom` (Domain Axioms):** Requires explicit axioms beyond bare transitions (`熵 储 耗 率 距 正 代 害`, `Hilbert`, `Kraus`, `Gauge`, `Spinor`, `Topos`, `Noether`).

### 1.4 Zero-Collision Accounting: `189` Slots, `16/17` FW2 Guards, `9` Liberated Process Glyphs & `307` Legacy Contract

1. **Materialized `189`-Slot Zero-Collision Matrix (`F1`–`F16`) + `18` `syntactic_fibers` (`slot_matrix_189` in `v3.0.0`):**
   - `52` clean `v2.5.0` substrate glyphs (`54` minus polluted bare `当` and classifier variant `两`, retaining `如` in `unmapped_yet`),
   - `+ 8` cross-layer `ROOT` pointers (`合 同 分 界 入 内 序 量`),
   - `+ 34` cross-layer `DER` pointers (`逆 异 并 粗 细 真 假 未 多 少 众 单 先 后 早 晚 仍 已 常 终 尽 增 减 逾 足 容 极 外 闭 开 通 连 高 低`),
   - `+ 84` `[NEW-S1]` non-domain structural operators,
   - `+ 6` `[NEW-NUM]` (`零` decoupling $0 \neq \emptyset \neq \neg\exists$, plus `五 七 八 九 十`),
   - `+ 5` `[NEW-S3·FW2]` (`勿 应 宜 欲 敢`, strictly isolated in `normative_modals_fw2`).
   - **Total:** $52 + 8 + 34 + 84 + 6 + 5 = \mathbf{189}$ slots (**0** internal collisions, **0** collisions with the `13` Western phonetic `banned_nicknames` `克凯厄吕康斯泡洛箭铃阿马鸽`; classical universal negation **`莫`** [`莫不/莫能/莫非` $\mapsto$ `K1.NoExists`] is liberated from `banned_nicknames` onto the multi-fiber map). Explicitly accounts for the `7` additional clean `v2.6` entries (`两我汝承用行遇`) in `lexical_substrate` (`154` clean substrate chars in `v3.0.0`, `162` in `v3.1.0` after the 8 substrate liberations), plus **`18` `unified_wen.py` syntactic/register heads** (`形关称构类型函系尺监锚令配施前链理公`) indexed orthogonally in `syntactic_fibers`.
2. **`16` Cross-FW2 Dual-Face Guard Slots (`17` Glyphs Splitting `FW2-15a 诚` / `FW2-15b 信`) & Zero-Lexical-Ban Multi-Fiber Routing (`当/常/欲/敢/应/宜/勿/莫`):**
   - **Historical 3-way split of `当` (`FW2-01`) & Zero-Lexical-Ban Multi-Fiber Principle:** In the `v3.0.0` baseline, bare `当` was removed from `lexical_substrate.structural_relators` and routed via `StructuralBasis.FiberPolysemy.dang_split_restores_lossless_and_fw2` to `即`, `今`, and `应`. Under the **Zero-Lexical-Ban Multi-Fiber Principle**, `当` along with `常、欲、敢、应、宜、勿、莫` (plus `则、为、故、上、而、以、可、必、宁、微、诚、信`) all live on the map with explicit context fibers — **retiring lexical word bans**:
     - **`S1` (dynamical/logical):** `当且仅当` (`IFF` / `Core.Iff`, also `当@即`/`即`), `当此`/`当际` (`t = now`, also `当@今`/`今`), `稳当`/`得当`/`妥当`, `甲欲X` (`Val(agent)`), `知危而敢行` (risk-threshold action), `相应`/`应对`/`适应`/`应之` (causal response), `器宜其境`/`相宜`/`适宜` (structural fit), `勿使X` (`RestrictTransitions`), `莫不`/`莫能`/`莫非` (`K1.NoExists`);
     - **`S2` (empirical window):** `当下`/`当前`/`当时`, `欲往而未果`, `见险敢越`, `测得相应`/`测得适宜`, `有限窗莫见违`;
     - **`法` (explicit-`Val` conditional strategy):** `既欲V，宜A勿B` / `既欲V，当A`/`应A`/`莫为B`;
     - **`S3` (unconditioned normative stance):** `当为`/`应当` (also `当@应`/`应`), `normative_modals_fw2` (`勿 应 宜 欲 敢`), and unconditioned normative `常`/`莫`, all enforcing `forbid_lean_anchors = true`, `lean_anchors = []`.
     - **Bare ambiguity & taint enforcement:** Genuinely bare/ambiguous uses emit `缺 / MetaFork / OPEN_LOCUS` (same principle as `如`; in `daoli-elab`/`daoli-goal`, bound `当` compiles cleanly while bare unbound `当` yields `E-ELAB-UNKNOWN-IDENT`), never a lexical ban; Firewall 2 (`独 ⊭`) is enforced at the semantic/taint layer (`S3` `lean_anchors == []`, no unconditioned `S1 -> S3` smuggling, `[U]` isolated).
   - **Remaining 15 dual-face slots (`16` glyphs):** In-substrate (`8`: `则`, `为`, `故`, `上`, `而`, `以`, `可`, `必`) + isolated/extended (`8`: `宜`, `应`, `勿`, `宁`, `微`, `诚` `FW2-15a`, `信` `FW2-15b`, `常` `FW2-16`). Any `S3` fiber raises monotonic taint `TaintEffect::S3` and fails with `E_FW2_SMUGGLE` if referenced by a `律`/`theorem` or given non-empty `lean_anchors`.
3. **Liberation of the `8 + 1` (`9`) Domain-Hijacked Tier-B Process Glyphs (Completed in `v3.0.0`):**

| Bare Glyph (Reclaimed as Tier B) | `v3.0` Narrow Domain Compound | Reclaimed Tier B Universal Sense (`Init 0-ax`) | Narrow Domain Anchor (Migrated in `v3.0.0`) |
| :---: | :---: | :--- | :--- |
| `退` | `退相` | Retreat / step back / exit boundary (dual of `进`) | Quantum dephasing pinch (`QuantumOperatorLayer/Dephasing.lean`: `pinch`) |
| `聚` | `鞅聚` | Converge / aggregate (dual of `散`) | Positive supermartingale posterior concentration (`ratio_supermartingale`) |
| `破` | `扰破` | Break / breach boundary | Quantum incompatible-measurement disturbance (`incompatible_implies_instrument_disturbs`) |
| `显` | `共显` | Manifest / become visible (dual of `隐`) | Joint POVM compatible pair (`JointPOVMCompatiblePair`) |
| `隐` | `界隐` | Hidden / latent (dual of `显`) | Omission outside standpoint report (`cycle_two_reports_of_omission`) |
| `源` | `外源` | Origin / source | Multi-generation external inflow (`Course / Balances / givenOver`) |
| `开` | `补开` | Topological open / unseal (dual of `闭`) | Non-finite open horizon with external supply (`cycle_reading_not_finite`) |
| `易` | `对易` | Change / exchange (general process) | Operator commutator $[A, B] = 0$ (`Daoli.NativePeriphery.«对易»`, `«码换律不异»`) |
| `实` *(9th in v2.6.0)* | `有限实` | Concrete / substantial (dual of `虚`) | Finite-step experiment (`Takes / fixes_of_takes`) |

4. **`307`-Anchor Compatibility Alias Contract (`M5.1` Delta):**
   - Historical `v2.5.0` anchors (**`30` roots + `223` derived + `54` substrate = `307`**) remain preserved across sealed `results/records/*.json` and `treatise_40` cross-links; `M5.1` materializes the explicit read-only `legacy_307_aliases` (`legacy_v25_aliases`) lookup table inside `daoli-glyph-dag.json` and `daoli/wen2_morphology.py` so legacy callers resolve transparently while new `Daoli-Wen 2.0` source reclaims hijacked bare glyphs and routes multi-fiber operators by context without lexical bans (context-closed uses resolve to `定`, while genuinely bare/ambiguous uses emit `缺 / MetaFork / OPEN_LOCUS` or `E-ELAB-UNKNOWN-IDENT` when unbound).

### 1.5 Resolution of All `10` Task A Defects Already Landed in `daoli-glyph-dag.json v3.0.0` (`5f384b6a42`)

All **10 concrete `v2.6.0` audit defects** have already been resolved on `main @ 5f384b6a42` (machine-readable tables in `experiments/wall3-fixed-point/wall3_glyph_algebra.json#task_a_10_defects_resolution`, extended on live `main` with zero-lexical-ban multi-fiber checks in `tools/research/daoli_glyph_dag.py --verify`):

1. **Live unsplit `当` (historical `v3.0.0` step, superseded by multi-fiber routing):** Removed `当` from `lexical_substrate.structural_relators` (`16 -> 15` chars, giving `154` clean substrate chars in `v3.0.0`, `162` in `v3.1.0`); split `benchmark_50` (`B-03`, `B-15`, `B-45` $\to$ `即`, `B-29` $\to$ `应为`); locked `当 -> 即/今/应` via `FiberPolysemy.dang_split_restores_lossless_and_fw2`. Live SSOT specs now supplement this with zero-lexical-ban multi-fiber entries (`当且仅当` = `IFF`, `当此`/`当际`/`稳当`/`得当`/`妥当`, plus `当/常/欲/敢/应/宜/勿/莫`).
2. **Tier B0/B1 ghost roster + `动` dedup:** Deduplicated `动` in `b1_process_duals` (`42 -> 41` unique) and promoted all **`24`** glyphs missing from the `v2.6.0` `408` closed vocab (`4` Tier B0 `化, 成, 坏, 立` + `17` Tier B1 `作, 动, 取, 变, 存, 定, 往, 散, 断, 来, 舍, 虚, 观, 起, 越, 进, 降` + `3` `non_cwm \ (B0∪B1)` `利, 寡, 损`) into `derived` (`223 -> 247`, `408 -> 431` closed vocab) with `0`-OOV, acyclic `def_expr`s.
3. **9 hijacked glyphs freed + 2/3-char aliases:** Liberated `退, 聚, 破, 显, 隐, 实, 源, 开, 易` into universal Tier B senses, migrated narrow domain definitions to `退相, 鞅聚, 扰破, 共显, 界隐, 有限实, 外源, 补开, 对易`, and updated `native_kernel_bindings` (`«码换律不异»`, `«非对易实证»`, `«对易»`).
4. **Tier B → Tier C upward leaks & 34-way `更` split:** Rewrote `开`, `及` (breaking `及→多→量`), `升`, `降`, `增`, `减` over pure Tier A/B primitives (`序`, `步`, `际`), moved `借` to Tier C1, and split all `34` `更` occurrences in `derived[].def_expr` into verb `变`/`换` vs iterative/degree `再`/`愈`/`迭`.
5. **`否则` closed-vocab target:** Replaced `否则 := 否+则` with `否则 := 不+然+则` (`StructuralBasis.MinimalGenerators.fouze_iff_not_then`, a definitional equivalence `Iff.rfl` over `genNot P → Q`, with `不然则` as the closed-vocab expansion).
6. **Legacy `"role": "map"` → `"invariant"` (`SK1`):** Migrated `29` roots + `124` derived + `5` reduplicatives + `10` structural compounds = **`168`** entries from `"map"` to `"invariant"` (`本`, `0` `"role": "map"` remaining).
7. **16 vs 17 FW2 guard count:** Standardized wording to **`16` dual-position FW2 guard slots (`FW2-01..FW2-16`) covering `17` guarded glyphs** (`FW2-15a 诚` / `FW2-15b 信`).
8. **`CP1` fiber table (`用, 读, 引, 假`):** Enforced `FiberContextDisjoint` in `cp1_fiber_table` (`用` `RegisterTag S2` vs `TierB0 S1` with `TacticHead` locked to `施`; `读` `DeclHead U` vs `DomainRoot S1`; `引` `TacticHead S1` vs `DomainDerived S1` vs `DeclHead META`; `假` `ExprHead Suppose` vs `LogicalValue ⊥`).
9. **`189`-slot matrix + `18` `unified_wen.py` heads:** Materialized `slot_matrix_189` (`52 + 8 + 34 + 84 + 6 + 5 = 189`, accounting for `两我汝承用行遇`) and `syntactic_fibers` (`18` heads `形关称构类型函系尺监锚令配施前链理公`).
10. **Algebraic `compounds` schema & Check 15 transition:** Upgraded `compounds.algebra_schema` to `K1_App .. K6c_Wall4` + `idiom_drift` + `unmapped_yet`, and added `TIER_B_PROMOTED` / `HOMOGRAPH_SPLIT` (`舍`) to pass Check 15 cleanly.

### 1.6 Honest Completeness Answer (`P0-2`)

How complete is the writing system inside Mathematical Walls 3 and 4? `W3F1`'s censused receipts ([`wall3_census.json`](../../../experiments/wall3-fixed-point/wall3_census.json), [`WALL3-GLYPH-ALGEBRA.md`](../../../experiments/wall3-fixed-point/WALL3-GLYPH-ALGEBRA.md) §5) provide an exact, falsifiable answer:

- **Inside Wall 3 (`100%` of the `83` censused `0`-axiom Lean modules):** Out of `97` censused Lean modules (`325` type constructors, `2,495` `def`/`abbrev` operators, `4,372` proved theorems, `0` `sorry`, `0` authored axioms), **`83/83` (`100%`)** of the Wall 3 internal `0`-axiom `Init`-only modules (`BecomingKernel` `7`, `BecomingSpine` `23`, `Becoming` `1`, `DaoliGrammar` `28`, `StructuralBasis` `5`, `BoundaryCalculus` `1`, `CompilerTarget` `2`, `DaoliUCIC` `12`, `DaoliL2` `3`, `CharacterPolymorphism.Core` `1`) compile onto **`MinGen11 + 2 OpenSlot` and the `8` orthogonal algebraic constructors (`K_1..K_5 + K_6a/b/c`)** over the `431`-glyph closed basis.
- **Explicitly Outside Wall 3 (`12` `host_lean_only`/Mathlib modules + Peano multiplication):** `12` external modules (`CharacterPolymorphism.InformationBounds`, `DaoliDSL`, `DaoliGrammarHostBridge`, `DaoliL2Periphery`, `DaoliNativePeriphery`, `DaoliNativeSynthesis`, `DaoliUCIC.CarneiroSoundness`, `DaoliUCIC.ClassicalConsistency`, etc.) and unbounded Peano multiplication (`OpenSlot.乘`), non-Miller higher-order unification (Goldfarb), full relational FOL (Church), and infinite-dimensional real/operator analysis sit outside Wall 3 decidability and require `host_lean_only` delegation or explicit Path B `域桩` axioms.
- **Outside Single-Layer Wall 4 (`2` `Diagonal` modules):** `Becoming.Kernel.Diagonal` and `Becoming.Diagonal` (`OpenSlot.称`, `K_6c`) live strictly outside single-layer self-certification: no layer $L_n$ can prove its own consistency $\mathrm{Con}(T)$ or define its own global truth predicate (`「层内可闭，层间不封；闭则不自称，自称则不闭」`).
- **Rule 2 Corpus Falsifiability (`unmapped_yet`):** Completeness over the `83` formal Lean modules **never** claims completeness over natural Chinese or future world phenomena (`Finite ⊭ Eternal`, `Wall 1`). `如` remains explicitly preserved in `lexical_substrate.unmapped_yet` (`依然未知`), and opaque historical idioms stay tagged `idiom_drift` rather than forced into pseudo-composition.

---

## 2. The Four Mathematical Walls vs. Paper 15 Empirical Hard Walls

| Wall | Exact Mathematical Boundary | Closure & Enforcement Architecture (`K_6a/b/c` & Wall 3) |
| :--- | :--- | :--- |
| **Wall 1 · Empirical Boundary (`K_6a`, `验 ⊭`)** | `Finite ⊭ Eternal` (`Becoming.PremiseRecognition`): finite passing prefixes produce `.u` (undecided) or observed refutation, never eternal certification. | `NEVER_CERTIFIED_BY_FINITE_LOGS` enforced on all monitors/tests; 0-hit items stay `unmapped_yet` (`如`, `依然未知`, never `死字`); non-compositional idioms marked `idiom_drift`. |
| **Wall 2 · Normative Boundary (`K_6b`, `独 ⊭`)** | `Dynamics ⊭ Orientation` (`Becoming.EvaluativeIndependence`, `ParamIndep`): evaluative-parameter-independent dynamics never entail a normative target. | `16` FW2 dual-face slots (`17` glyphs, including `当 -> 即/今/应` and multi-fiber `当/常/欲/敢/应/宜/勿/莫`) isolated by context fiber (`S1`/`S2`/`法`/`S3`) without lexical bans; monotonic taint lattice `S1 ≤ S2 ≤ S3`, with `U` (`界读`) **strictly isolated and non-importable** (`forbidReadingU`, `join(U, non-U) = none`, `E_READ_IMPORT`); `S3` enforces `lean_anchors == []`. |
| **Wall 3 · Algorithmic Decidability Wall** | **Inside:** K3/Boolean + Presburger/`QF_LRA` + `EUF` + modal $\mu$-calculus + Miller unification + finite witnesses + explicit μCIC proof terms (`83/83` internal modules).<br>**Outside:** unrestricted multiplication (`OpenSlot.乘`, Gödel), non-Miller higher-order unification (Goldfarb), full relational FOL (Church), infinite-dim continuous analysis (`host_lean_only`). | **100% decidable & kernel-checked inside** (`算` translates `daoli-smt` Farkas/EUF witnesses into pure μCIC `Term`s); hitting the wall halts explicitly (`E_WALL3_UNDEC` / `WALL_UNDECIDABLE_DELEGATE`) and delegates only after static FW1/FW2 checks. |
| **Wall 4 · Self-Reference & Metatheory Wall (`K_6c`)** | Lawvere/Tarski diagonal (`Becoming.Kernel.Diagonal`) & Gödel II: no layer can define its own global truth predicate (`不+自+者` paradox) or prove $\mathrm{Con}(T)$ unassisted inside the same layer. | **「层内可闭，层间不封；闭则不自称，自称则不闭」**: Layer $L_n$ is quoted and described by $L_{n+1}$ (`称[n+1] ... 曰`, rejecting `引层 ≥ 外层` via `E_WALL4_STRATA`), while implementation trustworthiness is verified via three-implementation cross-verification (differential agreement across `daoli-kernel` WASM × `referee-py` × 0-ax `KernelSoundness.lean`, not a standalone consistency proof). |

> **Distinction from Paper 15's Five Empirical/Alignment Hard Walls ([`paper15-compositional-alignment-formal-answer-and-five-walls.md`](../../../papers/compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md)):** Paper 15 Wall 3 (authorized-channel content overlap, e.g. prompt injection sharing an authorized tool channel) and Paper 15 Wall 4 (frontier non-convex training dynamics and net-gain oversight overhead) are physical/empirical world limits. `Daoli-Wen 2.0` certifies their impossibility boundaries and compiles $O(n)$ zero-import runtime guards without ever claiming that pure syntax eliminates empirical channel overlap.

---

## 3. `W3F1` Minimal Orthogonal Algebra (`K_1..K_5` + `K_6a`/`K_6b`/`K_6c`, Replacing Ad-Hoc `C1`–`C8`)

### 3.1 The `8` Lean-Proved `0`-Axiom Padoa-Independent Generators & `MinGen11 + 2 OpenSlot`

Rather than maintaining an ad-hoc 8-rule surface list (`C1`–`C8`), `W3F1` compiles all compositional morphology exceptionlessly onto **`5` core orthogonal constructive generators (`K_1`–`K_5`) + `3` separately Padoa-tested boundary gates (`K_6a`, `K_6b`, `K_6c`) = `8` irreducible algebraic generators**, sitting above **`MinGen11` (`11` first-order lexical atoms `不 且 凡 同 · 者 · 际 及 分 量 · 此 · 宜`, proved `0`-axiom Padoa-independent in `StructuralBasis.MinimalGenerators` via `core_not_independent` .. `core_ought_independent`, plus definitional `fouze_iff_not_then`) + `2` `OpenSlot`s (`称`, `乘`)**. Under our predicative, non-impredicative typed signature (`Sort(Level)` without Church-encoding axioms), all `8` algebraic generators and `MinGen11` are proved **`0`-axiom Padoa-independent** in `DaoliGrammar.Metatheory` (`CognitiveGrammar.wall3_*`):

| ID | Formal Algebra Constructor | μCIC / `CGGExpr` Grounding | Subsumed `C1`–`C8` Patterns | `0`-Axiom Padoa Theorem (`CognitiveGrammar.*`) & Separation Witness |
| :---: | :--- | :--- | :--- | :--- |
| **`K_1`** | Predicative Role-Typed Abstraction & Application (`Π / λ / App`; `Let` derived) | `DaoliUCIC.Term.{pi, lam, app}`, `CGGExpr.roleApp` | `C5` (lambda/role binder), `C8` (positional `.patient` `生之`), `C6` directed `相_dir` | `wall3_k1_app_pi_independent` — `(fun f x => f x)` vs collapsed constant evaluation separates `App` |
| **`K_2`** | Single-Carrier Subtype & Asymmetric Fiber Refinement (`Subtype / ▷ / Restrict`) | `CGGExpr.{guard, restrict, bearer, domProj, codProj}` | `C1` (`A ▷ B ≠ B ▷ A`), `C2` (`Rel ▷ Carrier`), `C5` (`DynObj`/subtype) | `wall3_k2_sigma_refine_independent` — `{b : Bool // b = true}` (`Restrict(true, b)`) vs `{b : Bool // True}` separates single-carrier refinement |
| **`K_3`** | Cartesian Product & Conjunction (`× / ∧ / ⊗`; `Swap` derived) | `CGGExpr.{prod, meet, converse, mutual}` | `C6` symmetric `相_sym`/`互`, `zh_grammar.COORDINATE` | `wall3_k3_prod_sym_independent` — two-carrier product/meet (`&&` vs `\|\|`, mutual `R x y ∧ R y x` vs unilateral) separates `K_3` from `K_2` |
| **`K_4`** | Quotient, Contextual Summary & Fiber-Pin (`ContextEq / ExactSummary / (字, 位)`) | `CGGExpr.{quotPack, classPack, contPack, atCtx, seq}` | `C3` quotient blindness `界盲` & polarity typing, `C8` `字@境` | `wall3_k4_quotient_fiber_independent` — fine `S1` quotient `Prod.fst` vs trivial quotient separates `K_4` |
| **`K_5`** | Inductive / Coinductive Fixed Point (`Lfp / Gfp`; `Reach` derived, `Box` FO-derived) | `CGGExpr.{lfp, gfp, redup}` | `C7` reduplicative iteration `AA` (`步步`, `代代`) | `wall3_k5_fixpoint_independent` — unbounded `Lfp`/`Gfp` (`«及» chainStep2`) vs single-step `(0, 2)` separates `K_5` |
| **`K_6a`** | **Wall 1 Empirical Gate** (`WindowClosed` / `.u` / `finiteWindow`) | `CGGExpr.monitor`, `LossTag.finiteWindow` | Wall 1 finite-prefix monitor isolation (`Finite ⊭ Eternal`) | `wall3_k6a_fw1_gate_independent` — `WindowClosed` / `WindowEq` (`PrefixAgree T trGood trBad`) forces `.u` on `S2` sound monitors while differing at `T+1` |
| **`K_6b`** | **Wall 2 Normative Gate** (`ParamIndep` / `TaintEffect` / `∅_dyn`) | `CGGExpr.offerNode`, `TaintEffect` (`S1 ≤ S2 ≤ S3` + isolated `U`) | Wall 2 taint isolation (`生生[S3]`, `爱情[S3]`, `计失[S3]`) | `wall3_k6b_fw2_gate_independent` — `ParamIndep` over `v : Bool` with fixed dynamics, monitors, and levels |
| **`K_6c`** | **Wall 4 Stratification Gate** (`Quote_n` / `L_{n+1}` `称·曰` / `Level`) | `Sort(Level)`, `CGGExpr.metaLift` | Stratified meta-reference (`L_{n+1}` quotes `< n`; blocks `Con(T)`) | `wall3_k6c_wall4_gate_independent` — `natLe` + `Diagonal.gap_unsaid` (`quoteValid 1 0 = true` vs flat collapse) agreeing on all `K_1..K_6b` |

- **Derived Combinators (`:=`, eliminating redundant primitives):**
  - `Let(x : A := v, b) := K_1.App(K_1.Lam(.any, A, b), v)`
  - `Swap(p) := K_3.Pair(K_3.Snd(p), K_3.Fst(p))`
  - `Box(R, P, x) := K_1.Pi(y, R x y → P y)`
  - `及(R) := K_5.Lfp(λ X x z, x = z ∨ ∃ y, K_3.Meet(R x y, X y z))` (independent in FO `MinGen11` without `K_5`; derived from `K_5`)
  - `C1` (`A ▷ B`) `:= K_2.Subtype(head=B, pred=K_2.Restrict(A))`
  - `C5` role nominalizers: `所(V) := K_2.Subtype(Patient(V), K_1.Lam(.patient, V))`, `能(V) := K_2.Subtype(Agent(V), K_1.Lam(.agent, V))`, `者(P) := K_2.Subtype(Subject(P), K_1.Lam(.subject, P))`
  - `C6` mutual coupling: `相_sym(V) := K_1.Lam(x, K_1.Lam(y, K_3.Meet(K_1.App(V, x, y), K_1.App(Swap(V), x, y))))`

### 3.2 Surface Grammar & Precedence Ladder

```ebnf
Module        ::= { Decl } ;
Decl          ::= RegisterHdr? DeclCore ( ";" | Block ) ;
RegisterHdr   ::= "[" ("理" | "用" | "向" | "公") ("×" ("本" | "影" | "构"))? "]" ;
DeclCore      ::= "引" ModulePath | "序" | "归图" ForeignSym "{" GuituFields "}"
                | "型" Ident LevelEff? Params ":" Expr "曰" CtorList
                | "构" Ident LevelEff? Params "曰" FieldList
                | "类" Ident LevelEff? Params "曰" FieldList
                | "例" Ident? ":" Expr ":=" Expr
                | "函" Ident LevelEff? Params ":" Expr ":=" Expr
                | "律" Ident LevelEff? Params ":" Expr ("证" TacticSeq | ":=" Expr)
                | "测" Ident ":" Expr | "监" Ident ":" Expr
                | "愿" Ident ":=" StringLit | "读" Ident ":=" StringLit
                | "称" "[" NatLit "]" Ident "曰" QuoteBody ;

(* Precedence: 14 字@境 (K_4) > 13 Iter (K_5) / 所·能·者 (K_2+K_1) > 12 相_sym (K_3) / 有·无·非·不 (K_1)
               > 10..9 ▷_fib / ▷ (K_2.Sigma/Fiber) > 8 App (K_1) > 7..1 Rel / ¬ / ∧ / ∨ / → / ↔ / ⊢, ⊭ *)
```

### 3.3 Exceptionless Compilation of `C1`–`C8` Showcase Patterns, Intra-Fiber Polarity & Monotonic Taint

Every `K_1..K_5 + K_6a/b/c` constructor propagates FW2 taint monotonically inside $(\{\mathtt{S1} \sqsubseteq \mathtt{S2} \sqsubseteq \mathtt{S3}\},\, \sqcup)$, while **`U` (`界读`) sits strictly outside this lattice as non-importable reading data** (`forbidReadingU`, `join(U, non-U) = none`, static rejection via `E_READ_IMPORT`).

| Legacy | Pattern | `W3F1` Wall 3 Algebraic Compilation (`K_1..K_5 + K_6a/b/c`) | Stratum & Taint | Resolution |
| :---: | :--- | :--- | :---: | :--- |
| **C1** | `蜂蜜` ≠ `蜜蜂` | `蜂蜜 := K_2.Sigma(蜜, Restrict(蜂))` ≠ `蜜蜂 := K_2.Sigma(蜂, Restrict(蜜))` | `S1 / cleanS1` | Resolves `P0-2`: `蜂/蜜` live in scoped domain lexicon (`zh_grammar_golden_v1`), compiled via `K_2` without ad-hoc tables |
| **C2** | `爱情` / `友情` | `爱情[S1] := K_2.Fiber(IsNonPossessiveLove, 情)`; `爱情[S3] := K_6b.Offer(爱_norm, 情)[∅_dyn]`; `友情[S1] := K_2.Fiber(CoRegulation, 情)` | `S1` (mech) \| `S3` (offer) | **Resolves `P1-4`:** `爱情[S1]` anchors on `BoundaryCalculus.IsNonPossessiveLove`; `爱情[S3]` carries `S3` taint & `anchors == []` |
| **C3** | `有情` / `无情` / `非闭` / `界盲` | `有情 := K_1.App(有, K_4.FiberPin(情))`; `无情 := K_1.App(无, K_4.FiberPin(情))`; `非闭 := K_1.App(非, K_5.Closed)`; `界盲 := K_4.QuotBlind(Agree s t ∧ P s ∧ ¬ P t)` | `S1 / cleanS1` | **Resolves `P1-6`:** intra-fiber polarity disambiguation + `▷` (`K_2`) vs `∘` (`K_1/K_4`) vs `⊗` (`K_3`) + quotient blindness `界盲` |
| **C4** | `假如` / `如果` / `如何` | `unmapped_yet_frame(假, 如)`, `unmapped_yet_frame(如, 果)`, `unmapped_yet_frame(如, 何)` | `S1 / cleanS1` | Preserves `如` explicitly in `unmapped_yet` (Rule 2) without claiming a closed `K_4` law for bare `如` |
| **C5** | `所生` / `能生` / `观者` | `所生 := K_2.Sigma(Patient, K_1.Lam(.patient, 生_mech))`; `能生 := K_2.Sigma(Agent, K_1.Lam(.agent, 生_mech))`; `观者 := K_2.Sigma(Subject, K_1.Lam(.subject, 观))` | `S1 / cleanS1` | Typed `RoleSlot` binder projection; `K_6b` blocks stripping `S3` if `生` is `向〔生〕` |
| **C6** | `相生` / `相助` / `互补` / `储耗` | `相生 := K_3.Meet(生_mech, Swap(生_mech))`; `相助 := K_1.App(助, partner)` (directed `相_dir`) \| `K_3.Mutual(助)` (symmetric `相_sym`); `互补 := K_3.Meet(补, Swap(补))`; `储耗 := K_3.Prod(储[D](x') + 补 ≤ 储[D](x) + 耗)` | `S1 / cleanS1` | **Resolves `P1-5`:** `相_sym` (`K_3`) vs `相_dir` (`K_1`) disambiguated cleanly by fiber tag + `DissipativeOpen` `储耗` |
| **C7** | `步步` / `生生` | `步步 := K_5.Lfp_Iter(步)`; `生生 := K_6b.Offer(S3, K_5.Gfp_Open(生[∅_dyn]))` | `S1` (`步步`) \| `S3` (`生生`) | **Resolves `P1-4`:** `Taint.join` preserves `S3` across `K_5` iteration on `生生` (`lean_anchors == []`) |
| **C8** | `生之` / `当@今` / `当且仅当` vs `当@应` | `生之 := K_1.roleApp(.patient, 生_mech, 之[.patient])`; `当且仅当 := Core.Iff` / `当@今 := K_4.FiberPin(当→今, S1)`; `当@应 := K_6b.Offer(当→应, S3)` | `S1` \| `S3` (`应`) | Zero-lexical-ban multi-fiber routing (building on `dang_split_restores_lossless_and_fw2`): context-closed `当且仅当`/`当@即`/`当@今`/`当此`/`稳当` in `S1`; `当@应` ONLY in `S3` (`lean_anchors == []`); bare ambiguous emits `缺/MetaFork` |
| **P1-12** | `否则` | `否则 := 不 + 然 + 则` (closed-vocab expansion `不然则`) | `S1 / cleanS1` | **Resolves `P1-12`:** eliminates out-of-vocab `否` (`fouze_iff_not_then`: `Iff.rfl` over `genNot P → Q`) |

- **Intra-Fiber Polarity Typing (`P1-6`):**
  - `不` : `Prop → Prop` (`¬ P`) — predicate/clausal negation (`不闭`);
  - `非` : `∀ {α}, α → α → Prop` / `(α → Prop) → α → Prop` (`x ≠ y`, `¬ C x`) — copular/categorical exclusion (`非对易`, `非闭`);
  - `无` : `∀ {α}, (α → Prop) → Prop` (`¬ ∃ x, P x`) — existential/channel absence (`无情`);
  - `有` : `∀ {α}, (α → Prop) → Prop` (`∃ x, P x`) — existential/channel presence (`有情`).

### 3.4 `T1`–`T4` `idiom_drift` Criteria (`PRC7` `P1-11`, Rule 2)

Per Wall 1 / Rule 2 (`道可道，非常道`), opaque historically drifted multi-character idioms are **never** force-decomposed into `K_1..K_5` (forcing `东▷西` raises **`E_IDIOM_SPLIT`**). They are tagged `idiom_drift` and bound atomically when satisfying **`T1`–`T4`**:

1. **`T1` · Non-Compositionality:** $\forall f_1\,f_2\,k,\; \mathrm{meaning}(AB) \neq \mathrm{eval}(K_k(\mathrm{decode}(A, f_1), \mathrm{decode}(B, f_2)))$.
2. **`T2` · Diachronic Irreversibility:** Historical semantic shift severed the synchronic compositional trace (e.g., `东西` and `马上` lost their literal compositional senses).
3. **`T3` · Atomic Holistic Binding:** Compiled as `Term.Const(holistic_id)` mapped directly to its Full-Map coordinate without child AST decomposition.
4. **`T4` · Rule 2 & Firewall Honesty:** Must carry `tag = "idiom_drift"`, never masquerade as `C1`–`C8` / `K_1`–`K_5`, and never erase `unmapped_yet`.
- **Canonical `idiom_drift` Witnesses (`daoli-glyph-dag.json v3.1.0` `compounds.idiom_drift.canonical_examples`):** **`东西`** (generic entity/object `物`, not spatial meet), **`马上`** (immediately `顿/即刻`, not `OrderPolarity(上) ▷ Entity(马)`), and **`左右`** (`idiom_drift_when_approx`: approximate bound/vicinity `略近/上下` vs compositional chiral pair `左 ⊗ 右` disambiguated via `CP1`).

### 3.5 Natural Default Writing, 4 Minimal Ambiguity Triggers & Rule 2 `unmapped_yet`

Authors write natural Chinese expressions (`假如`, `如果`, `如何`, `蜂蜜`, `蜜蜂`, `爱情`, `友情`, `有情`, `无情`, `生生`) with zero mandatory punctuation clutter. A contiguous CJK run resolves deterministically:
1. Check `idiom_drift` and `classical_reductions` (Grade A only; Grade B `弗`/`勿` remain flagged for counterexamples).
2. Prune per-character candidate senses using the enclosing `CP1` syntactic fiber (`FiberContextDisjoint`).
3. Compile uniquely via `K_1..K_5 + K_6a/b/c` (§3.3); if unique and FW2-clean, accept silently.
4. **The ONLY 4 triggers requiring explicit `▷`, `∘`, or `@` markers:**
   - **`AMBIG_PARSE_SPLIT`:** $k \ge 3$ run yields $\ge 2$ distinct typed `K_1..K_5` trees (require `▷` or `(...)`).
   - **`AMBIG_INTRA_FIBER`:** A glyph has $\ge 2$ live senses in the *same* fiber (e.g., `假@值` vs `假@设`, or Simplified merger `干@乾` vs `干@幹`; require `@`).
   - **`AMBIG_FW2_DUAL`:** Bare, uncontextualized dual-face glyph in a genuinely ambiguous span where both `S1` and `S3` apply without context closure (emitting `缺 / MetaFork / OPEN_LOCUS`, or requiring `@`/`▷` disambiguation). Context-closed forms (`当且仅当`, `当此/当际`, `稳当/得当/妥当`, `甲欲X`, `知危而敢行`, `相应/应对`, `器宜其境`, `既欲V，宜A勿B`, `莫不/莫能`) resolve deterministically to `定` without any lexical ban.
   - **`AMBIG_ZERO_SLOT`:** Ambiguity between ordinary transitive application and `K_1` positional causative/putative slot (`生之`; require explicit `使(...)` or role pin).
5. **Rule 2 Non-Obsolete Unknowns (`unmapped_yet` / `依然未知`):** Zero hits in a finite corpus never prove a character obsolete (`死字`, [`2026-12-05-no-dead-characters-still-unknown.md`](../../../sources/15-codex-theory-conversations/2026-12-05-no-dead-characters-still-unknown.md)). In `daoli-glyph-dag.json v3.1.0`, **`如` remains explicitly preserved in `lexical_substrate.unmapped_yet`**, and `假如`/`如果`/`如何` compile through `unmapped_yet_frame` without claiming a closed `K_4` law for bare `如`.

---

## 4. Roman-Priority Foreign Precision Symbol Protocol & Mandatory `归图` Contract

### 4.1 Four Orthographic & Semantic Laws

1. **Roman-Priority Primary Identifier:** Foreign precision symbols use unaccented ASCII CamelCase/PascalCase (`[A-Z][A-Za-z0-9_]*` for types/concepts; **`[a-z][A-Za-z0-9_]*` for bound variables** — never uppercase `P`/`R`) plus the closed international Greek/math operator set (`α β γ δ ε η θ λ μ ν π ρ σ τ φ ψ ω`, `∀ ∃ λ → ↔ ⊢ ⊭ ⊗ ∘ ▷ := ≤ ≥ ≠ ∈ ⊆ ⊇ ≅`). Original diacritics and native scripts (`Śūnyatā`, `शून्यता`, `Pratītyasamutpāda`, `धर्म`) are preserved losslessly in `metadata.original_script` / `native_spellings`, never in raw identifier slots.
2. **Zero-Friction Morphological Mixing:** Every registered `ForeignSym` is a first-class atom composing directly with Chinese operators and `K_1..K_5` (e.g., `∀ (h : Hilbert), Kraus 映 h → 正`, `Ville ▷ 监`, `SmallGain ▷ 环环`, `Sunyata ∘ 界`).
3. **Mandatory `归图` Return Contract (Zero Floating Symbols):** Referencing an unregistered foreign token fails with **`E_GUITU_MISSING`**. Built-in exemptions (`Type`, `Nat`, `Prop`, `Sort`, `Bool`, `True`, `False`, `G0`–`G5`, `G域`, `S1`–`S3`, `U`, `L0`–`L2`, `PathA_Expansion`, `PathB_DomainStub`, `E_*`) match `validate_wen2_full_map.py`'s `BUILTIN_WEN_ROMAN_TOKENS` 1-for-1 (alongside tier/basis tokens `Init_0ax`, `Mathlib`, `Empirical`, `S3_EmptyDyn`, `MinGen11`, `K_1`..`K_5`, `K_6a`..`K_6c`), while **bound variables match `[a-z][A-Za-z0-9_]*`** (no uppercase `P`/`R` bound variables). Every `归图` card must supply complete `coords` (`register`, `role`, `cluster`, `erlangen_grade`, `dep_tier`) and commit to **either**:
   - **Path A (`:=` Compositional Expansion):** Expressed purely in Full-Map operators + `Init_0ax`/`Mathlib` without new domain axioms.
   - **Path B (`域桩` Domain Axiom Stub):** Declares `axioms_added`, `countermodel_witness` (a Tier A+B model failing the stub), `failure_boundary` (Rule 2 refutation condition), `host_lean_only` (true outside Wall 3), and `tradition_residue` (for cross-tradition terms, guaranteeing `lean_anchors == []` whenever `firewall_taint` is `S3` or `U` [`界读`]).
4. **Lossless Tri-Surface Invariance (`文 ⇄ 中文骨架 ⇄ EN ASCII`):** Registered Roman precision symbols pass identically across all three surfaces (`project_unified_wen` / `projectUnifiedSurface`), while surrounding operators project bijectively.

### 4.2 Formal `归图` Card Schema

```json
{
  "$schema": "daoli-guitu-card/2.0",
  "symbol": "Hilbert",
  "native_spellings": ["Hilbert"],
  "metadata": {"tradition": "physics/math", "original_script": "Hilbert"},
  "coords": {
    "register": "理",
    "role": "影",
    "cluster": "形",
    "erlangen_grade": "G_dom",
    "dep_tier": "Mathlib"
  },
  "return_path": {
    "kind": "domain_stub",
    "expr": "域桩(内积完备线性空间)",
    "axioms_added": ["CompleteInnerProductSpace"],
    "countermodel_witness": "FiniteDiscreteTransitionGraph",
    "failure_boundary": "Infinite-dimensional convergence sits outside Wall 3 decidability",
    "host_lean_only": true,
    "tradition_residue": null
  },
  "firewall_taint": "S1",
  "lean_anchors": []
}
```

### 4.3 Initial Registry of `22` Concrete Foreign Precision Symbols (`11` Path A `:=` + `11` Path B `域桩`)

#### Path A · Compositional Expansion (`:=`, 11 Symbols)

| # | Symbol | Coord (`Reg×Role`, Cluster, Grade, Tier) | Taint | Formal `:=` Expansion | Repo Lean Anchor / Wall Note |
| :-: | :--- | :--- | :-: | :--- | :--- |
| 1 | **`Entropy`** | `理×本`, `形`, `G_dom`, `Mathlib` | `S1` | `函 (q p : 分布) => ∑ i, 率 q i · 距_log (率 q i) (率 p i)` | *Nearest-domain / nearby Lean anchors:* `ProbabilityCore.RelativeEntropyDPI.divergence_kpush_le`, `Becoming.FreeEnergy.freeEnergy_eq_divergence` |
| 2 | **`Martingale`** | `理×构`, `化`, `G_dom`, `Mathlib` | `S1` | `函 (m : 步 → 态 → 率) (滤 : 步 → 态 → 命) => ∀ t, 率_期 (m (t + 1)) (滤 t) ≤ m t ∧ 正 (m t)` | `ConstructiveSynthesis.Ville.IsNonnegSupermartingale` |
| 3 | **`Ville`** | `理×构`, `界`, `G_dom`, `Mathlib` | `S1` | `函 (m : 步 → 态 → 率) (际 : 步 → 态 → 命) (α : 正率) => Martingale m 际 → 率 (∃ t, m t ≥ 1 / α) ≤ α · m 0` | `ConstructiveSynthesis.Ville.anytime_ville_inequality`; **FW1:** finite prefixes stay `.u` |
| 4 | **`SmallGain`** | `理×本`, `合`, `G_dom`, `Mathlib` | `S1` | `函 (c₁ c₂ : 耗散系) (γ₁ γ₂ : 正率) => γ₁ · γ₂ ≤ 1 ∧ 环环 c₁ c₂ → 守核 (储_加权 c₁ c₂)` | `OperationalSpace.Willems.quadratic_small_gain_certifies_kernel` |
| 5 | **`Markov`** | `理×本`, `关`, `G3`, `Init_0ax` | `S1` | `函 (r : 态 → 态 → 命) (b : 态 → 界) (x y z : 态) => 界同 b x y → 独_条 z x y \| b(x)` | *Nearest-domain / nearby Lean anchor:* `Becoming.Blanket.Blanketed.internal_through_blanket` |
| 6 | **`Bayes`** | `理×影`, `化`, `G_dom`, `Mathlib` | `S1` | `函 (h_prior obs : 分布) => 率 (后 h_prior obs) = (率 (似然 obs h_prior) · 率 h_prior) / 率 obs` | *Nearest-domain / nearby Lean anchor:* `ProbabilisticLearning.PosteriorConcentration.posterior_tail_tends_to_zero` (pending dedicated Bayes theorem) |
| 7 | **`Farkas`** | `理×构`, `合`, `G2`, `Init_0ax` | `S1` | `函 a b => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0)` | `[]` (`planned_m53_smt`: Wall 3 **inside** `QF_LRA`; powers `M5.3` `算` via `daoli-smt`) |
| 8 | **`Congruence`** | `理×构`, `关`, `G0`, `Init_0ax` | `S1` | `函 {α : Type} (r : α → α → 命) (f : α → α) => ∀ x y, r x y → r (f x) (f y)` | *Nearest-domain / nearby Lean anchor:* `Becoming.Kernel.Modal.ContextEq` (pending dedicated EUF congruence theorem) |
| 9 | **`Bisim`** | `理×本`, `关`, `G1`, `Init_0ax` | `S1` | `函 {α β : Type} (r₁ : α → α → 命) (r₂ : β → β → 命) (sim : α → β → 命) => ∀ x y, sim x y → (∀ x', r₁ x x' → ∃ y', r₂ y y' ∧ sim x' y') ∧ (∀ y', r₂ y y' → ∃ x', r₁ x x' ∧ sim x' y')` | *Nearest-domain / nearby Lean anchor:* `Becoming.Kernel.Enriched.VSimulation` (pending dedicated two-system bisimulation theorem) |
| 10 | **`Gfp`** | `理×本`, `合`, `G1`, `Init_0ax` | `S1` | `函 {α : Type} (f_op : (α → 命) → (α → 命)) (x : α) => ∃ s_set : α → 命, (∀ u, s_set u → f_op s_set u) ∧ s_set x` | `Becoming.Kernel.Modal.Gfp` |
| 11 | **`Willems`** | `理×本`, `化`, `G_dom`, `Mathlib` | `S1` | `函 {α β γ : Type} (储 : α → 整数) (补 : β → γ → 整数) (耗 : α → 整数) (x : α) (u : β) (y : γ) (next : α → α) => 储 (next x) - 储 x ≤ 补 u y - 耗 x` | `OperationalSpace.Willems.RelDissipative` |

#### Path B · Explicit Domain Axiom Stubs (`域桩`, 11 Symbols)

| # | Symbol (`native`) | Coord (`Reg×Role`, Cluster, Grade, Tier) | Taint | `host_lean_only` | Added Axioms / Core Interface | Lean Anchors / Countermodel / Failure Boundary |
| :-: | :--- | :--- | :-: | :-: | :--- | :--- |
| 12 | **`Hilbert`** | `理×影`, `形`, `G_dom`, `Mathlib` | `S1` | `true` | Complete inner-product space $(\mathcal{H}, \langle\cdot,\cdot\rangle)$ | `[]` (`domain_stub`, `host_lean_only: true`). *Countermodel:* finite discrete transition graph. *Boundary:* infinite-dim convergence outside Wall 3. |
| 13 | **`Kraus`** | `理×影`, `化`, `G_dom`, `Mathlib` | `S1` | `true` | CPTP map $\Phi(\rho) = \sum_k K_k \rho K_k^\dagger$, $\sum_k K_k^\dagger K_k = I$ | *Nearest repo Lean anchor:* `OperationalSpace.Quantum.no_broadcasting_noncommuting` (pending dedicated Kraus-representation theorem). *Countermodel:* non-CP positive transpose map. |
| 14 | **`Gauge`** | `理×影`, `关`, `G_dom`, `Mathlib` | `S1` | `true` | Principal $G$-bundle connection $A$ & local gauge redundancy | `[]` (`domain_stub`, `host_lean_only: true`). *Countermodel:* global quotient `界` without parallel transport. |
| 15 | **`Spinor`** | `理×影`, `形`, `G_dom`, `Mathlib` | `S1` | `true` | Double cover $\mathrm{Spin}(p,q) \to \mathrm{SO}(p,q)$ ($2\pi \mapsto -1$) | `[]` (`domain_stub`, `host_lean_only: true`). *Countermodel:* ordinary $\mathrm{SO}(n)$ vector; $2\pi$ sign invisible to $G_0$–$G_3$ quotients. |
| 16 | **`Topos`** | `理×影`, `形`, `G_dom`, `Mathlib` | `S1` | `true` | Elementary topos (finite limits, exponentials, $\Omega$) | `[]` (`domain_stub`, `host_lean_only: true`). *Countermodel:* bare preorder `序`; internal logic intuitionistic. |
| 17 | **`Sheaf`** | `理×影`, `合`, `G3`, `Mathlib` | `S1` | `true` | Presheaf on site $(\mathcal{C}, J)$ satisfying locality & gluing | `CatClosure.SheafGluing.glues_iff_compatible_family`. *Countermodel:* locally compatible presheaf failing global gluing. |
| 18 | **`Noether`** | `理×影`, `界`, `G_dom`, `Mathlib` | `S1` | `true` | Differentiable action symmetry $\implies \partial_\mu J^\mu = 0$ | `[]` (`domain_stub`, `host_lean_only: true`). *Countermodel:* discrete dissipative flow (`耗 > 0`, no smooth Lagrangian). |
| 19 | **`Presburger`** | `理×本`, `合`, `G2`, `Init_0ax` | `S1` | `false` | First-order theory of $(\mathbb{Z}, +, <, 0, 1)$ (decidable) | `[]` (`domain_stub`, `planned_m53_smt`). *Countermodel:* $(\mathbb{N}, +, \times)$ crosses Wall 3 into Gödel incompleteness. |
| 20 | **`Pratityasamutpada`** (`Pratītyasamutpāda`, `缘起`) | `公×影`, `关`, `G1`, `U` (`界读`) | `U` | `false` | Relational dependent co-arising (`无自性` outside `际`+`补` web) | `lean_anchors: []` (`U` card; mechanics-only slice in `S1` corresponds to `Becoming.Lone`). *Residue (`U`):* 12-link soteriology exceeds dynamics. |
| 21 | **`Sunyata`** (`Śūnyatā`, `शून्यता`, `空性`) | `公×影`, `界`, `G3`, `U` (`界读`) | `U` | `false` | Anti-reification / non-sealing openness of every `Obj(dyn)` | `lean_anchors: []` (`U` card; mechanics-only hook corresponds to `OpenOntology.open_ontology_universal_non_sealing`). *Residue (`U`):* Madhyamaka *tetralemma* never reduced to theorem. |
| 22 | **`Dharma`** (`धर्म`, `法`) | `公×影`, `界`, `G5`, `U` (`界读`, *FW2 split!*) | `U` | `false` | Cross-tradition residue (`taint = U`, `anchors = []`); **`M5.1` compiler preprocessor** desugars `Dharma@S1` $\rightsquigarrow$ `律` (`S1`) and `Dharma@S3` $\rightsquigarrow$ `义/宜` (`S3`) **before** taint computation | `lean_anchors: []` (`Dharma` card keeps `taint = U`; **`M5.0` static `.wen` validator** rejects un-desugared `Dharma` in `S1`–`S3` with `E_FW2_DUAL_BARE` / `E_READ_IMPORT`, while `M5.1` desugars `Dharma@S1 -> 律` and `Dharma@S3 -> 义/宜` pre-taint so `U`-tainted `Dharma` never enters `S1`/`S3`). |

---

## 5. Self-Describing Stratified Core (`DAOLI-WEN-FULL-MAP.wen`) & Decoder Derivation Contract (`M5.1`–`M5.5`)

### 5.1 Four-Volume Stratified Architecture of [`DAOLI-WEN-FULL-MAP.wen`](DAOLI-WEN-FULL-MAP.wen)

Respecting Wall 4 (`「层内可闭，层间不封；闭则不自称，自称则不闭」`), the self-describing live specification is organized into four checkable sections (**syntactically and structurally checked by `validate_wen2_full_map.py`, not yet elaborated or checked by `daoli-kernel`**):

1. **`序 ;` + `卷零` (`[Reg×Role] 归图 <Sym> { ... }`):** Registers every foreign symbol referenced in the file (`Farkas`, `Congruence`, `Gfp`, `Sunyata`, etc.) with zero floating tokens; built-in exemptions (`Type`, `Nat`, `Prop`, `Sort`, `Bool`, `True`, `False`, `G0`–`G5`, `G域`, `S1`–`S3`, `U`, `L0`–`L2`, `PathA_Expansion`, `PathB_DomainStub`, `E_*`) match `BUILTIN_WEN_ROMAN_TOKENS` 1-for-1 (alongside `Init_0ax`, `Mathlib`, `Empirical`, `S3_EmptyDyn`, `MinGen11`, `K_1`..`K_5`, `K_6a`..`K_6c`), and bound variables match `[a-z][A-Za-z0-9_]*`.
2. **`卷一` ($L_0$ Object-Level Full Map):** Defines `三域`, `三角色`, `依赖层`, `三值`, `一脉流`, `闭之及`, `界盲无全证`, `验不推常` (`验 ⊭`), `律不推义` (`独 ⊭`), `[向×本] 愿 生生之向`, and `[公×影] 读 道可道之读`.
3. **`卷二` ($L_1$ Stratified Metalanguage `称[1] ... 曰`):** Quotes and formalizes `算子簇` (`化/形/关/合/界`), `不变阶` (`G0`–`G5`, `G域`), `基底三层` (`虚层A → 动基B0 → 动衍B1 → 域根C`), `语法纤维` (`纤维不混`), `词形树` (subsumed under `W3F1` `K_1..K_5 + K_6a/b/c` + `习语冻` + `归图符` + `偏正非交换`), `污点格` (`S1清`, `S2验`, `S3向` plus orthogonal non-importable `读隔离` `U读`), and `禁同层自指` (`引层 < 外层`, proved via `Nat.lt_irrefl`).
4. **`卷三` ($L_2$ Decoder Derivation Contract `称[2] 解码器派生契约 曰`):** States the 5 executable acceptance laws for `M5.1`–`M5.5`:
   - `往返同构律` (both cross-surface invariance `解 (印 t s₁) = 解 (印 t s₂)` across `文 ⇄ 中文骨架 ⇄ EN ASCII` and single-surface roundtrip injectivity `∀ t₁ t₂ s, 解 (印 t₁ s) = 解 (印 t₂ s) → t₁ = t₂`),
   - `污点单调不失` (monotonic FW2 taint across `S1 < S2 < S3`, with `U读` isolated by `读隔离`),
   - `独立核验契约` (`daoli-goal` bypassing `daoli-elab` directly into frozen `daoli-kernel`),
   - `拒收码` (13 mandatory negative-control error codes), and
   - `三裁判互验` (three-implementation differential agreement across `daoli-kernel` WASM × `referee-py` × 0-axiom `KernelSoundness.lean`, not a standalone consistency proof).

### 5.2 Decoder Derivation Matrix (`M5.1` Delta-Only Through `M5.5`)

> **`W3F1` / `v3.1.0` Scope Note:** Because `daoli-glyph-dag.json` (`v3.0.0` → `v3.1.0`, `431` closed vocab, `10` Task A defects resolved) and `PRC1`/`PRC2` board archival have already landed on `main @ 5f384b6a42` via `W3F1`, **`M5.1` is strictly delta-scoped**.

| Milestone | Derived Artifacts & Exact Interfaces | Key Contracts & Negative Controls |
| :--- | :--- | :--- |
| **`M5.1`**<br>Delta-Only Morphology + `归图` + `contract` + `7` `.wasm` | • Delta additions to `daoli-glyph-dag.json` (`legacy_307_aliases` + `foreign_precision_registry` `归图` 22 cards); `tools/research/daoli_glyph_dag.py` Check 24 already synced on `main` (`daoli/prc_v3_adt_schema.json` & `daoli/zh_grammar_golden_v1.json`)<br>• `daoli/wen2_morphology.py` (compiles onto `W3F1` `K_1..K_5 + K_6a/b/c`, enforces `idiom_drift` `T1`–`T4`, `validate_guitu_card`, `307`-anchor read-only compat), `daoli/unified_wen.py`, `daoli/zh_grammar.py`, `daoli/daoli_cli.py`<br>• `experiments/formal-chinese-contract/lang/*` (`daoli contract`)<br>• `daoli-wasm/web/copy_wasm.mjs` (7 `.wasm` + `web/dist/`, `daoli_cgg_wasm` non-optional) | • Preserves `431`-glyph `v3.1.0` closed vocab & `upward_leakage_audit == 0`<br>• Preserves frozen `EXPECTED_FROZEN_SHA256` (`CGG7`/`BF1`/`BF3`/`Unseen-16`)<br>• Rejects `东▷西` (`E_IDIOM_SPLIT`), unregistered foreign sym (`E_GUITU_MISSING`, exempting `Type`/`Nat`/`Prop`/`Sort`), unmarked ambiguity (`E_CONSTR_AMBIG`/`E_FIBER_AMBIG`), and unconditioned `S1 -> S3` smuggling (`E_FW2_SMUGGLE`), while routing multi-fiber operators by context without lexical bans (emitting `缺 / OPEN_LOCUS` on genuinely bare ambiguous uses)<br>• Keeps `如` in `unmapped_yet` (`unmapped_yet_frame`) per Rule 2 |
| **`M5.2`**<br>`daoli-goal` + `KernelSoundness.lean` (`P1-13` Scoped) | • `daoli-wasm/crates/daoli-goal/` (`< 350` lines Rust `#![no_std]`, `#![forbid(unsafe_code)]`, 0 external deps, depends ONLY on `daoli-kernel`)<br>• Embeds pre-encoded `PRELUDE_DCERT` (`ConstId 1..35`: `DBool 1..4`, `DNat 10..13`, `dadd 14`, `bnot 15`, `band 16`, `DEq 20..22`, `DFalse 23..24`, `DTrue 25..27`, `DAnd 28..30`, `DOr 31..34`, `dnot 35`), allocates user decls at `ConstId >= 40`<br>• Wired into `daoli-wasm/crates/daoli-elab/src/bundle.rs`<br>• `daoli-wasm/proofs/KernelSoundness.lean` (`import Init` ONLY, `0` axioms `[]`, NO new `lakefile.toml`, strictly scoped as operational `DCERT\x01`/reduction/FW2 companion to `DaoliUCIC`'s metatheory) + `verify_kernel_soundness.py` + `test_kernel_soundness_cross.mjs` | • `daoli-goal` strips `Thm`/`律` proof bodies (`Term::prop()`), elaborating only goal types & non-root `Def` unfoldings<br>• **`G-ATK-1..4`** malicious elaborator tests 100% trigger `E_CERT_ROOT_MISMATCH`<br>• `KernelSoundness.lean` proves `subject_reduction`, `fw2_taint_noninterference`, `dcert_encode_decode_roundtrip`, `dcert_encode_injective`; three-implementation differential agreement across `daoli-kernel` WASM × `dcert_referee.py` × Lean 4.30.0-rc2 |
| **`M5.3`**<br>Modules + `构/类/例` + `算/化/得/链` | • `daoli-elab/src/module_graph.rs`: `引` topological DAG + `.dcert` hash cache + monotonic taint<br>• Backward-compatible `#![no_std]` WASM JSON envelope `{ "entry", "modules": {...}, "cache": {...}, "guitu": [...] }` alongside `{ "source": ... }` in `daoli-elab-wasm` & `daoli/wasm_dispatch.py`<br>• `构` $\to$ single-ctor `Inductive` + projections; bounded `类`/`例` (`MAX_INSTANCE_DEPTH = 16`)<br>• `daoli-elab/src/smt_bridge.rs` (`算` via `daoli-smt`) + `化` (bounded `simp`), `得` (`have`), `链` (`calc`) | • **Immutable `daoli-smt` Prelude (`ConstId 1..52`, `PRELUDE_NEXT_ID = 60`)** kept unchanged in [`cert.rs`](../../../daoli-wasm/crates/daoli-smt/src/cert.rs). Full collision table vs `daoli-elab` (`1..35`, user `>= 40`): `smt` `DBool 1..4` (shared), `DCmp 5..9`, `DPos 10..14` (`ID_DPOS_REC = 14`), `DNat 15..18`, unused ID `19`, `DEq 20..22` (shared), `DAnd 23..25`, `DFalse 26..27`, `DTrue 28..30`, `DOr 31..34` (shared), `ID_DPOS_SUCC 35`, and `36..52` vs `elab` `DBool 1..4`, `DNat 10..13`, `dadd 14`, `bnot/band 15..16`, `DEq 20..22`, `DFalse 23..24`, `DTrue 25..27`, `DAnd 28..30`, `DOr 31..34`, `dnot 35`, user `>= 40`.<br>• **Semantic Nat translation:** Unary `DNat` (`daoli-elab`) vs binary `DPos`/`DNat` (`daoli-smt`) requires **kernel-checked semantic translation** (conversion lemmas checked by `daoli-kernel`), not mere `ConstId` renumbering.<br>• Blocks `E-MODULE-CYCLE`, `E-CACHE-CORRUPT`, `E-READ-IMPORT`, `E-FW2-TAINT-DROP`, `WALL_INSTANCE_DEPTH`, `WALL_INSTANCE_AMBIGUOUS`, `WALL_UNDECIDABLE_DELEGATE` |
| **`M5.4`**<br>Stage 2 Self-Hosting Parity | • `daoli-wasm/wen-compiler/{main,taint_anf,runtime,wasm_emit,lexer}.wen` | • Polymorphic `Eq.rec`, real Scratch→Result DAG `promote` (`rtPromote`), lexical `lex(src)` prelude token scanning<br>• Preserves 9-section (`[1,3,4,5,6,7,9,10,11]`) / 5-export ABI & `K-ATK-15` anchors; bit-exact `wen-stage2.wasm == wen-stage3.wasm`, `K-ATK-1..15` passing |
| **`M5.5`**<br>Developer Tooling & Blind Eval | • `daoli/lsp.py` (`daoli lsp` JSON-RPC 2.0) + `tools/vscode-daoli/` (strictly local)<br>• Offline `见道` IDE v2 (`daoli-wasm/web/`, strict CSP `default-src 'self'`, `worker.mjs::projectUnifiedSurface` synced to `v3.1.0`)<br>• [`HUMAN-BLIND-PACKET.md`](../../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) $\to$ `tests.json` + `tests.zh.json` $\to$ [`TESTS.md`](../../../TESTS.md) | • Hover displays 5-tuple coords, FW2 stratum, `K_1..K_6c` tree, `归图` card, and `文 ⇄ 中文骨架 ⇄ EN ASCII` preview<br>• Honest human evaluation recording (`awaiting_human_run` if uncompleted; zero fabricated scores) |

### 5.3 Thirteen Mandatory Rejection Codes (`卷三 · 拒收码`)

*(Identifier mapping convention: `.wen` constructor names use underscores `E_*`, while Rust/Python/CLI JSON error codes use hyphenated `E-*`, e.g. `E_FW2_DUAL_BARE` $\leftrightarrow$ `E-FW2-DUAL-BARE`, `E_CERT_ROOT_MISMATCH` $\leftrightarrow$ `E-CERT-ROOT-MISMATCH`, `E_GUITU_MISSING` $\leftrightarrow$ `E-GUITU-MISSING` / `E-GUITU-UNANCHORED`, and `E_FIBER_COLLISION` $\leftrightarrow$ `E-CONSTR-AMBIG` / `E-FIBER-AMBIG`.)*

1. `E_FW1_CERT` — Attempting to certify eternal premise satisfaction from finite passing logs (`Wall 1`, `K_6a`).
2. `E_FW2_SMUGGLE` — `S1` theorem referencing `S3` `愿`, or `S3` card carrying non-empty `lean_anchors` (`Wall 2`, `K_6b`).
3. `E_FW2_DUAL_BARE` — Un-desugared `Dharma` (`U`-tainted residue) or dual-face glyph smuggling unconditioned `S3` polarity into `S1`/`S2` (under the zero-lexical-ban multi-fiber principle, context-closed `当/常/欲/敢/应/宜/勿/莫` resolve by fiber, genuinely bare ambiguous uses emit `缺 / MetaFork / OPEN_LOCUS`, and unbound bare `当` in `daoli-elab` emits `E-ELAB-UNKNOWN-IDENT`).
4. `E_FW2_UNKNOWN_DECL` — Unrecognized declaration head or pre-declaration statement (blocks Firewall 2 bypass via unknown declaration heads).
5. `E_READ_IMPORT` — `U`/`公`/`界读` card carrying non-empty `lean_anchors`, or `S1`/`S2`/`S3` importing or referencing `[U]` `读` (`forbidReadingU`).
6. `E_IDIOM_SPLIT` — Forcing a compositional split on an `idiom_drift`-registered atom (e.g., `东▷西`).
7. `E_GUITU_MISSING` — Referencing a foreign precision symbol without a registered valid `归图` card (`E-GUITU-UNANCHORED` if missing `coords` or `return_path`; built-in exemptions `Type`, `Nat`, `Prop`, `Sort`, `Bool`, `True`, `False`, `G0`–`G5`, `G域`, `S1`–`S3`, `U`, `L0`–`L2`, `PathA_Expansion`, `PathB_DomainStub`, `E_*` match `BUILTIN_WEN_ROMAN_TOKENS` 1-for-1 alongside `Init_0ax`, `Mathlib`, `Empirical`, `S3_EmptyDyn`, `MinGen11`, `K_1`..`K_5`, `K_6a`..`K_6c`, and bound variables match `[a-z][A-Za-z0-9_]*`).
8. `E_GUITU_ANCHOR_MISSING` — A `归图` card's non-empty anchor is not a full `Namespace.Decl` identifier or is missing from live Lean 4 declarations.
9. `E_FIBER_COLLISION` — Violating `CP1` `FiberContextDisjoint` or conflicting `@f₁`/`@f₂` pins (`E-CONSTR-AMBIG` / `E-FIBER-AMBIG` for unmarked triggers).
10. `E_TIER_LEAK` — `Tier B` process definition referencing a `Tier C` domain root (`upward_leakage_audit > 0`).
11. `E_WALL3_UNDEC` — Crossing Wall 3 decidability (`WALL_UNDECIDABLE_DELEGATE`; requires static FW1/FW2 pass before `host_lean_only` delegation).
12. `E_WALL4_STRATA` — Same-level or upward quotation (`引层 ≥ 外层`, `K_6c`) or unstratified `不自谓者`.
13. `E_CERT_ROOT_MISMATCH` — `proof_dcert` root or taint/constructor signature disagrees with independent `daoli-goal` (`G-ATK-1..4`).
