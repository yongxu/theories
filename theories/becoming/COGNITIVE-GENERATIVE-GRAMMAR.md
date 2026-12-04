# Complete Cognitive-Generative Grammar (`CGG v1.0`)

[中文版](COGNITIVE-GENERATIVE-GRAMMAR.zh.md) · [Formal Kernel](KERNEL.md) · [L2 Lossless Spec](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [Native Glyph Kernel](DAOLI-NATIVE-KERNEL.zh.md) · [Source Directive](../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md)

**North Star.** Traditional parts of speech (*noun, verb, adjective, preposition*) classify surface grammatical roles in a sentence, not the underlying cognitive operations that organize reality. Grounded in [Ren's 4 December 2026 formulation](../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md) and integrated with the one interconnected causal unfolding of [01-ROOT.md](chapters/01-ROOT.md), **`CGG v1.0`** replaces static parts of speech with a **stratified Structure / Dynamics / Recursive-Abstraction calculus**:

1. **Structure and Dynamics are not two separate ontological kinds.** A mountain, a flow, a river (macro-pattern sustained by constantly changing water), and life are appearances of one causal web across scales and invariants (`续` / `核`).
2. **"Turning dynamics into structure" splits into two mathematically distinct operations** with opposite information profiles:
   - **Abstraction I — Coarse-Graining / Quotient Nominalization (`凝化 / Quot`, `类 / Class`, `续 / Cont`):** Folds micro-states by equivalence or projection $\pi : X \to S$. Always carries `LossTag = coarsened` and emits a mandatory `BlindnessObligation` (proving `coarsening_blindness`: no predicate factoring through $\pi$ can separate merged fibers).
   - **Abstraction II — Higher-Order Reification (`物化 / Reify`, `展开 / Unfold`, `递升 / MetaLift`):** Lifts a relation or transformation $f : \alpha \to \beta$ into a higher-order object $\mathrm{DynObj}\;\alpha\;\beta$ without losing information (`LossTag = exact`, `reify_unfold_id : unfoldDyn (reifyDyn f) = f`), enabling arbitrary recursive cognitive towers (`OrderTower n α`), bounded at self-completeness by Lawvere's diagonal wall (`self_reification_diagonal_wall`).
3. **Three interconnected layers within one unfolding:** Reality's causal unfolding (`缘 / 及`) $\to$ bounded cognitive subsystems performing coarse-graining and higher-order reification $\to$ public Tri-Surface language (`Zh ⇄ Math ⇄ Ascii`) aligning abstractions across humans and AI, guarded by **Firewall 1** (finite prefix monitors never certify eternal premises) and **Firewall 2** (`S1` dynamics never entail bodyless `S3` normative offers, and `[U]` readings never leak into logical terms).

---

## 1. The Eight Orthogonal Combinator Families (`CGG-IR v1`)

Every CGG expression belongs to one of 8 orthogonal families (`Family` in [`Syntax.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/CognitiveGrammar/Syntax.lean) and [`ir.rs`](../../daoli-wasm/cgg/daoli-cgg/src/ir.rs)):

| # | Family | Core Constructors (`CGGExpr`) | Tri-Surface (`Zh` / `Math` / `Ascii`) | Cognitive Role & Order |
|---:|---|---|---|---|
| 1 | **Substrate & Dynamics** (`substrate_dyn`) | `Var`, `Root(name, taint)` | `元(x)` / `var(x)` / `var(x)`; `生` / `生` / `生` | Ground carriers, bare relations/processes (`order 0`) |
| 2 | **Composition & Coupling** (`compose_coupling`) | `Seq`, `Meet`, `Prod`, `Converse`, `Mutual` | `而` / `;` / `seq`; `且` / `⊓` / `meet`; `与` / `×` / `prod`; `逆` / `˘` / `converse`; `相(R)` / `Mutual(R)` / `mutual(R)` | Sequential, conjunctive, parallel, reversed, and cyclic mutual coupling |
| 3 | **Boundary & Qualification** (`boundary_qual`) | `Guard`, `Restrict`, `Not`, `Implies` | `护(P, B)` / `Guard(P, B)` / `guard`; `限(D, B)` / `Restrict(D, B)` / `restrict`; `非` / `¬` / `not`; `若…则…` / `→` / `imp` | Sub-state qualification, domain restriction, negation, implication |
| 4 | **Projection & Role** (`projection_role`) | `DomProj` (`能`), `CodProj` (`所`), `Bearer` (`者`), `RoleApp` (`施`) | `能(R)` (`能生`) / `Dom(R)` / `dom(R)`; `所(R)` (`所生`) / `Cod(R)` / `cod(R)`; `者(P)` / `Bearer(P)` / `bearer(P)`; `施[r](F, A)` / `Role[r](F, A)` / `app[r](F, A)` | Explicit Classical Chinese combinators projecting agent/patient/bearer poles |
| 5 | **Coarse-Graining & Packaging** (`coarse_package`) | `ClassPack` (`类`), `ContPack` (`续`), `ClosedPack` (`闭`), `QuotPack` (`凝化`) | `类(E)` / `Class(E)` / `class(E)`; `续(R, C)` / `Cont(R, C)` / `cont`; `闭(R, P)` / `Closed(R, P)` / `closed`; `凝化[π](E)` / `Quot[π](E)` / `quot[π](E)` | Abstraction I: equivalence classes, continuation, invariance, quotient packaging (`LossTag=coarsened` on class/cont/quot; emits `BlindnessObligation`) |
| 6 | **Higher-Order Reification** (`higher_reify`) | `Reify` (`物化`), `Unfold` (`展开`), `MetaLift` (`递升`), `SelfCompleteClaim` (rejected) | `物化(E)` / `Reify(E)` / `reify(E)`; `展开(E)` / `Unfold(E)` / `unfold(E)`; `递升(F, B)` / `Lift(F, B)` / `lift(F, B)`; `自全(T)` (error) | Abstraction II: exact order-ascending lifting (`+1`), exact unfolding (`-1`, rejected at order `0`), Lawvere completeness wall (`E-CGG-DIAGONAL-SELF`) |
| 7 | **Iteration, Modality & Fixed Points** (`iter_modal_fixed`) | `Reach` (`及`), `BoxModal` (`必`), `DiaModal` (`可`), `Lfp` (`始`), `Gfp` (`核`), `Redup` (`叠`), `Forall`, `Exists` | `及(R)` / `Reach(R)`; `必(R, P)` / `Box[R](P)`; `可(R, P)` / `Dia[R](P)`; `始` / `Lfp`; `核` / `Gfp`; `叠[mode](E)` (`生生/步步/层层/人人/试试`) / `Redup`; `凡` / `∀`; `有` / `∃` | Transitive closure, modal necessity/possibility, least/greatest fixed points, 5-mode reduplication law |
| 8 | **Immanent Context & Firewalls** (`immanent_firewall`) | `AtCtx` (`位`), `Monitor` (`验`), `OfferNode` (`愿`), `EternalCertClaim` (rejected) | `位[ctx](E)` / `At[ctx](E)`; `验[M, T](E)` / `Monitor[M, T](E)`; `愿[id, label]` / `Offer[id, label]`; `永证[M, T]` (error) | Immanent causal viewpoint, Firewall 1 finite-horizon monitors (`S2`, `FiniteWindow`), Firewall 2 bodyless Stratum-3 offers (`S3`) |

### Stratified Order & Classical Chinese Morphology

- **5-Stage Cognitive Abstraction Tower (`生 → 生长 → 生长规律 → 规律的演化 → 演化规律`):** Modeled in Lean (`ShengTowerWitness` over `OrderTower : Nat → Type u → Type u`) and verified in Rust/WASM (`Op 5`) & Python at exact ascending orders `[0, 1, 2, 3, 4]`.
- **Classical Chinese Combinator Morphology:** Single-character roots (`生`, `化`) combine deterministically without pre-assigned noun/verb tags:
  - `能生` $\equiv \mathrm{Dom}(\text{生})$ (agentive enabling pole)
  - `所生` $\equiv \mathrm{Cod}(\text{生})$ (generated patient pole)
  - `相生` $\equiv \mathrm{Mutual}(\text{生})$ (cyclic bidirectional coupling)
  - `生生` $\equiv \mathrm{Redup}[\text{gfp\_renewal}](\text{生})$ (greatest invariant renewal fixed point)
  - `化生` $\equiv \text{化} ; \mathrm{Cod}(\text{生})$ (resultative generation via transformation) vs. `生化` $\equiv \text{生} \times \text{化}$ (parallel coupling)
- **Asymmetric `AB` vs `BA` Compound Resolution (`prc2_bridge.rs`):** Enforces Construction Uniqueness (`|parses| = 1`): `蜜蜂` (head=`蜂`), `蜂蜜` (head=`蜜`), `牛奶` (head=`奶`), `奶牛` (head=`牛`), rejecting `0` parses (`E-CGG-ILL-TYPED`) and `>= 2` parses (`E-CGG-AMBIG`).

---

## 2. Machine-Checked Verification Receipts

### 2.1 Lean 4 Formalization (`0` Axioms, `Init`-Only)

Verified in [`experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/CognitiveGrammar.lean) via `verify_cognitive_grammar.py` (`lake +leanprover/lean4:v4.30.0-rc2 --wfail build CognitiveGrammar` + independent `Lean.collectAxioms` stdin audit):

- **Package receipt:** [`cognitive-grammar-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/cognitive-grammar-verification.json)
- **Totals:** `158` theorems (`676` declarations) across `CognitiveGrammar.{Syntax, Semantics, Metatheory, UCICLowering}` — **`0` axioms (`[]`, no `propext`, no `Classical.choice`, no `Quot.sound`)**.
- **33 Flagship Theorems (all `axioms == []`):**
  - **T1 — Lossless Reification:** `reify_unfold_id`, `unfold_reify_id`, `metaApply_reify`, `orderTower_lift_unfold`, `shengTower_roundtrip`
  - **T2 — Coarse-Graining Blindness:** `coarsening_blindness`, `exact_nominalization_iff_fiber_constant`, `coarsening_loss_monotone_left`, `coarsening_loss_monotone_right`
  - **T3 — Dynamics-as-Structure ("River Theorem"):** `closed_along_reach`, `gfp_greatest_invariant`, `gfp_fixed`, `river_persists_while_parts_always_change`, `river_cont_gfp`
  - **T4 — Lawvere Diagonal Wall:** `self_reification_diagonal_wall`, `prop_self_reification_incomplete`
  - **T5 — Dual Firewalls & Taint Lattice:** `taint_le_refl`, `taint_le_trans`, `taint_join_le_left`, `taint_join_le_right`, `cleanS1_comb_seq`, `firewall2_param_indep_not_entails`, `firewall1_finite_prefix_cannot_certify_eternal`
  - **T6 — Classical Chinese Combinator Algebra:** `dom_converse_iff_cod`, `cod_converse_iff_dom`, `mutual_symm`, `mutual_iff_meet_converse`, `gfp_renewal_fixed`
  - **T7 — Faithful `PRC2` Embedding:** `prc2_embed_preserves_cleanS1`, `prc2_embed_preserves_loss`, `prc2_embed_family_exact`
  - **T8 — Taint-Preserving `μCIC` Lowering:** `lowering_preserves_taint`, `lowering_preserves_cleanS1`

### 2.2 Pure-Rust, Pure-`wasm32` (`daoli-kernel` Verified), and Python Differential Oracle

- **Rust + `daoli-kernel` (`daoli-wasm/cgg/`):**
  - `cargo test` (`daoli-cgg/tests/cgg_suite.rs`): `6/6` tests passed (`0` warnings).
  - Pure `wasm32-unknown-unknown` release build (`daoli_cgg_wasm.wasm`): `289,389` bytes, **`0` host/WASI imports**, exports `memory`, `daoli_alloc`, `daoli_reset`, `daoli_invoke` (Ops 1–5).
  - Node 23 headless test (`test_cgg_wasm.mjs`): all ops 1–5 passed, including in-WASM `daoli_kernel::verify_dcert_against_goal_bundle` (`"DCERT\x01"`) and `daoli_kernel::export_env_to_lean4`.
- **Python Reference & Differential Corpus (`experiments/guarded-alignment-runtime/`):**
  - [`cgg_reference.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/cgg_reference.py), [`cgg_golden_v1.json`](../../experiments/guarded-alignment-runtime/guarded_alignment/cgg_golden_v1.json) (`54` cases `G01–G54`), [`test_cgg.py`](../../experiments/guarded-alignment-runtime/tests/test_cgg.py): `3/3` `-B -O` unittest suites passed (`0.159s`), confirming 100% parity across Python, pure `wasm32`, and the Lean 4 `0`-axiom receipt.

---

## 3. Compiler & Theory Iteration Roadmap (Non-Theorem Engineering Plan)

> *The items below are the planned integration roadmap across peer compiler tracks once active worktrees land; they are not claims about already-modified peer crates.*

1. **Iterating `PRC2` ([`zh_grammar.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/zh_grammar.py)) & `daoli-core/tri_surface`:**
   - Replace the static 9-way `RoleKind` taxonomy (`Entity` vs `Action` vs `State`) with stratified `CGGType` (`Carrier`, `Dyn`, `Quot`, `Reified`, `Tower`) using `prc2_bridge.rs`'s explicit 9-to-8 upgrade map.
   - Replace the 5 ad-hoc phrase construction templates with `CGGExpr` composition (`Guard`, `RoleApp`, `Seq`, `Prod`, `CodProj`), preserving `AB/BA` Construction Uniqueness (`蜜蜂`/`蜂蜜`, `牛奶`/`奶牛`).
2. **Iterating `daoli-elab` (`daoli-wasm/crates/daoli-elab/`):**
   - Add direct elaboration rules lowering `Reify`/`Unfold`/`MetaLift` into `daoli_kernel::Term` universe-stratified definitions and `QuotPack`/`ContPack` into fiber-indexed pairs carrying explicit `BlindnessObligation` witnesses verified by `daoli_kernel::verify_dcert_against_goal_bundle`.
3. **Iterating `wen-compiler` (`daoli-wasm/wen-compiler/`):**
   - Adopt `CGG` cognitive combinators (`能`/`所`/`相`/`物化`/`凝化`/`续`/`核`) as first-class surface forms in self-hosted `文` source files, carrying `LossTag` alongside `anf_eff` so projection loss and taint are jointly tracked across compilation stages.
4. **Iterating `DAOLI-ROSETTA` / `《生生字经》` & Alignment Theory:**
   - **Combinators before lexicon:** Fix the tiny closed set of CGG combinators (`能/所/相/而/且/与/逆/护/限/类/续/闭/凝化/物化/展开/递升/及/必/可/核/位/验/愿`) first, letting content roots remain pure relational/dynamical primitives rather than fixed noun/verb entries.
   - **Alignment & Meta-Attractor diagnostics:** Separate **quotient blindness** (Abstraction I: unavoidable fiber-merging error in reward/proxy metrics, dual to Firewall 1) from **self-referential capture** (Abstraction II: higher-order rule rewriting hitting the Lawvere diagonal wall and `RuleCapture`), ensuring `CGG` tracks both in one unified compiler pipeline.
