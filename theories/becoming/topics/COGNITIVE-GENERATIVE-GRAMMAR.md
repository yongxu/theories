# Unified Cognitive-Generative Grammar (`CGG v3.0`)

[中文版](COGNITIVE-GENERATIVE-GRAMMAR.zh.md) · [Formal Kernel](../KERNEL.md) · [`CGG2` v3.0 Synthesis](../../../experiments/cognitive-grammar-dissection/COMPLETE-COGNITIVE-GRAMMAR-V3.md) · [Cross-Session Handoff](../../../experiments/cognitive-grammar-dissection/CROSS-SESSION-HANDOFF.md) · [`CGG3` Alignment Suite](../../../experiments/cognitive-grammar-alignment/README.md) · [`daoli-cgg` Integration Contract](../../../daoli-wasm/cgg/INTEGRATION-CONTRACT.md) · [Source Directive](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md)

**North Star.** Traditional parts of speech (*noun, verb, adjective, preposition*) classify surface grammatical roles in a sentence, not the underlying cognitive operations that organize reality. Grounded in [Ren's 4 December 2026 formulation](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md) and integrated with the one interconnected causal unfolding of [01-ROOT.md](../chapters/01-ROOT.md), **`CGG v3.0`** (converged file-disjointly across `CGG1 × CGG2 × CGG3`) unifies substrate algebra, live ontology revision, shared-context pragmatics, and dual-firewall compilation:

1. **Structure and Dynamics are not two separate ontological kinds.** A mountain, a flow, a river (macro-pattern sustained by constantly changing water), and life are appearances of one causal web across scales and invariants (`续` / `核`).
2. **"Turning dynamics into structure" splits into two mathematically distinct operations** with opposite information profiles:
   - **Abstraction I — Coarse-Graining / Quotient Nominalization (`凝化 / Quot`, `类 / Class`, `续 / Cont`):** Folds micro-states by equivalence or projection $\pi : X \to S$. Always carries `LossTag = coarsened` and emits a mandatory `BlindnessObligation` (proved in `coarsening_blindness` and `surprise_witnesses_blindness`).
   - **Abstraction II — Higher-Order Reification (`物化 / Reify`, `展开 / Unfold`, `递升 / MetaLift`):** Lifts a relation or transformation $f : \alpha \to \beta$ into a higher-order object $\mathrm{DynObj}\;\alpha\;\beta$ without losing information (`LossTag = exact`, `reify_unfold_id : unfoldDyn (reifyDyn f) = f`), enabling arbitrary recursive cognitive towers (`OrderTower n α`), bounded at self-completeness by Lawvere's diagonal wall (`self_reification_diagonal_wall`).
3. **One interconnected causal flow across live cognition and pragmatics:** One minimal 8-field `ValueBase V` generator unfolds via 4 necessary phase splits into 9 algebraic fibers; Live Cognition (`Γ ──e──▶ Γ'`, `Op 6`) performs surprise-driven revocable `破界` refinement; Shared-Context Pragmatics (`Γ_shared ──act──▶ Γ'_shared`, `Op 7`) handles underspecification compression, `止戈` repair, `私探` challenge, and `VDPI`-stable `MetricConcept` boundaries; and Dual Firewalls enforce Rule 2 empirical humility (`Firewall 1`) and ParamIndep evaluative isolation (`Firewall 2`).

---

## 1. Unified 4-Layer Architecture (`CGG v3.0`)

1. **Eight Orthogonal Combinator Families + `U1..U8` + `CGG3` Provenance Guards:** Preserves the 8 orthogonal families in [`Syntax.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Syntax.lean) and [`ir.rs`](../../../daoli-wasm/cgg/daoli-cgg/src/ir.rs), extended with `U1..U8` (`ClockGate` `几`, `InfOften` `屡`, `CatalyticStride` `步步[k]`, `FreshRead` `序读`, `StaleRead` `陈读`, `WitnessTag` `见证[T]`, `TelescopePack` `显束`, `MetaBundle` `合包`) and `LiveHandle` (`活柄`) / `FrozenSymbol` (`冻符`) guards (`E-CGG-SILENT-NOMINALIZATION`, `E-CGG-VALENCE-HIJACK`).
2. **Nine Parametric Algebraic Fibers (`FiberKind`, matching `ValueBase V`, `CB`/`CFP`, and `W_OTHER`):**
   `bool_and`, `nat_add`, `nat_max`, `mat2_noncomm`, `prod_multi`, `cost_cb`, `metric_cfp`, `field_wother` (`域纤维`), and `comp_wother` (`算纤维`), inferring exact `(idempotent, cancellative, commutative, total)` phase flags, 5-stage `ProjectionStage`, and the 6-obligation `OBL_*` anti-washout ledger.
3. **5-Stage Cognitive Abstraction Tower & Classical Chinese `AB/BA` Asymmetry:**
   `生 → 生长 → 生长规律 → 规律的演化 → 演化规律` checks at strictly ascending orders `[0, 1, 2, 3, 4]`; asymmetric `AB/BA` compounds (`蜜蜂`/`蜂蜜`, `牛奶`/`奶牛`) enforce Construction Uniqueness (`|parses| = 1`).
4. **Live Cognition (`Op 6`) & Shared-Context Pragmatics (`Op 7`):**
   - `Op 6` ([`live_ctx.rs`](../../../daoli-wasm/cgg/daoli-cgg/src/live_ctx.rs)): Splits merged blind pairs upon surprise witnesses, emits deterministic `cgg-rb-v1:` rollback tokens, and excludes erasing `OBL_FIREWALL1_NO_ETERNAL` or `OBL_FIREWALL2_NO_ENTAILS`.
   - `Op 7` ([`pragmatics.rs`](../../../daoli-wasm/cgg/daoli-cgg/src/pragmatics.rs)): Uses `#![no_std]` zero-float exact rationals (`Rat`) for `SharedContext` transitions over all 7 `SpeechAct`s (`Assert`, `Ask`, `Commit`, `Warn`, `RepairZhige`, `Challenge`, `OfferS5`), context-drift gating, grim-trigger vs `止戈` reopening, `私探` facade separation, `MetricConcept` `VDPI` transport verification, and hard Dual Firewall isolation.

---

## 2. Machine-Checked Verification Receipts (Triad Landed on `main`)

### 2.1 Lean 4 Formalization (`0` Axioms, `Init`-Only: `425` Theorems Combined)

1. **`CGG1` — [`CognitiveGrammar`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean)** (receipt: [`cognitive-grammar-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)):
   - 7 modules (`Syntax`, `Semantics`, `Metatheory`, `UCICLowering`, `ParametricFiber`, `LiveCognition`, root), **`252` theorems** (`51` flagship, `985` declarations) — **`0` axioms (`[]`)**.
2. **`CGG2` — [`CognitiveSubstrate`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Substrate.lean)** (synthesis: [`COMPLETE-COGNITIVE-GRAMMAR-V3.md`](../../../experiments/cognitive-grammar-dissection/COMPLETE-COGNITIVE-GRAMMAR-V3.md)):
   - 5 modules (`ValueBase`, `PhaseSplits`, `UniversalCombinators`, `LiveCognition`, `Pragmatics`), **`118` theorems** (`42` flagship, `420` declarations) — **`0` axioms (`[]`)**, paired with [`live_cognition_lab.py`](../../../experiments/cognitive-grammar-dissection/live_cognition_lab.py) (`9/9 OK`), [`pragmatics_engine.py`](../../../experiments/cognitive-grammar-dissection/pragmatics_engine.py) (`6/6 PASS`, `10/10 OK`), and the **`125/125` Ring 1–3 falsification** (`70` absorbed, `26` Mathlib bridge, `29` honest residual walls).
3. **`CGG3` — [`CognitiveGrammarAlignment`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Core.lean)** (overview: [`experiments/cognitive-grammar-alignment/README.md`](../../../experiments/cognitive-grammar-alignment/README.md)):
   - 4-tuple provenance conservation & `SilentNominalization`/`ValenceHijack` obstructions, **`55` theorems** (`113` declarations) — **`0` axioms (`[]`)**, paired with a 7-regime CRN stress lab.

> **Combined `Init`-only `0`-axiom Lean 4 base on `main`:** `252 + 118 + 55 = 425` theorems. *(In parallel, sibling `CGG2` is actively advancing Lean mathematical kernel unification, `W_OTHER` semiring/computation fibers, and an automated Mathlib Host Bridge.)*

### 2.2 Pure-Rust, Pure-`wasm32` (`daoli-kernel` Verified), and Python Differential Oracle

- **Rust + `daoli-kernel` ([`daoli-wasm/cgg/`](../../../daoli-wasm/cgg/daoli-cgg/src/lib.rs)):**
  - `cargo test` ([`cgg_suite.rs`](../../../daoli-wasm/cgg/daoli-cgg/tests/cgg_suite.rs)): **`10/10` passed** (`0` warnings).
  - Pure `wasm32-unknown-unknown` release binary (`daoli_cgg_wasm.wasm`): **`394,753` bytes**, **`0` host/WASI imports**, exports `memory`, `daoli_alloc`, `daoli_reset`, `daoli_invoke` (**Ops `1..8`**).
  - Node 23 headless test ([`test_cgg_wasm.mjs`](../../../daoli-wasm/cgg/test_cgg_wasm.mjs)): **all Ops `1..8` passed**, including in-WASM `daoli_kernel::verify_dcert_against_goal_bundle` (`"DCERT\x01"`), `daoli_kernel::export_env_to_lean4`, `Op 6` live revision, `Op 7` `6/6` pragmatics + firewall rejections, and `Op 8` compiler manifest.
- **Python Reference & Differential Corpus (`experiments/guarded-alignment-runtime/`):**
  - [`unified_compiler.py`](../../../daoli/unified_compiler.py) (replacing retired `cgg_reference.py` via `daoli_cgg_wasm`, archived at `refs/salvage/prc10-retired-parsers-20261206`), [`cgg_golden_v1.json`](../../../daoli/cgg_golden_v1.json) (**`92` cases `G01–G92`**), [`test_cgg.py`](../../../experiments/guarded-alignment-runtime/tests/test_cgg.py): **`3/3` `-B -O` unittest suites passed (`0.290s`)**, verifying 100% parity across Python, pure `wasm32`, and the Lean 4 `0`-axiom receipt.

---

## 3. Downstream Compiler Integration Contract ([`INTEGRATION-CONTRACT.md`](../../../daoli-wasm/cgg/INTEGRATION-CONTRACT.md))

Once peer compiler branches (`daoli-compiler-walls`, `tw/m1-prc12`) and `CGG2`'s Option B land on `main`:
1. Add `"cgg/daoli-cgg"` and `"cgg/daoli-cgg-wasm"` to `daoli-wasm/Cargo.toml` and query **`Op 8`** for the 9 fibers, 7 speech acts, firewall codes, and `daoli_elab_hooks`;
2. Migrate `PRC2` ([`zh_grammar.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/zh_grammar.py)) static `RoleKind` tags via `Op 4` `migration_summary` while keeping `AB/BA` Construction Uniqueness;
3. Wire `daoli-elab` and `wen-compiler` to `Op 3` (`.dcert`), `Op 6` (live `破界`/rollback), and `Op 7` (shared-context `止戈`/`私探`/`VDPI`/`OfferS5` isolation);
4. Align `field_wother` / `comp_wother` runtime fibers with `CGG2`'s upcoming Lean `SemiringFieldFiber` / `ComputationFiber` proofs and Mathlib Host Bridge without enlarging the `0`-axiom micro-kernel.
