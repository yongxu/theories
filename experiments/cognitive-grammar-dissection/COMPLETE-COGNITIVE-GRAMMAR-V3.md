# Complete Cognitive-Generative Grammar `CGG v3.0`: Unified Substrate, Live Cognition, Pragmatics & Full-Set Falsification

> **Scope & Epistemic Integrity (`AGENTS.md` Rules 1, 4, 5, 7):** This document synthesizes all machine-checked deliverables of Row **`CGG2`**, built cleanly alongside landed sibling tracks **`CGG1`** and **`CGG3`** on local `main`. It fulfills the complete target state of Cognitive Grammar as a co-equal track alongside computational complexity (`CB`), quantum foundations (`CFP`), AI alignment, and `生生` ethics—never claiming an unsealed finality (`«通而不封»`).

---

## 1. Integrated Architecture (`CGG v3.0`)

1. **Priority #1 — Inevitable Structure Beneath the Layers (`CognitiveSubstrate`):**
   - One minimal 8-field `0`-axiom substrate `ValueBase V` ([`ValueBase.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Substrate.lean)) instantiating all 6 canonical fibers (`boolAndBase`, `natAddBase`, `natEqBase`, `natMaxBase`, `mat2Base`, `prodBase`/`prodNatBase`).
   - Four proved `0`-axiom Phase Splits ([`PhaseSplits.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/PhaseSplits.lean)): `Idempotent` vs. `RightCancellative` (`idempotent_and_cancellative_collapses_preorder`), `Interchange` vs. non-commutativity (`mat2Base_not_interchange`), crossed contexts vs. 1D `TotalOrder`, and the universal epistemic/firewall nucleus.
   - Universal combinators written once ([`UniversalCombinators.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/UniversalCombinators.lean)): `VDPI`, `VClosed`/`VGfp`, `VStorage`, and `VSim`, with 4 proved unification biconditionals replacing the ad-hoc `𝒜₀..𝒜₄` catalog.
2. **Objective #2 — Live Cognition (`Γ ──e──▶ Γ'`):**
   - [`LiveCognition.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/SubstrateLiveCognition.lean) (`0` axioms): surprise fiber splitting (`surprise_witnesses_blindness`, `refine_splits_blind_fiber`), revocable ontology pullback (`revocable_expansion_preserves_pullback`), cost-bounded sweet-spot dominance (`sweet_spot_dominates_extremes`), and frozen-drain vs. live-revision `VGfp` separation.
   - Pre-registered CRN Stress Lab ([`live_cognition_lab.py`](live_cognition_lab.py), `N = 60` seeds/arm, 4 arms × 5 regimes): `LiveRevocableCGG` achieves **`1.0` (`60/60`)** under `R2_RegimeShiftSurprise` while `FrozenCoarse` & `GoodhartSelfRefit` score **`0.0`**, respects honest physical/aliasing walls in `R3`/`R4` (`0.0`), and emits `"NEVER_CERTIFIED_BY_FINITE_LOGS"` in `R5` (**`9/9` unit tests `OK`**).
3. **Objective #3 — True Pragmatic & Natural Language Layer:**
   - [`Pragmatics.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Pragmatics.lean) (`0` axioms): shared-BG underspecification compression (`underspec_co_resolves_under_shared_bg`), context-drift split (`context_mismatch_breaks_underspec`), grim-trigger peace closure vs. `止戈` reopening, private challenge facade separation, `VDPI`-stable graded `MetricConcept`s, and dual firewalls.
   - Executable dialogue engine ([`pragmatics_engine.py`](pragmatics_engine.py)): **`6/6` scenarios `PASS`**, **`10/10` unit tests `OK`**.
4. **Objective #4 — End-to-End 125-Theorem Full-Set Falsification (Rings 1–3):**
   - Verified across **`41`** distinct `.lean` files on `main` ([`full_set_125_dissection.json`](full_set_125_dissection.json), [`verify_full_set_125.py`](verify_full_set_125.py), [`FULL-SET-125-FALSIFICATION-REPORT.zh.md`](FULL-SET-125-FALSIFICATION-REPORT.zh.md)): **`125/125` `PASS`**.
   - Absorption: **`39` Core + `31` `U1..U8` = `70/125` (`56.0%`) directly absorbed** (`Ring 1: 23/35 = 65.7%`, `Ring 2: 26/65 = 40.0%`, `Ring 3: 21/25 = 84.0%`, `10/10` across `CGG1`/`CGG2`/`CGG3`), **`26/125` (`20.8%`) cleanly routed via Mathlib Host Bridges**, and **`29/125` (`23.2%`) documented as honest residual walls** (`W2` continuum `29`, `W7` witnesses `22`, `W3` quantum non-commutative `21`, `W1` telescopes `18`, `W_OTHER` `8` covering `DiscreteField` inverses / multiplicative cross-ratios / universal `Primrec₂` interpreters / `List` combinatorics).

---

## 2. Combined `CGG1 × CGG2 × CGG3` Verified Footprint on `main`

- **`CGG1` (`CognitiveGrammar` + `daoli-cgg` WASM):** `158` `0`-axiom Lean theorems (`676` decls), `289,389`-byte `0`-import WASM, `54` golden cases (`G01–G54`).
- **`CGG2` (`CognitiveSubstrate` + Spec/Dissection/Labs/Pragmatics):** `118` `0`-axiom Lean theorems (`420` decls, `42/42` flagships, `3/3` tampers), `74/74` glue, `61/61` spine theorems, `125/125` Ring 1–3 theorems, `5`-regime live-cognition CRN lab (`9/9` tests), `6`-scenario pragmatics engine (`10/10` tests).
- **`CGG3` (`CognitiveGrammarAlignment`):** `55` `0`-axiom Lean theorems (`113` decls), `18`-case 4-tuple provenance auditor (`13/13` tests), `1,600`-episode CRN lab (`11/11` tests).
- **Combined `0`-axiom Lean 4 corpus across the 3 strictly disjoint tracks:** `158 + 118 + 55 = 331` theorems.
