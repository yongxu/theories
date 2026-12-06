# Living Language Dynamics: Open Analogy (`如`), Diachronic Drift & Arbiter-Free Co-Lexicalization (`Pillar II` · `Row LD1`)

[Home](../../../README.md) · [中文](LIVING-LANGUAGE-DYNAMICS.zh.md) · [Endogenous Modeling & Language `WM1–WM2`](ENDOGENOUS-MODELING-AND-LANGUAGE.md) · [Canonical Map `CANONICAL-MAP`](CANONICAL-MAP.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Daoli Wen Full Map `DAOLI-WEN`](../daoli/DAOLI-WEN-FULL-MAP.md) · [`THEWAY`](../../../THEWAY.md)

*7 December 2026 (Row `LD1`, anchored to [Ren's 7 December living-language directive](../../../sources/15-codex-theory-conversations/2026-12-07-ld1-living-language-dynamics-and-ru.md) and [`2026-12-05` verbatim `unmapped_yet = "如"` source](../../../sources/15-codex-theory-conversations/2026-12-05-no-dead-characters-still-unknown.md)). Every claim marks its epistemic seat (`理 ⊢`, `用 ▷`, `验 ⊭`, `独 ⊭`, or `unmapped_yet`).*

> **Why `如` Stays Open Instead of Being Closed into `K_4`:**
> Leaving `如` as `unmapped_yet` in `daoli-glyph-dag.json` is a structural necessity rather than an omission. `如` is an *unclosed lax analogy morphism* (`LaxAnalogy`). Forcing exploratory analogies into exact `K_4` congruence creates hidden `FiberSplit` collisions and destroys concept generation.

---

## 1. Main Package & Branches: `LivingLanguageDynamics` (`0`-Axiom `Init` · `43` Theorems)

Root barrel: [`LivingLanguageDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics.lean) (`4` modules / `43` theorems / `47` defs / `15` types / `105` authored declarations / `450` kernel constants, strictly `allowed_axioms: []`, `import Init` + `Becoming.Kernel.*`).

| Branch | Core Construction & Theorems (`理 ⊢`) | Obstructions, Walls & Boundaries (`验 ⊭` / `独 ⊭`) | Lean Module |
|---|---|---|---|
| **Main Package `OpenAnalogyRu`: Four Faces of `如`** | 1. **`如同` (`LaxAnalogy`)**: partitions domain states into disjoint `verified`, `openFrontier`, and `diverged` regions, lifting `verified` transitions to `VSimulation` and `Modal.Gfp` viability (`verified_analogy_transfers_gfp`).<br>2. **`例如` (`WitnessAnchor`)**: anchors laws at explicit world witnesses; counterexample refinement moves failures to `diverged` with bounded rank stabilization (`analogy_refinement_stabilizes_within_rank`).<br>3. **`如果 / 假如` (`CounterfactualBranch`)**: evaluates `(actual ∧ assume) → branchLaw` without mutating actual truth (`counterfactual_preserves_actual_isolation`).<br>4. **`如何` (`RuPath`)**: constructive finite transition path; static identity labels fail to decide reachability (`entity_naming_does_not_decide_pathQuery`). | 1. **Forced `K_4` Closure Wall**: merging `verified` with failing `openFrontier` states (`ForcedK4Agree`) refutes every closed certificate (`forced_k4_closure_breaks_transfer`, `analogy_forced_k4_refutes_sound_cert`).<br>2. **Single-Layer Closure Obstruction**: `analogy_closure_diagonal_obstruction` (via `Diagonal.gap_unsaid`).<br>3. **`验 ⊭`**: `finite_liru_never_certifies_total_analogy`.<br>4. **`独 ⊭`**: `ru_analogy_dynamics_not_entails_normative`. | [`OpenAnalogyRu.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/OpenAnalogyRu.lean) |
| **Branch 1 `DiachronicDrift`: `idiom_drift` & Reversible Unfreezing** | 1. **Time-Varying Lexicon**: proves `SlotDisjointAt t ↔ LosslessAt t` via `exactSummary_iff_fibers` (`slotDisjointAt_iff_losslessAt`).<br>2. **Compression Advantage**: chunking (`stepLen ≥ 2 → 1`) strictly lowers `ifaceDraw` (`chunking_strictly_lowers_ifaceDraw`, `compositional_over_reserve_vs_chunked_viable`).<br>3. **Premise-Invalidation Unfreeze Gate (`ReversibleChunk`)**: keeps low `1`-draw before `tShift`, unfreezes on premise shift, and maintains `floor = 2 ≤ reserve` forever (`reversible_chunk_survives_shift`). | 1. **Semi-Transparent Merge Phase Transition** (`左右`-style shared bare token): holds silently at `t = 0` (`t0_slotDisjoint_holds`), collapses under `t = 1` context merge (`t1_drift_refutes_closed_cert`).<br>2. **Irreversible `SEVERED` (`T2`) Drain**: `irreversible_chunk_drains_after_shift` drains reserve to `0`.<br>3. **Unfreeze Overhead Wall**: checking overhead `checkDraw = 4` exceeding headroom breaches reserve floor (`unfreeze_overhead_wall`). | [`DiachronicDrift.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/DiachronicDrift.lean) |
| **Branch 2 `CoLexicalization`: Arbiter-Free Two-Layer Evolution** | 1. **Contravariant `AnchorStep`**: preserves prior `ExactSummary` distinctions across epoch chains (`anchorStep_preserves_exactSummary`).<br>2. **Three-Way Regime Separation**: symmetric conflict witnesses trigger `forceSplitBy` with zero central arbiter (`counterexample_split_is_arbiter_free`), resolve collision while keeping `AnchorStep` (`forced_splitBy_eliminates_collision_and_preserves_anchor`), and preserve eternal viability (`anchored_overlay_splitBy_viable`). | 1. **Frozen Blindness (`Wall 1`)**: `frozen_lexicon_suffocates_under_shift`.<br>2. **Unanchored Drift (`Wall 2`)**: `unanchored_drift_breaks_alignment_and_drains`.<br>3. **Competing-Clocks Deadline Wall**: delayed propagation (`reserve ≤ delay`) hits `0` before `splitBy` (`delayed_counterexample_breaches_horizon`).<br>4. **`验 ⊭` & `独 ⊭`**: `colex_finite_agreement_never_certifies_alignment`, `colex_dynamics_not_entails_normative_unity`. | [`CoLexicalization.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/CoLexicalization.lean) |

---

## 2. Clean Sibling Disjointness (Zero Overlap)

- **`WM1` / `WM2` ([`ENDOGENOUS-MODELING-AND-LANGUAGE.md`](ENDOGENOUS-MODELING-AND-LANGUAGE.md)):** Covers neural superposition-to-symbol condensation, dual-timescale plasticity, and cross-substrate heterogeneous co-language (`WorldModelLanguage.CoLanguage`).
- **`WM3` (`LanguageEmergenceGrounding`):** Covers `EX8_H2` `daoli-wasm` grounding, compositional bottleneck, and multi-generation corpus renewal.
- **`ISW1` (`RoleSymmetricLanguage`) & `NCD2` (`NeuroBoundaryBridges`):** Cover role-symmetric word–deed walls and biological neural boundaries `NS-08 / NS-09 / NS-10`.
- **`PRC11` (`daoli/semantic_compiler/interactive.py`):** Covers Python compiler runtime `OverlayLexicon`; Row `LD1` supplies the unclaimed Lean 4 formal foundations for open `如`, diachronic chunking drift, and arbiter-free `AnchorStep + splitBy`.

---

## 3. Honest Rule 2 Limitations

1. **No historical corpus claim:** Theorems characterize discrete abstract transition systems and do not prove empirical fit on historical Chinese corpora or live dialogue logs.
2. **`"unmapped_yet": "如"` preserved intact in `daoli-glyph-dag.json`:** `LD1` formalizes *why* `如` cannot be folded into closed `K_4` equivalence, leaving DAG edge closure strictly untouched.
3. **Strict `验 ⊭` and `独 ⊭` separation:** Passing all `11` tamper controls or `T` finite agreement steps never certifies infinite-horizon non-aliasing or entails normative values in [`THEWAY.md`](../../../THEWAY.md).
