# Remaining Local Formal Closures (`08-METHOD.md` Items 2, 8, 9, 10, 11) (`I2891011`)

[Formal Kernel](../KERNEL.md) · [08-METHOD](../chapters/08-METHOD.md#open-items-ranked) · [Tests Ledger](../../../TESTS.md) · **English** · [中文](REMAINING-FORMAL-CLOSURES.zh.md)

*Row `I2891011`, 7 December 2026 (`Seeing the Way` `见道`: `理 ⊢ · 验 ⊭ · 独 ⊭`).*
*Verification status: **Lean `v4.30.0-rc2` `Init`-only `0`-axiom kernel-verified** ([`remaining-formal-closures-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/remaining-formal-closures-verification.json): `6` modules, `176` authored theorems, `502` authored declarations (`176` theorems + `326` defs/types), `777` total environment constants, **`authored_axioms: []`**, **`compiler_helpers_with_axioms: {}`** across every module, zero Mathlib, `14/14` live tamper/wall controls passed under `-B -O -W error`, receipt SHA-256 `8ae5a768d7577be8f3065b0e6aa1ff8b2e60e1aad7510e5e0f54f90b5c06b346`).*

> **Worktree-isolation / deferred-registration note:** To keep zero write conflicts with parallel Wave F2 core work (`U4B` on `Becoming.*`), `FM4` (`records/`, `regions.json`, `tests.json`), and global hotspots (`lakefile.toml`, `periphery-manifest.json`, `lean-architecture.json`, `_process/FOUNDATION-FREEZE-v1.json`, `08-METHOD.md`), this package delivers standalone verified Lean modules, independent checker, tamper suite, signed receipt, and these bilingual topic notes on branch `antigravity/i2891011-remaining-formal-closures-20261207`; three-way global registration and `08-METHOD.md` sync remain deferred to `HC1`/`CC3` after Wave F2 lands.

---

## 1. Scope & Epistemic Architecture

[`08-METHOD.md`](../chapters/08-METHOD.md#open-items-ranked) listed five remaining local formal open items (`#2`, `#8`, `#9`, `#10`, `#11`) whose shared kernel interfaces (`Becoming.Kernel.Modal`, `Becoming.Relevance`, `Becoming.Direction`, `Becoming.RelationalIdentity`, `Becoming.Transmission`, `Becoming.Optimum`, `Becoming.DrawnBeyond`, `Becoming.Lifting`, `Becoming.Ranking`, `Becoming.FinitePrefixFirewall`, `Becoming.EvaluativeIndependence`) are already frozen and verified. Package [`RemainingFormalClosures`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures.lean) closes every clause inside a dedicated `L1`, `Init`-only (`mathlib: false`), strictly `0`-axiom (`[]`) extension package:

1. Every positive characterization is machine-checked as an explicit `iff` or structural theorem with all premises carried in the type (`Proved`).
2. Every boundary is matched by a concrete finite counterexample witness proving why weaker hypotheses fail (`Counterexample Wall`).
3. Every item enforces both foundational non-entailment boundaries: finite prefix observations never certify global continuation/couplings/lifting (`验 ⊭`), and descriptive laws never entail normative orientation or risk criteria (`独 ⊭`).
4. Empirical correspondence to real biological, neural, or multi-agent systems remains outside Lean (`Rule 2`, marked open to prospective empirical tests).

---

## 2. Summary Across the Six Modules (`RemainingFormalClosures`)

| Item / Module | Positively Characterized (`Proved`) | Sharp Counterexample Walls (`Wall`) | Dual Non-Entailment (`验 ⊭` / `独 ⊭`) |
|---|---|---|---|
| **Item 2:** [`Item2GenerativeLiving.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item2GenerativeLiving.lean) (`30` thms, `61` defs/types) | `gen_livingSignificance_iff_restricted_sig`, `paths_one_object_iff_all_living`, `gen_extension_of_widens_with_gen`, `gen_narrowed_not_chosen`, `gen_grounded_widening_selected`, `lexGenMore_iff_widens_of_all_gen` | `SterileBystander.gen_living_breaks_unrestricted_converse`, `SterileBystander.widens_not_gen_extension_wall`, `SterileBystander.other_more_separates_from_widens_wall` | `item2_finite_prefix_cannot_certify_further_gen` (`验 ⊭`), `item2_gen_living_param_indep_wall` (`独 ⊭`) |
| **Item 8:** [`Item8SplitMergeIdentity.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item8SplitMergeIdentity.lean) (`37` thms, `92` defs/types) | `world_org_continuations_coset`, `world_org_fixed_iff_orbit`, `structural_drift_admits_no_reidentify`, `OrgTieBreak.org_relation_fixes_equal_standing`, `unique_forward_trajectory_iff_no_split`, `unique_backward_ancestry_iff_no_merge`, `split_daughters_inherit_closed_invariant`, `merge_target_inherits_closed_invariant` | `OrgTieBreak.org_twins_continue_as_other`, `merge_fiber_split_erases_ancestry`, `SplitWitness.split_witness_holds`, `MergeWitness.merge_witness_holds` | `item8_finite_prefix_cannot_certify_no_split_merge` (`验 ⊭`), `item8_identity_cannot_entail_normative` (`独 ⊭`) |
| **Item 9:** [`Item9DescendantCoupling.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item9DescendantCoupling.lean) (`30` thms, `49` defs/types) | `descendant_depends_on_giver_drawn_of_coupling`, `dependsOnDrawn_of_closed_carrying_pathway`, `inherits_of_closed_carrying`, `world_transmitting_of_closed_carrying`, `descendant_requires_giver_drawn_iff`, `multi_gen_coupling_preserves_dependence` | `DecouplingWalls.metabolic_bypass_decouples_wall`, `DecouplingWalls.exogenous_niche_breaks_dependsOnDrawn_wall`, `DecouplingWalls.uncoupled_transfer_wall`, `DecouplingWalls.forms_anew_from_drawing_without_giver_dependence_wall` | `item9_finite_prefix_cannot_certify_no_bypass` (`验 ⊭`), `item9_coupling_cannot_entail_normative` (`独 ⊭`) |
| **Item 10:** [`Item10MultiStepBeyondOptima.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item10MultiStepBeyondOptima.lean) (`45` thms, `70` defs/types) | `multistep_balance_identity`, `multistep_end_le_noDraw`, `multistep_valued_le_bound`, `constrained_peak_le_ceiling_bound`, `ceilingHold_valid_and_attains`, `outside_mbr_preserves_need_iff`, `open_whole_multistep_balance`, `external_replenishment_shields_beyond_iff` | `multistep_zero_draw_attains_and_beats_one_step`, `v_eq_one_indifferent_wall`, `unreachable_peak_gap_wall`, `non_mbr_long_horizon_strict_dominance`, `suboptimal_overdraw_still_breaks`, `external_cutoff_collapse_wall` | `item10_finite_prefix_cannot_certify_self_sustaining` (`验 ⊭`), `item10_optima_cannot_entail_normative` (`独 ⊭`) |
| **Item 11:** [`Item11ConditionedLifting.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures/Item11ConditionedLifting.lean) (`27` thms, `50` defs/types) | `all_lifts_agree_on_singletons`, `unanimous_implies_hoare_and_smyth`, `cross_standpoint_unanimous_iff_liftExtension`, `unrestricted_widening_lift_iff`, `unrestricted_lifted_reason_all_standpoints`, `unrestricted_lift_coherent_excludes_narrowed` | `mixed_high_three_way_separation`, `MixedRiskUnderUnrestricted.mixed_risk_incomparable_under_unrestricted`, `dead_response_vacuity_wall` | `item11_finite_prefix_cannot_certify_unanimous_lift` (`验 ⊭`), `item11_lifting_choice_cannot_entail_risk_rule` (`独 ⊭`) |
| **Root Barrel:** [`RemainingFormalClosures.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/RemainingFormalClosures.lean) (`7` thms, `4` defs/types) | `remaining_formal_closures_master_synthesis` | Composes all 5 item witnesses under `RemainingFormalClosuresMasterWitness` | `remaining_formal_closures_dual_boundaries` (`验 ⊭` + `独 ⊭`) |

---

## 3. Exact Findings & Counterexample Boundaries per Open Item

### Item 2 — "Further Generation" Component in Living & Other "More" Readings

- **Model & Exact Characterizations (`Proved`):** Defines `GenLiving` by adjoining the generative admissibility predicate `FurtherGen` (`(w, c)` admits a generative form `f`) onto relational `living` (`Becoming.Relevance.Living`) and characterizes restricted significance (`gen_livingSignificance_iff_restricted_sig`), `Web.paths_one_object` compatibility (`paths_one_object_iff_all_living`), grounded generative extension (`gen_extension_of_widens_with_gen`, `gen_narrowed_not_chosen`, `gen_grounded_widening_selected`), and alternative "more" orderings via lexicographic generative count (`lexGenMore_iff_widens_of_all_gen`).
- **Counterexample Walls (`Wall`):** `SterileBystander` proves that (1) unrestricted significance breaks when non-generative conditions have sterile bystanders (`gen_living_breaks_unrestricted_converse`), (2) plain widening without fresh generative admission fails `GenLiving` extension (`widens_not_gen_extension_wall`), and (3) a count-based "more" reading (`GenerativeCountMore`) strictly separates from plain set widening when sterile forms drop out (`other_more_separates_from_widens_wall`).

### Item 8 — Split/Merge Organizational Identity & Orbital Uniqueness

- **Model & Exact Characterizations (`Proved`):**
  - *World & Organizational Relations:* `world_org_continuations_coset` proves organizational continuations form an exact coset `g * h` under world symmetry; `world_org_fixed_iff_orbit` characterizes fixed organizational identity by orbit stabilization; `OrgTieBreak.org_relation_fixes_equal_standing` shows organizational relations break ties where `Becoming.RelationalIdentity` equal-standing leaves branches symmetric.
  - *Forward / Backward Uniqueness:* `unique_forward_trajectory_iff_no_split` proves forward trajectory uniqueness over `0..n` holds iff `NoSplitAt` holds at every reachable `(t, x)` with `t < n`; `unique_backward_ancestry_iff_no_merge` proves backward ancestry uniqueness holds iff `NoMergeAt` holds along the backward cone.
  - *Invariants & Erasure:* `split_daughters_inherit_closed_invariant` and `merge_target_inherits_closed_invariant` show step-closed invariants survive both split and merge.
- **Counterexample Walls (`Wall`):** `structural_drift_admits_no_reidentify` (structural drift breaks re-identification), `OrgTieBreak.org_twins_continue_as_other` (symmetry swap under equal standing), `SplitWitness.split_witness_holds` (forward branching destroys uniqueness), and `MergeWitness.merge_witness_holds` + `merge_fiber_split_erases_ancestry` (merging collapses distinct pre-merge ancestors under post-merge readout via `FiberSplit`).

### Item 9 — Descendant Carrying, Metabolic Coupling & Bypass Boundaries

- **Model & Exact Characterizations (`Proved`):** `descendant_depends_on_giver_drawn_of_coupling` and `descendant_requires_giver_drawn_iff` establish exact necessary-and-sufficient coupling conditions under which a descendant's realized continuation (`Becoming.Transmission`, `Becoming.World`, `Becoming.WhatLasts`) depends on what the giver draws; `dependsOnDrawn_of_closed_carrying_pathway`, `inherits_of_closed_carrying`, `world_transmitting_of_closed_carrying`, and `multi_gen_coupling_preserves_dependence` lift this across closed carrying pathways and multi-generation chains.
- **Counterexample Walls (`Wall`):** `DecouplingWalls` delivers four sharp independence countermodels separating carrying from giver-draw dependence: (1) alternative internal metabolic pathway (`metabolic_bypass_decouples_wall`), (2) exogenous niche replenishment (`exogenous_niche_breaks_dependsOnDrawn_wall`), (3) carrier transfer without metabolic coupling (`uncoupled_transfer_wall`), and (4) `forms_anew` continuation drawing independently of the nominal giver (`forms_anew_from_drawing_without_giver_dependence_wall`).

### Item 10 — Multi-Step Remainder Valuation, Unreachable Peaks, Non-MBR Draws & External Replenishment

- **Model & Exact Characterizations (`Proved`):**
  1. *Multi-step remainder valuation:* `multistep_balance_identity`, `multistep_end_le_noDraw`, and `multistep_valued_le_bound` generalize `Becoming.Optimum`'s one-step-regrowth ceiling using the exact no-draw envelope `noDrawLevel s₀ R (n + 1)`.
  2. *Unreachable peak optimum:* Under feasible ceiling `hi < y*`, `constrained_peak_le_ceiling_bound` and `ceilingHold_valid_and_attains` characterize and attain the boundary ceiling optimum `s₀ + R s₀ + n * R hi`.
  3. *Outside mutual best response:* `outside_mbr_preserves_need_iff` proves stationary joint draw `d` preserves a positive dependent need `m` for all `t` iff `d ≤ r`, independent of equilibrium status.
  4. *External replenishment:* `open_whole_multistep_balance` (`ds n + B n + totalLoss n = ds₀ + B₀ + totalExt n`) yields the exact shielding equivalence `external_replenishment_shields_beyond_iff`.
- **Counterexample Walls (`Wall`):** `multistep_zero_draw_attains_and_beats_one_step` (`v = 3` strictly beats one-step-regrowth `7 < 12`), `v_eq_one_indifferent_wall`, `unreachable_peak_gap_wall` (`8 < 22`), `non_mbr_long_horizon_strict_dominance` (alternating non-MBR restraint strictly outdraws `MutualBest` beyond finite horizon while failing unilateral stability `0 < 1`), `suboptimal_overdraw_still_breaks`, and `external_cutoff_collapse_wall`.

### Item 11 — Conditioned Outcome Lifting Under `Unrestricted` & Mixed-Risk Separation

- **Model & Exact Characterizations (`Proved`):**
  - *Singletons & Unanimity:* `all_lifts_agree_on_singletons` (`Becoming.Lifting`), `unanimous_implies_hoare_and_smyth`, and `cross_standpoint_unanimous_iff_liftExtension` characterize exact cross-standpoint consensus (`UnanimousLift`) alongside optimistic `HoareLift` and worst-case `SmythLift`.
  - *Under `Unrestricted` Condition:* `unrestricted_widening_lift_iff` and `unrestricted_lifted_reason_all_standpoints` prove that genuine `Unrestricted` widening yields a coherent lifted reason across all standpoints, while `unrestricted_lift_coherent_excludes_narrowed` excludes narrowed alternatives.
- **Counterexample Walls (`Wall`):** `mixed_high_three_way_separation` constructs concrete outcomes separating `HoareLift` (accepts high ceiling), `UnanimousLift` (incomparable), and `SmythLift` (rejects lower floor); `MixedRiskUnderUnrestricted.mixed_risk_incomparable_under_unrestricted` shows high-variance gambles under `Unrestricted` remain strictly incomparable against safe acts; `dead_response_vacuity_wall` isolates vacuous `SmythLift` / `UnanimousLift` traps when response sets empty out.

---

## 4. Verification Reproducibility & Open Empirical Interfaces (`Rule 2`)

- **Machine-checked verification (standalone, light `BO10` lane):**
  ```bash
  PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 BECOMING_LEAN_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1 \
    python3 -B -O -W error experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/check_remaining_formal_closures.py --check-only --with-tampers
  ```
- **Tamper audit (`14/14` passed):** Verified against missing theorem renames, injected axioms/constants, `sorry` / `admit`, `simp` / `omega`, `Mathlib` / unapproved imports, workspace-outside file reads, hotspot modifications, tampered receipt hashes, `Rule 2` market-word slips, and `cli` `-B -O` runtime optimization checks in [`test_remaining_formal_closures_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/remaining-formal-closures/test_remaining_formal_closures_tampers.py).
- **Deferred integration & `Open` boundary (`Rule 2`):** Three-way registration into `lakefile.toml`, `periphery-manifest.json`, and `lean-architecture.json`, plus updating [`08-METHOD.md`](../chapters/08-METHOD.md#open-items-ranked), are landed and closed on the [workboard](../../../_process/BECOMING-WORKBOARD.md) (row `I2891011`, `HC-TRAIN-141`, `#142` Extended Domain). Any claim that a real-world biological lineage, multi-agent interaction, or continual learner satisfies the formal hypotheses (`FurtherGen`, `NoSplitAt`/`NoMergeAt`, metabolic coupling, ceiling `hi`, or `Unrestricted`) remains open (`Rule 2`).
