import KRWComposition.TwoStageUniversal
import KRWComposition.StrongComposition
import KRWComposition.FrontierBridge

/-!
`KRWComposition`: Machine-checked Karchmer–Raz–Wigderson (KRW) compositional depth package
building strictly downward atop `CompositionalDepth` (CB4) and `ProbabilityCore.DonskerVaradhan`.

What is proved across the four modules:
1. `KRWComposition.TwoStageUniversal`: Genuine two-stage composed search relations
   `ComposedRel`, `ComposedKW`, and Universal Relation composition `UnivCompose m k` (`U_m ⋄ U_k`),
   matching additive upper bound `univ_two_stage_compose_upper`, exact EIRS (1991/2001) /
   Håstad–Wigderson (1993) additive depth lower bound (`2 ^ (m + k) ≤ 4 * p.leaves`,
   `m + k ≤ p.depth + 2`, tight at `m = k = 1`), downward `DonskerVaradhan` bridge, and
   explicit `1 / 16` nonnegative leaf wall (`univ_direct_prod_nonneg_leaf_wall`).
2. `KRWComposition.StrongComposition`: Or Meir (FOCS 2023) / Chukhin–Kulikov–Mihajlin
   (STACS 2025) Strong Composition (`StrongComposeKW f g`, `KW_f ⊛ KW_g`), exact upper bounds
   and gap witness vs. `ComposedKW` (`strong_vs_std_compose_gap_witness`), unconditional
   fiber-normalized multiplicative lower bound (`strong_compose_kappa_lower_bound`,
   `strong_compose_unconditional_khrap_product`, `strong_compose_xor_and_breaks_cb4_gap`),
   and sharp quadratic ceiling `kappaHalf_triv_le_k`.
3. `KRWComposition.FrontierBridge`: Static-DV `log₂(2N)` ceiling (`static_dv_log_two_n_ceiling`),
   Rényi-`(1+θ)` simultaneous heavy-branch drift & `s = 4` Shannon switching-component arbitrage
   (`renyi_heavy_branch_drift`, `min_entropy_heavy_branch_drift`,
   `switching_component_kl_jump_witness`), agreement-compatible `α = 1/2` spectral DV lift for
   standard `ComposedKW f g` (`compat_bilinear_compose_leaves_bound`,
   `xor2_and2_exact_eight_leaves`, `xor2_maj3_sixteen_leaves`), and sharpened `e^{-B}` KL-DPI
   decay for bounded-MI relaxed strong composition (`relaxed_strong_compose_mi_decay`).
4. `KRWComposition` (root): Cross-module synthesis theorems tightening `StrongComposeKW (parity 2) andTwo`
   from `6` leaves to exact optimum `8` leaves (`strong_compose_xor2_and2_exact_eight_leaves`) and
   showing standard `ComposedKW (parity 2) maj3` strictly exceeds the `2 * N = 12` static-DV leaf
   ceiling (`xor2_maj3_beats_static_dv_ceiling`).

What is NOT proved here (Rule 2 limitations):
- The general non-monotone KRW conjecture (`D(KW_{f ⋄ g}) ≥ D(KW_f) + D(KW_g) - O(1)`),
- Super-cubic `N^(3 + γ - o(1))` De Morgan formula lower bounds or `P ⊈ NC^1`,
- Any empirical correspondence outside the stated finite relational and spectral hypotheses.
-/

namespace KRWComposition

/-- Combining `StrongComposition.solves_composedKW_of_strong` with
`FrontierBridge.xor2_and2_exact_eight_leaves` tightens the `StrongComposeKW (parity 2) andTwo`
leaf lower bound from `6` to the exact optimum `8` (`depth ≥ 3`), matching `formulaStrongCompose`
and dissolving CB4's `unbalanced_xor_and_khrap_gap`. -/
theorem strong_compose_xor2_and2_exact_eight_leaves
    (p : RelProtocol (BlockWord 2 2) (BlockWord 2 2) (Fin 2 × Fin 2))
    (hp : SolvesRel (StrongComposeKW (CompositionalDepth.parity 2) CompositionalDepth.andTwo) p) :
    8 ≤ p.leaves ∧ 3 ≤ p.depth := by
  have hcomp : SolvesRel (ComposedKW (CompositionalDepth.parity 2) CompositionalDepth.andTwo) p :=
    solves_composedKW_of_strong hp
  exact xor2_and2_exact_eight_leaves p hcomp

/-- Every deterministic protocol solving standard `ComposedKW (parity 2) maj3` requires strictly
more leaves than Theorem O1's `2 * (2 * 3) = 12` static-DV leaf ceiling, and depth at least `4`. -/
theorem xor2_maj3_beats_static_dv_ceiling
    (p : RelProtocol (BlockWord 2 3) (BlockWord 2 3) (Fin 2 × Fin 3))
    (hp : SolvesRel (ComposedKW (CompositionalDepth.parity 2) maj3) p) :
    2 * (2 * 3) < p.leaves ∧ 4 ≤ p.depth := by
  have h := xor2_maj3_sixteen_leaves p hp
  exact ⟨by omega, h.2⟩

end KRWComposition
