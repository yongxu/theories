import OverlapGapGluing.OverlapGapCore
import OverlapGapGluing.LocalGlobalGluing
import OverlapGapGluing.XorSatJumpWall
import CrossScaleUnification.WindowOrder

/-!
# Two-Layer Obstruction Spine — 0D Window Blindness → 1D Connectivity & Gluing Holonomy
(`CrossScaleUnification.TwoLayerObstruction`)

Honest unification of `OverlapGapGluing` (`OGP1`, #116) into `CrossScaleUnification` without
falsely conflating 1D path connectivity (`HasOverlapGap`) with 0D window indistinguishability
(`FiberSplit`):

1. **Layer 0 (0D Window Blindness):** `FiberSplit` + `WindowOrder` (`agree_refutes_closed_cert`).
2. **Layer 1a (1D Path Connectivity Trap):** `HasOverlapGap` + `IsStepStable`
   (`stable_evolution_hits_overlap_gap`).
3. **Layer 1b (1D Gluing / Holonomy Obstruction):** `ParitySystem.Contradicts` forbids
   `LocalContextNet.HasGlobalSection` (`parity_contradiction_forbids_global_section`,
   `parity_glues_or_contradicts`).
4. **0D → 1D Bridge (`bounded_window_evolution_hits_overlap_gap`):** any iterative solver whose
   per-step update depends on a bounded local window/cone of at most `δ` positions is `δ`-step
   stable (`bounded_lightcone_implies_step_stable`), hence automatically inherits the 1D overlap
   gap trap (`stable_evolution_hits_overlap_gap`).
5. **Global Non-Window Escape (`non_window_jump_bypasses_1d_gap`):** on `twoIslandPath n`, the
   `n`-bit global `gaussianJumpSolver` breaks local step-stability (`hammingDist = n`) and
   succeeds everywhere where every `δ < n` local-window solver fails (`ogp_and_poly_solver_coexist`).
-/

namespace CrossScaleUnification

open OverlapGapGluing
open ScaleRenormalization.RenormalizationCore

/-! ## 1. 0D Bounded-Window Evolution → 1D Overlap-Gap Trap -/

/-- **0D → 1D Bridge (`bounded_window_evolution_hits_overlap_gap`):**
Any solver whose single-step transition reads/modifies at most `δ` coordinates (`BoundedLightConeAlg`)
is `δ`-step stable (`IsStepStable`) and therefore falls into every 1D overlap gap wider than `δ`. -/
theorem bounded_window_evolution_hits_overlap_gap {Inst : Type} {n T δ lo hi : Nat}
    (sys : OGPSystem Inst n) (I : InterpolationPath Inst T) (ref : Word n)
    (A : Inst → Word n) (L : BoundedLightConeAlg I A δ)
    (hGap : HasOverlapGap sys I ref lo hi) (hBand : lo + δ < hi)
    (hStart : hi ≤ overlapCount ref (A (I.step ⟨0, Nat.zero_lt_succ T⟩)))
    (hEnd : overlapCount ref (A (I.step ⟨T, Nat.lt_succ_self T⟩)) ≤ lo) :
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (A (I.step t)) :=
  stable_evolution_hits_overlap_gap sys I ref A hGap
    (bounded_lightcone_implies_step_stable L) hBand hStart hEnd

/-- **Global Non-Window Jump Escape (`non_window_jump_bypasses_1d_gap`):**
On `twoIslandPath n`, every `δ < n` bounded-window solver correct at both ends fails somewhere,
whereas the global `gaussianJumpSolver` breaks step stability (`hammingDist = n`) and succeeds
at every step. -/
theorem non_window_jump_bypasses_1d_gap {n δ : Nat} (hδ : δ < n) :
    (∀ (A : XorSatSystem n → Word n),
      BoundedLightConeAlg (twoIslandPath n) A δ →
      XorSatSystem.Sat (twoIslandSystem n 0) (A (twoIslandSystem n 0)) →
      XorSatSystem.Sat (twoIslandSystem n (2 * n)) (A (twoIslandSystem n (2 * n))) →
      ∃ t : Fin (2 * n + 1),
        ¬ XorSatSystem.Sat (twoIslandSystem n t.val) (A (twoIslandSystem n t.val))) ∧
    (∀ t : Nat, XorSatSystem.Sat (twoIslandSystem n t) (gaussianJumpSolver n t)) ∧
    hammingDist (gaussianJumpSolver n n) (gaussianJumpSolver n (n + 1)) = n := by
  have hCo := ogp_and_poly_solver_coexist hδ
  refine ⟨fun A L h0 hT => ?_, hCo.2.1, hCo.2.2⟩
  exact hCo.1 A (bounded_lightcone_implies_step_stable L) h0 hT

/-! ## 2. Unified Two-Layer Obstruction Synthesis -/

/-- Named structure holding Layer 0 (0D window coarsening), Layer 1a (0D bounded-window
solvers trapped by 1D overlap gaps + global jump escape), and Layer 1b (1D local–global parity
gluing vs. contradiction holonomy). -/
structure TwoLayerObstructionWitness (n δ : Nat) : Prop where
  windowCoarsen : ∀ {S Q₁ Q₂ : Type} {q₁ : S → Q₁} {q₂ : S → Q₂} {P : S → Prop},
    (∀ s t, q₁ s = q₁ t → q₂ s = q₂ t) →
    FiberSplit q₁ P →
    FiberSplit q₂ P
  boundedWindowTrapped : ∀ (A : XorSatSystem n → Word n),
    BoundedLightConeAlg (twoIslandPath n) A δ →
    XorSatSystem.Sat (twoIslandSystem n 0) (A (twoIslandSystem n 0)) →
    XorSatSystem.Sat (twoIslandSystem n (2 * n)) (A (twoIslandSystem n (2 * n))) →
    ∃ t : Fin (2 * n + 1),
      ¬ XorSatSystem.Sat (twoIslandSystem n t.val) (A (twoIslandSystem n t.val))
  globalJumpSucceeds : ∀ t : Nat, XorSatSystem.Sat (twoIslandSystem n t) (gaussianJumpSolver n t)
  localGlobalGluing : ∀ {K C : Type} [DecidableEq C] (S : Becoming.ParitySystem K C),
    Becoming.Distinct S.claims → ∀ all : List K,
      (parityContextNet S all).HasGlobalSection ∨
        ∃ ks, (∀ k, k ∈ ks → k ∈ all) ∧ S.Contradicts ks

/-- **Two-Layer Obstruction Synthesis (`two_layer_obstruction_synthesis`):**
Constructs `TwoLayerObstructionWitness n δ` for any `δ < n`. -/
theorem two_layer_obstruction_synthesis {n δ : Nat} (hδ : δ < n) :
    TwoLayerObstructionWitness n δ where
  windowCoarsen := fun hF hS => fiberSplit_coarsen hF hS
  boundedWindowTrapped := (non_window_jump_bypasses_1d_gap hδ).1
  globalJumpSucceeds := (non_window_jump_bypasses_1d_gap hδ).2.1
  localGlobalGluing := fun S hD all => parity_glues_or_contradicts S hD all

end CrossScaleUnification
