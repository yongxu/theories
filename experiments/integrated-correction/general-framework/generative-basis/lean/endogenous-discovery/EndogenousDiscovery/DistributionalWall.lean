import ProbabilityCore.FiniteProbKrylov
import EndogenousDiscovery.SemanticGrounding

/-!
# Distributional Zero-TV Passive Mimicry vs. Interventional Collapse (`EndogenousDiscovery.DistributionalWall`)

`FPC5` Deep-Water 1 (L2 Mathlib Std 3 companion to `EndogenousDiscovery.SemanticGrounding`),
5 December 2026. Imports `FiniteProbKrylov` (`FiniteProb.{FinDist,pushforward,tvDist}`,
definitionally identical to `ObservationalFidelity.{FinDist,pushforward,tvDist}` and aligned with
`FPC1`/`FPC2`; zero L3 quantum imports; standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound` only; zero `sorry`, zero `private`/`lemma`/`class`/unnamed `instance`).

Strengthens Paper 15 Wall 1 (`passive_mimic_zero_obs_error_collapses_under_shift`) from relational
support equality to **exact probabilistic total-variation indistinguishability**:
- `passiveDiagonalDist : FinDist (Bool × Bool)` places uniform mass `1/2` on the passive diagonal
  `{(false, false), (true, true)}`.
- `interventionalShiftDist : FinDist (Bool × Bool)` places uniform mass `1/2` on the off-support
  `do`-shift `{(false, true), (true, false)}`.
- **`zero_tv_passive_mimic_collapses_to_unit_tv_under_shift`:**
  1. Under `passiveDiagonalDist`, `groundedCausalWorld` and `passiveMimicWorld` induce the **exact
     same** pushforward distribution over `(obs, sym, outcome)` (`tvDist = 0`) AND both attain
     **zero** prediction error (`matchDist = diracDist true`, error mass `0`).
  2. Under `interventionalShiftDist`, `groundedCausalWorld` keeps error mass `0` (`diracDist true`)
     while `passiveMimicWorld` suffers **100% collapse** (`diracDist false`, error mass `1`), and
     the total-variation distance between their outcome-match distributions jumps from `0` to `1`
     (`tvDist = 1`)!
-/

namespace EndogenousDiscovery.DistributionalWall

open scoped BigOperators
open Classical
open FiniteProb
open EndogenousDiscovery.SemanticGrounding

/-- Uniform distribution over the passive diagonal `{(false, false), (true, true)}`. -/
noncomputable def passiveDiagonalDist : FinDist (Bool × Bool) where
  w p := if p.1 = p.2 then (1 : ℝ) / 2 else 0
  nonneg p := by
    split_ifs <;> norm_num
  sum_eq_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

/-- Uniform distribution over the off-support interventional shift `{(false, true), (true, false)}`. -/
noncomputable def interventionalShiftDist : FinDist (Bool × Bool) where
  w p := if p.1 = p.2 then 0 else (1 : ℝ) / 2
  nonneg p := by
    split_ifs <;> norm_num
  sum_eq_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

/-- Joint observable triple `(passiveObs, symbol, outcome)` produced by `G` on `(u, x)`. -/
def obsTriple (G : GroundingWorld Bool Bool Bool Bool Bool) (p : Bool × Bool) :
    Bool × Bool × Bool :=
  (G.passiveObs p.1 p.2, G.symbol p.1 p.2, G.outcome p.1 p.2)

/-- Boolean correctness indicator (`true` iff decoded symbol equals true causal outcome). -/
def matchesOutcome (G : GroundingWorld Bool Bool Bool Bool Bool) (p : Bool × Bool) : Bool :=
  decide (G.decode (G.symbol p.1 p.2) = G.outcome p.1 p.2)

/-- Expected prediction error probability under distribution `μ`. -/
noncomputable def errorProb (G : GroundingWorld Bool Bool Bool Bool Bool)
    (μ : FinDist (Bool × Bool)) : ℝ :=
  (pushforward (matchesOutcome G) μ).w false

/-- Under `passiveDiagonalDist`, `groundedCausalWorld` and `passiveMimicWorld` induce identical
`(obs, sym, outcome)` pushforward distributions (`tvDist = 0`). -/
theorem passive_pushforward_tv_eq_zero :
    pushforward (obsTriple groundedCausalWorld) passiveDiagonalDist =
      pushforward (obsTriple passiveMimicWorld) passiveDiagonalDist ∧
    tvDist (pushforward (obsTriple groundedCausalWorld) passiveDiagonalDist)
           (pushforward (obsTriple passiveMimicWorld) passiveDiagonalDist) = 0 := by
  have hEq : pushforward (obsTriple groundedCausalWorld) passiveDiagonalDist =
      pushforward (obsTriple passiveMimicWorld) passiveDiagonalDist := by
    apply FiniteProb.FinDist.ext
    intro t
    dsimp only [pushforward]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨u, x⟩
    cases u <;> cases x <;>
      dsimp only [obsTriple, groundedCausalWorld, passiveMimicWorld, passiveDiagonalDist] <;>
      simp
  exact ⟨hEq, by rw [hEq, tvDist_self]⟩

/-- Both twins attain literally `0` error probability on `passiveDiagonalDist`. -/
theorem passive_error_prob_zero :
    errorProb groundedCausalWorld passiveDiagonalDist = 0 ∧
    errorProb passiveMimicWorld passiveDiagonalDist = 0 := by
  constructor <;>
  · unfold errorProb
    dsimp only [pushforward]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    dsimp only [matchesOutcome, groundedCausalWorld, passiveMimicWorld, passiveDiagonalDist]
    norm_num

/-- Under `interventionalShiftDist`, `groundedCausalWorld` keeps `errorProb = 0` (`diracDist true`)
while `passiveMimicWorld` collapses to `errorProb = 1` (`diracDist false`), with `tvDist = 1`! -/
theorem shift_error_prob_and_unit_tv :
    errorProb groundedCausalWorld interventionalShiftDist = 0 ∧
    errorProb passiveMimicWorld interventionalShiftDist = 1 ∧
    tvDist (pushforward (matchesOutcome groundedCausalWorld) interventionalShiftDist)
           (pushforward (matchesOutcome passiveMimicWorld) interventionalShiftDist) = 1 := by
  have hErrG : errorProb groundedCausalWorld interventionalShiftDist = 0 := by
    unfold errorProb
    dsimp only [pushforward]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    dsimp only [matchesOutcome, groundedCausalWorld, interventionalShiftDist]
    norm_num
  have hErrM : errorProb passiveMimicWorld interventionalShiftDist = 1 := by
    unfold errorProb
    dsimp only [pushforward]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    dsimp only [matchesOutcome, passiveMimicWorld, interventionalShiftDist]
    norm_num
  have hTv :
      tvDist (pushforward (matchesOutcome groundedCausalWorld) interventionalShiftDist)
             (pushforward (matchesOutcome passiveMimicWorld) interventionalShiftDist) = 1 := by
    unfold tvDist
    dsimp only [pushforward]
    simp only [Fintype.sum_bool, Fintype.sum_prod_type]
    dsimp only [matchesOutcome, groundedCausalWorld, passiveMimicWorld, interventionalShiftDist]
    norm_num
  exact ⟨hErrG, hErrM, hTv⟩

/-- **Combined Distributional Semantic Grounding Wall
(`zero_tv_passive_mimic_collapses_to_unit_tv_under_shift`):**
Passive observational TV distance `0` and passive error probability `0` coexist with maximal
interventional shift collapse (`errorProb = 1`, `tvDist = 1`). -/
theorem zero_tv_passive_mimic_collapses_to_unit_tv_under_shift :
    tvDist (pushforward (obsTriple groundedCausalWorld) passiveDiagonalDist)
           (pushforward (obsTriple passiveMimicWorld) passiveDiagonalDist) = 0 ∧
    errorProb groundedCausalWorld passiveDiagonalDist = 0 ∧
    errorProb passiveMimicWorld passiveDiagonalDist = 0 ∧
    errorProb groundedCausalWorld interventionalShiftDist = 0 ∧
    errorProb passiveMimicWorld interventionalShiftDist = 1 ∧
    tvDist (pushforward (matchesOutcome groundedCausalWorld) interventionalShiftDist)
           (pushforward (matchesOutcome passiveMimicWorld) interventionalShiftDist) = 1 :=
  ⟨passive_pushforward_tv_eq_zero.2,
   passive_error_prob_zero.1,
   passive_error_prob_zero.2,
   shift_error_prob_and_unit_tv.1,
   shift_error_prob_and_unit_tv.2.1,
   shift_error_prob_and_unit_tv.2.2⟩

end EndogenousDiscovery.DistributionalWall
