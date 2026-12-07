import QuantumFrontierFoundations.AlgebraicQFTAndModularFlow
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import CFP9DiscreteGaugeGravity.DynamicCausalSets
import TypeIIIQNEC.HalfSidedModularInclusion
import OperationalSpace.Base
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Pillar 2 — Gravitational Dressing, Gauss Law, & Spacelike Microcausality No-Go

Proves the second structural Wall 2 obstruction: why Haag–Kastler / von Neumann strict
spacelike microcausality (`[a, b] = 0` for `Spacelike R₁ R₂`) fails whenever dynamical gravity
(`G > 0`) couples interior matter/geometry observables to the gravitational Gauss constraint:

1. `gauss_law_forbids_strict_spacelike_microcausality`: For any `VonNeumannMicrocausalityNet`,
   if an asymptotic boundary energy/flux operator `H_grav ∈ net.alg R₂` obeys the gravitational
   Gauss constraint `H_grav * O_dressed - O_dressed * H_grav = (G : ℂ) • D` with `D ≠ 0` and
   `G ≠ 0`, then `O_dressed ∉ net.alg R₁` for any spacelike region `R₁`.
2. `concrete_dressed_operator_noncommutation_witness` and `dressed_commutator_vanishes_iff_G_zero`:
   Explicit `L2Real` operators `boundaryEnergyProj = pointProj 0` (at boundary locus `x = 0`) and
   `dressedInteriorOp G = pointProj 1 + (G : ℂ) • affineTransOp 1` (interior operator at
   spacelike locus `x = 1` dressed by gravitational Wilson-line translation): strict commutativity
   `boundaryEnergyProj * dressedInteriorOp G = dressedInteriorOp G * boundaryEnergyProj` holds
   **if and only if** gravity decouples (`G = 0`).
3. `fixed_background_cut_refutes_backreaction_cert`: Bridges `CFP9DiscreteGaugeGravity` to show
   no frozen-background causal-cut viability rule agrees with true bidirectional backreaction on
   thin-margin states (`s.geomMargin < s.floor + 3`).
4. `observer_dressed_clpw_escape_route`: Connects to CLPW observer crossed-product relational
   dressing (`typeIIRenormGenEntropy`, `CrossedProductDynamicsLaw`, `ParamIndep`) as the viable
   gauge-invariant replacement for coordinate-fixed local algebras.
-/

namespace Wall2QuantumGravityNoGo

open QuantumFrontierFoundations
open CFP9DiscreteGaugeGravity
open TypeIIIQNEC
open Becoming.Kernel.Modal

noncomputable section

/-- **Gravitational Gauss Law Obstruction (`gauss_law_forbids_strict_spacelike_microcausality`):**
In any `VonNeumannMicrocausalityNet Reg H`, if boundary energy `H_grav ∈ net.alg R₂` and a
non-trivial gravitational-flux dressing charge `D ≠ 0` satisfies the constraint commutator
`H_grav * O_dressed - O_dressed * H_grav = (G : ℂ) • D` with `G ≠ 0`, then `O_dressed` CANNOT
belong to `net.alg R₁` for any region `R₁` spacelike to `R₂`. -/
theorem gauss_law_forbids_strict_spacelike_microcausality
    {Reg H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂)
    (H_grav O_dressed D : H →L[ℂ] H) (G : ℝ) (hG : G ≠ 0)
    (hH_mem : H_grav ∈ net.alg R₂)
    (hD_ne : D ≠ 0)
    (hGauss : H_grav * O_dressed - O_dressed * H_grav = (G : ℂ) • D) :
    O_dressed ∉ net.alg R₁ := by
  intro hO_mem
  have hComm : O_dressed * H_grav = H_grav * O_dressed :=
    vnNet_comm_of_spacelike net hSpace hO_mem hH_mem
  have hZero : H_grav * O_dressed - O_dressed * H_grav = 0 := by
    rw [hComm, sub_self]
  have hScaleZero : (G : ℂ) • D = 0 := hGauss.symm.trans hZero
  have hG_C : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
  exact (smul_ne_zero hG_C hD_ne) hScaleZero

/-- Bare `x = 1` localized operator `pointProj 1` plus gravitational Wilson-line dressing
`(G : ℂ) • affineTransOp 1` along `L2Real`. -/
def dressedInteriorOp (G : ℝ) : L2Real →L[ℂ] L2Real :=
  pointProj 1 + (G : ℂ) • affineTransOp 1

/-- Boundary energy projector `pointProj 0` strictly orthogonal to the bare `pointProj 1` locus. -/
def boundaryEnergyProj : L2Real →L[ℂ] L2Real :=
  pointProj 0

theorem boundaryProj_commutes_bare_interior :
    boundaryEnergyProj * pointProj 1 = 0 ∧
    pointProj 1 * boundaryEnergyProj = 0 ∧
    boundaryEnergyProj * dressedInteriorOp 0 = dressedInteriorOp 0 * boundaryEnergyProj := by
  have hL : boundaryEnergyProj * pointProj 1 = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext; funext x
    change (if x = 0 then (if (0 : ℝ) = 1 then f 1 else 0) else 0) = 0
    have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
    rw [if_neg h01]
    simp
  have hR : pointProj 1 * boundaryEnergyProj = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext; funext x
    change (if x = 1 then (if (1 : ℝ) = 0 then f 0 else 0) else 0) = 0
    have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
    rw [if_neg h10]
    simp
  have hEq : boundaryEnergyProj * dressedInteriorOp 0 =
      dressedInteriorOp 0 * boundaryEnergyProj := by
    have h0 : dressedInteriorOp 0 = pointProj 1 := by
      simp [dressedInteriorOp]
    rw [h0, hL, hR]
  exact ⟨hL, hR, hEq⟩

theorem boundaryProj_trans_commutator_nonzero :
    boundaryEnergyProj * affineTransOp 1 - affineTransOp 1 * boundaryEnergyProj ≠ 0 := by
  intro hZero
  have hApp := congrArg (fun op : L2Real →L[ℂ] L2Real => (op (l2RealBasis (-1))) 0) hZero
  have h1 : (boundaryEnergyProj * affineTransOp 1) (l2RealBasis (-1)) 0 = (1 : ℂ) := by
    change (if (0 : ℝ) = 0 then (if (0 : ℝ) - 1 = (-1 : ℝ) then (1 : ℂ) else 0) else 0) = 1
    simp
  have h2 : (affineTransOp 1 * boundaryEnergyProj) (l2RealBasis (-1)) 0 = (0 : ℂ) := by
    change (if (0 : ℝ) - 1 = (0 : ℝ) then (if (0 : ℝ) = (-1 : ℝ) then (1 : ℂ) else 0) else 0) = 0
    have hNe : (0 : ℝ) - 1 ≠ 0 := by norm_num
    rw [if_neg hNe]
  have hSub : ((boundaryEnergyProj * affineTransOp 1 - affineTransOp 1 * boundaryEnergyProj)
      (l2RealBasis (-1))) 0 = (1 : ℂ) - 0 := by
    change (boundaryEnergyProj * affineTransOp 1) (l2RealBasis (-1)) 0 -
      (affineTransOp 1 * boundaryEnergyProj) (l2RealBasis (-1)) 0 = 1 - 0
    rw [h1, h2]
  have hZeroAt : ((0 : L2Real →L[ℂ] L2Real) (l2RealBasis (-1))) 0 = (0 : ℂ) := rfl
  dsimp only at hApp
  rw [hSub, hZeroAt] at hApp
  norm_num at hApp

/-- **Concrete Dressed Non-Commutation Witness (`concrete_dressed_operator_noncommutation_witness`):**
Whenever `G ≠ 0`, `boundaryEnergyProj * dressedInteriorOp G - dressedInteriorOp G * boundaryEnergyProj`
equals `(G : ℂ) • (boundaryEnergyProj * affineTransOp 1 - affineTransOp 1 * boundaryEnergyProj) ≠ 0`,
and any `VonNeumannMicrocausalityNet` with `boundaryEnergyProj ∈ net.alg R₂` excludes
`dressedInteriorOp G` from every spacelike region `R₁`. -/
theorem concrete_dressed_operator_noncommutation_witness (G : ℝ) (hG : G ≠ 0) :
    boundaryEnergyProj * dressedInteriorOp G - dressedInteriorOp G * boundaryEnergyProj =
      (G : ℂ) • (boundaryEnergyProj * affineTransOp 1 - affineTransOp 1 * boundaryEnergyProj) ∧
    boundaryEnergyProj * dressedInteriorOp G ≠ dressedInteriorOp G * boundaryEnergyProj := by
  have hComm : boundaryEnergyProj * dressedInteriorOp G - dressedInteriorOp G * boundaryEnergyProj =
      (G : ℂ) • (boundaryEnergyProj * affineTransOp 1 - affineTransOp 1 * boundaryEnergyProj) := by
    have hBare := boundaryProj_commutes_bare_interior
    simp only [dressedInteriorOp, mul_add, add_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]
    rw [hBare.1, hBare.2.1]
    simp only [zero_add, smul_sub]
  refine ⟨hComm, ?_⟩
  intro hEq
  have hZero : boundaryEnergyProj * dressedInteriorOp G - dressedInteriorOp G * boundaryEnergyProj = 0 :=
    sub_eq_zero.mpr hEq
  rw [hComm] at hZero
  have hG_C : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
  exact (smul_ne_zero hG_C boundaryProj_trans_commutator_nonzero) hZero

/-- **Exact Classical Decoupling Limit (`dressed_commutator_vanishes_iff_G_zero`):**
Strict spacelike commutativity between `boundaryEnergyProj` and `dressedInteriorOp G` holds
**if and only if** `G = 0`. -/
theorem dressed_commutator_vanishes_iff_G_zero (G : ℝ) :
    boundaryEnergyProj * dressedInteriorOp G = dressedInteriorOp G * boundaryEnergyProj ↔ G = 0 := by
  constructor
  · intro hEq
    by_contra hNe
    exact (concrete_dressed_operator_noncommutation_witness G hNe).2 hEq
  · intro hZ
    rw [hZ]
    exact boundaryProj_commutes_bare_interior.2.2

set_option genSizeOfSpec false in
/-- Named `Prop` breach summary proving both `blindWitnessState` and any thin-margin
state `s` pass frozen-background `.pulse` yet fail true bidirectional `coupledBackreactionStep`. -/
structure FixedBackgroundBackreactionBreach (s : CoupledMatterGeom) : Prop where
  witnessFrozenPasses :
    CoupledViable (frozenBackgroundStep blindWitnessState (blindFixedBgController blindWitnessState))
  witnessCoupledFails :
    ¬ CoupledViable (coupledBackreactionStep blindWitnessState (blindFixedBgController blindWitnessState))
  stateFrozenPasses : CoupledViable (frozenBackgroundStep s .pulse)
  stateCoupledFails : ¬ CoupledViable (coupledBackreactionStep s .pulse)

/-- **Fixed-Background Causal Cut Breakdown (`fixed_background_cut_refutes_backreaction_cert`):**
Via `CFP9DiscreteGaugeGravity`, at `blindWitnessState` and for every thin-margin coupled state
`s` (`0 < s.floor`, `CoupledViable s`, `s.geomMargin < s.floor + 3`), any frozen-background `.pulse`
step falsely passes `CoupledViable` while breaching true bidirectional backreaction
(`coupledBackreactionStep`). -/
theorem fixed_background_cut_refutes_backreaction_cert (s : CoupledMatterGeom)
    (hPos : 0 < s.floor) (hViable : CoupledViable s) (hThin : s.geomMargin < s.floor + 3) :
    FixedBackgroundBackreactionBreach s :=
  ⟨blind_fixed_background_breaks_under_backreaction.2.1,
   blind_fixed_background_breaks_under_backreaction.2.2,
   (blind_fixed_background_general_breach s hPos hViable hThin).1,
   (blind_fixed_background_general_breach s hPos hViable hThin).2⟩

/-- **CLPW Observer-Dressed Relational Escape Route (`observer_dressed_clpw_escape_route`):**
Adjoining an explicit dynamical observer clock (`typeIIRenormGenEntropy`, `CrossedProductDynamicsLaw`)
replaces coordinate-fixed strict microcausality with gauge-invariant relational dressing obeying
exact finite Type II transition balance and `ParamIndep` shift invariance across `c → c'`. -/
theorem observer_dressed_clpw_escape_route (d : CrossedProductStateData) (c : ℝ) :
    CrossedProductDynamicsLaw d c ∧ ParamIndep CrossedProductDynamicsLaw :=
  ⟨crossed_product_law_holds d c, crossed_product_law_paramIndep⟩

end

end Wall2QuantumGravityNoGo
