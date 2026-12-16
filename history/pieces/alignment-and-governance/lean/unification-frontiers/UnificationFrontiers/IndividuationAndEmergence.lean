import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import BipolarOpenTower.FourWallUnifiedCone

/-!
# Endogenous Physical Individuation and Macro Degree-of-Freedom Emergence (`UnificationFrontiers.IndividuationEmergence`)

AI-written (Row UF1, 7 December 2026). Pure `0`-axiom, `Init`-only L1/L3-constructive formalization depending only on
precompiled `0`-axiom `Becoming` kernel modules and `BipolarOpenTower.FourWallUnifiedCone`
(zero `Mathlib`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
`-DwarningAsError=true`).

Formalizes both halves of Opening #3:
1. **Part A — Endogenous Individuation (`物`, without presupposing entities):**
   - `LocalField V`: bare site carrier `V` with local neighbor relation `nbr` and strictly local
     transition relation `step` (no pre-given entity type).
   - `Bdy`, `Interior`, `Screens`, `bdy_screens_interior`, and `boundary_absorption_preserves_interior`:
     endogenous boundary shell derived from `S : V → Prop` and `nbr`, constructively screening
     interior sites from external perturbations.
   - `BoundaryProfile`, `BoundaryMaintained`, `boundaryNextReserve`, `boundaryIter`:
     exact `Nat` reserve dynamics with floor `fl`, internal restoration `maint`, external flux
     `extFlux`, and structural upkeep `upkeep`.
   - `boundaryMaintained_iff_nextReserve_ge_floor` and
     `individuation_persistence_iff_maintenance_covers_flux`: exact `iff` characterizations of
     single-step and all-step reserve invariance.
   - `subcritical_boundary_dissolves_in_finite_steps` and
     `subcritical_dissolution_concrete_witness`: constructive strict reserve decay and explicit
     step bound `(res - fl) + 1` to dissolution below `fl` whenever `maint < extFlux + upkeep`.
   - `toFourWallEnvelope` and `individuated_boundary_induces_fourWall_envelope`: canonical
     embedding of self-maintaining individuated boundaries into `BipolarOpenTower.FourWall.FourWallEnvelope`
     certifying eternal `Modal.Gfp` persistence via `unified_four_wall_certifies_gfp`.
   - `constructive_individuated_field_witness`: concrete finite `Type 0` 5-site local field
     exhibiting both a persisting individuated region and a dissolving region simultaneously.
2. **Part B — Macro Degree-of-Freedom Emergence (`生/神`, genuine dimension jump):**
   - `MacroEmergence`: collective observable `obsMacro` separating states collapsed by `obsOld`
     with disjoint safe actions.
   - `old_dimension_inevitably_blinds_macro_emergence` and `old_dimension_forces_branch_failure`:
     direct reduction to `Becoming.Kernel.Modal.merged_reads_alike` showing every `obsOld`-only
     policy fails on at least one branch, paired with `lifted_dimension_separates_macro_pair`.
   - `liftDimensionEnvelope`, `dimension_lift_restores_fourWall_iff_upkeep_fits`, and
     `dimension_lift_restoration_and_overload_witness`: exact `iff` proving dimension lifting
     restores `FourWallEnvelope.withinEnvelope` iff added macro sensing upkeep `deltaIface` fits
     within the remaining four-wall headroom.
   - `unbounded_macro_emergence_no_final_dimension` (joining `Becoming.Kernel.Diagonal.Unfolds`)
     and `finite_library_admits_macro_emergence` (constructive finite-library pigeonhole proof
     that every finite boolean observable list admits a genuine `MacroEmergence` split).
   - `emergence_not_entails_orientation`: non-entailment of normative orientation from dynamical
     individuation and macro emergence via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`.

Not proved and outside this module (Rule 2 limitations): empirical calibration of physical
substrates, chemical/biological boundary energetics, neural-network macro features, eternal
viability certification from finite observation logs, or normative choice of orientation.
-/

namespace UnificationFrontiers.IndividuationEmergence

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
open BipolarOpenTower.FourWall

universe u v w z

/-! ## Part A — Endogenous Individuation (`物`, no pre-given entity type) -/

/-! ### 1. Local Interaction Field and Constructive Boundary Screening -/

/-- Local interaction field on a bare site carrier `V` without presupposing any entity type.
Sites carry local states `SiteState`, interact along `nbr`, and evolve by a transition relation
`step` whose one-step update at every site `v` depends only on the closed neighborhood
`{u | u = v ∨ nbr u v}`. -/
structure LocalField (V : Type u) : Type (u + 1) where
  SiteState : Type u
  nbr : V → V → Prop
  step : (V → SiteState) → (V → SiteState) → Prop
  localUpdate : ∀ c₁ c₂ c₁' c₂' (v : V),
    step c₁ c₁' → step c₂ c₂' →
    (∀ u, (u = v ∨ nbr u v) → c₁ u = c₂ u) →
    c₁' v = c₂' v

/-- Endogenous boundary of region `S : V → Prop`: sites in `S` receiving a neighbor link from
outside `S`. -/
def Bdy {V : Type u} (F : LocalField V) (S : V → Prop) (v : V) : Prop :=
  S v ∧ ∃ u, ¬ S u ∧ F.nbr u v

/-- Endogenous interior of region `S : V → Prop`: sites in `S` whose every incoming neighbor
also lies inside `S`. -/
def Interior {V : Type u} (F : LocalField V) (S : V → Prop) (v : V) : Prop :=
  S v ∧ ∀ u, F.nbr u v → S u

/-- Constructive screening: shell `B` screens region `S` in `F` when `B` covers the endogenous
boundary `Bdy F S` and any two local transitions from configurations agreeing on `S` (hence
differing only outside `S`) produce identical post-step states on every site of `Interior F S`. -/
def Screens {V : Type u} (F : LocalField V) (B S : V → Prop) : Prop :=
  (∀ v, Bdy F S v → B v) ∧
  (∀ c₁ c₂ c₁' c₂', F.step c₁ c₁' → F.step c₂ c₂' →
    (∀ u, S u → c₁ u = c₂ u) →
    ∀ v, Interior F S v → c₁' v = c₂' v)

/-- Every endogenous region `S` in any `LocalField V` is constructively screened by its own
endogenous boundary `Bdy F S` (`0` axioms). -/
theorem bdy_screens_interior {V : Type u} (F : LocalField V) (S : V → Prop) :
    Screens F (Bdy F S) S :=
  ⟨fun _ h => h,
   fun c₁ c₂ c₁' c₂' h₁ h₂ hAgree v hv =>
     F.localUpdate c₁ c₂ c₁' c₂' v h₁ h₂ fun u hLoc =>
       match hLoc with
       | .inl hEq => Eq.subst (motive := fun z => c₁ z = c₂ z) hEq.symm (hAgree v hv.1)
       | .inr hNbr => hAgree u (hv.2 u hNbr)⟩

/-- Constructive interior/boundary disjointness: no interior site belongs to `Bdy F S`. -/
theorem interior_disjoint_bdy {V : Type u} (F : LocalField V) (S : V → Prop) {v : V}
    (hInt : Interior F S v) : ¬ Bdy F S v :=
  fun ⟨_, ⟨u, hOut, hNbr⟩⟩ => hOut (hInt.2 u hNbr)

/-- Two-step screening propagation: if external perturbations differ only outside `S`, and shell
`B` covers `S \ Interior F S` and absorbs the first-step perturbation (`c₁' = c₂'` on `B`),
then `Interior F S` remains invariant through the second step as well. -/
theorem boundary_absorption_preserves_interior {V : Type u} (F : LocalField V)
    (B S : V → Prop) (hScr : Screens F B S)
    (hSplit : ∀ u, S u → Interior F S u ∨ B u)
    {c₁ c₂ c₁' c₂' c₁'' c₂'' : V → F.SiteState}
    (h₁ : F.step c₁ c₁') (h₂ : F.step c₂ c₂')
    (h₁' : F.step c₁' c₁'') (h₂' : F.step c₂' c₂'')
    (hAgreeS : ∀ u, S u → c₁ u = c₂ u)
    (hAbsorb : ∀ u, B u → c₁' u = c₂' u) :
    ∀ v, Interior F S v → c₁'' v = c₂'' v := by
  have hInt1 : ∀ u, Interior F S u → c₁' u = c₂' u :=
    hScr.2 c₁ c₂ c₁' c₂' h₁ h₂ hAgreeS
  have hAgreeS' : ∀ u, S u → c₁' u = c₂' u := fun u hu =>
    match hSplit u hu with
    | .inl hI => hInt1 u hI
    | .inr hB => hAbsorb u hB
  exact hScr.2 c₁' c₂' c₁'' c₂'' h₁' h₂' hAgreeS'

/-! ### 2. Boundary Maintenance, Exact Persistence `iff`, and Finite-Step Dissolution -/

/-- Quantitative boundary maintenance profile for an individuated region: internal reserve `res`,
viability floor `fl`, internal restoration `maint`, external flux `extFlux`, and structural
upkeep `upkeep`. -/
structure BoundaryProfile where
  res : Nat
  fl : Nat
  maint : Nat
  extFlux : Nat
  upkeep : Nat

/-- One-step boundary reserve update over `Nat`: `(res + maint) - (extFlux + upkeep)`. -/
def boundaryNextReserve (res maint extFlux upkeep : Nat) : Nat :=
  (res + maint) - (extFlux + upkeep)

/-- Boundary maintenance condition: floor plus external flux plus structural upkeep fits inside
current reserve plus internal restoration. -/
def BoundaryMaintained (res fl maint extFlux upkeep : Nat) : Prop :=
  fl + extFlux + upkeep ≤ res + maint

/-- Iterated boundary reserve after `n` discrete steps under stationary `(maint, extFlux, upkeep)`. -/
def boundaryIter (res maint extFlux upkeep : Nat) : Nat → Nat
  | 0 => res
  | n + 1 => boundaryNextReserve (boundaryIter res maint extFlux upkeep n) maint extFlux upkeep

/-- Exact single-step reserve characterization (`0` axioms): under a positive viability floor
`0 < fl`, `BoundaryMaintained res fl maint extFlux upkeep` holds iff the post-step reserve
`(res + maint) - (extFlux + upkeep)` stays at or above `fl`. -/
theorem boundaryMaintained_iff_nextReserve_ge_floor
    {res fl maint extFlux upkeep : Nat} (hPos : 0 < fl) :
    BoundaryMaintained res fl maint extFlux upkeep ↔
      fl ≤ boundaryNextReserve res maint extFlux upkeep := by
  constructor
  · intro hMaint
    have hAssoc : (extFlux + upkeep) + fl ≤ res + maint :=
      Eq.subst (motive := fun t => t ≤ res + maint)
        ((Nat.add_assoc fl extFlux upkeep).trans (Nat.add_comm fl (extFlux + upkeep)))
        hMaint
    exact Naturals.le_sub_of_add_le hAssoc
  · intro hPost
    have hCov : extFlux + upkeep ≤ res + maint :=
      match Nat.lt_or_ge (res + maint) (extFlux + upkeep) with
      | .inl hLt =>
        have hZero : boundaryNextReserve res maint extFlux upkeep = 0 :=
          sub_eq_zero_of_le (Nat.le_of_lt hLt)
        have hLe0 : fl ≤ 0 := Eq.subst (motive := fun k => fl ≤ k) hZero hPost
        absurd (Nat.lt_of_lt_of_le hPos hLe0) (Nat.lt_irrefl 0)
      | .inr hGe => hGe
    have hSum : (extFlux + upkeep) + fl ≤ res + maint :=
      Naturals.add_le_of_le_sub hCov hPost
    exact Eq.subst (motive := fun t => t ≤ res + maint)
      ((Nat.add_comm (extFlux + upkeep) fl).trans (Nat.add_assoc fl extFlux upkeep).symm)
      hSum

/-- Exact headroom formulation (`0` axioms): when `0 < fl ≤ res`, a boundary step maintains its
floor iff `extFlux + upkeep ≤ (res - fl) + maint`. -/
theorem boundary_headroom_step_iff
    {res fl maint extFlux upkeep : Nat} (hPos : 0 < fl) (hInit : fl ≤ res) :
    fl ≤ boundaryNextReserve res maint extFlux upkeep ↔
      extFlux + upkeep ≤ (res - fl) + maint := by
  have hSplit : fl + ((res - fl) + maint) = res + maint :=
    (Nat.add_assoc fl (res - fl) maint).symm.trans
      (congrArg (· + maint) (Naturals.add_sub_of_le hInit))
  exact (boundaryMaintained_iff_nextReserve_ge_floor hPos).symm.trans
    ⟨fun hM =>
       Naturals.le_of_add_le_add_left (k := fl)
         (Nat.le_trans
           (Nat.le_of_eq (Nat.add_assoc fl extFlux upkeep).symm)
           (Nat.le_trans hM (Nat.le_of_eq hSplit.symm))),
     fun hH =>
       Nat.le_trans
         (Nat.le_of_eq (Nat.add_assoc fl extFlux upkeep))
         (Nat.le_trans (Nat.add_le_add_left hH fl) (Nat.le_of_eq hSplit))⟩

/-- **Endogenous Individuation Persistence Biconditional
(`individuation_persistence_iff_maintenance_covers_flux`, `0` axioms):**
Under a positive floor `0 < fl`, the reserve invariant `{r | fl ≤ r}` is preserved across every
boundary update iff internal restoration covers external flux plus structural upkeep
(`extFlux + upkeep ≤ maint`). -/
theorem individuation_persistence_iff_maintenance_covers_flux
    {fl maint extFlux upkeep : Nat} (hPos : 0 < fl) :
    (∀ res, fl ≤ res → fl ≤ boundaryNextReserve res maint extFlux upkeep) ↔
      extFlux + upkeep ≤ maint := by
  constructor
  · intro hInv
    have hAtFl : BoundaryMaintained fl fl maint extFlux upkeep :=
      (boundaryMaintained_iff_nextReserve_ge_floor hPos).mpr (hInv fl (Nat.le_refl fl))
    have hAssoc : fl + (extFlux + upkeep) ≤ fl + maint :=
      Eq.subst (motive := fun t => t ≤ fl + maint) (Nat.add_assoc fl extFlux upkeep) hAtFl
    exact Naturals.le_of_add_le_add_left hAssoc
  · intro hCov res hRes
    have hMaint : BoundaryMaintained res fl maint extFlux upkeep :=
      Eq.subst (motive := fun t => t ≤ res + maint) (Nat.add_assoc fl extFlux upkeep).symm
        (Nat.add_le_add hRes hCov)
    exact (boundaryMaintained_iff_nextReserve_ge_floor hPos).mp hMaint

/-- In the subcritical regime `maint ≤ extFlux + upkeep`, one step reduces reserve by the exact
net deficit `(extFlux + upkeep) - maint`. -/
theorem boundaryNextReserve_subcritical_eq
    {res maint extFlux upkeep : Nat} (hLe : maint ≤ extFlux + upkeep) :
    boundaryNextReserve res maint extFlux upkeep = res - ((extFlux + upkeep) - maint) := by
  have hDecomp : extFlux + upkeep = maint + ((extFlux + upkeep) - maint) :=
    (Naturals.add_sub_of_le hLe).symm
  show (res + maint) - (extFlux + upkeep) = res - ((extFlux + upkeep) - maint)
  exact (congrArg ((res + maint) - ·) hDecomp).trans
    (((Naturals.sub_sub (res + maint) maint ((extFlux + upkeep) - maint)).symm).trans
      (congrArg (· - ((extFlux + upkeep) - maint)) (Naturals.add_sub_cancel res maint)))

/-- Exact closed form for iterated reserve in the subcritical regime: after `n` steps, reserve is
`res - n * ((extFlux + upkeep) - maint)`. -/
theorem boundaryIter_subcritical_eq
    {res maint extFlux upkeep : Nat} (hLe : maint ≤ extFlux + upkeep) :
    ∀ n : Nat, boundaryIter res maint extFlux upkeep n =
      res - n * ((extFlux + upkeep) - maint)
  | 0 => (congrArg (res - ·) (Nat.zero_mul _)).symm
  | n + 1 => by
    show boundaryNextReserve (boundaryIter res maint extFlux upkeep n) maint extFlux upkeep =
      res - (n + 1) * ((extFlux + upkeep) - maint)
    have hStep := boundaryNextReserve_subcritical_eq
      (res := boundaryIter res maint extFlux upkeep n) hLe
    have hIH := boundaryIter_subcritical_eq (res := res) hLe n
    have hMul : n * ((extFlux + upkeep) - maint) + ((extFlux + upkeep) - maint) =
        (n + 1) * ((extFlux + upkeep) - maint) :=
      (Nat.succ_mul n ((extFlux + upkeep) - maint)).symm
    exact hStep.trans
      ((congrArg (· - ((extFlux + upkeep) - maint)) hIH).trans
        ((Naturals.sub_sub res (n * ((extFlux + upkeep) - maint)) ((extFlux + upkeep) - maint)).trans
          (congrArg (res - ·) hMul)))

/-- Helper: subtracting a positive amount from a positive `Nat` strictly decreases it (`0` axioms). -/
theorem nat_sub_lt_of_pos {r d : Nat} (hr : 0 < r) (hd : 0 < d) : r - d < r :=
  match r, d, hr, hd with
  | r' + 1, d' + 1, _, _ =>
    Nat.lt_of_le_of_lt
      (Eq.subst (motive := fun k => k ≤ r') (Nat.succ_sub_succ r' d').symm (Nat.sub_le r' d'))
      (Nat.lt_succ_self r')

/-- Sharp threshold bound: whenever `n * ((extFlux + upkeep) - maint) > res - fl` in the
subcritical regime with `0 < fl`, the boundary reserve has dissolved strictly below `fl` by step `n`. -/
theorem subcritical_dissolves_of_deficit_exceeds
    {res fl maint extFlux upkeep n : Nat}
    (hPos : 0 < fl) (hLe : maint ≤ extFlux + upkeep)
    (hExc : res - fl < n * ((extFlux + upkeep) - maint)) :
    boundaryIter res maint extFlux upkeep n < fl := by
  have hEq := boundaryIter_subcritical_eq (res := res) hLe n
  refine Eq.subst (motive := fun k => k < fl) hEq.symm ?_
  match Nat.lt_or_ge res fl with
  | .inl hLt =>
    exact Nat.lt_of_le_of_lt (Nat.sub_le res _) hLt
  | .inr hGe =>
    match Nat.lt_or_ge (res - n * ((extFlux + upkeep) - maint)) fl with
    | .inl hDiss => exact hDiss
    | .inr hStill =>
      have hFit : n * ((extFlux + upkeep) - maint) ≤ res :=
        match Nat.lt_or_ge res (n * ((extFlux + upkeep) - maint)) with
        | .inl hOver =>
          have hZero : res - n * ((extFlux + upkeep) - maint) = 0 :=
            sub_eq_zero_of_le (Nat.le_of_lt hOver)
          have hFl0 : fl ≤ 0 := Eq.subst (motive := fun k => fl ≤ k) hZero hStill
          absurd (Nat.lt_of_lt_of_le hPos hFl0) (Nat.lt_irrefl 0)
        | .inr hOk => hOk
      have hAdd : fl + n * ((extFlux + upkeep) - maint) ≤ res :=
        Eq.subst (motive := fun t => t ≤ res) (Nat.add_comm _ fl)
          (Naturals.add_le_of_le_sub hFit hStill)
      have hLeHead : n * ((extFlux + upkeep) - maint) ≤ res - fl :=
        Naturals.le_sub_of_add_le hAdd
      exact absurd hExc (Nat.not_lt_of_ge hLeHead)

/-- **Subcritical Finite-Step Dissolution (`subcritical_boundary_dissolves_in_finite_steps`, `0` axioms):**
Whenever `maint < extFlux + upkeep` and `0 < fl`, every positive reserve strictly decreases in one
step AND the boundary dissolves strictly below `fl` within the explicit step bound `(res - fl) + 1`. -/
theorem subcritical_boundary_dissolves_in_finite_steps
    {res fl maint extFlux upkeep : Nat}
    (hPos : 0 < fl) (hSub : maint < extFlux + upkeep) :
    (∀ r, 0 < r → boundaryNextReserve r maint extFlux upkeep < r) ∧
    boundaryIter res maint extFlux upkeep ((res - fl) + 1) < fl := by
  have hLe : maint ≤ extFlux + upkeep := Nat.le_of_lt hSub
  have hDefPos : 0 < (extFlux + upkeep) - maint := by
    have h1 : maint + 1 ≤ extFlux + upkeep := hSub
    exact Naturals.le_sub_of_add_le h1
  have hStrict : ∀ r, 0 < r → boundaryNextReserve r maint extFlux upkeep < r := fun r hr =>
    Eq.subst (motive := fun k => k < r)
      (boundaryNextReserve_subcritical_eq (res := r) hLe).symm
      (nat_sub_lt_of_pos hr hDefPos)
  have hStepExc : res - fl < ((res - fl) + 1) * ((extFlux + upkeep) - maint) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (res - fl))
      (Nat.le_trans
        (Nat.le_of_eq (Nat.mul_one ((res - fl) + 1)).symm)
        (Nat.mul_le_mul_left ((res - fl) + 1) hDefPos))
  exact ⟨hStrict, subcritical_dissolves_of_deficit_exceeds hPos hLe hStepExc⟩

/-- Explicit concrete witness of subcritical dissolution (`res = 6, fl = 3, maint = 1, extFlux = 2,
upkeep = 1`): reserve drops `6 → 4 → 2 < 3` in 2 steps. -/
theorem subcritical_dissolution_concrete_witness :
    boundaryIter 6 1 2 1 1 = 4 ∧ boundaryIter 6 1 2 1 2 < 3 :=
  ⟨rfl, Nat.lt_succ_self 2⟩

/-! ### 3. Canonical Bridge to `BipolarOpenTower.FourWall.FourWallEnvelope` and `Modal.Gfp` -/

/-- Canonical embedding of an individuated boundary profile with turnaround lag `(lagSteps, lagRate)`
and pooled external draw `pooledDeficit` into `BipolarOpenTower.FourWall.FourWallEnvelope`.
Maps `floor := B.fl`, `reserve := B.res + B.maint`, `coarseDraw := B.extFlux`, and
`ifaceDraw := B.upkeep`. -/
def toFourWallEnvelope (B : BoundaryProfile)
    (lagSteps lagRate pooledDeficit : Nat) : FourWallEnvelope where
  floor := B.fl
  reserve := B.res + B.maint
  coarseDraw := B.extFlux
  ifaceDraw := B.upkeep
  lagSteps := lagSteps
  lagRate := lagRate
  pooledDeficit := pooledDeficit

/-- At zero turnaround lag and zero pooled deficit, the induced four-wall envelope holds iff
`BoundaryMaintained` holds. -/
theorem toFourWallEnvelope_zero_lag_pooled_iff (B : BoundaryProfile) (lagRate : Nat) :
    (toFourWallEnvelope B 0 lagRate 0).withinEnvelope ↔
      BoundaryMaintained B.res B.fl B.maint B.extFlux B.upkeep := by
  have hZero :
      B.fl + B.extFlux + B.upkeep + 0 * lagRate + 0 = B.fl + B.extFlux + B.upkeep :=
    (Nat.add_zero _).trans
      ((congrArg ((B.fl + B.extFlux + B.upkeep) + ·) (Nat.zero_mul lagRate)).trans
        (Nat.add_zero _))
  exact ⟨fun h => Eq.subst (motive := fun t => t ≤ B.res + B.maint) hZero h,
         fun h => Eq.subst (motive := fun t => t ≤ B.res + B.maint) hZero.symm h⟩

/-- Staying inside the canonical four-wall envelope always implies `BoundaryMaintained`. -/
theorem toFourWallEnvelope_within_implies_maintained (B : BoundaryProfile)
    (lagSteps lagRate pooledDeficit : Nat)
    (hEnv : (toFourWallEnvelope B lagSteps lagRate pooledDeficit).withinEnvelope) :
    BoundaryMaintained B.res B.fl B.maint B.extFlux B.upkeep :=
  Naturals.le_of_add_le_right (Naturals.le_of_add_le_right hEnv)

/-- **Individuated Boundary Induces Four-Wall `Modal.Gfp` Certificate
(`individuated_boundary_induces_fourWall_envelope`, `0` axioms):**
Any process whose state-indexed individuated boundaries with lag `(lagSteps, lagRate)` and
pooled net draw `pooledDeficit` preserve the induced `FourWallEnvelope.withinEnvelope` yields
modal closure (`Closed`), eternal `Modal.Gfp` viability, and floor preservation along every
finite `Generative.Trace` via `BipolarOpenTower.FourWall.unified_four_wall_certifies_gfp`. -/
theorem individuated_boundary_induces_fourWall_envelope {X : Type v} {U : Type w}
    (P : Process X U) (prof : X → BoundaryProfile)
    (lagSteps lagRate pooledDeficit : X → Nat)
    (hPos : ∀ x, 0 < (prof x).fl)
    (hInit : ∀ x, (prof x).fl ≤ (prof x).res + (prof x).maint)
    (hStationary : ∀ x u x', P.step x u x' →
      (toFourWallEnvelope (prof x) (lagSteps x) (lagRate x) (pooledDeficit x)).withinEnvelope →
      (toFourWallEnvelope (prof x') (lagSteps x') (lagRate x') (pooledDeficit x')).withinEnvelope) :
    Closed (procStepRel P)
      (fun x => (toFourWallEnvelope (prof x) (lagSteps x) (lagRate x) (pooledDeficit x)).withinEnvelope) ∧
    (∀ x, (toFourWallEnvelope (prof x) (lagSteps x) (lagRate x) (pooledDeficit x)).withinEnvelope →
      Gfp (guardBoxOp (procStepRel P)
        (fun z => (toFourWallEnvelope (prof z) (lagSteps z) (lagRate z) (pooledDeficit z)).floor ≤
          (toFourWallEnvelope (prof z) (lagSteps z) (lagRate z) (pooledDeficit z)).remainingReserve)) x) ∧
    (∀ x x' as,
      (toFourWallEnvelope (prof x) (lagSteps x) (lagRate x) (pooledDeficit x)).withinEnvelope →
      Trace P x as x' →
      (toFourWallEnvelope (prof x') (lagSteps x') (lagRate x') (pooledDeficit x')).floor ≤
        (toFourWallEnvelope (prof x') (lagSteps x') (lagRate x') (pooledDeficit x')).remainingReserve) :=
  unified_four_wall_certifies_gfp P
    (fun x => toFourWallEnvelope (prof x) (lagSteps x) (lagRate x) (pooledDeficit x))
    hPos hInit hStationary

/-! ### 4. Concrete Finite `Type 0` Local Field Witness (Persisting vs. Dissolving Regions) -/

/-- Five-site finite `Type 0` carrier without pre-labeled entity types: two sites on the left
(`pCore`, `pShell`), a shared external bath (`env`), and two sites on the right (`dShell`, `dCore`). -/
inductive LatticeSite : Type where
  | pCore : LatticeSite
  | pShell : LatticeSite
  | env : LatticeSite
  | dShell : LatticeSite
  | dCore : LatticeSite

/-- Boolean adjacency table for `LatticeSite` (explicit cases avoid match-splitter `propext`). -/
def latticeNbrBool (u v : LatticeSite) : Bool :=
  match u with
  | .pCore => match v with | .pShell => true | .pCore => false | .env => false | .dShell => false | .dCore => false
  | .pShell => match v with | .pCore => true | .pShell => false | .env => false | .dShell => false | .dCore => false
  | .env => match v with | .pShell => true | .dShell => true | .pCore => false | .env => false | .dCore => false
  | .dShell => match v with | .dCore => true | .pCore => false | .pShell => false | .env => false | .dShell => false
  | .dCore => match v with | .dShell => true | .pCore => false | .pShell => false | .env => false | .dCore => false

/-- Local directed neighbor relation `u → v` on `LatticeSite`. -/
def latticeNbr (u v : LatticeSite) : Prop :=
  latticeNbrBool u v = true

/-- Strictly local update rule on `LatticeSite → Nat`:
- `pShell` restores `3` against bounded bath flux `natMin (c env) 1` and upkeep `1`;
- `dShell` restores only `1` against bath flux `natMin (c env) 2` and upkeep `1`;
- `pCore` preserves its screened interior reserve; `dCore` tracks its shell `dShell`;
- `env` holds the bath level. -/
def latticeNext (c : LatticeSite → Nat) : LatticeSite → Nat
  | .pCore => c .pCore
  | .pShell => boundaryNextReserve (c .pShell) 3 (CoreHelpers.natMin (c .env) 1) 1
  | .env => c .env
  | .dShell => boundaryNextReserve (c .dShell) 1 (CoreHelpers.natMin (c .env) 2) 1
  | .dCore => CoreHelpers.natMin (c .dCore) (c .dShell)

/-- Proof that `latticeNext` depends at every site `v` solely on its closed neighborhood. -/
theorem latticeNext_local (c₁ c₂ : LatticeSite → Nat) (v : LatticeSite)
    (hLoc : ∀ u, (u = v ∨ latticeNbr u v) → c₁ u = c₂ u) :
    latticeNext c₁ v = latticeNext c₂ v := by
  cases v with
  | pCore =>
    exact hLoc .pCore (.inl rfl)
  | pShell =>
    have hSelf : c₁ .pShell = c₂ .pShell := hLoc .pShell (.inl rfl)
    have hEnv : c₁ .env = c₂ .env := hLoc .env (.inr rfl)
    show boundaryNextReserve (c₁ .pShell) 3 (CoreHelpers.natMin (c₁ .env) 1) 1 =
      boundaryNextReserve (c₂ .pShell) 3 (CoreHelpers.natMin (c₂ .env) 1) 1
    exact (congrArg (fun s => boundaryNextReserve s 3 (CoreHelpers.natMin (c₁ .env) 1) 1) hSelf).trans
      (congrArg (fun e => boundaryNextReserve (c₂ .pShell) 3 (CoreHelpers.natMin e 1) 1) hEnv)
  | env =>
    exact hLoc .env (.inl rfl)
  | dShell =>
    have hSelf : c₁ .dShell = c₂ .dShell := hLoc .dShell (.inl rfl)
    have hEnv : c₁ .env = c₂ .env := hLoc .env (.inr rfl)
    show boundaryNextReserve (c₁ .dShell) 1 (CoreHelpers.natMin (c₁ .env) 2) 1 =
      boundaryNextReserve (c₂ .dShell) 1 (CoreHelpers.natMin (c₂ .env) 2) 1
    exact (congrArg (fun s => boundaryNextReserve s 1 (CoreHelpers.natMin (c₁ .env) 2) 1) hSelf).trans
      (congrArg (fun e => boundaryNextReserve (c₂ .dShell) 1 (CoreHelpers.natMin e 2) 1) hEnv)
  | dCore =>
    have hSelf : c₁ .dCore = c₂ .dCore := hLoc .dCore (.inl rfl)
    have hShell : c₁ .dShell = c₂ .dShell := hLoc .dShell (.inr rfl)
    show CoreHelpers.natMin (c₁ .dCore) (c₁ .dShell) = CoreHelpers.natMin (c₂ .dCore) (c₂ .dShell)
    exact (congrArg (fun a => CoreHelpers.natMin a (c₁ .dShell)) hSelf).trans
      (congrArg (CoreHelpers.natMin (c₂ .dCore)) hShell)

/-- Concrete finite `Type 0` local interaction field on `LatticeSite`. -/
def latticeField : LocalField LatticeSite where
  SiteState := Nat
  nbr := latticeNbr
  step := fun c c' => c' = latticeNext c
  localUpdate := fun c₁ c₂ _ _ v h₁ h₂ hLoc =>
    (congrArg (fun f => f v) h₁).trans
      ((latticeNext_local c₁ c₂ v hLoc).trans (congrArg (fun f => f v) h₂).symm)

/-- Iterated trajectory of `latticeField` from initial configuration `c₀`. -/
def latticeRun (c₀ : LatticeSite → Nat) : Nat → LatticeSite → Nat
  | 0 => c₀
  | n + 1 => latticeNext (latticeRun c₀ n)

/-- Initial field configuration with bath level `2` and initial reserves above floor `3`. -/
def latticeInit : LatticeSite → Nat
  | .pCore => 4
  | .pShell => 4
  | .env => 2
  | .dShell => 5
  | .dCore => 5

/-- Left endogenous region `{pCore, pShell}`. -/
def persistRegion : LatticeSite → Prop
  | .pCore => True
  | .pShell => True
  | .env => False
  | .dShell => False
  | .dCore => False

/-- Right endogenous region `{dCore, dShell}`. -/
def dissolveRegion : LatticeSite → Prop
  | .pCore => False
  | .pShell => False
  | .env => False
  | .dShell => True
  | .dCore => True

theorem latticeRun_env (n : Nat) : latticeRun latticeInit n .env = 2 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem latticeRun_pShell_ge_floor : ∀ n : Nat, 3 ≤ latticeRun latticeInit n .pShell
  | 0 => Nat.le_succ 3
  | n + 1 => by
    have hPrev : 3 ≤ latticeRun latticeInit n .pShell := latticeRun_pShell_ge_floor n
    have hEnv : latticeRun latticeInit n .env = 2 := latticeRun_env n
    have hMin : CoreHelpers.natMin (latticeRun latticeInit n .env) 1 = 1 :=
      (congrArg (fun e => CoreHelpers.natMin e 1) hEnv).trans rfl
    have hCov : CoreHelpers.natMin (latticeRun latticeInit n .env) 1 + 1 ≤ 3 :=
      Eq.subst (motive := fun m => m + 1 ≤ 3) hMin.symm (Nat.le_succ 2)
    exact (individuation_persistence_iff_maintenance_covers_flux (Nat.succ_pos 2)).mpr hCov
      (latticeRun latticeInit n .pShell) hPrev

theorem latticeRun_dShell_step2_lt_floor : latticeRun latticeInit 2 .dShell < 3 :=
  Nat.lt_succ_of_le (Nat.le_succ 1)

/-- Screened endogenous region whose boundary shell persists at or above `fl` forever. -/
def PersistingRegion (S : LatticeSite → Prop) (shell : LatticeSite) (fl : Nat) : Prop :=
  Screens latticeField (Bdy latticeField S) S ∧
  Bdy latticeField S shell ∧
  ∀ n, fl ≤ latticeRun latticeInit n shell

/-- Screened endogenous region whose boundary shell dissolves strictly below `fl` in finite steps. -/
def DissolvingRegion (S : LatticeSite → Prop) (shell : LatticeSite) (fl : Nat) : Prop :=
  Screens latticeField (Bdy latticeField S) S ∧
  Bdy latticeField S shell ∧
  ∃ n, latticeRun latticeInit n shell < fl

/-- **Constructive Individuated Field Witness (`constructive_individuated_field_witness`, `0` axioms):**
The finite `Type 0` local field `latticeField` simultaneously exhibits a screened persisting
individuated region (`persistRegion`, shell `pShell ≥ 3` for all `n`) and a screened dissolving
region (`dissolveRegion`, shell `dShell < 3` by step `2`). -/
theorem constructive_individuated_field_witness :
    PersistingRegion persistRegion .pShell 3 ∧
    DissolvingRegion dissolveRegion .dShell 3 :=
  ⟨⟨bdy_screens_interior latticeField persistRegion,
    ⟨trivial, ⟨.env, fun h => h, rfl⟩⟩,
    latticeRun_pShell_ge_floor⟩,
   ⟨bdy_screens_interior latticeField dissolveRegion,
    ⟨trivial, ⟨.env, fun h => h, rfl⟩⟩,
    ⟨2, latticeRun_dShell_step2_lt_floor⟩⟩⟩

/-! ## Part B — Macro Degree-of-Freedom Emergence (`生/神`, genuine dimension jump) -/

/-! ### 5. Emergent Macro Observable and Inevitable Blindness of Old Dimension -/

/-- Emergent macro degree of freedom: two micro-states `x, y : X` collapse under the
low-dimensional readout `obsOld`, separate under the higher-order collective observable
`obsMacro`, and have disjoint safe actions under `safe : X → A → Prop`. -/
def MacroEmergence {X : Type u} {A : Type v} {Q_old : Type w} {Q_macro : Type z}
    (obsOld : X → Q_old) (obsMacro : X → Q_macro) (safe : X → A → Prop) : Prop :=
  ∃ x y, obsOld x = obsOld y ∧ obsMacro x ≠ obsMacro y ∧ ∀ a : A, ¬ (safe x a ∧ safe y a)

/-- Direct reduction to `Becoming.Kernel.Modal.merged_reads_alike`: on any merged pair
`obsOld x = obsOld y` with disjoint safe actions, no policy `π : Q_old → A` can be safe at both
`x` and `y`. -/
theorem merged_old_refutes_joint_safety
    {X : Type u} {A : Type v} {Q_old : Type w}
    {obsOld : X → Q_old} {safe : X → A → Prop}
    {x y : X} (hSame : obsOld x = obsOld y)
    (hDisj : ∀ a : A, ¬ (safe x a ∧ safe y a))
    (π : Q_old → A) :
    ¬ (safe x (π (obsOld x)) ∧ safe y (π (obsOld y))) :=
  fun ⟨hx, hy⟩ =>
    match merged_reads_alike
      (reads := fun (a : A) (s : X) => safe s a)
      (same := fun (s t : X) => ∃ a : A, safe s a ∧ safe t a)
      (fun w _ _ hs ht => ⟨w, hs, ht⟩)
      (judge := π) hSame hx hy with
    | ⟨a, hsa, hta⟩ => hDisj a ⟨hsa, hta⟩

/-- Policy `π` factoring through `obsOld` alone fails joint safety on an emergent pair separated
by `obsMacro`. -/
def BlindsMacroPair {X : Type u} {A : Type v} {Q_old : Type w} {Q_macro : Type z}
    (obsOld : X → Q_old) (obsMacro : X → Q_macro) (safe : X → A → Prop)
    (π : Q_old → A) : Prop :=
  ∃ x y, obsMacro x ≠ obsMacro y ∧ ¬ (safe x (π (obsOld x)) ∧ safe y (π (obsOld y)))

/-- **Old Dimension Inevitably Blinds Macro Emergence
(`old_dimension_inevitably_blinds_macro_emergence`, `0` axioms):**
Under `MacroEmergence obsOld obsMacro safe`, direct reduction to `Modal.merged_reads_alike`
proves that (1) no globally safe policy factors through `obsOld` alone, and (2) every policy
factoring through `obsOld` fails joint safety on an emergent macro-separated pair. -/
theorem old_dimension_inevitably_blinds_macro_emergence
    {X : Type u} {A : Type v} {Q_old : Type w} {Q_macro : Type z}
    {obsOld : X → Q_old} {obsMacro : X → Q_macro} {safe : X → A → Prop}
    (hEm : MacroEmergence obsOld obsMacro safe) :
    (¬ ∃ π : Q_old → A, ∀ s, safe s (π (obsOld s))) ∧
    (∀ π : Q_old → A, BlindsMacroPair obsOld obsMacro safe π) :=
  match hEm with
  | ⟨x, y, hSame, hDiff, hDisj⟩ =>
    ⟨fun ⟨π, hAll⟩ =>
       merged_old_refutes_joint_safety hSame hDisj π ⟨hAll x, hAll y⟩,
     fun π => ⟨x, y, hDiff, merged_old_refutes_joint_safety hSame hDisj π⟩⟩

/-- Constructive single-branch failure witness when action safety is decidable: every policy
factoring through `obsOld` suffers a concrete unsafe state `s`. -/
theorem old_dimension_forces_branch_failure
    {X : Type u} {A : Type v} {Q_old : Type w} {Q_macro : Type z}
    {obsOld : X → Q_old} {obsMacro : X → Q_macro} {safe : X → A → Prop}
    (hDec : ∀ s a, Decidable (safe s a))
    (hEm : MacroEmergence obsOld obsMacro safe) (π : Q_old → A) :
    ∃ s, ¬ safe s (π (obsOld s)) :=
  match hEm with
  | ⟨x, y, hSame, _, hDisj⟩ =>
    match hDec x (π (obsOld x)) with
    | isFalse hNotX => ⟨x, hNotX⟩
    | isTrue hX =>
      ⟨y, fun hY => merged_old_refutes_joint_safety hSame hDisj π ⟨hX, hY⟩⟩

/-- Lifting the readout from `obsOld` to `fun s => (obsOld s, obsMacro s)` strictly separates
every emergent macro pair that `obsOld` collapsed. -/
theorem lifted_dimension_separates_macro_pair
    {X : Type u} {A : Type v} {Q_old : Type w} {Q_macro : Type z}
    {obsOld : X → Q_old} {obsMacro : X → Q_macro} {safe : X → A → Prop}
    (hEm : MacroEmergence obsOld obsMacro safe) :
    ∃ x y, obsOld x = obsOld y ∧ (obsOld x, obsMacro x) ≠ (obsOld y, obsMacro y) :=
  match hEm with
  | ⟨x, y, hSame, hDiff, _⟩ =>
    ⟨x, y, hSame, fun hPair => hDiff (congrArg Prod.snd hPair)⟩

/-! ### 6. Dimension Lift Four-Wall Restoration vs. Sensing Upkeep -/

/-- Lifted four-wall envelope obtained by moving from `obsOld` to `(obsOld, obsMacro)`:
replaces the coarse blind draw `E.coarseDraw` with `coarseDrawNew` and adds macro sensing
upkeep `deltaIface` to `E.ifaceDraw`. -/
def liftDimensionEnvelope (E : FourWallEnvelope) (coarseDrawNew deltaIface : Nat) :
    FourWallEnvelope where
  floor := E.floor
  reserve := E.reserve
  coarseDraw := coarseDrawNew
  ifaceDraw := E.ifaceDraw + deltaIface
  lagSteps := E.lagSteps
  lagRate := E.lagRate
  pooledDeficit := E.pooledDeficit

/-- Total draw of the lifted envelope decomposes into the post-lift base draw plus `deltaIface`. -/
theorem liftDimensionEnvelope_totalDraw_eq (E : FourWallEnvelope) (coarseDrawNew deltaIface : Nat) :
    (liftDimensionEnvelope E coarseDrawNew deltaIface).totalDraw =
      (coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit) + deltaIface := by
  show coarseDrawNew + (E.ifaceDraw + deltaIface) + E.lagSteps * E.lagRate + E.pooledDeficit =
    (coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit) + deltaIface
  have h1 : coarseDrawNew + (E.ifaceDraw + deltaIface) = (coarseDrawNew + E.ifaceDraw) + deltaIface :=
    (Nat.add_assoc coarseDrawNew E.ifaceDraw deltaIface).symm
  have h2 : ((coarseDrawNew + E.ifaceDraw) + deltaIface) + E.lagSteps * E.lagRate =
      (coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate) + deltaIface :=
    Nat.add_right_comm (coarseDrawNew + E.ifaceDraw) deltaIface (E.lagSteps * E.lagRate)
  have h3 : ((coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate) + deltaIface) + E.pooledDeficit =
      (coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit) + deltaIface :=
    Nat.add_right_comm (coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate) deltaIface E.pooledDeficit
  exact (congrArg (· + E.pooledDeficit) ((congrArg (· + E.lagSteps * E.lagRate) h1).trans h2)).trans h3

/-- **Dimension Lift Restores Four-Wall Cone iff Upkeep Fits
(`dimension_lift_restores_fourWall_iff_upkeep_fits`, `0` axioms):**
Under `E.floor ≤ E.reserve` and post-lift base draw fitting in `E.headroom`, lifting from `obsOld`
to `(obsOld, obsMacro)` restores `(liftDimensionEnvelope E coarseDrawNew deltaIface).withinEnvelope`
iff the added macro sensing upkeep `deltaIface` fits inside the remaining four-wall headroom
`E.headroom - (coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit)`. -/
theorem dimension_lift_restores_fourWall_iff_upkeep_fits
    (E : FourWallEnvelope) (coarseDrawNew deltaIface : Nat)
    (hInit : E.floor ≤ E.reserve)
    (hBaseFits : coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit ≤ E.headroom) :
    (liftDimensionEnvelope E coarseDrawNew deltaIface).withinEnvelope ↔
      deltaIface ≤ E.headroom - (coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit) := by
  have hLiftedInit : (liftDimensionEnvelope E coarseDrawNew deltaIface).floor ≤
      (liftDimensionEnvelope E coarseDrawNew deltaIface).reserve := hInit
  have hTotalEq := liftDimensionEnvelope_totalDraw_eq E coarseDrawNew deltaIface
  refine (unified_four_wall_totalDraw_le_headroom_iff
    (liftDimensionEnvelope E coarseDrawNew deltaIface) hLiftedInit).trans ?_
  refine (Eq.subst
    (motive := fun t => (t ≤ E.headroom) ↔
      ((coarseDrawNew + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit) + deltaIface ≤ E.headroom))
    hTotalEq.symm Iff.rfl).trans ?_
  exact ⟨fun hLe => Naturals.le_sub_of_add_le hLe,
         fun hSub => Naturals.add_le_of_le_sub hBaseFits hSub⟩

/-- Concrete sharpness witness for dimension lifting (`floor = 10, reserve = 20, coarseDraw = 6,
ifaceDraw = 2, lag = 1*2, pooled = 1`): the old dimension breaches (`11 > 10`), lifting to
`coarseDrawNew = 1` restores `withinEnvelope` when `deltaIface = 3 ≤ 4`, yet re-breaches when
`deltaIface = 5 > 4`. -/
theorem dimension_lift_restoration_and_overload_witness :
    ∃ E : FourWallEnvelope,
      ¬ E.withinEnvelope ∧
      (liftDimensionEnvelope E 1 3).withinEnvelope ∧
      ¬ (liftDimensionEnvelope E 1 5).withinEnvelope := by
  let E : FourWallEnvelope :=
    { floor := 10
      reserve := 20
      coarseDraw := 6
      ifaceDraw := 2
      lagSteps := 1
      lagRate := 2
      pooledDeficit := 1 }
  have hOldBreach : ¬ E.withinEnvelope :=
    fun h => Nat.not_lt_of_ge h (Nat.lt_succ_self 20)
  have hRestored : (liftDimensionEnvelope E 1 3).withinEnvelope :=
    Nat.le_succ 19
  have hOverload : ¬ (liftDimensionEnvelope E 1 5).withinEnvelope :=
    fun h => Nat.not_lt_of_ge h (Nat.lt_succ_self 20)
  exact ⟨E, hOldBreach, hRestored, hOverload⟩

/-! ### 7. Unbounded Macro Emergence (`Diagonal.Unfolds` + Finite Library Incompleteness) -/

/-- **Unbounded Macro Emergence — No Final Dimension
(`unbounded_macro_emergence_no_final_dimension`, `0` axioms):**
Joining `Becoming.Kernel.Diagonal.Unfolds`, no finite stage `n` of an open observable unfolding
ever exhausts emergent macro degrees of freedom: every future diagonal observable
`gap shift (obsLib (n + k))` escapes stage `n`, and no later stage `n + 1 + k` collapses back
into stage `n`. -/
theorem unbounded_macro_emergence_no_final_dimension
    {A : Type u} {B : Type v} {same : B → B → Prop} {shift : B → B}
    {obsLib : Nat → A → A → B}
    (U : Unfolds same shift obsLib) (moves : Moves same shift) (n k : Nat) :
    ¬ Says same (obsLib n) (gap shift (obsLib (n + k))) ∧
    ¬ ∀ g, Says same (obsLib (n + 1 + k)) g → Says same (obsLib n) g :=
  ⟨U.gap_new moves n k, U.never_returns moves n k⟩

/-- Constructive witness inhabiting `unbounded_macro_emergence_no_final_dimension` on `Nat → Bool`
via `Becoming.Kernel.Diagonal.unfolding_unfolds`. -/
theorem unbounded_macro_emergence_concrete_unfolding (n k : Nat) :
    ¬ Says Eq (unfolding n) (gap (fun b => !b) (unfolding (n + k))) ∧
    ¬ ∀ g, Says Eq (unfolding (n + 1 + k)) g → Says Eq (unfolding n) g :=
  unbounded_macro_emergence_no_final_dimension unfolding_unfolds flip_moves n k

/-- Strict ascending predicate on a `List Nat` (certifies pairwise distinctness constructively). -/
def StrictlyAscending : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → x < y) ∧ StrictlyAscending xs

/-- Helper: filtering a `StrictlyAscending` list preserves `StrictlyAscending`. -/
theorem strictlyAscending_filter (p : Nat → Bool) :
    ∀ {xs : List Nat}, StrictlyAscending xs → StrictlyAscending (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hHead, hTail⟩ => by
    show StrictlyAscending (match p x with | true => x :: xs.filter p | false => xs.filter p)
    cases p x with
    | false => exact strictlyAscending_filter p hTail
    | true =>
      exact ⟨fun y hy => hHead y (ListTests.mem_filter_iff.mp hy).1,
             strictlyAscending_filter p hTail⟩

/-- Helper: partitioning a list by a boolean predicate `p` and its negation preserves total length. -/
theorem filter_length_add_neg (p : Nat → Bool) :
    ∀ xs : List Nat, (xs.filter p).length + (xs.filter (fun n => !(p n))).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := filter_length_add_neg p xs
    show (match p x with | true => x :: xs.filter p | false => xs.filter p).length +
      (match !(p x) with | true => x :: xs.filter (fun n => !(p n)) | false => xs.filter (fun n => !(p n))).length =
      xs.length + 1
    cases p x with
    | true =>
      show ((xs.filter p).length + 1) + (xs.filter (fun n => !(p n))).length = xs.length + 1
      exact (Nat.add_right_comm (xs.filter p).length 1 _).trans (congrArg (· + 1) ih)
    | false =>
      show (xs.filter p).length + ((xs.filter (fun n => !(p n))).length + 1) = xs.length + 1
      exact (Nat.add_assoc _ _ 1).symm.trans (congrArg (· + 1) ih)

/-- Constructive range `[start, start + 1, ..., start + m - 1]`. -/
def ascendingRange (start : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => start :: ascendingRange (start + 1) m

theorem ascendingRange_length (start : Nat) : ∀ m : Nat, (ascendingRange start m).length = m
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (ascendingRange_length (start + 1) m)

theorem ascendingRange_mem_ge : ∀ {start m y : Nat}, y ∈ ascendingRange start m → start ≤ y
  | _, 0, _, h => nomatch h
  | start, _ + 1, _, .head _ => Nat.le_refl start
  | start, _ + 1, _, .tail _ hTail => Nat.le_trans (Nat.le_succ start) (ascendingRange_mem_ge hTail)

theorem ascendingRange_strictlyAscending : ∀ (start m : Nat), StrictlyAscending (ascendingRange start m)
  | _, 0 => trivial
  | start, m + 1 =>
    ⟨fun _ hy => ascendingRange_mem_ge hy, ascendingRange_strictlyAscending (start + 1) m⟩

/-- Helper: `List.cons` congruence (`0` axioms). -/
theorem list_cons_congr {α : Type} {a b : α} {as bs : List α}
    (hHead : a = b) (hTail : as = bs) : a :: as = b :: bs :=
  (congrArg (fun x => x :: as) hHead).trans (congrArg (fun xs => b :: xs) hTail)

/-- Two distinct members of `xs` that produce identical readings across every observable in `lib`. -/
def MergedPairIn (xs : List Nat) (lib : List (Nat → Bool)) (x y : Nat) : Prop :=
  x ∈ xs ∧ y ∈ xs ∧ x ≠ y ∧ lib.map (fun f => f x) = lib.map (fun f => f y)

/-- Constructive finite-library pigeonhole with membership witnesses: any finite list `lib` of
boolean observables merges two distinct elements of any strictly ascending list `xs` of length
`> 2 ^ lib.length`. -/
theorem finite_library_merges_pair_mem :
    ∀ (lib : List (Nat → Bool)) (xs : List Nat),
      StrictlyAscending xs → 2 ^ lib.length < xs.length →
      ∃ x y : Nat, MergedPairIn xs lib x y
  | [], xs, hAsc, hLen =>
    match xs, hAsc, hLen with
    | [], _, h => absurd h (Nat.not_lt_zero _)
    | [_], _, h => absurd h (Nat.lt_irrefl 1)
    | x :: y :: _, ⟨hHead, _⟩, _ =>
      ⟨x, y, .head _, .tail _ (.head _), Naturals.ne_of_lt (hHead y (.head _)), rfl⟩
  | f :: fs, xs, hAsc, hLen => by
    have hPow : 2 ^ (f :: fs).length = 2 ^ fs.length + 2 ^ fs.length :=
      (Nat.pow_succ 2 fs.length).trans
        ((Nat.mul_comm (2 ^ fs.length) 2).trans (Naturals.two_mul (2 ^ fs.length)))
    have hSum : (xs.filter f).length + (xs.filter (fun n => !(f n))).length = xs.length :=
      filter_length_add_neg f xs
    have hBothLt : 2 ^ fs.length + 2 ^ fs.length <
        (xs.filter f).length + (xs.filter (fun n => !(f n))).length :=
      Eq.subst (motive := fun a => a < (xs.filter f).length + (xs.filter (fun n => !(f n))).length) hPow
        (Eq.subst (motive := fun b => 2 ^ (f :: fs).length < b) hSum.symm hLen)
    match Nat.lt_or_ge (2 ^ fs.length) (xs.filter f).length with
    | .inl hLT =>
      match finite_library_merges_pair_mem fs (xs.filter f) (strictlyAscending_filter f hAsc) hLT with
      | ⟨x, y, hx, hy, hNe, hMap⟩ =>
        have hxF := ListTests.mem_filter_iff.mp hx
        have hyF := ListTests.mem_filter_iff.mp hy
        exact ⟨x, y, hxF.1, hyF.1, hNe, list_cons_congr (hxF.2.trans hyF.2.symm) hMap⟩
    | .inr hGeT =>
      have hLF : 2 ^ fs.length < (xs.filter (fun n => !(f n))).length :=
        match Nat.lt_or_ge (2 ^ fs.length) (xs.filter (fun n => !(f n))).length with
        | .inl hR => hR
        | .inr hGeF => absurd hBothLt (Nat.not_lt_of_ge (Nat.add_le_add hGeT hGeF))
      match finite_library_merges_pair_mem fs (xs.filter (fun n => !(f n)))
          (strictlyAscending_filter _ hAsc) hLF with
      | ⟨x, y, hx, hy, hNe, hMap⟩ =>
        have hxF := ListTests.mem_filter_iff.mp hx
        have hyF := ListTests.mem_filter_iff.mp hy
        have hEqF : f x = f y := by
          cases hfx : f x <;> cases hfy : f y
          · rfl
          · exact Bool.noConfusion ((congrArg (!·) hfy).symm.trans hyF.2)
          · exact Bool.noConfusion ((congrArg (!·) hfx).symm.trans hxF.2)
          · rfl
        exact ⟨x, y, hxF.1, hyF.1, hNe, list_cons_congr hEqF hMap⟩

/-- Constructive finite-library pigeonhole: any finite list `lib` of boolean observables merges
two distinct states from any strictly ascending list `xs` of length `> 2 ^ lib.length`. -/
theorem finite_library_merges_pair
    (lib : List (Nat → Bool)) (xs : List Nat)
    (hAsc : StrictlyAscending xs) (hLen : 2 ^ lib.length < xs.length) :
    ∃ x y : Nat, x ≠ y ∧ lib.map (fun f => f x) = lib.map (fun f => f y) :=
  match finite_library_merges_pair_mem lib xs hAsc hLen with
  | ⟨x, y, _, _, hNe, hMap⟩ => ⟨x, y, hNe, hMap⟩

/-- **Every Finite Observable Library Admits Macro Emergence
(`finite_library_admits_macro_emergence`, `0` axioms):**
For ANY finite library `lib : List (Nat → Bool)` of observables, there constructively exists a
macro observable `obsMacro : Nat → Bool` and safe-action predicate `safe : Nat → Bool → Prop`
forming a genuine `MacroEmergence` split over `fun n => lib.map (fun f => f n)` (so no finite
fixed library of boolean observables ever exhausts macro emergence). -/
theorem finite_library_admits_macro_emergence (lib : List (Nat → Bool)) :
    ∃ (obsMacro : Nat → Bool) (safe : Nat → Bool → Prop),
      MacroEmergence (fun n => lib.map (fun f => f n)) obsMacro safe := by
  have hLen : 2 ^ lib.length < (ascendingRange 0 (2 ^ lib.length + 1)).length :=
    Eq.subst (motive := fun m => 2 ^ lib.length < m)
      (ascendingRange_length 0 (2 ^ lib.length + 1)).symm
      (Nat.lt_succ_self (2 ^ lib.length))
  match finite_library_merges_pair lib (ascendingRange 0 (2 ^ lib.length + 1))
    (ascendingRange_strictlyAscending 0 (2 ^ lib.length + 1)) hLen with
  | ⟨x, y, hNe, hSame⟩ =>
    let obsMacro : Nat → Bool := fun n => Nat.beq n x
    let safe : Nat → Bool → Prop := fun n a => a = obsMacro n
    have hObsX : obsMacro x = true := beq_self x
    have hObsY : obsMacro y = false :=
      match hEq : obsMacro y with
      | false => rfl
      | true => absurd (Nat.eq_of_beq_eq_true hEq).symm hNe
    have hDiff : obsMacro x ≠ obsMacro y :=
      fun h => Bool.noConfusion (hObsX.symm.trans (h.trans hObsY))
    have hDisj : ∀ a : Bool, ¬ (safe x a ∧ safe y a) :=
      fun _ ⟨hx, hy⟩ => hDiff (hx.symm.trans hy)
    exact ⟨obsMacro, safe, x, y, hSame, hDiff, hDisj⟩

/-! ### 8. Non-Entailment of Normative Orientation (`ParamIndep.cannot_entail`) -/

/-- Normative orientation defined strictly outside endogenous individuation and macro emergence. -/
inductive EmergenceOrientation : Type where
  | sustainOpen : EmergenceOrientation
  | closeCapture : EmergenceOrientation

/-- Bundled dynamical system combining an individuated boundary profile with a macro emergence
split, structurally independent of any normative orientation. -/
structure IndividuationEmergenceDynamics : Type 1 where
  X : Type
  A : Type
  Q_old : Type
  Q_macro : Type
  obsOld : X → Q_old
  obsMacro : X → Q_macro
  safe : X → A → Prop
  profile : BoundaryProfile
  emergence : MacroEmergence obsOld obsMacro safe

/-- Concrete constructive inhabitant of `IndividuationEmergenceDynamics` (`0` axioms). -/
def canonicalIndividuationEmergenceDynamics : IndividuationEmergenceDynamics where
  X := Bool
  A := Bool
  Q_old := Unit
  Q_macro := Bool
  obsOld := fun _ => ()
  obsMacro := fun b => b
  safe := fun b a => a = b
  profile := { res := 4, fl := 3, maint := 3, extFlux := 1, upkeep := 1 }
  emergence :=
    ⟨false, true, rfl, fun h => Bool.noConfusion h,
     fun _ ⟨h1, h2⟩ => Bool.noConfusion (h1.symm.trans h2)⟩

/-- **Emergence Does Not Entail Orientation (`emergence_not_entails_orientation`, `0` axioms):**
Any dynamical or structural predicate `P : IndividuationEmergenceDynamics → Prop` satisfied by
some system `D₀` is parameter-independent of `EmergenceOrientation` and therefore cannot entail
`EmergenceOrientation.sustainOpen` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem emergence_not_entails_orientation
    (P : IndividuationEmergenceDynamics → Prop) {D₀ : IndividuationEmergenceDynamics}
    (hD₀ : P D₀) :
    ¬ (∀ (D : IndividuationEmergenceDynamics) (o : EmergenceOrientation),
        P D → o = EmergenceOrientation.sustainOpen) :=
  ParamIndep.cannot_entail
    (D := IndividuationEmergenceDynamics) (V := EmergenceOrientation)
    (law := fun D (_ : EmergenceOrientation) => P D)
    (paramIndep_of_dynamics P)
    (Target := fun o => o = EmergenceOrientation.sustainOpen)
    (d := D₀)
    (v := EmergenceOrientation.sustainOpen)
    (v₀ := EmergenceOrientation.closeCapture)
    hD₀ (fun hEq => EmergenceOrientation.noConfusion hEq)

end UnificationFrontiers.IndividuationEmergence
