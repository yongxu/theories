import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.DeadlineCore
import BipolarOpenTower.FourWallUnifiedCone

/-!
# Domain 3 — Spatiality, Locality & Physical Damping (`UnificationFrontiers.SpatialDampingAndLocality`)

AI-written (`dc3_*`, December 2026). Pure `0`-axiom, `Init`-only module depending solely on
precompiled `0`-axiom `Becoming` and `BipolarOpenTower.FourWallUnifiedCone` modules (zero `Mathlib`,
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, `-DwarningAsError=true`).

Formalizes spatiality, finite-speed causal locality, and semi-permeable compartmental damping:
1. **Discrete Spatial Web & Finite-Speed Light Cone (`dc3_SpatialWeb`,
   `dc3_locality_bounds_capture_spread_cone`, `dc3_spatial_compartment_preserves_refugia`):**
   A `dc3_SpatialWeb` equips a patch carrier with a symmetric triangle-inequality metric `dist`,
   positive propagation speed `speed`, and patch `permeability`. Local capture propagation at
   bounded step radius `speed` obeys `dist src p ≤ t * speed`, giving any distant patch `p` a
   strict `dist src p / speed` arrival buffer before capture reaches `p`, which restores refugium
   turnaround margin inside `Becoming.CutAt` and `BipolarOpenTower.FourWall.FourWallEnvelope`.
2. **Metric Collapse vs Spatial Separation (`dc3_zero_distance_collapses_global_commons_wall`,
   `dc3_spatial_vs_collapsed_separation_witness`):**
   Collapsing pairwise distances to `0` (`∀ p q, W.dist p q = 0`) annihilates the `dist / speed`
   turnaround margin for every patch simultaneously (`O(1)` simultaneous global collapse), separated
   from a 3-patch spatial line (`Type 0` witness) where the distant compartment seals in time and
   persists inside `Modal.Gfp`.
3. **Two-Sided Semi-Permeable Corridor (`dc3_zero_permeability_starves_dissipative_patch`,
   `dc3_semipermeable_corridor_iff`):**
   A closed compartment (`permeability = 0`) with internal deficit `localYield < upkeep` starves
   below `floor` in finite steps (`≤ (reserve - floor) / (upkeep - localYield) + 1`), refuting
   `Modal.Gfp`, while excess permeability floods when ambient inflow saturates at `maxInflow`.
   Exact biconditional `dc3_semipermeable_corridor_iff` characterizes sustained patch viability iff
   both the starvation lower bound and the leakage upper bound hold simultaneously.
4. **Both Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`):**
   - `dc3_finite_prefix_cannot_certify_spatial_refugia`: `Becoming.FinitePrefixFirewall` refutes
     any prefix-closed monitor claiming eternal refugium survival from finite spatial logs.
   - `dc3_spatial_locality_not_entails_orientation`: `Becoming.Kernel.Modal.ParamIndep.cannot_entail`
     proves that spatial locality, refugium preservation, and corridor viability never entail
     external normative orientation.

Not proved and outside this formalism (Rule 2 limitations): empirical estimation of physical graph
metrics, propagation speeds, membrane permeabilities, or reserve parameters on biological,
ecological, or socio-technical substrates; eternal certification from finite logs; or derivation
of external normative stances from spatial dynamics.
-/

namespace UnificationFrontiers.SpatialDampingAndLocality

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched
open Becoming.FinitePrefixFirewall
open BipolarOpenTower.FourWall

universe u v

/-! ## Section 1: Spatial Web, Quasi-Metric Bridge & Finite-Speed Capture Cone -/

/-- Discrete spatial web carrying a symmetric graph metric `dist`, positive finite propagation
speed `speed`, and patch-wise compartment `permeability`. -/
structure dc3_SpatialWeb where
  Patch : Type
  dist : Patch → Patch → Nat
  dist_self : ∀ p, dist p p = 0
  dist_symm : ∀ p q, dist p q = dist q p
  dist_tri : ∀ p q r, dist p r ≤ dist p q + dist q r
  speed : Nat
  speed_pos : 0 < speed
  permeability : Patch → Nat

/-- Canonical embedding of `dc3_SpatialWeb.dist` into `Becoming.Kernel.Enriched.QuasiDist`. -/
def dc3_toQuasiDist (W : dc3_SpatialWeb) :
    QuasiDist natOrderedScale W.Patch where
  d := W.dist
  refl := W.dist_self
  tri := W.dist_tri

/-- Local capture propagation assumption: initially only `src` is captured, and each discrete
step advances capture by at most `W.speed` in graph distance `W.dist`. -/
def dc3_BoundedSpeedSpread (W : dc3_SpatialWeb) (src : W.Patch)
    (captured : Nat → W.Patch → Prop) : Prop :=
  (∀ p, captured 0 p → p = src) ∧
  (∀ t q, captured (t + 1) q → ∃ p, captured t p ∧ W.dist p q ≤ W.speed)

theorem dc3_div_mul_le_nat (d s : Nat) (hs : 0 < s) : (d / s) * s ≤ d := by
  have hDecomp := CoreHelpers.div_mod_decomp hs d
  exact Eq.subst (motive := fun n => (d / s) * s ≤ n) hDecomp.1.symm
    (Nat.le_add_right ((d / s) * s) (d % s))

theorem dc3_mul_lt_of_lt_div {t d s : Nat} (hs : 0 < s) (hLt : t < d / s) :
    t * s < d := by
  have hSuccLe : t + 1 ≤ d / s := hLt
  have hMulLe : (t + 1) * s ≤ (d / s) * s := Nat.mul_le_mul_right s hSuccLe
  have hDecompLe : (d / s) * s ≤ d := dc3_div_mul_le_nat d s hs
  have hLtSucc : t * s < (t + 1) * s := by
    have hEq : (t + 1) * s = t * s + s := Nat.succ_mul t s
    have h0 : t * s + 0 < t * s + s := Nat.add_lt_add_left hs (t * s)
    exact Eq.subst (motive := fun r => t * s < r) hEq.symm
      (Eq.subst (motive := fun l => l < t * s + s) (Nat.add_zero (t * s)) h0)
  exact Nat.lt_of_lt_of_le hLtSucc (Nat.le_trans hMulLe hDecompLe)

theorem dc3_capture_dist_bound (W : dc3_SpatialWeb) (src : W.Patch)
    (captured : Nat → W.Patch → Prop) (hSpread : dc3_BoundedSpeedSpread W src captured) :
    ∀ t p, captured t p → W.dist src p ≤ t * W.speed
  | 0, p, h0 => by
    have hEq : p = src := hSpread.1 p h0
    rw [hEq, W.dist_self src, Nat.zero_mul]
    exact Nat.le_refl 0
  | t + 1, q, hNext => by
    match hSpread.2 t q hNext with
    | ⟨p, hp, hStep⟩ =>
      have ih : W.dist src p ≤ t * W.speed := dc3_capture_dist_bound W src captured hSpread t p hp
      have hTri : W.dist src q ≤ W.dist src p + W.dist p q := W.dist_tri src p q
      have hSum : W.dist src p + W.dist p q ≤ t * W.speed + W.speed := Nat.add_le_add ih hStep
      have hMul : t * W.speed + W.speed = (t + 1) * W.speed := (Nat.succ_mul t W.speed).symm
      exact Nat.le_trans hTri (Eq.subst (motive := fun r => W.dist src p + W.dist p q ≤ r) hMul hSum)

/-- **Finite-Speed Causal Locality Cone (`dc3_locality_bounds_capture_spread_cone`, `0` axioms):**
Under finite propagation speed `W.speed`, any captured patch at step `t` obeys `W.dist src p ≤ t * W.speed`,
so every distant patch `p` remains strictly uncaptured at all steps `t < W.dist src p / W.speed`. -/
theorem dc3_locality_bounds_capture_spread_cone
    (W : dc3_SpatialWeb) (src : W.Patch) (captured : Nat → W.Patch → Prop)
    (hSpread : dc3_BoundedSpeedSpread W src captured) (p : W.Patch) :
    (∀ t, captured t p → W.dist src p ≤ t * W.speed) ∧
    (∀ t, t < W.dist src p / W.speed → ¬ captured t p) :=
  ⟨fun t hp => dc3_capture_dist_bound W src captured hSpread t p hp,
   fun t hLt hp =>
     Nat.not_lt_of_ge (dc3_capture_dist_bound W src captured hSpread t p hp)
       (dc3_mul_lt_of_lt_div W.speed_pos hLt)⟩

/-- Refugium compartment state combining local `FourWallEnvelope` with sealing turnaround `tSeal + δ`
protected by the spatial arrival margin `W.dist src p / W.speed`. -/
structure dc3_SpatialRefugium (W : dc3_SpatialWeb) where
  src : W.Patch
  refuge : W.Patch
  captured : Nat → W.Patch → Prop
  envelope : FourWallEnvelope
  deadline : Nat
  detectStep : Nat
  sealDelay : Nat

/-- **Spatial Compartment Preserves Refugia Inside `CutAt` (`dc3_spatial_compartment_preserves_refugia`, `0` axioms):**
When capture spreads at finite speed `W.speed`, a distant refugium patch `R.refuge` whose sealing
turnaround `R.detectStep + R.sealDelay` completes strictly before BOTH the arrival cone
`W.dist R.src R.refuge / W.speed` AND the four-wall `Becoming.CutAt` deadline `R.deadline`
(`R.envelope.lagSteps = R.detectStep + R.sealDelay`) remains uncaptured at sealing completion AND
satisfies `R.envelope.withinEnvelope` (`lag_turnaround_fits_cutAt`), certifying `Modal.Gfp` when
stationary. -/
theorem dc3_spatial_compartment_preserves_refugia
    (W : dc3_SpatialWeb) (R : dc3_SpatialRefugium W)
    (hSpread : dc3_BoundedSpeedSpread W R.src R.captured)
    (hPosFloor : 0 < R.envelope.floor)
    (hInit : R.envelope.floor ≤ R.envelope.reserve)
    (hCut : CutAt (lagReserveViable R.envelope) R.deadline)
    (hSteps : R.envelope.lagSteps = R.detectStep + R.sealDelay)
    (hBeforeArrival : R.detectStep + R.sealDelay < W.dist R.src R.refuge / W.speed)
    (hBeforeCut : R.detectStep + R.sealDelay < R.deadline) :
    ¬ R.captured (R.detectStep + R.sealDelay) R.refuge ∧
    R.envelope.withinEnvelope := by
  have hCone := (dc3_locality_bounds_capture_spread_cone W R.src R.captured hSpread R.refuge).2
    (R.detectStep + R.sealDelay) hBeforeArrival
  have hEnv : R.envelope.withinEnvelope :=
    (lag_turnaround_fits_cutAt R.envelope hPosFloor hInit hCut hSteps).mpr hBeforeCut
  exact ⟨hCone, hEnv⟩

/-- Stationary refugium transitions inside `dc3_SpatialRefugium` induce an eternal `Modal.Gfp`
viability certificate via `BipolarOpenTower.FourWall.unified_four_wall_certifies_gfp`. -/
theorem dc3_spatial_refugium_certifies_gfp {X U : Type}
    (P : Process X U) (env : X → FourWallEnvelope)
    (hPos : ∀ x, 0 < (env x).floor)
    (hInit : ∀ x, (env x).floor ≤ (env x).reserve)
    (hStationary : ∀ x u x', P.step x u x' → (env x).withinEnvelope → (env x').withinEnvelope)
    (x₀ : X) (hStart : (env x₀).withinEnvelope) :
    Gfp (guardBoxOp (procStepRel P) (fun z => (env z).floor ≤ (env z).remainingReserve)) x₀ :=
  (unified_four_wall_certifies_gfp P env hPos hInit hStationary).2.1 x₀ hStart

/-! ## Section 2: Zero-Distance Global Collapse & Spatial Separation Witness -/

/-- When a `dc3_SpatialWeb` collapses all pairwise distances to `0`, every patch's turnaround
margin `W.dist src p / W.speed` vanishes identically to `0`, so every patch's sealing turnaround
`detectStep + sealDelay` with `0 < sealDelay` (or `N ≤ detectStep + sealDelay` inside `CutAt N`)
arrives too late and simultaneous global capture at step `0` hits all patches in `O(1)`. -/
theorem dc3_zero_distance_collapses_global_commons_wall
    (W : dc3_SpatialWeb)
    (hCollapse : ∀ p q : W.Patch, W.dist p q = 0)
    (src : W.Patch)
    (globalCapture : Nat → W.Patch → Prop)
    (hGlobalZero : ∀ p, globalCapture 0 p)
    (env : W.Patch → FourWallEnvelope)
    (hPos : ∀ p, 0 < (env p).floor)
    (hInit : ∀ p, (env p).floor ≤ (env p).reserve)
    {N : Nat} (hCut : ∀ p, CutAt (lagReserveViable (env p)) N)
    (t δ : Nat) (hSteps : ∀ p, (env p).lagSteps = t + δ)
    (hLate : N ≤ t + δ) :
    (∀ p, W.dist src p / W.speed = 0) ∧
    (∀ p, globalCapture 0 p) ∧
    (∀ p, ¬ (env p).withinEnvelope) := by
  have hZeroDiv : 0 / W.speed = 0 :=
    CoreHelpers.div_eq_zero_of_lt W.speed_pos W.speed_pos
  refine ⟨fun p => ?_, hGlobalZero, fun p => ?_⟩
  · rw [hCollapse src p]
    exact hZeroDiv
  · exact lag_late_turnaround_breaches_cutAt (env p) (hPos p) (hInit p) (hCut p) (hSteps p) hLate

/-- Concrete 3-patch spatial line `Fin 3` (`0 — 1 — 2`) with `dist i j = absDiff i j`, `speed = 1`. -/
def dc3_absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem dc3_absDiff_self (a : Nat) : dc3_absDiff a a = 0 := by
  unfold dc3_absDiff
  rw [if_pos (Nat.le_refl a), Nat.sub_self a]

theorem dc3_absDiff_symm (a b : Nat) : dc3_absDiff a b = dc3_absDiff b a := by
  unfold dc3_absDiff
  cases Nat.decLe a b with
  | isTrue hAb =>
    cases Nat.decLe b a with
    | isTrue hBa =>
      have hEq : a = b := Nat.le_antisymm hAb hBa
      rw [if_pos hAb, if_pos hBa, hEq]
    | isFalse hNotBa =>
      rw [if_pos hAb, if_neg hNotBa]
  | isFalse hNotAb =>
    have hBa : b ≤ a := Nat.le_of_lt (Nat.gt_of_not_le hNotAb)
    rw [if_neg hNotAb, if_pos hBa]

theorem dc3_absDiff_tri (a b c : Nat) :
    dc3_absDiff a c ≤ dc3_absDiff a b + dc3_absDiff b c := by
  unfold dc3_absDiff
  cases Nat.decLe a b with
  | isTrue hAb =>
    cases Nat.decLe b c with
    | isTrue hBc =>
      have hAc : a ≤ c := Nat.le_trans hAb hBc
      rw [if_pos hAb, if_pos hBc, if_pos hAc]
      have hEq : (b - a) + (c - b) = c - a := by
        have h1 : a + ((b - a) + (c - b)) = c := by
          calc a + ((b - a) + (c - b))
            _ = (a + (b - a)) + (c - b) := (Nat.add_assoc a (b - a) (c - b)).symm
            _ = b + (c - b) := congrArg (· + (c - b)) (Naturals.add_sub_of_le hAb)
            _ = c := Naturals.add_sub_of_le hBc
        exact ((congrArg (· - a) h1).symm.trans (Naturals.add_sub_cancel_left a ((b - a) + (c - b)))).symm
      exact Nat.le_of_eq hEq.symm
    | isFalse hNotBc =>
      have hCb : c ≤ b := Nat.le_of_lt (Nat.gt_of_not_le hNotBc)
      rw [if_pos hAb, if_neg hNotBc]
      cases Nat.decLe a c with
      | isTrue hAc =>
        rw [if_pos hAc]
        have hLe : c - a ≤ b - a :=
          Naturals.sub_le_of_le_add (Nat.le_trans hCb (CoreHelpers.le_add_sub_self_nat b a))
        exact Nat.le_trans hLe (Nat.le_add_right (b - a) (b - c))
      | isFalse hNotAc =>
        have hCa : c ≤ a := Nat.le_of_lt (Nat.gt_of_not_le hNotAc)
        rw [if_neg hNotAc]
        have hLe : a - c ≤ b - c :=
          Naturals.sub_le_of_le_add (Nat.le_trans hAb (CoreHelpers.le_add_sub_self_nat b c))
        exact Nat.le_trans hLe (Nat.le_add_left (b - c) (b - a))
  | isFalse hNotAb =>
    have hBa : b ≤ a := Nat.le_of_lt (Nat.gt_of_not_le hNotAb)
    cases Nat.decLe b c with
    | isTrue hBc =>
      rw [if_neg hNotAb, if_pos hBc]
      cases Nat.decLe a c with
      | isTrue hAc =>
        rw [if_pos hAc]
        have hLe : c - a ≤ c - b := by
          have h1 : (c - a) + a = c := Naturals.sub_add_cancel hAc
          have h2 : (c - b) + b = c := Naturals.sub_add_cancel hBc
          have h3 : (c - a) + b ≤ (c - a) + a := Nat.add_le_add_left hBa (c - a)
          have h4 : (c - a) + b ≤ (c - b) + b := Eq.subst (motive := fun r => (c - a) + b ≤ r) (h1.trans h2.symm) h3
          exact le_of_add_le_add_right b h4
        exact Nat.le_trans hLe (Nat.le_add_left (c - b) (a - b))
      | isFalse hNotAc =>
        have hCa : c ≤ a := Nat.le_of_lt (Nat.gt_of_not_le hNotAc)
        rw [if_neg hNotAc]
        have hLe : a - c ≤ a - b := by
          have h1 : (a - c) + c = a := Naturals.sub_add_cancel hCa
          have h2 : (a - b) + b = a := Naturals.sub_add_cancel hBa
          have h3 : (a - c) + b ≤ (a - c) + c := Nat.add_le_add_left hBc (a - c)
          have h4 : (a - c) + b ≤ (a - b) + b := Eq.subst (motive := fun r => (a - c) + b ≤ r) (h1.trans h2.symm) h3
          exact le_of_add_le_add_right b h4
        exact Nat.le_trans hLe (Nat.le_add_right (a - b) (c - b))
    | isFalse hNotBc =>
      have hCb : c ≤ b := Nat.le_of_lt (Nat.gt_of_not_le hNotBc)
      have hCa : c ≤ a := Nat.le_trans hCb hBa
      have hNotAc : ¬ a ≤ c := by
        intro hAc
        have hEq : a = b := Nat.le_antisymm (Nat.le_trans hAc hCb) hBa
        exact hNotAb (Nat.le_of_eq hEq)
      rw [if_neg hNotAb, if_neg hNotBc, if_neg hNotAc]
      have hEq : (a - b) + (b - c) = a - c := by
        have h1 : c + ((a - b) + (b - c)) = a := by
          calc c + ((a - b) + (b - c))
            _ = c + ((b - c) + (a - b)) := congrArg (c + ·) (Nat.add_comm (a - b) (b - c))
            _ = (c + (b - c)) + (a - b) := (Nat.add_assoc c (b - c) (a - b)).symm
            _ = b + (a - b) := congrArg (· + (a - b)) (Naturals.add_sub_of_le hCb)
            _ = a := Naturals.add_sub_of_le hBa
        exact ((congrArg (· - c) h1).symm.trans (Naturals.add_sub_cancel_left c ((a - b) + (b - c)))).symm
      exact Nat.le_of_eq hEq.symm

/-- Concrete 3-patch spatial line web (`Patch = Fin 3`, `speed = 1`, `permeability 2 = 2`). -/
def dc3_lineSpatialWeb : dc3_SpatialWeb where
  Patch := Fin 3
  dist := fun p q => dc3_absDiff p.val q.val
  dist_self := fun p => dc3_absDiff_self p.val
  dist_symm := fun p q => dc3_absDiff_symm p.val q.val
  dist_tri := fun p q r => dc3_absDiff_tri p.val q.val r.val
  speed := 1
  speed_pos := Nat.zero_lt_succ 0
  permeability := fun p => if p.val = 2 then 2 else 0

/-- Concrete collapsed-distance web (`Patch = Fin 3`, `dist _ _ = 0`). -/
def dc3_collapsedWeb : dc3_SpatialWeb where
  Patch := Fin 3
  dist := fun _ _ => 0
  dist_self := fun _ => rfl
  dist_symm := fun _ _ => rfl
  dist_tri := fun _ _ _ => Nat.zero_le 0
  speed := 1
  speed_pos := Nat.zero_lt_succ 0
  permeability := fun _ => 0

/-- Unit-step capture cone along `dc3_lineSpatialWeb` starting at `0`. -/
def dc3_lineCapture : Nat → Fin 3 → Prop
  | t, p => p.val ≤ t

theorem dc3_lineCapture_spread :
    dc3_BoundedSpeedSpread dc3_lineSpatialWeb ⟨0, Nat.zero_lt_succ 2⟩ dc3_lineCapture := by
  constructor
  · intro p hp
    cases p with
    | mk v hv =>
      have hv0 : v = 0 := Nat.le_antisymm hp (Nat.zero_le v)
      subst hv0
      rfl
  · intro t q hNext
    cases q with
    | mk v hv =>
      cases v with
      | zero =>
        refine ⟨⟨0, Nat.zero_lt_succ 2⟩, Nat.zero_le t, ?_⟩
        dsimp only [dc3_lineSpatialWeb]
        rw [dc3_absDiff_self]
        exact Nat.zero_le 1
      | succ v' =>
        have hv'Lt : v' < 3 := Nat.lt_trans (Nat.lt_succ_self v') hv
        have hv'Le : v' ≤ t := Nat.le_of_succ_le_succ hNext
        refine ⟨⟨v', hv'Lt⟩, hv'Le, ?_⟩
        dsimp only [dc3_lineSpatialWeb, dc3_absDiff]
        rw [if_pos (Nat.le_succ v'), Naturals.add_sub_cancel_left]
        exact Nat.le_refl 1

/-- Sample `FourWallEnvelope` parametrized by `lagSteps` (`floor = 10`, `reserve = 20`, `lagRate = 2`). -/
def dc3_refugiumEnvelope (lagSteps : Nat) : FourWallEnvelope where
  floor := 10
  reserve := 20
  coarseDraw := 2
  ifaceDraw := 2
  lagSteps := lagSteps
  lagRate := 2
  pooledDeficit := 1

theorem dc3_refugiumEnvelope_cutAt_three :
    CutAt (lagReserveViable (dc3_refugiumEnvelope 1)) 3 := by
  refine ⟨?_, ?_⟩
  · intro hViable
    dsimp only [lagReserveViable, dc3_refugiumEnvelope] at hViable
    exact absurd hViable (Nat.not_le_of_gt (Nat.lt_succ_self 9))
  · intro m hLt
    dsimp only [lagReserveViable, dc3_refugiumEnvelope]
    cases m with
    | zero => exact Nat.le_add_right 10 5
    | succ m' =>
      cases m' with
      | zero => exact Nat.le_add_right 10 3
      | succ m'' =>
        cases m'' with
        | zero => exact Nat.le_add_right 10 1
        | succ m''' => exact absurd hLt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m''')))))

/-- **Spatial vs Collapsed Separation Witness (`dc3_spatial_vs_collapsed_separation_witness`, `0` axioms):**
On the 3-patch spatial line (`speed = 1`), patch `2` has turnaround margin `2 / 1 = 2` so sealing
with `lagSteps = 0 + 1 < 2` keeps patch `2` uncaptured and inside `FourWallEnvelope.withinEnvelope`,
whereas collapsing `dist` to `0` wipes out the margin (`0 / 1 = 0`), allows immediate global
capture at `t = 0`, and under turnaround `lagSteps = 1 + 2 = 3` breaches `FourWallEnvelope` across
all patches simultaneously. -/
theorem dc3_spatial_vs_collapsed_separation_witness :
    let src : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
    let refuge : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
    (dc3_lineSpatialWeb.dist src refuge / dc3_lineSpatialWeb.speed = 2 ∧
     ¬ dc3_lineCapture 1 refuge ∧
     (dc3_refugiumEnvelope 1).withinEnvelope) ∧
    (∀ p : Fin 3, dc3_collapsedWeb.dist src p / dc3_collapsedWeb.speed = 0 ∧
     ¬ (dc3_refugiumEnvelope 3).withinEnvelope) := by
  intro src refuge
  have hDiv2 : dc3_lineSpatialWeb.dist src refuge / dc3_lineSpatialWeb.speed = 2 := by
    dsimp only [dc3_lineSpatialWeb, dc3_absDiff, src, refuge]
    rw [if_pos (Nat.zero_le 2)]
  have hBeforeArr : 0 + 1 < dc3_lineSpatialWeb.dist src refuge / dc3_lineSpatialWeb.speed := by
    rw [hDiv2]
    exact Nat.lt_succ_self 1
  have hRef := dc3_spatial_compartment_preserves_refugia dc3_lineSpatialWeb
    { src := src
      refuge := refuge
      captured := dc3_lineCapture
      envelope := dc3_refugiumEnvelope 1
      deadline := 3
      detectStep := 0
      sealDelay := 1 }
    dc3_lineCapture_spread
    (Nat.succ_pos 9)
    (Nat.le_add_right 10 10)
    dc3_refugiumEnvelope_cutAt_three
    rfl
    hBeforeArr
    (Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2))
  have hCol := dc3_zero_distance_collapses_global_commons_wall dc3_collapsedWeb
    (fun _ _ => rfl) src (fun _ _ => True) (fun _ => trivial)
    (fun _ => dc3_refugiumEnvelope 3)
    (fun _ => Nat.succ_pos 9)
    (fun _ => Nat.le_add_right 10 10)
    (fun _ => dc3_refugiumEnvelope_cutAt_three)
    1 2 (fun _ => rfl) (Nat.le_refl 3)
  exact ⟨⟨hDiv2, hRef.1, hRef.2⟩, fun p => ⟨hCol.1 p, hCol.2.2 p⟩⟩

/-! ## Section 3: Two-Sided Semi-Permeable Corridor & Zero-Permeability Starvation -/

/-- Dissipative patch parameters coupling permeability `κ` to saturating ambient inflow
`natMin (κ * inflowRate) maxInflow` and permeable leakage `κ * leakRate` against internal
`localYield` and `upkeep`. -/
structure dc3_PatchParams where
  floor : Nat
  reserve : Nat
  localYield : Nat
  upkeep : Nat
  inflowRate : Nat
  maxInflow : Nat
  leakRate : Nat

/-- One-step reserve update for a patch operating at permeability `κ`. -/
def dc3_patchStep (P : dc3_PatchParams) (κ r : Nat) : Nat :=
  (r + (P.localYield + CoreHelpers.natMin (κ * P.inflowRate) P.maxInflow)) -
    (P.upkeep + κ * P.leakRate)

/-- `t`-step reserve orbit of a patch starting from `P.reserve` at permeability `κ`. -/
def dc3_patchOrbit (P : dc3_PatchParams) (κ : Nat) : Nat → Nat
  | 0 => P.reserve
  | t + 1 => dc3_patchStep P κ (dc3_patchOrbit P κ t)

/-- Deterministic single-action `Generative.Process` for a patch at permeability `κ`. -/
def dc3_patchProcess (P : dc3_PatchParams) (κ : Nat) : Process Nat Unit :=
  ⟨fun r _ r' => r' = dc3_patchStep P κ r⟩

/-- Patch viability balance at permeability `κ`: inflow plus internal yield covers upkeep plus
permeable leakage (`P.upkeep + κ * P.leakRate ≤ P.localYield + natMin (κ * P.inflowRate) P.maxInflow`). -/
def dc3_PatchViable (P : dc3_PatchParams) (κ : Nat) : Prop :=
  P.upkeep + κ * P.leakRate ≤ P.localYield + CoreHelpers.natMin (κ * P.inflowRate) P.maxInflow

theorem dc3_add_natMin_distrib (a b c : Nat) :
    a + CoreHelpers.natMin b c = CoreHelpers.natMin (a + b) (a + c) := by
  unfold CoreHelpers.natMin
  cases Nat.decLe b c with
  | isTrue hBc =>
    have hAbc : a + b ≤ a + c := Nat.add_le_add_left hBc a
    rw [if_pos hBc, if_pos hAbc]
  | isFalse hNotBc =>
    have hNotAbc : ¬ a + b ≤ a + c := fun h => hNotBc (Naturals.le_of_add_le_add_left h)
    rw [if_neg hNotBc, if_neg hNotAbc]

theorem dc3_le_natMin_iff {x a b : Nat} :
    x ≤ CoreHelpers.natMin a b ↔ x ≤ a ∧ x ≤ b :=
  ⟨fun h => ⟨Nat.le_trans h (CoreHelpers.natMin_le_left a b),
             Nat.le_trans h (CoreHelpers.natMin_le_right a b)⟩,
   fun ⟨ha, hb⟩ => CoreHelpers.le_natMin ha hb⟩

/-- **Exact Two-Sided Semi-Permeable Corridor (`dc3_semipermeable_corridor_iff`, `0` axioms):**
A patch at permeability `κ` sustains its dissipative balance `dc3_PatchViable P κ` **if and only if**:
(1) *Lower starvation corridor:* `P.upkeep + κ * P.leakRate ≤ P.localYield + κ * P.inflowRate`
    (permeability is high enough to cover internal deficit `upkeep - localYield`), AND
(2) *Upper flooding corridor:* `P.upkeep + κ * P.leakRate ≤ P.localYield + P.maxInflow`
    (permeability is low enough that leakage does not exceed saturated ambient supply). -/
theorem dc3_semipermeable_corridor_iff (P : dc3_PatchParams) (κ : Nat) :
    dc3_PatchViable P κ ↔
      (P.upkeep + κ * P.leakRate ≤ P.localYield + κ * P.inflowRate) ∧
      (P.upkeep + κ * P.leakRate ≤ P.localYield + P.maxInflow) := by
  unfold dc3_PatchViable
  rw [dc3_add_natMin_distrib]
  exact dc3_le_natMin_iff

theorem dc3_patchStep_zero_perm_eq_sub (P : dc3_PatchParams) (hDeficit : P.localYield ≤ P.upkeep)
    (r : Nat) :
    dc3_patchStep P 0 r = r - (P.upkeep - P.localYield) := by
  unfold dc3_patchStep
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
  have hMin0 : CoreHelpers.natMin 0 P.maxInflow = 0 := CoreHelpers.natMin_eq_left (Nat.zero_le P.maxInflow)
  rw [hMin0, Nat.add_zero]
  have hDecomp : P.upkeep = P.localYield + (P.upkeep - P.localYield) :=
    (Naturals.add_sub_of_le hDeficit).symm
  calc (r + P.localYield) - P.upkeep
    _ = (r + P.localYield) - (P.localYield + (P.upkeep - P.localYield)) :=
        congrArg ((r + P.localYield) - ·) hDecomp
    _ = ((r + P.localYield) - P.localYield) - (P.upkeep - P.localYield) :=
        (Naturals.sub_sub (r + P.localYield) P.localYield (P.upkeep - P.localYield)).symm
    _ = r - (P.upkeep - P.localYield) :=
        congrArg (· - (P.upkeep - P.localYield)) (Naturals.add_sub_cancel r P.localYield)

theorem dc3_patchOrbit_zero_perm_eq (P : dc3_PatchParams) (hDeficit : P.localYield ≤ P.upkeep) :
    ∀ t : Nat, dc3_patchOrbit P 0 t = P.reserve - t * (P.upkeep - P.localYield)
  | 0 => by
    change P.reserve = P.reserve - 0 * (P.upkeep - P.localYield)
    rw [Nat.zero_mul, Nat.sub_zero]
  | t + 1 => by
    have ih := dc3_patchOrbit_zero_perm_eq P hDeficit t
    change dc3_patchStep P 0 (dc3_patchOrbit P 0 t) = P.reserve - (t + 1) * (P.upkeep - P.localYield)
    rw [dc3_patchStep_zero_perm_eq_sub P hDeficit, ih, Naturals.sub_sub, Nat.succ_mul]

theorem dc3_patchOrbit_trace (P : dc3_PatchParams) (κ : Nat) :
    ∀ t : Nat, ∃ as, Trace (dc3_patchProcess P κ) P.reserve as (dc3_patchOrbit P κ t)
  | 0 => ⟨[], .nil P.reserve⟩
  | t + 1 =>
    match dc3_patchOrbit_trace P κ t with
    | ⟨as, hTr⟩ => ⟨as ++ [()], trace_append_iff.mpr ⟨dc3_patchOrbit P κ t, hTr, .cons rfl (.nil _)⟩⟩

theorem dc3_lt_succ_div_mul {a d : Nat} (hd : 0 < d) : a < (a / d + 1) * d := by
  have hDecomp := CoreHelpers.div_mod_decomp hd a
  rw [Nat.succ_mul]
  have hLt : (a / d) * d + a % d < (a / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((a / d) * d)
  exact Eq.subst (motive := fun n => n < (a / d) * d + d) hDecomp.1.symm hLt

/-- **Zero-Permeability Starvation Wall (`dc3_zero_permeability_starves_dissipative_patch`, `0` axioms):**
When a dissipative patch cannot sustain its internal upkeep alone (`P.localYield < P.upkeep`) and
has positive floor `0 < P.floor`, sealing its boundary completely (`permeability = 0`) causes its
reserve to fall strictly below `P.floor` in at most `tStar := (P.reserve - P.floor) / (P.upkeep - P.localYield) + 1`
steps, refuting eternal `Modal.Gfp` viability. -/
theorem dc3_zero_permeability_starves_dissipative_patch
    (P : dc3_PatchParams) (hFloor : 0 < P.floor) (hDeficit : P.localYield < P.upkeep) :
    let netDrain := P.upkeep - P.localYield
    let tStar := (P.reserve - P.floor) / netDrain + 1
    dc3_patchOrbit P 0 tStar < P.floor ∧
    ¬ Gfp (guardBoxOp (procStepRel (dc3_patchProcess P 0)) (fun r => P.floor ≤ r)) P.reserve := by
  intro netDrain tStar
  have hLe : P.localYield ≤ P.upkeep := Nat.le_of_lt hDeficit
  have hDrainPos : 0 < netDrain :=
    Nat.lt_of_add_lt_add_left
      (Eq.subst (motive := fun r => P.localYield + 0 < r) (Naturals.add_sub_of_le hLe).symm hDeficit)
  have hProdGt : P.reserve - P.floor < tStar * netDrain := dc3_lt_succ_div_mul hDrainPos
  have hOrb : dc3_patchOrbit P 0 tStar = P.reserve - tStar * netDrain :=
    dc3_patchOrbit_zero_perm_eq P hLe tStar
  have hBreach : dc3_patchOrbit P 0 tStar < P.floor := by
    rw [hOrb]
    cases Nat.le_total P.reserve (tStar * netDrain) with
    | inl hZero =>
      rw [Becoming.sub_eq_zero_of_le hZero]
      exact hFloor
    | inr hGe =>
      have hSumLt : P.reserve < tStar * netDrain + P.floor := by
        cases Nat.le_total P.floor P.reserve with
        | inl hFl =>
          have hAdd := Nat.add_lt_add_right hProdGt P.floor
          exact Eq.subst (motive := fun n => n < tStar * netDrain + P.floor)
            (Naturals.sub_add_cancel hFl) hAdd
        | inr hFl =>
          have hPos : 0 < tStar * netDrain :=
            Nat.lt_of_le_of_lt (Nat.zero_le (P.reserve - P.floor)) hProdGt
          have h2 : P.floor < tStar * netDrain + P.floor :=
            Eq.subst (motive := fun n => n < tStar * netDrain + P.floor) (Nat.zero_add P.floor)
              (Nat.add_lt_add_right hPos P.floor)
          exact Nat.lt_of_le_of_lt hFl h2
      have hAddLt : (P.reserve - tStar * netDrain) + tStar * netDrain < P.floor + tStar * netDrain := by
        rw [Naturals.sub_add_cancel hGe, Nat.add_comm P.floor (tStar * netDrain)]
        exact hSumLt
      exact Nat.lt_of_add_lt_add_right hAddLt
  refine ⟨hBreach, fun hGfp => ?_⟩
  have hReach : ∃ as, Trace (dc3_patchProcess P 0) P.reserve as (dc3_patchOrbit P 0 tStar) :=
    dc3_patchOrbit_trace P 0 tStar
  have hSafe : P.floor ≤ dc3_patchOrbit P 0 tStar :=
    (gfp_step_viability (dc3_patchProcess P 0) (fun r => P.floor ≤ r) P.reserve).mp hGfp
      (dc3_patchOrbit P 0 tStar) hReach
  exact Nat.not_lt_of_ge hSafe hBreach

/-- Sustained `Modal.Gfp` patch persistence whenever `dc3_PatchViable P κ` holds and `P.floor ≤ P.reserve`. -/
theorem dc3_semipermeable_viable_certifies_gfp
    (P : dc3_PatchParams) (κ : Nat)
    (hInit : P.floor ≤ P.reserve) (hViable : dc3_PatchViable P κ) :
    Gfp (guardBoxOp (procStepRel (dc3_patchProcess P κ)) (fun r => P.floor ≤ r)) P.reserve := by
  refine (gfp_step_viability_iff_cert (dc3_patchProcess P κ) (fun r => P.floor ≤ r) P.reserve).mpr ?_
  refine ⟨fun r => P.floor ≤ r, hInit, fun _ h => h, ?_⟩
  intro r _ r' hStep hr
  rw [hStep]
  unfold dc3_patchStep
  have hNonDec : r ≤ (r + (P.localYield + CoreHelpers.natMin (κ * P.inflowRate) P.maxInflow)) -
      (P.upkeep + κ * P.leakRate) :=
    Naturals.le_sub_of_add_le
      (Nat.add_comm (P.upkeep + κ * P.leakRate) r ▸ Nat.add_le_add_left hViable r)
  exact Nat.le_trans hr hNonDec

/-- Concrete `Type 0` patch profile demonstrating the exact two-sided semi-permeable corridor:
`κ = 0` starves, `κ = 2` clears `dc3_PatchViable` and certifies `Modal.Gfp`, and `κ = 6` floods. -/
def dc3_samplePatch : dc3_PatchParams where
  floor := 5
  reserve := 8
  localYield := 1
  upkeep := 4
  inflowRate := 4
  maxInflow := 8
  leakRate := 1

theorem dc3_samplePatch_corridor_witness :
    ¬ dc3_PatchViable dc3_samplePatch 0 ∧
    dc3_PatchViable dc3_samplePatch 2 ∧
    Gfp (guardBoxOp (procStepRel (dc3_patchProcess dc3_samplePatch 2))
      (fun r => dc3_samplePatch.floor ≤ r)) dc3_samplePatch.reserve ∧
    ¬ dc3_PatchViable dc3_samplePatch 6 := by
  have hZero : ¬ dc3_PatchViable dc3_samplePatch 0 := by
    intro hV
    have hLow := ((dc3_semipermeable_corridor_iff dc3_samplePatch 0).mp hV).1
    dsimp only [dc3_samplePatch] at hLow
    exact Nat.not_le_of_gt (Nat.lt_succ_self 1) (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))) hLow)
  have hMid : dc3_PatchViable dc3_samplePatch 2 := by
    refine (dc3_semipermeable_corridor_iff dc3_samplePatch 2).mpr ⟨?_, ?_⟩
    · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3))))))
    · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3))))))
  have hGfp : Gfp (guardBoxOp (procStepRel (dc3_patchProcess dc3_samplePatch 2))
      (fun r => dc3_samplePatch.floor ≤ r)) dc3_samplePatch.reserve :=
    dc3_semipermeable_viable_certifies_gfp dc3_samplePatch 2
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3))))))
      hMid
  have hHigh : ¬ dc3_PatchViable dc3_samplePatch 6 := by
    intro hV
    have hUp := ((dc3_semipermeable_corridor_iff dc3_samplePatch 6).mp hV).2
    dsimp only [dc3_samplePatch] at hUp
    exact Nat.not_le_of_gt (Nat.lt_succ_self 9) hUp
  exact ⟨hZero, hMid, hGfp, hHigh⟩

/-! ## Section 4: Both Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Finite `n`-step prefix of a spatial refugium reserve trajectory `Nat → Nat`. -/
def dc3_spatialPrefix : Nat → (Nat → Nat) → List Nat
  | 0, tr => [tr 0]
  | n + 1, tr => tr (n + 1) :: dc3_spatialPrefix n tr

/-- Eternally viable refugium reserve trace (`reserve = 20`). -/
def dc3_safeRefugiumTrace : Nat → Nat := fun _ => 20

/-- Delayed-breach spatial trace identical to `dc3_safeRefugiumTrace` through step `T`, then
collapsing to `0` at `T + 1`. -/
def dc3_delayedCollapseTrace (T : Nat) : Nat → Nat :=
  fun t => if t ≤ T then 20 else 0

theorem dc3_spatialPrefix_eq (T : Nat) :
    ∀ n, n ≤ T → dc3_spatialPrefix n dc3_safeRefugiumTrace =
      dc3_spatialPrefix n (dc3_delayedCollapseTrace T)
  | 0, hLe => by
    dsimp only [dc3_spatialPrefix, dc3_safeRefugiumTrace, dc3_delayedCollapseTrace]
    rw [if_pos hLe]
  | n + 1, hLe => by
    dsimp only [dc3_spatialPrefix, dc3_safeRefugiumTrace, dc3_delayedCollapseTrace]
    rw [if_pos hLe]
    exact congrArg (20 :: ·) (dc3_spatialPrefix_eq T n (Nat.le_trans (Nat.le_succ n) hLe))

/-- **Model–World / Finite-Prefix Boundary (`dc3_finite_prefix_cannot_certify_spatial_refugia`,
`0` axioms, `验 ⊭`):**
For every finite prefix horizon `T`, no prefix-closed classifier `clf : List Nat → Prop` can be both
complete and sound for eternal refugium survival `∀ t, 10 ≤ tr t` (via `FinitePrefixFirewall`). -/
theorem dc3_finite_prefix_cannot_certify_spatial_refugia (T : Nat) (clf : List Nat → Prop) :
    ((∀ tr, clf (dc3_spatialPrefix T tr) → ∀ t, 10 ≤ tr t) →
      ¬ clf (dc3_spatialPrefix T dc3_safeRefugiumTrace)) ∧
    ¬ ((∀ tr, (∀ t, 10 ≤ tr t) → clf (dc3_spatialPrefix T tr)) ∧
       (∀ tr, clf (dc3_spatialPrefix T tr) → ∀ t, 10 ≤ tr t)) := by
  have hGood : ∀ t, 10 ≤ dc3_safeRefugiumTrace t :=
    fun _ => Nat.le_add_left 10 10
  have hBad : ¬ ∀ t, 10 ≤ dc3_delayedCollapseTrace T t := by
    intro hAll
    have hStep : 10 ≤ dc3_delayedCollapseTrace T (T + 1) := hAll (T + 1)
    dsimp only [dc3_delayedCollapseTrace] at hStep
    rw [if_neg (Nat.not_succ_le_self T)] at hStep
    exact Nat.not_succ_le_zero 9 hStep
  have hClosed : Closed (fun a b => dc3_spatialPrefix T a = dc3_spatialPrefix T b)
      (fun tr => clf (dc3_spatialPrefix T tr)) :=
    prefix_factored_closed dc3_spatialPrefix T clf
  have hRef := agree_refutes_exact_classifier
    (Agree := fun a b => dc3_spatialPrefix T a = dc3_spatialPrefix T b)
    (TailProp := fun tr => ∀ t, 10 ≤ tr t)
    (dc3_spatialPrefix_eq T T (Nat.le_refl T)) hGood hBad
    (fun tr => clf (dc3_spatialPrefix T tr)) hClosed
  exact ⟨hRef.1, hRef.2.2⟩

/-- External normative stance independent of spatial damping dynamics (`独 ⊭`). -/
inductive dc3_Orientation : Type where
  | preserveRefugia
  | exploitCommons

/-- Bundled spatial locality + corridor witness state (`Type 0`). -/
structure dc3_SpatialDynamicsWitness where
  envelope : FourWallEnvelope
  patch : dc3_PatchParams
  kappa : Nat

def dc3_HoldsSpatialCorridor (w : dc3_SpatialDynamicsWitness) : Prop :=
  w.envelope.withinEnvelope ∧ dc3_PatchViable w.patch w.kappa

def dc3_canonicalSpatialWitness : dc3_SpatialDynamicsWitness where
  envelope := dc3_refugiumEnvelope 1
  patch := dc3_samplePatch
  kappa := 2

theorem dc3_canonicalSpatialWitness_holds :
    dc3_HoldsSpatialCorridor dc3_canonicalSpatialWitness :=
  ⟨dc3_spatial_vs_collapsed_separation_witness.1.2.2,
   dc3_samplePatch_corridor_witness.2.1⟩

/-- **Normative Non-Entailment Boundary (`dc3_spatial_locality_not_entails_orientation`,
`0` axioms, `独 ⊭`):**
Spatial locality, refugium preservation, and semi-permeable corridor viability are `ParamIndep`
of `dc3_Orientation` and never entail `dc3_Orientation.preserveRefugia` via `ParamIndep.cannot_entail`. -/
theorem dc3_spatial_locality_not_entails_orientation :
    ¬ (∀ (w : dc3_SpatialDynamicsWitness) (o : dc3_Orientation),
        dc3_HoldsSpatialCorridor w → o = dc3_Orientation.preserveRefugia) :=
  ParamIndep.cannot_entail
    (D := dc3_SpatialDynamicsWitness) (V := dc3_Orientation)
    (paramIndep_of_dynamics dc3_HoldsSpatialCorridor)
    (Target := fun o => o = dc3_Orientation.preserveRefugia)
    (d := dc3_canonicalSpatialWitness)
    (v := dc3_Orientation.preserveRefugia)
    (v₀ := dc3_Orientation.exploitCommons)
    dc3_canonicalSpatialWitness_holds
    (fun hEq => dc3_Orientation.noConfusion hEq)

end UnificationFrontiers.SpatialDampingAndLocality
