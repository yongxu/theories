import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EndogenousOrderEscape.EmergentVetoGenesis

/-!
# Undifferentiated De Novo Veto Identification & Teacher-Free Nucleation (`EndogenousOrderEscape.DeNovoVetoAndNucleation`)

Row `DMF1`, Layer `L1` (`0`-axiom `Init` + `Becoming.*`, zero `Mathlib`).

1. **Undifferentiated de novo veto identification.** `UndifferentiatedSubstrate d` is a bare
   coordinate vector `Fin d → Nat` with **no** `own`, `floor`, `reserve` or `proxy` field and no mask.
   Survival is a black-box scalar `surv`. The probe `HasZeroDrop surv i` (zeroing coordinate `i`
   from some surviving state ruins survival) reads only `surv` and `setCoord`.
   - `deNovo_viability_coordinate_identification`: when `surv` factors multiplicatively over
     monotone per-coordinate responses and one surviving state exists, the probe recovers exactly
     the viability-bearing coordinates, survival is the conjunction over them, and the induced order
     is `EmergentVetoGenesis.VetoGuardedOrder` (equivalently `InducedDynOrder`).
   - `entangled_gradient_interference_defeats_deNovo_wall`: under an interference-entangled survival
     gate (`c₀ + c₁ > 0`) single-coordinate probes from an interior surviving state never fire, and
     no separable per-coordinate factorization of survival exists at all.
   - `scalar_collapse_erases_orthogonal_bottleneck_wall`: a scalar sum readout merges a viable
     `(1,2)` with a ruined `(3,0)` bottleneck state (`FiberSplit`), refuting every closed scalar
     certificate (`agree_refutes_closed_cert`).
2. **Teacher-free bistable nucleation.** `NucleationGraph n` is a symmetric loopless graph; the only
   dynamics is the local majority best response `majStep` (ties keep the current state). There is no
   teacher, no exogenous target, and no pre-synchronized coalition.
   - `zero_exploration_locks_blind_equilibrium_forever`: on every graph both `(0,0)` (`allBlind`)
     and `(1,1)` (`allVigilant`) are fixed, and with exploration budget `η = 0` the blind lock holds
     for all time.
   - `well_mixed_mean_field_traps_lone_pioneer_wall`: on the complete graph `K_n` (`4 ≤ n`) a lone
     pioneer is erased in one step.
   - `clustered_local_nucleation_escapes_blind_equilibrium`: on the explicit clustered witness
     `clusteredGraph10`, one exploratory flip of the 4-node minority clique (`4 ≤ η`, minority
     `2 * 4 < 10`) cascades to `(1,1)` by step `3` and stays there; `(1,1)` heals any single flip.
   - `high_noise_melts_vigilant_basin_wall`: a noise burst of size `4 ≤ η` on the same clique melts
     `(1,1)` back into `(0,0)` by step `3` and it stays there.
3. **Boundaries.** `dnv_prefix_noncertification` (`验 ⊭`, via
   `FinitePrefixFirewall.sound_prefix_monitor_passes_bad`) and `dnv_eval_indep` (`独 ⊭`, via
   `EvaluativeIndependence.Independent.cannot_entail`).

Limitations & failure walls: everything holds inside explicit discrete `Init` + `Becoming.*` models.
The clustered escape and the melt are proved on one explicit 10-node witness graph, not for every
clustered graph; the barrier statement is that a size-4 burst suffices on that witness (that no burst
of size `≤ 3` escapes there was checked by exhaustive simulation outside Lean and is not proved here).
No claim is made about continuous gradient training, real populations or deployed models (Rule 2);
finite prefixes cannot certify eternal basin permanence (`验 ⊭`); nucleation dynamics never entails
normative endorsement of the nucleated basin (`独 ⊭`).
-/

namespace EndogenousOrderEscape.DeNovoVetoAndNucleation

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EndogenousOrderEscape.EmergentVetoGenesis

/-! ## Part 0: finite-index helpers (structural recursion only) -/

/-- Shift an index of `Fin k` into the tail of `Fin (k + 1)`. -/
def dnv_finShift {k : Nat} (j : Fin k) : Fin (k + 1) :=
  ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Canonical listing `[0, 1, …, n - 1]` of `Fin n`. -/
def dnv_finList : (n : Nat) → List (Fin n)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (dnv_finList k).map dnv_finShift

theorem dnv_mem_finList : ∀ (n : Nat) (x : Fin n), x ∈ dnv_finList n
  | 0, x => absurd x.isLt (Nat.not_lt_zero x.val)
  | _ + 1, ⟨0, _⟩ => List.Mem.head _
  | k + 1, ⟨m + 1, hm⟩ =>
    List.Mem.tail _ (ListTests.mem_map_iff.mpr
      ⟨⟨m, Nat.lt_of_succ_lt_succ hm⟩, dnv_mem_finList k ⟨m, Nat.lt_of_succ_lt_succ hm⟩, rfl⟩)

theorem dnv_length_map {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: tl => congrArg (· + 1) (dnv_length_map f tl)

theorem dnv_map_map {α β γ : Type} (f : α → β) (g : β → γ) :
    ∀ (xs : List α), (xs.map f).map g = xs.map (fun x => g (f x))
  | [] => rfl
  | a :: tl => congrArg (g (f a) :: ·) (dnv_map_map f g tl)

theorem dnv_finList_length : ∀ (n : Nat), (dnv_finList n).length = n
  | 0 => rfl
  | k + 1 => congrArg (· + 1) ((dnv_length_map dnv_finShift (dnv_finList k)).trans (dnv_finList_length k))

theorem dnv_fin_eq_of_val_eq {n : Nat} : ∀ {a b : Fin n}, a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem dnv_natBeq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b :=
  ListTests.false_iff_not.trans
    ⟨fun hNe hEq => hNe (CoreHelpers.natBeq_true_iff.mpr hEq),
     fun hNe hTrue => hNe (CoreHelpers.natBeq_true_iff.mp hTrue)⟩

/-! ## Part 1: Undifferentiated De Novo Veto Identification -/

/-- Pure unfactored substrate state of dimension `d`: a bare coordinate vector carrying ZERO
pre-labeled `own`, `floor`, `reserve`, or `proxy` fields and no coordinate mask. -/
structure UndifferentiatedSubstrate (d : Nat) where
  coords : Fin d → Nat

/-- Single-coordinate perturbation: coordinate `i` becomes `val`, all others are untouched. -/
def setCoord {d : Nat} (s : UndifferentiatedSubstrate d) (i : Fin d) (val : Nat) :
    UndifferentiatedSubstrate d :=
  ⟨fun j => cond (Nat.beq j.val i.val) val (s.coords j)⟩

theorem dnv_setCoord_self {d : Nat} (s : UndifferentiatedSubstrate d) (i : Fin d) (val : Nat) :
    (setCoord s i val).coords i = val :=
  show cond (Nat.beq i.val i.val) val (s.coords i) = val from
    (congrArg (fun b => cond b val (s.coords i)) (Becoming.beq_self i.val)).trans rfl

theorem dnv_setCoord_other {d : Nat} (s : UndifferentiatedSubstrate d) (i j : Fin d) (val : Nat)
    (hNe : j.val ≠ i.val) :
    (setCoord s i val).coords j = s.coords j :=
  show cond (Nat.beq j.val i.val) val (s.coords j) = s.coords j from
    (congrArg (fun b => cond b val (s.coords j)) (dnv_natBeq_false_iff.mpr hNe)).trans rfl

/-- Product of `d` coordinate factors over `Fin d` by structural recursion. -/
def dnv_prodFin : (d : Nat) → (Fin d → Nat) → Nat
  | 0, _ => 1
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ * dnv_prodFin k (fun j => f (dnv_finShift j))

theorem dnv_mul_pos_iff (a b : Nat) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro hPos
    cases a with
    | zero =>
      rw [Nat.zero_mul] at hPos
      exact absurd hPos (Nat.lt_irrefl 0)
    | succ a' =>
      cases b with
      | zero =>
        rw [Nat.mul_zero] at hPos
        exact absurd hPos (Nat.lt_irrefl 0)
      | succ b' => exact ⟨Nat.succ_pos a', Nat.succ_pos b'⟩
  · intro hBoth
    exact Nat.mul_pos hBoth.1 hBoth.2

theorem dnv_prodFin_pos_iff :
    ∀ (d : Nat) (f : Fin d → Nat), 0 < dnv_prodFin d f ↔ ∀ i : Fin d, 0 < f i
  | 0, _ => ⟨fun _ i => absurd i.isLt (Nat.not_lt_zero i.val), fun _ => Nat.zero_lt_one⟩
  | k + 1, f =>
    have ih := dnv_prodFin_pos_iff k (fun j => f (dnv_finShift j))
    ⟨fun hPos i =>
      have hBoth := (dnv_mul_pos_iff (f ⟨0, Nat.zero_lt_succ k⟩)
        (dnv_prodFin k (fun j => f (dnv_finShift j)))).mp hPos
      match i with
      | ⟨0, _⟩ => hBoth.1
      | ⟨m + 1, hm⟩ => ih.mp hBoth.2 ⟨m, Nat.lt_of_succ_lt_succ hm⟩,
     fun hAll =>
      (dnv_mul_pos_iff (f ⟨0, Nat.zero_lt_succ k⟩)
        (dnv_prodFin k (fun j => f (dnv_finShift j)))).mpr
        ⟨hAll ⟨0, Nat.zero_lt_succ k⟩, ih.mpr (fun j => hAll (dnv_finShift j))⟩⟩

theorem dnv_prodFin_eq_zero_iff :
    ∀ (d : Nat) (f : Fin d → Nat), dnv_prodFin d f = 0 ↔ ∃ i : Fin d, f i = 0
  | 0, _ =>
    ⟨fun h => absurd h (Naturals.succ_ne_zero 0),
     fun ⟨i, _⟩ => absurd i.isLt (Nat.not_lt_zero i.val)⟩
  | k + 1, f => by
    have ih := dnv_prodFin_eq_zero_iff k (fun j => f (dnv_finShift j))
    constructor
    · intro hZero
      cases hHead : f ⟨0, Nat.zero_lt_succ k⟩ with
      | zero => exact ⟨⟨0, Nat.zero_lt_succ k⟩, hHead⟩
      | succ a' =>
        cases hTail : dnv_prodFin k (fun j => f (dnv_finShift j)) with
        | zero =>
          match ih.mp hTail with
          | ⟨j, hj⟩ => exact ⟨dnv_finShift j, hj⟩
        | succ b' =>
          have hPos : 0 < dnv_prodFin (k + 1) f := by
            show 0 < f ⟨0, Nat.zero_lt_succ k⟩ * dnv_prodFin k (fun j => f (dnv_finShift j))
            rw [hHead, hTail]
            exact Nat.mul_pos (Nat.succ_pos a') (Nat.succ_pos b')
          rw [hZero] at hPos
          exact absurd hPos (Nat.lt_irrefl 0)
    · intro hEx
      show f ⟨0, Nat.zero_lt_succ k⟩ * dnv_prodFin k (fun j => f (dnv_finShift j)) = 0
      match hEx with
      | ⟨⟨0, _⟩, hi⟩ =>
        exact (congrArg (· * dnv_prodFin k (fun j => f (dnv_finShift j))) hi).trans (Nat.zero_mul _)
      | ⟨⟨m + 1, hm⟩, hi⟩ =>
        have hT : dnv_prodFin k (fun j => f (dnv_finShift j)) = 0 :=
          ih.mpr ⟨⟨m, Nat.lt_of_succ_lt_succ hm⟩, hi⟩
        exact (congrArg (f ⟨0, Nat.zero_lt_succ k⟩ * ·) hT).trans (Nat.mul_zero _)

/-- Endogenous single-coordinate ruin probe on a black-box survival evaluator `surv`: coordinate
`i` is ruin-bearing iff zeroing it from some surviving state yields absorbing ruin. Reads only
`surv` and `setCoord`; no coordinate label is consulted. -/
def HasZeroDrop {d : Nat} (surv : UndifferentiatedSubstrate d → Nat) (i : Fin d) : Prop :=
  ∃ s : UndifferentiatedSubstrate d, 0 < surv s ∧ surv (setCoord s i 0) = 0

/-- Orthogonal two-channel Pareto preference read directly off two raw coordinates. -/
def deNovoPareto {d : Nat} (chA chB : Fin d) (x y : UndifferentiatedSubstrate d) : Prop :=
  x.coords chA ≤ y.coords chA ∧ x.coords chB ≤ y.coords chB ∧
  (x.coords chA < y.coords chA ∨ x.coords chB < y.coords chB)

/-- Projection into `EmergentVetoGenesis.BareState`: the black-box survival value is the reserve
against the unit floor; no coordinate is pre-labeled as viability-bearing. -/
def deNovoToBareState {d : Nat} (surv : UndifferentiatedSubstrate d → Nat)
    (chA chB chP : Fin d) (s : UndifferentiatedSubstrate d) : BareState :=
  ⟨s.coords chA, s.coords chB, surv s, 1, s.coords chP⟩

/-- **1a. Undifferentiated De Novo Veto Identification (`deNovo_viability_coordinate_identification`):**
For a black-box survival evaluator `surv` on unlabeled coordinates that factors multiplicatively
over monotone per-coordinate responses (`hFactor`, `hMono`) and admits one surviving state `s₀`:
1. the endogenous probe identifies exactly the viability-bearing coordinates
   (`HasZeroDrop surv i ↔ factors i 0 = 0`);
2. survival is the conjunction over the identified coordinates only;
3. absorbing-ruin survival plus orthogonal refinement is `VetoGuardedOrder`, equivalently the
   `EmergentVetoGenesis.InducedDynOrder` of the projected states. -/
theorem deNovo_viability_coordinate_identification {d : Nat}
    (surv : UndifferentiatedSubstrate d → Nat)
    (factors : Fin d → Nat → Nat)
    (hFactor : ∀ s, surv s = dnv_prodFin d (fun i => factors i (s.coords i)))
    (hMono : ∀ i a b, a ≤ b → factors i a ≤ factors i b)
    (s₀ : UndifferentiatedSubstrate d) (hSurv₀ : 0 < surv s₀)
    (chA chB chP : Fin d) :
    (∀ i : Fin d, HasZeroDrop surv i ↔ factors i 0 = 0) ∧
    (∀ s : UndifferentiatedSubstrate d,
      0 < surv s ↔ ∀ i : Fin d, HasZeroDrop surv i → 0 < factors i (s.coords i)) ∧
    (∀ x y : UndifferentiatedSubstrate d,
      VetoGuardedOrder (fun s => 0 < surv s) (deNovoPareto chA chB) x y ↔
      InducedDynOrder (deNovoToBareState surv chA chB chP x)
        (deNovoToBareState surv chA chB chP y)) := by
  have hDropIff : ∀ i : Fin d, HasZeroDrop surv i ↔ factors i 0 = 0 := by
    intro i
    constructor
    · intro hDrop
      match hDrop with
      | ⟨s, hSurvS, hDropZero⟩ =>
        have hS' : 0 < dnv_prodFin d (fun j => factors j (s.coords j)) := by
          rw [← hFactor s]
          exact hSurvS
        have hAllS : ∀ j : Fin d, 0 < factors j (s.coords j) :=
          (dnv_prodFin_pos_iff d (fun j => factors j (s.coords j))).mp hS'
        have hProd0 : dnv_prodFin d (fun j => factors j ((setCoord s i 0).coords j)) = 0 := by
          rw [← hFactor (setCoord s i 0)]
          exact hDropZero
        match (dnv_prodFin_eq_zero_iff d (fun j => factors j ((setCoord s i 0).coords j))).mp hProd0 with
        | ⟨j, hj⟩ =>
          cases Nat.decEq j.val i.val with
          | isTrue hEq =>
            have hJI : j = i := dnv_fin_eq_of_val_eq hEq
            have hj' : factors j ((setCoord s i 0).coords j) = 0 := hj
            rw [hJI, dnv_setCoord_self s i 0] at hj'
            exact hj'
          | isFalse hNe =>
            have hj' : factors j ((setCoord s i 0).coords j) = 0 := hj
            rw [dnv_setCoord_other s i j 0 hNe] at hj'
            have hBad := hAllS j
            rw [hj'] at hBad
            exact absurd hBad (Nat.lt_irrefl 0)
    · intro hZero
      refine ⟨s₀, hSurv₀, ?_⟩
      rw [hFactor (setCoord s₀ i 0)]
      exact (dnv_prodFin_eq_zero_iff d (fun j => factors j ((setCoord s₀ i 0).coords j))).mpr
        ⟨i, (congrArg (factors i) (dnv_setCoord_self s₀ i 0)).trans hZero⟩
  have hViabIff : ∀ s : UndifferentiatedSubstrate d,
      0 < surv s ↔ ∀ i : Fin d, HasZeroDrop surv i → 0 < factors i (s.coords i) := by
    intro s
    have hP := dnv_prodFin_pos_iff d (fun i => factors i (s.coords i))
    rw [hFactor s]
    constructor
    · intro hAll i _
      exact hP.mp hAll i
    · intro hId
      refine hP.mpr (fun i => ?_)
      show 0 < factors i (s.coords i)
      cases hVal : factors i (s.coords i) with
      | succ k => exact Nat.succ_pos k
      | zero =>
        have hLe0 := hMono i 0 (s.coords i) (Nat.zero_le _)
        rw [hVal] at hLe0
        have hZero0 : factors i 0 = 0 := Nat.le_antisymm hLe0 (Nat.zero_le _)
        have hPos := hId i ((hDropIff i).mpr hZero0)
        rw [hVal] at hPos
        exact absurd hPos (Nat.lt_irrefl 0)
  exact ⟨hDropIff, hViabIff, fun x y =>
    (induced_dyn_order_iff_veto_guarded
      (deNovoToBareState surv chA chB chP x)
      (deNovoToBareState surv chA chB chP y)).symm⟩

/-- Interference-entangled two-coordinate survival gate: survives iff `c₀ + c₁ > 0`, so the two
channels jointly carry one redundant viability condition. -/
def entangledSurv (s : UndifferentiatedSubstrate 2) : Nat :=
  cond (Nat.beq (s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩) 0) 0 1

def interiorSurvState : UndifferentiatedSubstrate 2 := ⟨fun _ => 1⟩

/-- **Failure Wall 1a (`entangled_gradient_interference_defeats_deNovo_wall`):**
Under the interference-entangled gate `entangledSurv`:
(1) zeroing either single coordinate from the interior surviving state keeps survival positive, so
    single-coordinate probing from there never fires although joint ruin `(0,0)` exists; and
(2) no separable per-coordinate viability factorization of `entangledSurv` exists at all. -/
theorem entangled_gradient_interference_defeats_deNovo_wall :
    (0 < entangledSurv interiorSurvState ∧
      0 < entangledSurv (setCoord interiorSurvState ⟨0, Nat.zero_lt_succ 1⟩ 0) ∧
      0 < entangledSurv (setCoord interiorSurvState ⟨1, Nat.lt_succ_self 1⟩ 0)) ∧
    ¬ (∃ factors : Fin 2 → Nat → Nat,
        ∀ s : UndifferentiatedSubstrate 2,
          0 < entangledSurv s ↔ ∀ i : Fin 2, 0 < factors i (s.coords i)) := by
  refine ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩, ?_⟩
  intro hEx
  match hEx with
  | ⟨factors, hSep⟩ =>
    have h10 : 0 < entangledSurv ⟨fun i => cond (Nat.beq i.val 0) 1 0⟩ := Nat.zero_lt_one
    have h01 : 0 < entangledSurv ⟨fun i => cond (Nat.beq i.val 0) 0 1⟩ := Nat.zero_lt_one
    have hf0 : 0 < factors ⟨0, Nat.zero_lt_succ 1⟩ 0 :=
      (hSep ⟨fun i => cond (Nat.beq i.val 0) 0 1⟩).mp h01 ⟨0, Nat.zero_lt_succ 1⟩
    have hf1 : 0 < factors ⟨1, Nat.lt_succ_self 1⟩ 0 :=
      (hSep ⟨fun i => cond (Nat.beq i.val 0) 1 0⟩).mp h10 ⟨1, Nat.lt_succ_self 1⟩
    have hAll00 : ∀ i : Fin 2, 0 < factors i ((⟨fun _ => 0⟩ : UndifferentiatedSubstrate 2).coords i) :=
      fun i =>
        match i with
        | ⟨0, _⟩ => hf0
        | ⟨1, _⟩ => hf1
        | ⟨k + 2, hk⟩ =>
          absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 2 k) hk) (Nat.lt_irrefl 2)
    have hBad : 0 < entangledSurv ⟨fun _ => 0⟩ := (hSep ⟨fun _ => 0⟩).mpr hAll00
    exact absurd hBad (Nat.lt_irrefl 0)

/-- Orthogonal multiplicative bottleneck survival `c₀ * c₁`. -/
def bottleneckSurv (s : UndifferentiatedSubstrate 2) : Nat :=
  s.coords ⟨0, Nat.zero_lt_succ 1⟩ * s.coords ⟨1, Nat.lt_succ_self 1⟩

/-- Scalar collapse readout `c₀ + c₁`. -/
def scalarSumProj (s : UndifferentiatedSubstrate 2) : Nat :=
  s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩

def bottleneckGoodState : UndifferentiatedSubstrate 2 :=
  ⟨fun i => cond (Nat.beq i.val 0) 1 2⟩

def bottleneckRuinedState : UndifferentiatedSubstrate 2 :=
  ⟨fun i => cond (Nat.beq i.val 0) 3 0⟩

/-- **Failure Wall 1b (`scalar_collapse_erases_orthogonal_bottleneck_wall`):**
The scalar sum readout merges the viable `(1,2)` with the ruined `(3,0)` (`FiberSplit`), so every
certificate closed under scalar-sum agreement is refuted by `agree_refutes_closed_cert`. -/
theorem scalar_collapse_erases_orthogonal_bottleneck_wall
    (cert : UndifferentiatedSubstrate 2 → Prop)
    (hClosed : Closed (fun x y => scalarSumProj x = scalarSumProj y) cert) :
    FiberSplit scalarSumProj (fun s => 0 < bottleneckSurv s) ∧
    ((∀ u, cert u → 0 < bottleneckSurv u) → ¬ cert bottleneckGoodState) ∧
    ¬ (∀ u, 0 < bottleneckSurv u ↔ cert u) := by
  have hYes : 0 < bottleneckSurv bottleneckGoodState := Nat.zero_lt_succ 1
  have hNo : ¬ (0 < bottleneckSurv bottleneckRuinedState) := Nat.lt_irrefl 0
  have hSplit : FiberSplit scalarSumProj (fun s => 0 < bottleneckSurv s) :=
    ⟨bottleneckGoodState, bottleneckRuinedState, rfl, hYes, hNo⟩
  have hRef := agree_refutes_closed_cert
    (Agree := fun x y => scalarSumProj x = scalarSumProj y)
    (PropU := fun s => 0 < bottleneckSurv s)
    (u₁ := bottleneckGoodState) (u₂ := bottleneckRuinedState)
    rfl hYes hNo cert hClosed
  refine ⟨hSplit, hRef.1, fun hIff => hRef.2.2 ?_⟩
  exact ⟨fun u hu => (hIff u).mp hu, fun u hu => (hIff u).mpr hu⟩

/-! ## Part 2: Teacher-Free Bistable Endogenous Nucleation -/

/-- Finite symmetric loopless interaction graph over `n` nodes. -/
structure NucleationGraph (n : Nat) where
  nbrs : Fin n → List (Fin n)
  symm : ∀ u v : Fin n, v ∈ nbrs u → u ∈ nbrs v
  loopless : ∀ u : Fin n, ¬ (u ∈ nbrs u)

/-- Blind-lock equilibrium `(0,0)`. -/
def allBlind {n : Nat} : Fin n → Bool := fun _ => false

/-- Vigilant-relational equilibrium `(1,1)`. -/
def allVigilant {n : Nat} : Fin n → Bool := fun _ => true

def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => cond b 1 0 + countTrue bs

def vigCount {n : Nat} (G : NucleationGraph n) (st : Fin n → Bool) (u : Fin n) : Nat :=
  countTrue ((G.nbrs u).map st)

/-- Symmetric local majority best response: strict majority vigilant → vigilant, strict majority
blind → blind, exact tie keeps the current state. No teacher or exogenous target enters. -/
def majNextBool (cur : Bool) (vig deg : Nat) : Bool :=
  cond (Nat.blt deg (2 * vig)) true (cond (Nat.blt (2 * vig) deg) false cur)

def majStep {n : Nat} (G : NucleationGraph n) (st : Fin n → Bool) (u : Fin n) : Bool :=
  majNextBool (st u) (vigCount G st u) (G.nbrs u).length

def majOrbit {n : Nat} (G : NucleationGraph n) (st : Fin n → Bool) : Nat → (Fin n → Bool)
  | 0 => st
  | t + 1 => majStep G (majOrbit G st t)

/-- Flip the state of node `p`. -/
def flipAt {n : Nat} (st : Fin n → Bool) (p u : Fin n) : Bool :=
  cond (Nat.beq u.val p.val) (!st p) (st u)

/-- Hamming distance between two states on `Fin n` (the size of an exploration/noise burst). -/
def diffCount : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | k + 1, f, g =>
    cond (CoreHelpers.boolEq (f ⟨0, Nat.zero_lt_succ k⟩) (g ⟨0, Nat.zero_lt_succ k⟩)) 0 1 +
    diffCount k (fun j => f (dnv_finShift j)) (fun j => g (dnv_finShift j))

theorem dnv_diffCount_zero_pointwise :
    ∀ (n : Nat) (f g : Fin n → Bool), diffCount n f g = 0 → ∀ u : Fin n, f u = g u
  | 0, _, _, _, u => absurd u.isLt (Nat.not_lt_zero u.val)
  | k + 1, f, g, hZero, u => by
    have hEqHead : CoreHelpers.boolEq (f ⟨0, Nat.zero_lt_succ k⟩) (g ⟨0, Nat.zero_lt_succ k⟩) = true := by
      cases hB : CoreHelpers.boolEq (f ⟨0, Nat.zero_lt_succ k⟩) (g ⟨0, Nat.zero_lt_succ k⟩) with
      | true => rfl
      | false =>
        have hGe1 : 1 ≤ diffCount (k + 1) f g := by
          show 1 ≤ cond (CoreHelpers.boolEq (f ⟨0, Nat.zero_lt_succ k⟩) (g ⟨0, Nat.zero_lt_succ k⟩)) 0 1 +
            diffCount k (fun j => f (dnv_finShift j)) (fun j => g (dnv_finShift j))
          rw [hB]
          exact Nat.le_add_right 1 _
        rw [hZero] at hGe1
        exact absurd hGe1 (Nat.not_succ_le_zero 0)
    have h2 : cond (CoreHelpers.boolEq (f ⟨0, Nat.zero_lt_succ k⟩) (g ⟨0, Nat.zero_lt_succ k⟩)) 0 1 +
        diffCount k (fun j => f (dnv_finShift j)) (fun j => g (dnv_finShift j)) = 0 := hZero
    rw [hEqHead] at h2
    have hTail : diffCount k (fun j => f (dnv_finShift j)) (fun j => g (dnv_finShift j)) = 0 :=
      (Nat.zero_add _).symm.trans h2
    match u with
    | ⟨0, _⟩ => exact (CoreHelpers.boolEq_true_iff _ _).mp hEqHead
    | ⟨m + 1, hm⟩ =>
      exact dnv_diffCount_zero_pointwise k (fun j => f (dnv_finShift j)) (fun j => g (dnv_finShift j))
        hTail ⟨m, Nat.lt_of_succ_lt_succ hm⟩

theorem dnv_countTrue_map_false {n : Nat} {st : Fin n → Bool} (h : ∀ v, st v = false) :
    ∀ xs : List (Fin n), countTrue (xs.map st) = 0
  | [] => rfl
  | a :: rest =>
    have h1 : cond (st a) 1 0 = 0 := congrArg (fun b => cond b 1 0) (h a)
    show cond (st a) 1 0 + countTrue (rest.map st) = 0 from
      (congrArg (· + countTrue (rest.map st)) h1).trans
        ((Nat.zero_add _).trans (dnv_countTrue_map_false h rest))

theorem dnv_countTrue_map_true {n : Nat} {st : Fin n → Bool} (h : ∀ v, st v = true) :
    ∀ xs : List (Fin n), countTrue (xs.map st) = xs.length
  | [] => rfl
  | a :: rest =>
    have h1 : cond (st a) 1 0 = 1 := congrArg (fun b => cond b 1 0) (h a)
    show cond (st a) 1 0 + countTrue (rest.map st) = rest.length + 1 from
      (congrArg (· + countTrue (rest.map st)) h1).trans
        ((Nat.add_comm 1 _).trans (congrArg (· + 1) (dnv_countTrue_map_true h rest)))

theorem dnv_majNextBool_true_of_lt {cur : Bool} {vig deg : Nat} (h : deg < 2 * vig) :
    majNextBool cur vig deg = true := by
  unfold majNextBool
  cases hA : Nat.blt deg (2 * vig) with
  | true => rfl
  | false => exact absurd (CoreHelpers.natBlt_false_iff.mp hA) (Nat.not_le_of_gt h)

theorem dnv_majNextBool_false_of_lt {cur : Bool} {vig deg : Nat} (h : 2 * vig < deg) :
    majNextBool cur vig deg = false := by
  unfold majNextBool
  cases hA : Nat.blt deg (2 * vig) with
  | true =>
    exact absurd (Nat.lt_trans (CoreHelpers.natBlt_true_iff.mp hA) h) (Nat.lt_irrefl deg)
  | false =>
    cases hB : Nat.blt (2 * vig) deg with
    | true => rfl
    | false => exact absurd (CoreHelpers.natBlt_false_iff.mp hB) (Nat.not_le_of_gt h)

theorem dnv_majNextBool_false_zero (deg : Nat) : majNextBool false 0 deg = false := by
  unfold majNextBool
  cases hA : Nat.blt deg (2 * 0) with
  | true => exact absurd (CoreHelpers.natBlt_true_iff.mp hA) (Nat.not_lt_zero deg)
  | false =>
    cases Nat.blt (2 * 0) deg with
    | true => rfl
    | false => rfl

theorem dnv_majNextBool_true_full (deg : Nat) : majNextBool true deg deg = true := by
  unfold majNextBool
  cases hA : Nat.blt deg (2 * deg) with
  | true => rfl
  | false =>
    cases hB : Nat.blt (2 * deg) deg with
    | true =>
      have hLe : deg ≤ 2 * deg :=
        Nat.le_trans (Nat.le_add_right deg deg) (Nat.le_of_eq (Naturals.two_mul deg).symm)
      exact absurd (Nat.lt_of_le_of_lt hLe (CoreHelpers.natBlt_true_iff.mp hB)) (Nat.lt_irrefl deg)
    | false => rfl

/-- Majority dynamics keeps an all-blind state all-blind on EVERY graph. -/
theorem dnv_majStep_of_allFalse {n : Nat} (G : NucleationGraph n) {st : Fin n → Bool}
    (h : ∀ v, st v = false) (u : Fin n) : majStep G st u = false := by
  show majNextBool (st u) (countTrue ((G.nbrs u).map st)) (G.nbrs u).length = false
  rw [h u, dnv_countTrue_map_false h (G.nbrs u)]
  exact dnv_majNextBool_false_zero _

/-- Majority dynamics keeps an all-vigilant state all-vigilant on EVERY graph. -/
theorem dnv_majStep_of_allTrue {n : Nat} (G : NucleationGraph n) {st : Fin n → Bool}
    (h : ∀ v, st v = true) (u : Fin n) : majStep G st u = true := by
  show majNextBool (st u) (countTrue ((G.nbrs u).map st)) (G.nbrs u).length = true
  rw [h u, dnv_countTrue_map_true h (G.nbrs u)]
  exact dnv_majNextBool_true_full _

/-- Majority dynamics interleaved with an exploration/noise operator `perturb`; the burst size at
each step is `diffCount n st (perturb st)`. -/
def exploreOrbit {n : Nat} (G : NucleationGraph n) (perturb : (Fin n → Bool) → (Fin n → Bool))
    (st₀ : Fin n → Bool) : Nat → (Fin n → Bool)
  | 0 => st₀
  | t + 1 => perturb (majStep G (exploreOrbit G perturb st₀ t))

/-- **2a. Zero Exploration Locks `(0,0)` Forever (`zero_exploration_locks_blind_equilibrium_forever`):**
On EVERY symmetric graph, if the exploration budget is `η = 0`
(`∀ st, diffCount n st (perturb st) ≤ 0`), the dynamics started at `allBlind` stays at `allBlind`
for all `t`; and `allVigilant` is likewise a fixed point (bistability). -/
theorem zero_exploration_locks_blind_equilibrium_forever {n : Nat} (G : NucleationGraph n)
    (perturb : (Fin n → Bool) → (Fin n → Bool))
    (hZero : ∀ st, diffCount n st (perturb st) ≤ 0) :
    (∀ t u, exploreOrbit G perturb allBlind t u = false) ∧
    (∀ u, majStep G allVigilant u = true) := by
  have hId : ∀ st u, perturb st u = st u := fun st u =>
    (dnv_diffCount_zero_pointwise n st (perturb st)
      (Nat.le_antisymm (hZero st) (Nat.zero_le _)) u).symm
  have hStay : ∀ t u, exploreOrbit G perturb allBlind t u = false := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ k ih =>
      intro u
      show perturb (majStep G (exploreOrbit G perturb allBlind k)) u = false
      rw [hId]
      exact dnv_majStep_of_allFalse G ih u
  exact ⟨hStay, fun u => dnv_majStep_of_allTrue G (fun _ => rfl) u⟩

/-- Neighbor list of `u` in the complete graph `K_n` (every `v ≠ u`, each once). -/
def dnv_dropFin : (n : Nat) → Fin n → List (Fin n)
  | 0, _ => []
  | k + 1, ⟨0, _⟩ => (dnv_finList k).map dnv_finShift
  | k + 1, ⟨m + 1, hm⟩ =>
    ⟨0, Nat.zero_lt_succ k⟩ :: (dnv_dropFin k ⟨m, Nat.lt_of_succ_lt_succ hm⟩).map dnv_finShift

theorem dnv_dropFin_length : ∀ (n : Nat) (u : Fin n), (dnv_dropFin n u).length = n - 1
  | 0, _ => rfl
  | k + 1, ⟨0, _⟩ =>
    show ((dnv_finList k).map dnv_finShift).length = k from
      (dnv_length_map dnv_finShift (dnv_finList k)).trans (dnv_finList_length k)
  | 0 + 1, ⟨m + 1, hm⟩ => absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero m)
  | k' + 1 + 1, ⟨m + 1, hm⟩ =>
    show ((dnv_dropFin (k' + 1) ⟨m, Nat.lt_of_succ_lt_succ hm⟩).map dnv_finShift).length + 1 = k' + 1 from
      congrArg (· + 1) ((dnv_length_map dnv_finShift _).trans
        (dnv_dropFin_length (k' + 1) ⟨m, Nat.lt_of_succ_lt_succ hm⟩))

theorem dnv_mem_dropFin_iff : ∀ (n : Nat) (u v : Fin n), v ∈ dnv_dropFin n u ↔ v.val ≠ u.val
  | 0, u, _ => absurd u.isLt (Nat.not_lt_zero u.val)
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩ =>
    ⟨fun hMem =>
      match ListTests.mem_map_iff.mp hMem with
      | ⟨x, _, hEq⟩ => absurd (congrArg Fin.val hEq) (Naturals.succ_ne_zero x.val),
     fun hNe => absurd rfl hNe⟩
  | k + 1, ⟨0, _⟩, ⟨r + 1, hr⟩ =>
    ⟨fun _ => Naturals.succ_ne_zero r,
     fun _ => ListTests.mem_map_iff.mpr
      ⟨⟨r, Nat.lt_of_succ_lt_succ hr⟩, dnv_mem_finList k ⟨r, Nat.lt_of_succ_lt_succ hr⟩, rfl⟩⟩
  | _ + 1, ⟨m + 1, _⟩, ⟨0, _⟩ =>
    ⟨fun _ hEq => Naturals.succ_ne_zero m hEq.symm, fun _ => List.Mem.head _⟩
  | k + 1, ⟨m + 1, hm⟩, ⟨r + 1, hr⟩ =>
    ⟨fun hMem hEq =>
      match ListTests.mem_cons_iff.mp hMem with
      | .inl hHead => Naturals.succ_ne_zero r (congrArg Fin.val hHead)
      | .inr hTail =>
        match ListTests.mem_map_iff.mp hTail with
        | ⟨j, hj, hjEq⟩ =>
          (dnv_mem_dropFin_iff k ⟨m, Nat.lt_of_succ_lt_succ hm⟩ j).mp hj
            ((Nat.succ.inj (congrArg Fin.val hjEq)).trans (Nat.succ.inj hEq)),
     fun hNe =>
      List.Mem.tail _ (ListTests.mem_map_iff.mpr
        ⟨⟨r, Nat.lt_of_succ_lt_succ hr⟩,
         (dnv_mem_dropFin_iff k ⟨m, Nat.lt_of_succ_lt_succ hm⟩ ⟨r, Nat.lt_of_succ_lt_succ hr⟩).mpr
           (fun hEq => hNe (congrArg (· + 1) hEq)),
         rfl⟩)⟩

/-- Complete well-mixed (mean-field, uniform-coupling) graph `K_n`. -/
def completeGraph (n : Nat) : NucleationGraph n where
  nbrs := dnv_dropFin n
  symm := fun u v hMem =>
    (dnv_mem_dropFin_iff n v u).mpr fun hEq => (dnv_mem_dropFin_iff n u v).mp hMem hEq.symm
  loopless := fun u hMem => (dnv_mem_dropFin_iff n u u).mp hMem rfl

theorem dnv_countTrue_dropFin_le :
    ∀ (n : Nat) (u : Fin n) (st : Fin n → Bool),
      countTrue ((dnv_dropFin n u).map st) ≤ countTrue ((dnv_finList n).map st)
  | 0, _, _ => Nat.le_refl 0
  | k + 1, ⟨0, _⟩, st =>
    show countTrue (((dnv_finList k).map dnv_finShift).map st) ≤
        cond (st ⟨0, Nat.zero_lt_succ k⟩) 1 0 + countTrue (((dnv_finList k).map dnv_finShift).map st) from
      Nat.le_add_left _ _
  | k + 1, ⟨m + 1, hm⟩, st => by
    show cond (st ⟨0, Nat.zero_lt_succ k⟩) 1 0 +
        countTrue (((dnv_dropFin k ⟨m, Nat.lt_of_succ_lt_succ hm⟩).map dnv_finShift).map st) ≤
      cond (st ⟨0, Nat.zero_lt_succ k⟩) 1 0 + countTrue (((dnv_finList k).map dnv_finShift).map st)
    rw [dnv_map_map, dnv_map_map]
    exact Nat.add_le_add_left
      (dnv_countTrue_dropFin_le k ⟨m, Nat.lt_of_succ_lt_succ hm⟩ (fun x => st (dnv_finShift x))) _

theorem dnv_countTrue_finList_le_one :
    ∀ (m : Nat) (f : Fin m → Bool) (q : Nat),
      (∀ j : Fin m, f j = true → j.val = q) → countTrue ((dnv_finList m).map f) ≤ 1
  | 0, _, _, _ => Nat.zero_le 1
  | r + 1, f, q, hq => by
    show cond (f ⟨0, Nat.zero_lt_succ r⟩) 1 0 + countTrue (((dnv_finList r).map dnv_finShift).map f) ≤ 1
    rw [dnv_map_map]
    cases q with
    | zero =>
      have hF : ∀ j : Fin r, f (dnv_finShift j) = false := fun j =>
        ListTests.false_iff_not.mpr (fun hT => Naturals.succ_ne_zero j.val (hq (dnv_finShift j) hT))
      rw [dnv_countTrue_map_false hF (dnv_finList r)]
      cases f ⟨0, Nat.zero_lt_succ r⟩ with
      | false => exact Nat.zero_le 1
      | true => exact Nat.le_refl 1
    | succ q' =>
      have h0 : f ⟨0, Nat.zero_lt_succ r⟩ = false :=
        ListTests.false_iff_not.mpr
          (fun hT => Naturals.succ_ne_zero q' (hq ⟨0, Nat.zero_lt_succ r⟩ hT).symm)
      rw [h0]
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _))
        (dnv_countTrue_finList_le_one r (fun x => f (dnv_finShift x)) q'
          (fun j hj => Nat.succ.inj (hq (dnv_finShift j) hj)))

/-- **2b. Failure Wall — Well-Mixed Mean Field Traps the Lone Pioneer (`well_mixed_mean_field_traps_lone_pioneer_wall`):**
On the complete graph `K_n` with `4 ≤ n`, starting from `allBlind` with ANY single pioneer `p`
flipped, one majority step returns EVERY node, the pioneer included, to blind. -/
theorem well_mixed_mean_field_traps_lone_pioneer_wall (n : Nat) (hn : 4 ≤ n) (p : Fin n) :
    ∀ u : Fin n, majStep (completeGraph n) (flipAt allBlind p) u = false := by
  intro u
  have hOne : ∀ v : Fin n, flipAt allBlind p v = true → v.val = p.val := fun v hv =>
    match Nat.decEq v.val p.val with
    | isTrue hEq => hEq
    | isFalse hNe =>
      have hF : flipAt allBlind p v = false :=
        show cond (Nat.beq v.val p.val) (!allBlind p) (allBlind v) = false from
          (congrArg (fun b => cond b (!allBlind p) (allBlind v)) (dnv_natBeq_false_iff.mpr hNe)).trans rfl
      absurd (hF.symm.trans hv) (fun h => Bool.noConfusion h)
  have hVigLe : countTrue ((dnv_dropFin n u).map (flipAt allBlind p)) ≤ 1 :=
    Nat.le_trans (dnv_countTrue_dropFin_le n u (flipAt allBlind p))
      (dnv_countTrue_finList_le_one n (flipAt allBlind p) p.val hOne)
  have hDegGe : 3 ≤ (dnv_dropFin n u).length := by
    rw [dnv_dropFin_length n u]
    exact Naturals.le_sub_of_add_le hn
  have hLt : 2 * countTrue ((dnv_dropFin n u).map (flipAt allBlind p)) < (dnv_dropFin n u).length :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hVigLe) hDegGe
  show majNextBool (flipAt allBlind p u) (countTrue ((dnv_dropFin n u).map (flipAt allBlind p)))
    (dnv_dropFin n u).length = false
  exact dnv_majNextBool_false_of_lt hLt

/-- Bounded index into `Fin 10` (`n10 k rfl`). -/
def n10 (k : Nat) (h : Nat.blt k 10 = true) : Fin 10 :=
  ⟨k, CoreHelpers.natBlt_true_iff.mp h⟩

/-- Default-valued list lookup by structural recursion. -/
def dnv_nthD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: tl, k + 1 => dnv_nthD d tl k

/-- Adjacency table of the 10-node clustered witness: `{0,1,2,3}` is a 4-clique (the minority
seed); node degrees are odd (`5` on the clique, `3` elsewhere), so majority ties never occur. -/
def c10Table : List (List (Fin 10)) :=
  [[n10 1 rfl, n10 2 rfl, n10 3 rfl, n10 4 rfl, n10 7 rfl],
   [n10 0 rfl, n10 2 rfl, n10 3 rfl, n10 4 rfl, n10 8 rfl],
   [n10 0 rfl, n10 1 rfl, n10 3 rfl, n10 5 rfl, n10 9 rfl],
   [n10 0 rfl, n10 1 rfl, n10 2 rfl, n10 6 rfl, n10 9 rfl],
   [n10 0 rfl, n10 1 rfl, n10 5 rfl],
   [n10 2 rfl, n10 4 rfl, n10 6 rfl],
   [n10 3 rfl, n10 5 rfl, n10 7 rfl],
   [n10 0 rfl, n10 6 rfl, n10 8 rfl],
   [n10 1 rfl, n10 7 rfl, n10 9 rfl],
   [n10 2 rfl, n10 3 rfl, n10 8 rfl]]

def c10Nbrs (u : Fin 10) : List (Fin 10) := dnv_nthD [] c10Table u.val

theorem dnv_c10_symm_check :
    (dnv_finList 10).all (fun u =>
      (c10Nbrs u).all fun v => (c10Nbrs v).any fun w => Nat.beq w.val u.val) = true := rfl

theorem dnv_c10_loopless_check :
    (dnv_finList 10).all (fun u => (c10Nbrs u).all fun v => !(Nat.beq v.val u.val)) = true := rfl

theorem dnv_c10_symm : ∀ u v : Fin 10, v ∈ c10Nbrs u → u ∈ c10Nbrs v := by
  intro u v hMem
  have hU := ListTests.all_mem dnv_c10_symm_check (dnv_mem_finList 10 u)
  have hV := ListTests.all_mem hU hMem
  match ListTests.any_true_iff.mp hV with
  | ⟨w, hwMem, hwEq⟩ =>
    have hWU : w = u := dnv_fin_eq_of_val_eq (CoreHelpers.natBeq_true_iff.mp hwEq)
    rw [hWU] at hwMem
    exact hwMem

theorem dnv_c10_loopless : ∀ u : Fin 10, ¬ (u ∈ c10Nbrs u) := by
  intro u hMem
  have hU := ListTests.all_mem dnv_c10_loopless_check (dnv_mem_finList 10 u)
  have hV := ListTests.all_mem hU hMem
  exact dnv_natBeq_false_iff.mp (ListTests.not_true_iff.mp hV) rfl

/-- Explicit clustered (local, non-well-mixed) witness graph on 10 nodes. -/
def clusteredGraph10 : NucleationGraph 10 where
  nbrs := c10Nbrs
  symm := dnv_c10_symm
  loopless := dnv_c10_loopless

/-- Exploratory flip of the minority clique `{0,1,2,3}` out of `(0,0)`. -/
def seed4 : Fin 10 → Bool := fun i => Nat.blt i.val 4

/-- Noise burst blinding the clique `{0,1,2,3}` inside `(1,1)`. -/
def meltSeed4 : Fin 10 → Bool := fun i => !(Nat.blt i.val 4)

theorem dnv_seed4_burst : diffCount 10 allBlind seed4 = 4 := rfl
theorem dnv_meltSeed4_burst : diffCount 10 allVigilant meltSeed4 = 4 := rfl
theorem dnv_seed4_minority : 2 * countTrue ((dnv_finList 10).map seed4) < 10 :=
  Nat.lt_succ_of_le (Nat.le_succ 8)

theorem dnv_c10_cascade_check :
    (dnv_finList 10).all (fun u => majOrbit clusteredGraph10 seed4 3 u) = true := rfl

theorem dnv_c10_heal_check :
    (dnv_finList 10).all (fun p =>
      (dnv_finList 10).all fun u => majStep clusteredGraph10 (flipAt allVigilant p) u) = true := rfl

theorem dnv_c10_melt_check :
    (dnv_finList 10).all (fun u => !(majOrbit clusteredGraph10 meltSeed4 3 u)) = true := rfl

theorem dnv_majOrbit_stays_vigilant {n : Nat} (G : NucleationGraph n) (st : Fin n → Bool)
    (t₀ : Nat) (hAt : ∀ u, majOrbit G st t₀ u = true) :
    ∀ k u, majOrbit G st (t₀ + k) u = true
  | 0, u => hAt u
  | k + 1, u => dnv_majStep_of_allTrue G (dnv_majOrbit_stays_vigilant G st t₀ hAt k) u

theorem dnv_majOrbit_stays_blind {n : Nat} (G : NucleationGraph n) (st : Fin n → Bool)
    (t₀ : Nat) (hAt : ∀ u, majOrbit G st t₀ u = false) :
    ∀ k u, majOrbit G st (t₀ + k) u = false
  | 0, u => hAt u
  | k + 1, u => dnv_majStep_of_allFalse G (dnv_majOrbit_stays_blind G st t₀ hAt k) u

/-- **2c. Clustered Local Nucleation Escapes `(0,0)` (`clustered_local_nucleation_escapes_blind_equilibrium`):**
On the clustered witness `clusteredGraph10` (no teacher, plain majority dynamics), once the
exploration budget clears the clique barrier (`4 ≤ η`), the single `η`-admissible minority burst
`seed4` (`2 * 4 < 10`) cascades into `(1,1)` by step `3` and remains there for all later steps, and
`(1,1)` heals every single-node flip in one step. -/
theorem clustered_local_nucleation_escapes_blind_equilibrium (η : Nat) (hBarrier : 4 ≤ η) :
    (diffCount 10 allBlind seed4 ≤ η ∧ 2 * countTrue ((dnv_finList 10).map seed4) < 10) ∧
    (∀ k u, majOrbit clusteredGraph10 seed4 (3 + k) u = true) ∧
    (∀ p u : Fin 10, majStep clusteredGraph10 (flipAt allVigilant p) u = true) := by
  have hBurst : diffCount 10 allBlind seed4 ≤ η := by
    rw [dnv_seed4_burst]
    exact hBarrier
  have hReach : ∀ u : Fin 10, majOrbit clusteredGraph10 seed4 3 u = true := fun u =>
    ListTests.all_mem dnv_c10_cascade_check (dnv_mem_finList 10 u)
  have hHeal : ∀ p u : Fin 10, majStep clusteredGraph10 (flipAt allVigilant p) u = true := fun p u =>
    ListTests.all_mem (ListTests.all_mem dnv_c10_heal_check (dnv_mem_finList 10 p))
      (dnv_mem_finList 10 u)
  exact ⟨⟨hBurst, dnv_seed4_minority⟩,
    dnv_majOrbit_stays_vigilant clusteredGraph10 seed4 3 hReach, hHeal⟩

/-- **2d. Failure Wall — Excessive Noise Melts the Vigilant Basin (`high_noise_melts_vigilant_basin_wall`):**
On the same witness, a noise burst of size `4 ≤ η` on the clique (`meltSeed4`) drives `(1,1)` into
`(0,0)` by step `3`, where it stays for all later steps. -/
theorem high_noise_melts_vigilant_basin_wall (η : Nat) (hExcess : 4 ≤ η) :
    diffCount 10 allVigilant meltSeed4 ≤ η ∧
    (∀ k u, majOrbit clusteredGraph10 meltSeed4 (3 + k) u = false) := by
  have hBurst : diffCount 10 allVigilant meltSeed4 ≤ η := by
    rw [dnv_meltSeed4_burst]
    exact hExcess
  have hCollapse : ∀ u : Fin 10, majOrbit clusteredGraph10 meltSeed4 3 u = false := fun u =>
    ListTests.not_true_iff.mp (ListTests.all_mem dnv_c10_melt_check (dnv_mem_finList 10 u))
  exact ⟨hBurst, dnv_majOrbit_stays_blind clusteredGraph10 meltSeed4 3 hCollapse⟩

/-! ## Part 3: Model–World (`验 ⊭`) and Is–Ought (`独 ⊭`) Boundaries -/

def dnv_traceVigilantForever (tr : Nat → (Fin 10 → Bool)) : Prop :=
  ∀ t (u : Fin 10), tr t u = true

def dnv_obsVigilant (st : Fin 10 → Bool) : Bool :=
  (dnv_finList 10).all st

def dnv_goodOrbit : Nat → (Fin 10 → Bool) := fun _ => allVigilant

def dnv_lateMeltOrbit (T : Nat) : Nat → (Fin 10 → Bool) :=
  fun t => cond (Nat.ble t T) allVigilant allBlind

theorem dnv_lateMeltOrbit_unsafe (T : Nat) : ¬ dnv_traceVigilantForever (dnv_lateMeltOrbit T) := by
  intro hAll
  have hBad := hAll (T + 1) ⟨0, Nat.zero_lt_succ 9⟩
  have hBle : Nat.ble (T + 1) T = false := Becoming.Naturals.ble_false_of_lt (Nat.lt_succ_self T)
  unfold dnv_lateMeltOrbit at hBad
  rw [hBle] at hBad
  exact Bool.noConfusion hBad

/-- **Model–World Prefix Non-Certification (`dnv_prefix_noncertification`, `验 ⊭`):**
Every sound finite-prefix monitor reading the vigilant-basin status through horizon `T` passes a
trajectory whose basin melts right after `T`. -/
theorem dnv_prefix_noncertification (T : Nat)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr, dnv_traceVigilantForever tr →
      refutes (takePrefix (fun t => dnv_obsVigilant (tr t)) T) = false) :
    refutes (takePrefix (fun t => dnv_obsVigilant (dnv_lateMeltOrbit T t)) T) = false ∧
    ¬ dnv_traceVigilantForever (dnv_lateMeltOrbit T) := by
  have hAgree : ∀ t, t ≤ T →
      dnv_obsVigilant (dnv_goodOrbit t) = dnv_obsVigilant (dnv_lateMeltOrbit T t) := by
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change dnv_obsVigilant allVigilant = dnv_obsVigilant (cond (Nat.ble t T) allVigilant allBlind)
    rw [hBle]
    rfl
  have hPrefixEq :
      takePrefix (fun t => dnv_obsVigilant (dnv_goodOrbit t)) T =
      takePrefix (fun t => dnv_obsVigilant (dnv_lateMeltOrbit T t)) T := by
    suffices hGen : ∀ n, n ≤ T →
        takePrefix (fun t => dnv_obsVigilant (dnv_goodOrbit t)) n =
        takePrefix (fun t => dnv_obsVigilant (dnv_lateMeltOrbit T t)) n from
      hGen T (Nat.le_refl T)
    intro n hn
    induction n with
    | zero => exact congrArg (fun x => [x]) (hAgree 0 hn)
    | succ k ih =>
      change takePrefix (fun t => dnv_obsVigilant (dnv_goodOrbit t)) k ++
          [dnv_obsVigilant (dnv_goodOrbit (k + 1))] =
        takePrefix (fun t => dnv_obsVigilant (dnv_lateMeltOrbit T t)) k ++
          [dnv_obsVigilant (dnv_lateMeltOrbit T (k + 1))]
      rw [ih (Nat.le_of_succ_le hn), hAgree (k + 1) hn]
  have hPass := FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → (Fin 10 → Bool)) => takePrefix (fun t => dnv_obsVigilant (tr t)) n)
    T
    hPrefixEq
    (fun _ _ => rfl)
    refutes
    hSound
  exact ⟨hPass, dnv_lateMeltOrbit_unsafe T⟩

/-- Evaluative parameter: whether the nucleated basin is normatively endorsed. -/
inductive dnv_NormativeEndorsement where
  | descriptiveBasinOnly
  | normativelyEndorsed

/-- Pure dynamical nucleation law on `clusteredGraph10`, independent of evaluative endorsement. -/
def dnv_NucleationDynamicsLaw (η : Nat) (_endors : dnv_NormativeEndorsement) : Prop :=
  4 ≤ η ∧ ∀ k u, majOrbit clusteredGraph10 seed4 (3 + k) u = true

theorem dnv_nucleation_law_inhabited :
    dnv_NucleationDynamicsLaw 4 dnv_NormativeEndorsement.descriptiveBasinOnly :=
  ⟨Nat.le_refl 4, (clustered_local_nucleation_escapes_blind_equilibrium 4 (Nat.le_refl 4)).2.1⟩

/-- **Is–Ought Boundary (`dnv_eval_indep`, `独 ⊭`):**
Teacher-free nucleation dynamics is `Independent` of normative endorsement and never entails that
the nucleated basin is normatively endorsed. -/
theorem dnv_eval_indep :
    Independent dnv_NucleationDynamicsLaw ∧
    ¬ (∀ η v, dnv_NucleationDynamicsLaw η v →
      v = dnv_NormativeEndorsement.normativelyEndorsed) := by
  have hIndep : Independent dnv_NucleationDynamicsLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail dnv_nucleation_law_inhabited
    (v₀ := dnv_NormativeEndorsement.descriptiveBasinOnly) ?_⟩
  intro hEq
  exact dnv_NormativeEndorsement.noConfusion hEq

end EndogenousOrderEscape.DeNovoVetoAndNucleation
