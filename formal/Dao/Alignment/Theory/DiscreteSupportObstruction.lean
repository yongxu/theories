import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries

set_option genInjectivity false

/-!
# Discrete multi-coordinate support obstruction

**Main theorem.** `discreteProjectedRecoveryVsGuardedFailure`: Under the stated discrete growth conditions, a state that recovers in the projected orbit can fail once the coordinate floor is enforced.

Built on (`Init` + `Dao.Core.*` only, `set_option genInjectivity false`,
zero `funext`, zero `Classical`, no `sorry`) distillation
and upgrade of the discrete countermodel core of `MarketGenerativity.lean` and
`FiniteSupportObstruction.lean`:

## Part I — Non-Substitutable Multi-Coordinate Support Vectors (`n ≥ 2`)
* `averageAboveFloorHidesCoordinateBreach`: for every `n ≥ 2` and `L > 0`, a support vector
  can keep aggregate stock strictly above `n * L` while breaching a specific coordinate `< L`
  (anti-scalar aggregation).

## Part II — All-Time Excluded Non-Essential Harm + Evaluative Non-Entailment (`独 ⊭`)
* Upgrades archived single-step `MarketGenerativity.lean:L504-516` to full all-time
  `guardedHistory` and `ViabilityKernel`:
  `excludedNonEssentialHarmPersistsAllTimes` proves that when a coordinate `j₁` has
  `essential j₁ = false` and starts below its floor, the guarded process remains inside
  `ViabilityKernel` while coordinate `j₁` stays breached at every time `t : Nat`, **given** that
  each single step preserves both facts (`hPresOk`, `hPresHarm`). The proof is induction on these.
* `essentialDesignationNotEntailedByDynamics`: instantiates
  `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` (`独 ⊭`), proving that the stock
  dynamics alone do not entail which coordinates must be designated `essential`.

## Part III — Liquidity Timing Wall
* `liquidityTimingWallBlocksActivation`: when `budget < fee ≤ budget + levy`, current-period
  corrective activation is blocked even though post-levy capacity covers the fee.

## Part IV — Cross-Scale Discrete Finite-Support Obstruction (Repaired Quantifiers & Anti-Stagnation)
* **Explicit scope (scope limit):** time-varying corrective controls `ctrl : Nat → Ctrl` are
  restricted to internal adjustments with **no exogenous stock injection** and **no direct
  `x = 0` entry**.
* `discreteProjectedRecoveryVsGuardedFailure`: for every finite initial stock `C₀ ≥ L`,
  growth rate `p / q > 1`, low-maintenance threshold `a / b ∈ (0, 1)`, landing target
  `aL / bL ∈ (a / b, 1]`, and low-maintenance net drain `Δ > 0`, letting
  `N := (C₀ - L) / Δ + 1`, there exist discrete scale and seed `(S, u_c, u₀)` satisfying:
  1. exact ratio `b * u_c = a * S` and positive seed `0 < u₀ ≤ S`,
  2. anti-stagnation `q ≤ u₀ * (p - q)` (so integer truncation never stalls the projected orbit),
  3. repaired power bound `u₀ * p^N ≤ u_c * q^N`,
  such that on the **same** positive initial state `(S, u₀, C₀)`:
  - (i) the unguarded projected orbit reaches `Landing` in finite time;
  - (ii) under **every** admissible time-varying control sequence `ctrl : Nat → Ctrl`, the
    actual guarded history terminates (`none`) by step `k ≤ N` (`∃ k ≤ N`) and fails
    `ViabilityKernel`;
  - (iii) **if** every step from a state with `u > u_c` and stock `≥ L` keeps both conditions, then
    the same initial stock `C₀` paired with high seed `u_hi = S` stays in `ViabilityKernel`. This
    one-step preservation is assumed, not derived from the growth and drain laws.
* `noUniformPulseHorizonDiscrete`: cross-scale quantifier (`∀ N, ∃ S u_c u₀, ...`) proving no
  fixed horizon `N` lands every positive seed across scales.
-/

namespace Dao.Alignment.Theory.DiscreteSupportObstruction

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries

/-! ## 0. `Nat` Power & Multiplication Helpers -/

private theorem natPowPos {x : Nat} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => Nat.succ_pos 0
  | n + 1 => Nat.mul_pos (natPowPos hx n) hx

private theorem natPowMonoBase {a b : Nat} (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (natPowMonoBase hab n) hab

private theorem natPowAdd (a : Nat) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one (a ^ m)).symm
  | n + 1 => by
    change a ^ ((m + n) + 1) = a ^ m * (a ^ n * a)
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [natPowAdd a m n, mulAssocNat]

private theorem mulLtMulRight {a b v : Nat} (hlt : a < b) (hv : 0 < v) : a * v < b * v := by
  rw [Nat.mul_comm a v, Nat.mul_comm b v]
  exact Nat.mul_lt_mul_of_pos_left hlt hv

private theorem leOfMulLeMulRight {a b v : Nat} (hv : 0 < v) (h : a * v ≤ b * v) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hle => exact hle
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact Nat.le_of_eq heq.symm
    | inr hlt => exact absurd (mulLtMulRight hlt hv) (Nat.not_lt_of_le h)

private theorem divMulLeSelf (a q : Nat) (hq : 0 < q) : q * (a / q) ≤ a := by
  have hd := (divModDecomp hq a).1
  calc
    q * (a / q) = (a / q) * q := Nat.mul_comm q (a / q)
    _ ≤ (a / q) * q + a % q := Nat.le_add_right ((a / q) * q) (a % q)
    _ = a := hd.symm

private theorem leDivOfMulLe {k a q : Nat} (hq : 0 < q) (h : q * k ≤ a) : k ≤ a / q := by
  have h1 : (q * k) / q ≤ a / q := divMonoNat h q
  have h2 : (q * k) / q = k := by
    have h0 := divMulAddOfLt hq hq k
    rw [Nat.add_zero] at h0
    exact h0
  exact h2 ▸ h1

/-! ## Part I — Multi-Coordinate Non-Substitutable Support Vectors (`n ≥ 2`) -/

/-- Sum of coordinates `0 .. n - 1` of a support vector `stock : Nat → Nat`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, stock => sumTo n stock + stock n

theorem elemLeSumTo : ∀ {n j : Nat} (stock : Nat → Nat), j < n → stock j ≤ sumTo n stock
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, stock, h => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl heq =>
      subst j
      exact Nat.le_add_left (stock n) (sumTo n stock)
    | inr hlt =>
      exact Nat.le_trans (elemLeSumTo stock hlt) (Nat.le_add_right (sumTo n stock) (stock n))

/-- **Aggregate Stock Above `n * L` Hides a Single-Coordinate Floor Breach (`DE-20`):**
for every `n ≥ 2` and positive floor `L > 0`, there exist a support vector and coordinate
`j₀ < n` with total stock strictly exceeding `n * L` while `stock j₀ < L`. -/
theorem averageAboveFloorHidesCoordinateBreach {n L : Nat} (hn : 2 ≤ n) (hL : 0 < L) :
    ∃ (stock : Nat → Nat) (j₀ : Nat),
      j₀ < n ∧ n * L < sumTo n stock ∧ stock j₀ < L := by
  let stock : Nat → Nat := fun i => if i = 0 then 0 else n * L + 1
  refine ⟨stock, 0, Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn, ?_, ?_⟩
  · have h1Lt : 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hn
    have hAt1 : stock 1 = n * L + 1 := by
      change (if (1 : Nat) = 0 then 0 else n * L + 1) = n * L + 1
      exact iteNeg' (succNeZero 0)
    have hLe : n * L + 1 ≤ sumTo n stock := hAt1 ▸ elemLeSumTo stock h1Lt
    exact hLe
  · have hAt0 : stock 0 = 0 := rfl
    exact hAt0.symm ▸ hL

/-! ## Part II — All-Time Excluded Non-Essential Harm & Evaluative Non-Entailment (`独 ⊭`) -/

/-- Guard checks only coordinates designated `essential j = true`. -/
def GuardedOk (n : Nat) (essential : Nat → Bool) (floor stock : Nat → Nat) : Prop :=
  ∀ j, j < n → essential j = true → floor j ≤ stock j

/-- Process guarded solely by `GuardedOk n essential floor`. -/
def guardedSupportProcess (n : Nat) (essential : Nat → Bool) (floor : Nat → Nat)
    (nextStock : (Nat → Nat) → (Nat → Nat)) : Process (Nat → Nat) Unit where
  step s _ t := GuardedOk n essential floor s ∧ t = nextStock s

/-- Iterated multi-coordinate stock history. -/
def guardedHistory (nextStock : (Nat → Nat) → (Nat → Nat)) (s₀ : Nat → Nat) :
    Nat → (Nat → Nat)
  | 0 => s₀
  | t + 1 => nextStock (guardedHistory nextStock s₀ t)

/-- **Excluded Non-Essential Harm Persists Across All Times (`excludedNonEssentialHarmPersistsAllTimes`):**
upgrades archived single-step `MarketGenerativity.lean:L504-516` to all times `t : Nat` and full
`ViabilityKernel`. When `essential j₁ = false` and each step preserves both the guard (`hPresOk`)
and the breach (`hPresHarm`), the guarded process stays inside `ViabilityKernel` while coordinate
`j₁` stays below `floor j₁` at every step `t`. -/
theorem excludedNonEssentialHarmPersistsAllTimes
    (n : Nat) (essential : Nat → Bool) (floor : Nat → Nat)
    (nextStock : (Nat → Nat) → (Nat → Nat)) (s₀ : Nat → Nat)
    (j₁ : Nat) (_hj₁ : j₁ < n) (_hExcl : essential j₁ = false)
    (hInitOk : GuardedOk n essential floor s₀)
    (hPresOk : ∀ s, GuardedOk n essential floor s → GuardedOk n essential floor (nextStock s))
    (hInitHarm : s₀ j₁ < floor j₁)
    (hPresHarm : ∀ s, s j₁ < floor j₁ → nextStock s j₁ < floor j₁) :
    ViabilityKernel (guardedSupportProcess n essential floor nextStock)
        (GuardedOk n essential floor) s₀ ∧
    (∀ t : Nat,
      GuardedOk n essential floor (guardedHistory nextStock s₀ t) ∧
      guardedHistory nextStock s₀ t j₁ < floor j₁) := by
  have hCert : ViabilityCert (guardedSupportProcess n essential floor nextStock)
      (GuardedOk n essential floor) (GuardedOk n essential floor) :=
    ⟨fun _ h => h, fun _ _ _ ⟨hOk, hEq⟩ _ => hEq.symm ▸ hPresOk _ hOk⟩
  have hAll : ∀ t : Nat,
      GuardedOk n essential floor (guardedHistory nextStock s₀ t) ∧
      guardedHistory nextStock s₀ t j₁ < floor j₁ := by
    intro t
    induction t with
    | zero => exact ⟨hInitOk, hInitHarm⟩
    | succ t ih => exact ⟨hPresOk _ ih.1, hPresHarm _ ih.2⟩
  exact ⟨hCert.kernel hInitOk, hAll⟩

/-- Concrete `#[]` witness for `excludedNonEssentialHarmPersistsAllTimes` for any `n ≥ 2, L > 0`. -/
theorem excludedNonEssentialHarmWitness {n L : Nat} (hn : 2 ≤ n) (hL : 0 < L) :
    let essential : Nat → Bool := fun j => Nat.beq j 0
    let floor : Nat → Nat := fun _ => L
    let nextStock : (Nat → Nat) → (Nat → Nat) := fun s => s
    let s₀ : Nat → Nat := fun j => if j = 0 then L else 0
    ViabilityKernel (guardedSupportProcess n essential floor nextStock)
        (GuardedOk n essential floor) s₀ ∧
    (∀ t : Nat,
      GuardedOk n essential floor (guardedHistory nextStock s₀ t) ∧
      guardedHistory nextStock s₀ t 1 < floor 1) := by
  let essential : Nat → Bool := fun j => Nat.beq j 0
  let floor : Nat → Nat := fun _ => L
  let nextStock : (Nat → Nat) → (Nat → Nat) := fun s => s
  let s₀ : Nat → Nat := fun j => if j = 0 then L else 0
  have hInitOk : GuardedOk n essential floor s₀ := by
    intro j _ hEss
    have hj0 : j = 0 := natBeqTrueIff.mp hEss
    subst j
    exact Nat.le_refl L
  have hInitHarm : s₀ 1 < floor 1 := by
    change (if (1 : Nat) = 0 then L else 0) < L
    rw [iteNeg' (succNeZero 0)]
    exact hL
  exact excludedNonEssentialHarmPersistsAllTimes n essential floor nextStock s₀ 1
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hn) rfl
    hInitOk (fun _ h => h) hInitHarm (fun _ h => h)

/-- **Essential-Coordinate Designation Is Not Entailed by Dynamics (`独 ⊭`):**
directly instantiates `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`: a dynamical survival
law over `Dyn := ((Nat → Nat) → (Nat → Nat)) × (Nat → Nat)` that depends only on the stock
trajectory cannot entail designating coordinate `1` as `essential`. -/
theorem essentialDesignationNotEntailedByDynamics (L : Nat) :
    let Dyn := ((Nat → Nat) → (Nat → Nat)) × (Nat → Nat)
    let dynLaw : Dyn → (Nat → Bool) → Prop :=
      fun d _ => ∀ t : Nat, L ≤ guardedHistory d.1 d.2 t 0
    ¬ (∀ (d : Dyn) (ess : Nat → Bool), dynLaw d ess → ess 1 = true) := by
  let Dyn := ((Nat → Nat) → (Nat → Nat)) × (Nat → Nat)
  let dynLaw : Dyn → (Nat → Bool) → Prop :=
    fun d _ => ∀ t : Nat, L ≤ guardedHistory d.1 d.2 t 0
  have hInd : ParamIndep dynLaw :=
    paramIndepOfDynamics (V := Nat → Bool) (fun d : Dyn => ∀ t : Nat, L ≤ guardedHistory d.1 d.2 t 0)
  have hHolds : dynLaw ((fun s => s), fun _ => L) (fun _ => true) := by
    intro t
    induction t with
    | zero => exact Nat.le_refl L
    | succ t ih => exact ih
  have hFails : ¬ (fun j => Nat.beq j 0) 1 = true := fun h => Bool.noConfusion h
  exact hInd.cannotEntail (Target := fun ess => ess 1 = true) (v := fun _ => true)
    (v₀ := fun j => Nat.beq j 0) hHolds hFails

/-! ## Part III — Liquidity Timing Wall -/

/-- Immediate corrective activation succeeds iff current `budget` covers `fee`. -/
def canActivate (budget fee : Nat) : Bool := Nat.ble fee budget

/-- **Liquidity Timing Wall Blocks Activation (`liquidityTimingWallBlocksActivation`):**
when `budget < fee ≤ budget + levy`, current-period activation fails even though collecting
`levy` makes the same fee payable. -/
theorem liquidityTimingWallBlocksActivation {budget fee levy : Nat}
    (hShort : budget < fee) (hPost : fee ≤ budget + levy) :
    canActivate budget fee = false ∧ canActivate (budget + levy) fee = true :=
  ⟨(natBleFalseIff fee budget).mpr hShort, (natBleTrueIff fee (budget + levy)).mpr hPost⟩

/-! ## Part IV — Cross-Scale Discrete Finite-Support Obstruction -/

/-- Discrete coupled market state: renewal activity count `u` (at scale `S`) and essential stock. -/
structure CoupledState where
  u : Nat
  stock : Nat

/-- Time-varying internal control law (explicitly excluding exogenous stock injection and
direct `x = 0` entry). -/
structure InternalControlLaw (Ctrl : Type) (p q u_c Δ L : Nat) where
  nextU : Ctrl → Nat → Nat
  nextStock : Ctrl → Nat → Nat → Nat
  growthUpper : ∀ c u, q * nextU c u ≤ p * u
  noZeroEntry : ∀ c, nextU c 0 = 0
  lowDrain : ∀ c u C, u ≤ u_c → L ≤ C → nextStock c u C ≤ C - Δ

/-- Unguarded projected discrete renewal step at scale `S` with growth ceiling `p / q`. -/
def projStep (p q S u : Nat) : Nat := natMin S ((p * u) / q)

/-- Unguarded projected renewal orbit. -/
def projOrbit (p q S u₀ : Nat) : Nat → Nat
  | 0 => u₀
  | t + 1 => projStep p q S (projOrbit p q S u₀ t)

/-- Discrete landing predicate `aL / bL ≤ u / S` (cross-multiplied, zero division). -/
def Landing (aL bL S u : Nat) : Prop := aL * S ≤ bL * u

/-- Generic time-varying maintenance orbit under a control schedule `ctrl : Nat → Ctrl`. -/
def controlOrbitU {Ctrl : Type} (nextU : Ctrl → Nat → Nat) (ctrl : Nat → Ctrl) (u₀ : Nat) :
    Nat → Nat
  | 0 => u₀
  | t + 1 => nextU (ctrl t) (controlOrbitU nextU ctrl u₀ t)

/-- Guarded execution history under time-varying `ctrl : Nat → Ctrl` (`none` = stopped on floor breach). -/
def guardedRun {Ctrl : Type} {p q u_c Δ L : Nat}
    (law : InternalControlLaw Ctrl p q u_c Δ L) (ctrl : Nat → Ctrl) (s₀ : CoupledState) :
    Nat → Option CoupledState
  | 0 => if L ≤ s₀.stock then some s₀ else none
  | t + 1 =>
    match guardedRun law ctrl s₀ t with
    | none => none
    | some st =>
      let st' : CoupledState := ⟨law.nextU (ctrl t) st.u, law.nextStock (ctrl t) st.u st.stock⟩
      if L ≤ st'.stock then some st' else none

/-- Process view of the guarded coupled market for `ViabilityKernel` statements. -/
def coupledGuardedProcess {Ctrl : Type} {p q u_c Δ L : Nat}
    (law : InternalControlLaw Ctrl p q u_c Δ L) : Process CoupledState Ctrl where
  step s c t := L ≤ s.stock ∧ t = ⟨law.nextU c s.u, law.nextStock c s.u s.stock⟩

/-- **Exact Growth-Speed Upper Bound for Any Time-Varying Control Orbit:**
if `∀ c u, q * nextU c u ≤ p * u`, then `orbit(t) * q^t ≤ u₀ * p^t` for all `t`. -/
theorem controlOrbitGrowthUpper {Ctrl : Type} {p q : Nat}
    (nextU : Ctrl → Nat → Nat) (hGrowth : ∀ c u, q * nextU c u ≤ p * u)
    (ctrl : Nat → Ctrl) (u₀ : Nat) :
    ∀ t : Nat, controlOrbitU nextU ctrl u₀ t * q ^ t ≤ u₀ * p ^ t
  | 0 => by
    unfold controlOrbitU
    rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_refl u₀
  | t + 1 => by
    unfold controlOrbitU
    have ih := controlOrbitGrowthUpper nextU hGrowth ctrl u₀ t
    have hStep : q * nextU (ctrl t) (controlOrbitU nextU ctrl u₀ t) ≤
        p * controlOrbitU nextU ctrl u₀ t :=
      hGrowth (ctrl t) (controlOrbitU nextU ctrl u₀ t)
    have hL : nextU (ctrl t) (controlOrbitU nextU ctrl u₀ t) * q ^ (t + 1) =
        (q * nextU (ctrl t) (controlOrbitU nextU ctrl u₀ t)) * q ^ t := by
      change nextU (ctrl t) (controlOrbitU nextU ctrl u₀ t) * (q ^ t * q) = _
      rw [Nat.mul_comm (q ^ t) q, ← mulAssocNat,
        Nat.mul_comm (nextU (ctrl t) (controlOrbitU nextU ctrl u₀ t)) q]
    have hR : u₀ * p ^ (t + 1) = p * (u₀ * p ^ t) := by
      change u₀ * (p ^ t * p) = p * (u₀ * p ^ t)
      rw [Nat.mul_comm (p ^ t) p, mulTurn u₀ p (p ^ t)]
    rw [hL, hR]
    calc
      (q * nextU (ctrl t) (controlOrbitU nextU ctrl u₀ t)) * q ^ t
          ≤ (p * controlOrbitU nextU ctrl u₀ t) * q ^ t := Nat.mul_le_mul_right (q ^ t) hStep
      _ = p * (controlOrbitU nextU ctrl u₀ t * q ^ t) := mulAssocNat p _ _
      _ ≤ p * (u₀ * p ^ t) := Nat.mul_le_mul_left p ih

/-- From `u₀ * p^N ≤ u_c * q^N` (with `0 < q ≤ p`), every `t ≤ N` stays below `u_c`. -/
theorem controlOrbitPrefixLeThreshold {Ctrl : Type} {p q u₀ u_c N : Nat}
    (hqPos : 0 < q) (hqp : q ≤ p) (hPow : u₀ * p ^ N ≤ u_c * q ^ N)
    (nextU : Ctrl → Nat → Nat) (hGrowth : ∀ c u, q * nextU c u ≤ p * u)
    (ctrl : Nat → Ctrl) {t : Nat} (htN : t ≤ N) :
    controlOrbitU nextU ctrl u₀ t ≤ u_c := by
  have hOrb := controlOrbitGrowthUpper nextU hGrowth ctrl u₀ t
  have hd : t + (N - t) = N := addSubOfLe htN
  have hqPowPos : 0 < q ^ N := natPowPos hqPos N
  apply leOfMulLeMulRight hqPowPos
  have hqSplit : q ^ N = q ^ t * q ^ (N - t) := by
    calc
      q ^ N = q ^ (t + (N - t)) := congrArg (q ^ ·) hd.symm
      _ = q ^ t * q ^ (N - t) := natPowAdd q t (N - t)
  have hL : controlOrbitU nextU ctrl u₀ t * q ^ N =
      (controlOrbitU nextU ctrl u₀ t * q ^ t) * q ^ (N - t) := by
    rw [hqSplit, ← mulAssocNat]
  have hMid : (u₀ * p ^ t) * q ^ (N - t) ≤ u₀ * p ^ N := by
    have h1 : q ^ (N - t) ≤ p ^ (N - t) := natPowMonoBase hqp (N - t)
    have h2 : (u₀ * p ^ t) * q ^ (N - t) ≤ (u₀ * p ^ t) * p ^ (N - t) :=
      Nat.mul_le_mul_left (u₀ * p ^ t) h1
    have h3 : (u₀ * p ^ t) * p ^ (N - t) = u₀ * p ^ N := by
      rw [mulAssocNat, ← natPowAdd, hd]
    exact h3 ▸ h2
  rw [hL]
  exact Nat.le_trans (Nat.mul_le_mul_right (q ^ (N - t)) hOrb) (Nat.le_trans hMid hPow)

/-- Anti-stagnation guarantees the projected discrete orbit grows by at least `+1` per step
until saturating at `S`. -/
theorem projOrbitProgress {p q : Nat} (S : Nat) {u₀ : Nat}
    (hqPos : 0 < q) (hqp : q < p) (hAntiStag : q ≤ u₀ * (p - q)) :
    ∀ t : Nat, natMin S (u₀ + t) ≤ projOrbit p q S u₀ t ∧
      u₀ ≤ projOrbit p q S u₀ t ∨ projOrbit p q S u₀ t = S
  | 0 => by
    left
    unfold projOrbit
    rw [Nat.add_zero]
    exact ⟨natMinLeRight S u₀, Nat.le_refl u₀⟩
  | t + 1 => by
    have ih := projOrbitProgress S hqPos hqp hAntiStag t
    unfold projOrbit projStep
    cases ih with
    | inr hAtS =>
      right
      rw [hAtS]
      have hMul : q * S ≤ p * S := Nat.mul_le_mul_right S (Nat.le_of_lt hqp)
      exact natMinEqLeft (leDivOfMulLe hqPos hMul)
    | inl hPair =>
      obtain ⟨hMinLe, hu₀Le⟩ := hPair
      have hStepAnti : q ≤ projOrbit p q S u₀ t * (p - q) :=
        Nat.le_trans hAntiStag (Nat.mul_le_mul_right (p - q) hu₀Le)
      have hMulStep : q * (projOrbit p q S u₀ t + 1) ≤ p * projOrbit p q S u₀ t := by
        have hSplit : p = q + (p - q) := (addSubOfLe (Nat.le_of_lt hqp)).symm
        calc
          q * (projOrbit p q S u₀ t + 1)
              = q * projOrbit p q S u₀ t + q := Nat.mul_succ q _
          _ ≤ q * projOrbit p q S u₀ t + projOrbit p q S u₀ t * (p - q) :=
              Nat.add_le_add_left hStepAnti _
          _ = q * projOrbit p q S u₀ t + (p - q) * projOrbit p q S u₀ t := by
              rw [Nat.mul_comm (projOrbit p q S u₀ t) (p - q)]
          _ = (q + (p - q)) * projOrbit p q S u₀ t := (addMulSplit q (p - q) _).symm
          _ = p * projOrbit p q S u₀ t := congrArg (· * _) hSplit.symm
      have hDivGe : projOrbit p q S u₀ t + 1 ≤ (p * projOrbit p q S u₀ t) / q :=
        leDivOfMulLe hqPos hMulStep
      cases Nat.le_total S ((p * projOrbit p q S u₀ t) / q) with
      | inl hSat =>
        right
        exact natMinEqLeft hSat
      | inr hBelow =>
        left
        rw [natMinEqRight hBelow]
        have h1 : natMin S (u₀ + (t + 1)) ≤ projOrbit p q S u₀ t + 1 := by
          cases Nat.le_total S (u₀ + t) with
          | inl hS =>
            have hS' : S ≤ u₀ + (t + 1) := Nat.le_trans hS (Nat.le_succ _)
            rw [natMinEqLeft hS']
            rw [natMinEqLeft hS] at hMinLe
            exact Nat.le_trans hMinLe (Nat.le_succ _)
          | inr hU =>
            rw [natMinEqRight hU] at hMinLe
            exact Nat.le_trans (natMinLeRight S (u₀ + (t + 1))) (Nat.succ_le_succ hMinLe)
        exact ⟨Nat.le_trans h1 hDivGe,
          Nat.le_trans hu₀Le (Nat.le_trans (Nat.le_succ _) hDivGe)⟩

/-- Projected orbit reaches any valid `Landing` (`aL ≤ bL`) within `S` steps. -/
theorem projOrbitEventuallyLands {p q S u₀ aL bL : Nat}
    (hqPos : 0 < q) (hqp : q < p) (hAntiStag : q ≤ u₀ * (p - q)) (haLbL : aL ≤ bL) :
    ∃ T, Landing aL bL S (projOrbit p q S u₀ T) := by
  refine ⟨S, ?_⟩
  have hP := projOrbitProgress S hqPos hqp hAntiStag S
  have hAtS : S ≤ projOrbit p q S u₀ S := by
    cases hP with
    | inr hEq => exact Nat.le_of_eq hEq.symm
    | inl hPair =>
      have h1 : S ≤ u₀ + S := Nat.le_add_left S u₀
      rw [natMinEqLeft h1] at hPair
      exact hPair.1
  unfold Landing
  exact Nat.le_trans (Nat.mul_le_mul_right S haLbL) (Nat.mul_le_mul_left bL hAtS)

/-- Along any surviving prefix `t ≤ N` where `orbitU ≤ u_c`, stock drops by at least `Δ` per step. -/
private theorem guardedRunStockDrain {Ctrl : Type} {p q u_c Δ L : Nat}
    (law : InternalControlLaw Ctrl p q u_c Δ L) (ctrl : Nat → Ctrl)
    (s₀ : CoupledState) (hLPos : 0 < L)
    (hLow : ∀ t, t ≤ N → controlOrbitU law.nextU ctrl s₀.u t ≤ u_c) :
    ∀ t : Nat, t ≤ N → ∀ st : CoupledState,
      guardedRun law ctrl s₀ t = some st →
      st.u = controlOrbitU law.nextU ctrl s₀.u t ∧
      L ≤ st.stock ∧
      st.stock + t * Δ ≤ s₀.stock
  | 0, _, st, hRun => by
    unfold guardedRun at hRun
    cases Nat.decLe L s₀.stock with
    | isFalse hNo =>
      rw [iteNeg' hNo] at hRun
      cases hRun
    | isTrue hOk =>
      rw [itePos' hOk] at hRun
      have hEq : s₀ = st := Option.some.inj hRun
      subst st
      rw [Nat.zero_mul, Nat.add_zero]
      exact ⟨rfl, hOk, Nat.le_refl s₀.stock⟩
  | t + 1, htN, st, hRun => by
    unfold guardedRun at hRun
    cases hPrev : guardedRun law ctrl s₀ t with
    | none =>
      rw [hPrev] at hRun
      cases hRun
    | some prev =>
      rw [hPrev] at hRun
      have ih := guardedRunStockDrain law ctrl s₀ hLPos hLow t (Nat.le_of_succ_le htN) prev hPrev
      obtain ⟨huPrev, hLPrev, hDrainPrev⟩ := ih
      let nxt : CoupledState :=
        ⟨law.nextU (ctrl t) prev.u, law.nextStock (ctrl t) prev.u prev.stock⟩
      change (if L ≤ nxt.stock then some nxt else none) = some st at hRun
      cases Nat.decLe L nxt.stock with
      | isFalse hFail =>
        rw [iteNeg' hFail] at hRun
        cases hRun
      | isTrue hOk =>
        rw [itePos' hOk] at hRun
        have hEq : nxt = st := Option.some.inj hRun
        subst st
        have hPrevLow : prev.u ≤ u_c := huPrev.symm ▸ hLow t (Nat.le_of_succ_le htN)
        have hDrop : nxt.stock ≤ prev.stock - Δ :=
          law.lowDrain (ctrl t) prev.u prev.stock hPrevLow hLPrev
        have hΔLe : Δ ≤ prev.stock := by
          cases Nat.lt_or_ge prev.stock Δ with
          | inl hlt =>
            have hz : prev.stock - Δ = 0 := subEqZeroOfLe (Nat.le_of_lt hlt)
            have h0 : nxt.stock = 0 := Nat.eq_zero_of_le_zero (hz ▸ hDrop)
            exact absurd (h0 ▸ hOk) (Nat.not_le_of_gt hLPos)
          | inr hge => exact hge
        have hStepAdd : nxt.stock + Δ ≤ prev.stock :=
          Nat.le_trans (Nat.add_le_add_right hDrop Δ) (Nat.le_of_eq (subAddCancel hΔLe))
        have hDrain : nxt.stock + (t + 1) * Δ ≤ s₀.stock := by
          have hAssoc : nxt.stock + (t + 1) * Δ = (nxt.stock + Δ) + t * Δ := by
            rw [Nat.succ_mul, Nat.add_comm (t * Δ) Δ, Nat.add_assoc]
          rw [hAssoc]
          exact Nat.le_trans (Nat.add_le_add_right hStepAdd (t * Δ)) hDrainPrev
        exact ⟨congrArg (law.nextU (ctrl t)) huPrev, hOk, hDrain⟩

/-- Along any surviving prefix of `guardedRun`, `st` is `Reach`-able in `coupledGuardedProcess`. -/
private theorem guardedRunReach {Ctrl : Type} {p q u_c Δ L : Nat}
    (law : InternalControlLaw Ctrl p q u_c Δ L) (ctrl : Nat → Ctrl) (s₀ : CoupledState) :
    ∀ t st, guardedRun law ctrl s₀ t = some st →
      Reach (coupledGuardedProcess law) s₀ st
  | 0, st, hRun => by
    unfold guardedRun at hRun
    cases Nat.decLe L s₀.stock with
    | isFalse hNo =>
      rw [iteNeg' hNo] at hRun
      cases hRun
    | isTrue hOk =>
      rw [itePos' hOk] at hRun
      have hEq : s₀ = st := Option.some.inj hRun
      subst st
      exact Reach.refl _ s₀
  | t + 1, st, hRun => by
    unfold guardedRun at hRun
    cases hPrev : guardedRun law ctrl s₀ t with
    | none =>
      rw [hPrev] at hRun
      cases hRun
    | some prev =>
      rw [hPrev] at hRun
      let nxt : CoupledState :=
        ⟨law.nextU (ctrl t) prev.u, law.nextStock (ctrl t) prev.u prev.stock⟩
      change (if L ≤ nxt.stock then some nxt else none) = some st at hRun
      cases Nat.decLe L nxt.stock with
      | isFalse hFail =>
        rw [iteNeg' hFail] at hRun
        cases hRun
      | isTrue hOk =>
        rw [itePos' hOk] at hRun
        have hEq : nxt = st := Option.some.inj hRun
        subst st
        have hPrevL : L ≤ prev.stock := by
          cases t with
          | zero =>
            unfold guardedRun at hPrev
            cases Nat.decLe L s₀.stock with
            | isFalse hNo => rw [iteNeg' hNo] at hPrev; cases hPrev
            | isTrue hOk0 =>
              rw [itePos' hOk0] at hPrev
              exact Option.some.inj hPrev ▸ hOk0
          | succ k =>
            unfold guardedRun at hPrev
            cases hPrev2 : guardedRun law ctrl s₀ k with
            | none => rw [hPrev2] at hPrev; cases hPrev
            | some prev2 =>
              rw [hPrev2] at hPrev
              let nxt2 : CoupledState :=
                ⟨law.nextU (ctrl k) prev2.u, law.nextStock (ctrl k) prev2.u prev2.stock⟩
              change (if L ≤ nxt2.stock then some nxt2 else none) = some prev at hPrev
              cases Nat.decLe L nxt2.stock with
              | isFalse hNo => rw [iteNeg' hNo] at hPrev; cases hPrev
              | isTrue hOk2 =>
                rw [itePos' hOk2] at hPrev
                exact Option.some.inj hPrev ▸ hOk2
        exact Reach.trans (guardedRunReach law ctrl s₀ t prev hPrev)
          (Reach.ofStep (a := ctrl t) ⟨hPrevL, rfl⟩)

/-- If `guardedRun` starts from `L ≤ s₀.stock` and reaches `none` at `N`, then `s₀` fails
`ViabilityKernel (coupledGuardedProcess law) (fun st => L ≤ st.stock)`. -/
private theorem guardedRunNoneRefutesViability {Ctrl : Type} {p q u_c Δ L : Nat}
    (law : InternalControlLaw Ctrl p q u_c Δ L) (ctrl : Nat → Ctrl) (s₀ : CoupledState)
    (hL₀ : L ≤ s₀.stock) :
    ∀ N, guardedRun law ctrl s₀ N = none →
      ¬ ViabilityKernel (coupledGuardedProcess law) (fun st => L ≤ st.stock) s₀
  | 0, hNone, _ => by
    unfold guardedRun at hNone
    rw [itePos' hL₀] at hNone
    cases hNone
  | N + 1, hNone, hViab => by
    cases hPrev : guardedRun law ctrl s₀ N with
    | none => exact guardedRunNoneRefutesViability law ctrl s₀ hL₀ N hPrev hViab
    | some prev =>
      unfold guardedRun at hNone
      rw [hPrev] at hNone
      let nxt : CoupledState :=
        ⟨law.nextU (ctrl N) prev.u, law.nextStock (ctrl N) prev.u prev.stock⟩
      change (if L ≤ nxt.stock then some nxt else none) = none at hNone
      cases Nat.decLe L nxt.stock with
      | isTrue hOk =>
        rw [itePos' hOk] at hNone
        cases hNone
      | isFalse hBreach =>
        have hReachPrev : Reach (coupledGuardedProcess law) s₀ prev :=
          guardedRunReach law ctrl s₀ N prev hPrev
        have hLPrev : L ≤ prev.stock := hViab prev hReachPrev
        have hReachNxt : Reach (coupledGuardedProcess law) s₀ nxt :=
          Reach.trans hReachPrev (Reach.ofStep (a := ctrl N) ⟨hLPrev, rfl⟩)
        exact hBreach (hViab nxt hReachNxt)

/-- **Cross-Scale Discrete Finite-Support Obstruction (`discreteProjectedRecoveryVsGuardedFailure`, `#[]`):**
for every finite initial stock `C₀ ≥ L`, growth ratio `p / q > 1`, low-maintenance ratio
`a / b ∈ (0, 1)`, landing target `aL / bL ≤ 1`, and low-maintenance drain `Δ > 0`, letting
`N := (C₀ - L) / Δ + 1`, there exist scale and seed `(S, u_c, u₀)` satisfying:
- exact threshold ratio `b * u_c = a * S` and `0 < u₀ ≤ S`,
- anti-stagnation `q ≤ u₀ * (p - q)`,
- repaired power bound `u₀ * p^N ≤ u_c * q^N`,
such that on the **same** positive initial state `(S, u₀, C₀)`:
1. the unguarded projected orbit reaches `Landing aL bL S` in finite time;
2. for every admissible time-varying `InternalControlLaw` and every control schedule `ctrl`,
   `guardedRun` terminates by `k ≤ N` (`∃ k ≤ N, guardedRun ... k = none`) and fails
   `ViabilityKernel`;
3. **if** the law preserves `u_c < u ∧ L ≤ stock` at every step, the **same** initial stock `C₀`
   paired with `u_hi = S` stays inside `ViabilityKernel`. That hypothesis is itself the invariant;
   it does not follow from `InternalControlLaw`. -/
theorem discreteProjectedRecoveryVsGuardedFailure
    {p q a b aL bL Δ L C₀ : Nat}
    (hqPos : 0 < q) (hqp : q < p)
    (haPos : 0 < a) (hab : a < b) (haLbL : aL ≤ bL)
    (hΔPos : 0 < Δ) (hLPos : 0 < L) (hC₀ : L ≤ C₀) :
    let N : Nat := (C₀ - L) / Δ + 1
    ∃ (S u_c u₀ : Nat),
      b * u_c = a * S ∧
      0 < u₀ ∧ u₀ ≤ S ∧
      q ≤ u₀ * (p - q) ∧
      u₀ * p ^ N ≤ u_c * q ^ N ∧
      (∃ T, Landing aL bL S (projOrbit p q S u₀ T)) ∧
      (∀ (Ctrl : Type) (law : InternalControlLaw Ctrl p q u_c Δ L) (ctrl : Nat → Ctrl),
        (∃ k, k ≤ N ∧ guardedRun law ctrl ⟨u₀, C₀⟩ k = none) ∧
        ¬ ViabilityKernel (coupledGuardedProcess law) (fun st => L ≤ st.stock) ⟨u₀, C₀⟩) ∧
      (∀ (Ctrl : Type) (law : InternalControlLaw Ctrl p q u_c Δ L),
        (∀ c (st : CoupledState), u_c < st.u → L ≤ st.stock →
          u_c < law.nextU c st.u ∧ L ≤ law.nextStock c st.u st.stock) →
        u_c < S ∧
        ViabilityKernel (coupledGuardedProcess law) (fun st => L ≤ st.stock) ⟨S, C₀⟩) := by
  let N : Nat := (C₀ - L) / Δ + 1
  let u₀ : Nat := q
  let u_c : Nat := a * (q * p ^ N)
  let S : Nat := b * (q * p ^ N)
  have hpPos : 0 < p := Nat.lt_trans hqPos hqp
  have hqpPowPos : 0 < q * p ^ N := Nat.mul_pos hqPos (natPowPos hpPos N)
  have hRatio : b * u_c = a * S := mulTurn b a (q * p ^ N)
  have hAntiStag : q ≤ u₀ * (p - q) := by
    have h1 : 1 ≤ p - q := subPosOfLt hqp
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one q).symm) (Nat.mul_le_mul_left q h1)
  have hPow : u₀ * p ^ N ≤ u_c * q ^ N := by
    have hqPowGe1 : 1 ≤ q ^ N := natPowPos hqPos N
    have h1 : q * p ^ N ≤ a * (q * p ^ N) :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ haPos)
    have h2 : a * (q * p ^ N) ≤ a * (q * p ^ N) * q ^ N :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hqPowGe1)
    exact Nat.le_trans h1 h2
  have hu_cLtS : u_c < S := mulLtMulRight hab hqpPowPos
  have hu₀LeS : u₀ ≤ S := by
    have hpGe1 : 1 ≤ p ^ N := natPowPos hpPos N
    have h1 : q ≤ q * p ^ N :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one q).symm) (Nat.mul_le_mul_left q hpGe1)
    have h2 : q * p ^ N ≤ b * (q * p ^ N) :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
        (Nat.mul_le_mul_right _ (Nat.lt_trans haPos hab))
    exact Nat.le_trans h1 h2
  refine ⟨S, u_c, u₀, hRatio, hqPos, hu₀LeS, hAntiStag, hPow,
    projOrbitEventuallyLands hqPos hqp hAntiStag haLbL, ?_, ?_⟩
  · intro Ctrl law ctrl
    have hLow : ∀ t, t ≤ N → controlOrbitU law.nextU ctrl u₀ t ≤ u_c :=
      fun t htN => controlOrbitPrefixLeThreshold hqPos (Nat.le_of_lt hqp) hPow
        law.nextU law.growthUpper ctrl htN
    have hNone : guardedRun law ctrl ⟨u₀, C₀⟩ N = none := by
      cases hRun : guardedRun law ctrl ⟨u₀, C₀⟩ N with
      | none => rfl
      | some st =>
        obtain ⟨_, hLSt, hDrain⟩ := guardedRunStockDrain law ctrl ⟨u₀, C₀⟩ hLPos hLow N (Nat.le_refl N) st hRun
        have hLe : N * Δ ≤ C₀ - L :=
          leSubOfAddLe (Nat.le_trans (Nat.add_le_add_right hLSt (N * Δ)) hDrain)
        have hDecomp := divModDecomp hΔPos (C₀ - L)
        have hLt : C₀ - L < N * Δ := by
          have hStep : ((C₀ - L) / Δ) * Δ + (C₀ - L) % Δ < ((C₀ - L) / Δ) * Δ + Δ :=
            Nat.add_lt_add_left hDecomp.2 _
          have hEqN : ((C₀ - L) / Δ) * Δ + Δ = N * Δ := (Nat.succ_mul ((C₀ - L) / Δ) Δ).symm
          calc
            C₀ - L = ((C₀ - L) / Δ) * Δ + (C₀ - L) % Δ := hDecomp.1
            _ < ((C₀ - L) / Δ) * Δ + Δ := hStep
            _ = N * Δ := hEqN
        exact absurd hLe (Nat.not_le_of_gt hLt)
    exact ⟨⟨N, Nat.le_refl N, hNone⟩,
      guardedRunNoneRefutesViability law ctrl ⟨u₀, C₀⟩ hC₀ N hNone⟩
  · intro Ctrl law hHighPres
    refine ⟨hu_cLtS, ?_⟩
    have hCert : ViabilityCert (coupledGuardedProcess law) (fun st => L ≤ st.stock)
        (fun st => u_c < st.u ∧ L ≤ st.stock) :=
      ⟨fun _ h => h.2,
       fun st c nxt ⟨_, hEq⟩ ⟨huHi, hLSt⟩ => hEq.symm ▸ hHighPres c st huHi hLSt⟩
    exact hCert.kernel ⟨hu_cLtS, hC₀⟩

/-- **No Uniform Pulse Horizon Across Scales (`noUniformPulseHorizonDiscrete`, `#[]`):**
for every preset horizon `N : Nat` and landing target strictly above `a / b` (`a * bL < aL * b`),
there exists a discrete scale and positive anti-stagnating seed `(S, u_c, u₀)` such that NO
admissible growth-bounded control (including `projStep`) lands by step `N`. -/
theorem noUniformPulseHorizonDiscrete
    {p q a b aL bL : Nat}
    (hqPos : 0 < q) (hqp : q < p)
    (haPos : 0 < a) (hab : a < b)
    (hTargetAbove : a * bL < aL * b) (N : Nat) :
    ∃ (S u_c u₀ : Nat),
      b * u_c = a * S ∧
      0 < u₀ ∧ u₀ ≤ S ∧
      q ≤ u₀ * (p - q) ∧
      (∀ (Ctrl : Type) (nextU : Ctrl → Nat → Nat),
        (∀ c u, q * nextU c u ≤ p * u) →
        ∀ ctrl : Nat → Ctrl, ¬ Landing aL bL S (controlOrbitU nextU ctrl u₀ N)) ∧
      ¬ Landing aL bL S (projOrbit p q S u₀ N) := by
  let u₀ : Nat := q
  let u_c : Nat := a * (q * p ^ N)
  let S : Nat := b * (q * p ^ N)
  have hpPos : 0 < p := Nat.lt_trans hqPos hqp
  have hSPos : 0 < S := Nat.mul_pos (Nat.lt_trans haPos hab) (Nat.mul_pos hqPos (natPowPos hpPos N))
  have hRatio : b * u_c = a * S := mulTurn b a (q * p ^ N)
  have hAntiStag : q ≤ u₀ * (p - q) :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one q).symm) (Nat.mul_le_mul_left q (subPosOfLt hqp))
  have hPow : u₀ * p ^ N ≤ u_c * q ^ N := by
    have h1 : q * p ^ N ≤ a * (q * p ^ N) :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ haPos)
    exact Nat.le_trans h1
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ (natPowPos hqPos N)))
  have hu₀LeS : u₀ ≤ S :=
    Nat.le_trans
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one q).symm) (Nat.mul_le_mul_left q (natPowPos hpPos N)))
      (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
        (Nat.mul_le_mul_right _ (Nat.lt_trans haPos hab)))
  have hNotLandOfLe : ∀ u, u ≤ u_c → ¬ Landing aL bL S u := by
    intro u hu hLand
    unfold Landing at hLand
    have h1 : b * (aL * S) ≤ b * (bL * u) := Nat.mul_le_mul_left b hLand
    have h2 : b * (bL * u) ≤ b * (bL * u_c) :=
      Nat.mul_le_mul_left b (Nat.mul_le_mul_left bL hu)
    have hL : b * (aL * S) = (aL * b) * S := by
      rw [← mulAssocNat, Nat.mul_comm b aL]
    have hR : b * (bL * u_c) = (a * bL) * S := by
      rw [mulTurn b bL u_c, hRatio, ← mulAssocNat, Nat.mul_comm bL a]
    have hContrad : (aL * b) * S ≤ (a * bL) * S := hR ▸ hL ▸ Nat.le_trans h1 h2
    exact Nat.not_le_of_gt (mulLtMulRight hTargetAbove hSPos) hContrad
  have hAllCtrl : ∀ (Ctrl : Type) (nextU : Ctrl → Nat → Nat),
      (∀ c u, q * nextU c u ≤ p * u) →
      ∀ ctrl : Nat → Ctrl, ¬ Landing aL bL S (controlOrbitU nextU ctrl u₀ N) := by
    intro Ctrl nextU hGrowth ctrl
    exact hNotLandOfLe _
      (controlOrbitPrefixLeThreshold hqPos (Nat.le_of_lt hqp) hPow nextU hGrowth ctrl (Nat.le_refl N))
  have hProjGrowth : ∀ (_ : Unit) (u : Nat), q * projStep p q S u ≤ p * u := by
    intro _ u
    unfold projStep
    exact Nat.le_trans (Nat.mul_le_mul_left q (natMinLeRight S ((p * u) / q)))
      (divMulLeSelf (p * u) q hqPos)
  have hProjEq : ∀ t, projOrbit p q S u₀ t = controlOrbitU (fun (_ : Unit) => projStep p q S) (fun _ => ()) u₀ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (projStep p q S) ih
  refine ⟨S, u_c, u₀, hRatio, hqPos, hu₀LeS, hAntiStag, hAllCtrl, ?_⟩
  rw [hProjEq N]
  exact hAllCtrl Unit (fun _ => projStep p q S) hProjGrowth (fun _ => ())

end Dao.Alignment.Theory.DiscreteSupportObstruction
