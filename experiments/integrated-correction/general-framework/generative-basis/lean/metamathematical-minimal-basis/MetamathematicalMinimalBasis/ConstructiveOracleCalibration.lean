import Init

/-!
# Constructive Oracle Calibration: `LPO`, `WLPO`, and the Finite–Infinite Viability Boundary

AI-written (Row `MMB1`, 7 December 2026). Pure `0`-axiom (`[]`, including zero `propext`,
zero `Classical.choice`, zero `Quot.sound`), `Init`-only constructive reverse-mathematics
calibration of unbounded-horizon viability, monotone floor-breach, and finite-horizon
decision problems against Bishop's omniscience principles `LPO` and `WLPO`.

## Main Results

1. **Bishop's Omniscience Principles (`LPO`, `WLPO`, `lpo_implies_wlpo`):**
   - `LPO := ∀ f : Nat → Bool, (∃ n, f n = true) ∨ (∀ n, f n = false)`.
   - `WLPO := ∀ f : Nat → Bool, (∀ n, f n = false) ∨ ¬ (∀ n, f n = false)`.
   - `lpo_implies_wlpo : LPO → WLPO`.
2. **Exact Constructive Calibration of Unbounded Reserve Viability (`eternal_viability_dichotomy_iff_lpo`,
   `monotone_floor_breach_dichotomy_iff_lpo`):**
   Deciding for every discrete reserve run `r : ReserveRun` whether `r` remains eternally viable
   (`∀ n, r.floor ≤ r.reserve n`) or breaches at some finite step (`∃ n, r.reserve n < r.floor`)
   is constructively equivalent to `LPO`—and remains equivalent to `LPO` even when restricted to
   monotone non-increasing reserve trajectories (`MonotoneNonIncreasing`).
3. **Exact Constructive Calibration of Non-Eternal Refutation (`non_eternal_refutation_dichotomy_iff_wlpo`,
   `monotone_non_eternal_refutation_dichotomy_iff_wlpo`):**
   Deciding whether a discrete reserve run is eternally viable or not eternally viable
   (`EternallyViable r ∨ ¬ EternallyViable r`) is constructively equivalent to `WLPO` (and
   likewise on monotone non-increasing runs).
4. **Constructive Bounded-Horizon Decidability Without Any Oracle
   (`bounded_horizon_viability_decidable_without_oracle`, `viableUpToBool_spec`):**
   For every finite horizon `H : Nat`, `ViableUpTo r H ∨ BreachedUpTo r H` (together with the
   earliest failing step `bounded_horizon_first_breach_decidable` and computable checker
   `viableUpToBool`) is constructively decidable in pure `Init` with `[]` axioms, exposing the
   sharp finite-vs-infinite oracle phase boundary (`finite_prefix_cannot_certify_eternal_viability`,
   `oracle_phase_boundary_calibration`).

## Scope & Limitations (Rule 2)

Not proved and outside this formalization: that `LPO` or `WLPO` holds or is refuted inside pure
constructive `Init` (neither is derivable without classical axioms, nor falsifiable without
extra computability axioms such as Church's thesis); non-constructive real-analytic limits; or
empirical correspondence with finite-precision floating-point telemetry.
-/

namespace MetamathematicalMinimalBasis
namespace ConstructiveOracleCalibration

/-! ## 1. Constructive Arithmetic & Boolean Order Helpers (`0` Axioms) -/

/-- Boolean less-or-equal on `Nat`. -/
def leBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => leBool a b

theorem leBool_true_iff : ∀ a b : Nat, leBool a b = true ↔ a ≤ b
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | a + 1, b + 1 =>
    let ih := leBool_true_iff a b
    ⟨fun h => Nat.succ_le_succ (ih.mp h), fun h => ih.mpr (Nat.le_of_succ_le_succ h)⟩

theorem leBool_false_iff (a b : Nat) : leBool a b = false ↔ b < a :=
  ⟨fun h => match a, b, h with
     | 0, _, h => absurd h Bool.noConfusion
     | _ + 1, 0, _ => Nat.zero_lt_succ _
     | a + 1, b + 1, h => Nat.succ_lt_succ ((leBool_false_iff a b).mp h),
   fun hlt => match a, b, hlt with
     | _ + 1, 0, _ => rfl
     | a + 1, b + 1, hlt => (leBool_false_iff a b).mpr (Nat.lt_of_succ_lt_succ hlt)⟩

/-- Constructive trichotomy between `a ≤ b` and `b < a` on `Nat`. -/
theorem nat_le_or_gt : ∀ a b : Nat, a ≤ b ∨ b < a
  | 0, _ => .inl (Nat.zero_le _)
  | _ + 1, 0 => .inr (Nat.zero_lt_succ _)
  | a + 1, b + 1 => match nat_le_or_gt a b with
    | .inl h => .inl (Nat.succ_le_succ h)
    | .inr h => .inr (Nat.succ_lt_succ h)

theorem bool_or_true : ∀ b : Bool, (b || true) = true
  | false => rfl
  | true => rfl

theorem bool_not_true_eq_false : ∀ b : Bool, (!b) = true → b = false
  | false, _ => rfl
  | true, h => Bool.noConfusion h

theorem bool_not_false_eq_true : ∀ b : Bool, (!b) = false → b = true
  | false, h => Bool.noConfusion h
  | true, _ => rfl

/-- Zero-axiom reflexivity of `Nat.beq`. -/
theorem natBeq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

theorem bool_not_of_true : ∀ b : Bool, b = true → (!b) = false
  | true, _ => rfl
  | false, h => Bool.noConfusion h

theorem bool_not_of_false : ∀ b : Bool, b = false → (!b) = true
  | false, _ => rfl
  | true, h => Bool.noConfusion h

/-! ## 2. Bishop's `LPO` and `WLPO` -/

/-- **Limited Principle of Omniscience (`LPO`):**
Every boolean stream either hits `true` at a concrete step or stays `false` everywhere. -/
def LPO : Prop :=
  ∀ f : Nat → Bool, (∃ n, f n = true) ∨ (∀ n, f n = false)

/-- **Weak Limited Principle of Omniscience (`WLPO`):**
Every boolean stream is either everywhere `false` or not everywhere `false`. -/
def WLPO : Prop :=
  ∀ f : Nat → Bool, (∀ n, f n = false) ∨ ¬ (∀ n, f n = false)

/-- `LPO` strictly implies `WLPO` constructively (`0` axioms). -/
theorem lpo_implies_wlpo : LPO → WLPO :=
  fun hLpo f => match hLpo f with
    | .inl ⟨n, hn⟩ => .inr (fun hAll => Bool.noConfusion ((hAll n).symm.trans hn))
    | .inr hAll => .inl hAll

/-! ## 3. Discrete Reserve Runs, Viability, and Monotone Floor Breach -/

set_option genInjectivity false in
/-- Discrete reserve trajectory with non-negative reserve levels and a viability floor. -/
structure ReserveRun where
  reserve : Nat → Nat
  floor : Nat

/-- Reserve satisfies its floor at step `n`. -/
def ViableAt (r : ReserveRun) (n : Nat) : Prop :=
  r.floor ≤ r.reserve n

/-- Reserve breaches strictly below its floor at step `n`. -/
def BreachedAt (r : ReserveRun) (n : Nat) : Prop :=
  r.reserve n < r.floor

/-- Unbounded-horizon eternal viability (`∀ n, r.floor ≤ r.reserve n`). -/
def EternallyViable (r : ReserveRun) : Prop :=
  ∀ n, ViableAt r n

/-- Finite-step floor breach (`∃ n, r.reserve n < r.floor`). -/
def EventuallyBreaches (r : ReserveRun) : Prop :=
  ∃ n, BreachedAt r n

/-- Bounded-horizon viability up to and including step `H`. -/
def ViableUpTo (r : ReserveRun) (H : Nat) : Prop :=
  ∀ n, n ≤ H → ViableAt r n

/-- Bounded-horizon floor breach at or before step `H`. -/
def BreachedUpTo (r : ReserveRun) (H : Nat) : Prop :=
  ∃ n, n ≤ H ∧ BreachedAt r n

/-- Monotone non-increasing reserve trajectory. -/
def MonotoneNonIncreasing (r : ReserveRun) : Prop :=
  ∀ n, r.reserve (n + 1) ≤ r.reserve n

/-- Boolean indicator that `r` breaches at step `n`. -/
def breachStepBool (r : ReserveRun) (n : Nat) : Bool :=
  ! leBool r.floor (r.reserve n)

theorem breachStepBool_true_iff (r : ReserveRun) (n : Nat) :
    breachStepBool r n = true ↔ BreachedAt r n :=
  ⟨fun h => (leBool_false_iff r.floor (r.reserve n)).mp (bool_not_true_eq_false _ h),
   fun h => bool_not_of_false _ ((leBool_false_iff r.floor (r.reserve n)).mpr h)⟩

theorem breachStepBool_false_iff (r : ReserveRun) (n : Nat) :
    breachStepBool r n = false ↔ ViableAt r n :=
  ⟨fun h => (leBool_true_iff r.floor (r.reserve n)).mp (bool_not_false_eq_true _ h),
   fun h => bool_not_of_true _ ((leBool_true_iff r.floor (r.reserve n)).mpr h)⟩

/-! ## 4. Latching Monotone Reduction from `Nat → Bool` to `ReserveRun` -/

/-- Cumulative latch: becomes `true` as soon as `f` hits `true` and stays `true` forever. -/
def latchTrue (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n + 1 => latchTrue f n || f (n + 1)

theorem latchTrue_monotone (f : Nat → Bool) (n : Nat) :
    latchTrue f n = true → latchTrue f (n + 1) = true :=
  fun h => by
    show (latchTrue f n || f (n + 1)) = true
    exact congrArg (· || f (n + 1)) h

theorem latchTrue_witness_of_true (f : Nat → Bool) :
    ∀ n : Nat, latchTrue f n = true → ∃ k, k ≤ n ∧ f k = true
  | 0, h => ⟨0, Nat.le_refl 0, h⟩
  | n + 1, h => match hLat : latchTrue f n with
    | true => match latchTrue_witness_of_true f n hLat with
      | ⟨k, hle, hfk⟩ => ⟨k, Nat.le_succ_of_le hle, hfk⟩
    | false =>
      have hf : f (n + 1) = true :=
        (congrArg (· || f (n + 1)) hLat).symm.trans h
      ⟨n + 1, Nat.le_refl (n + 1), hf⟩

theorem latchTrue_of_true (f : Nat → Bool) (k : Nat) (hk : f k = true) :
    latchTrue f k = true :=
  match k with
  | 0 => hk
  | n + 1 =>
    show (latchTrue f n || f (n + 1)) = true from
      (congrArg (latchTrue f n || ·) hk).trans (bool_or_true (latchTrue f n))

theorem latchTrue_false_all_iff (f : Nat → Bool) :
    (∀ n, latchTrue f n = false) ↔ (∀ n, f n = false) :=
  ⟨fun hAll n => match n with
     | 0 => hAll 0
     | m + 1 => (congrArg (· || f (m + 1)) (hAll m)).symm.trans (hAll (m + 1)),
   fun hAll n => by
     induction n with
     | zero => exact hAll 0
     | succ m ih =>
       show (latchTrue f m || f (m + 1)) = false
       exact (congrArg (· || f (m + 1)) ih).trans (hAll (m + 1))⟩

/-- Canonical monotone reserve run encoding `f : Nat → Bool` with floor `1`. -/
def monotoneRunOf (f : Nat → Bool) : ReserveRun where
  reserve := fun n => cond (latchTrue f n) 0 1
  floor := 1

theorem monotoneRunOf_monotone (f : Nat → Bool) :
    MonotoneNonIncreasing (monotoneRunOf f) :=
  fun n => match hLat : latchTrue f n with
    | true =>
      have hNext : latchTrue f (n + 1) = true := latchTrue_monotone f n hLat
      have hLhs : (monotoneRunOf f).reserve (n + 1) = 0 := congrArg (cond · 0 1) hNext
      have hRhs : (monotoneRunOf f).reserve n = 0 := congrArg (cond · 0 1) hLat
      Eq.subst (motive := fun x => (monotoneRunOf f).reserve (n + 1) ≤ x) hRhs.symm
        (Eq.subst (motive := fun x => x ≤ 0) hLhs.symm (Nat.le_refl 0))
    | false =>
      have hRhs : (monotoneRunOf f).reserve n = 1 := congrArg (cond · 0 1) hLat
      have hBound : (monotoneRunOf f).reserve (n + 1) ≤ 1 :=
        match hNext : latchTrue f (n + 1) with
        | true =>
          have hZero : (monotoneRunOf f).reserve (n + 1) = 0 := congrArg (cond · 0 1) hNext
          Eq.subst (motive := fun x => x ≤ 1) hZero.symm (Nat.zero_le 1)
        | false =>
          have hOne : (monotoneRunOf f).reserve (n + 1) = 1 := congrArg (cond · 0 1) hNext
          Eq.subst (motive := fun x => x ≤ 1) hOne.symm (Nat.le_refl 1)
      Eq.subst (motive := fun x => (monotoneRunOf f).reserve (n + 1) ≤ x) hRhs.symm hBound

theorem monotoneRunOf_eternal_iff (f : Nat → Bool) :
    EternallyViable (monotoneRunOf f) ↔ ∀ n, f n = false :=
  ⟨fun hEt => (latchTrue_false_all_iff f).mp fun n =>
     match hLat : latchTrue f n with
     | false => rfl
     | true =>
       have hZero : (monotoneRunOf f).reserve n = 0 := congrArg (cond · 0 1) hLat
       absurd (Eq.subst (motive := fun x => 1 ≤ x) hZero (hEt n)) (Nat.not_succ_le_zero 0),
   fun hAll n =>
     have hLat : latchTrue f n = false := (latchTrue_false_all_iff f).mpr hAll n
     have hOne : (monotoneRunOf f).reserve n = 1 := congrArg (cond · 0 1) hLat
     show 1 ≤ (monotoneRunOf f).reserve n from
       Eq.subst (motive := fun x => 1 ≤ x) hOne.symm (Nat.le_refl 1)⟩

theorem monotoneRunOf_breach_iff (f : Nat → Bool) :
    EventuallyBreaches (monotoneRunOf f) ↔ ∃ n, f n = true :=
  ⟨fun ⟨n, hBr⟩ =>
     match hLat : latchTrue f n with
     | true => match latchTrue_witness_of_true f n hLat with
       | ⟨k, _, hfk⟩ => ⟨k, hfk⟩
     | false =>
       have hOne : (monotoneRunOf f).reserve n = 1 := congrArg (cond · 0 1) hLat
       absurd (Eq.subst (motive := fun x => x < 1) hOne hBr) (Nat.lt_irrefl 1),
   fun ⟨k, hfk⟩ =>
     have hLat : latchTrue f k = true := latchTrue_of_true f k hfk
     have hZero : (monotoneRunOf f).reserve k = 0 := congrArg (cond · 0 1) hLat
     ⟨k, show (monotoneRunOf f).reserve k < 1 from
       Eq.subst (motive := fun x => x < 1) hZero.symm Nat.zero_lt_one⟩⟩

/-! ## 5. Unbounded-Horizon Oracle Calibration (`LPO` and `WLPO` Equivalences) -/

/-- Unbounded-horizon viability dichotomy on arbitrary discrete reserve runs. -/
def EternalViabilityDichotomy : Prop :=
  ∀ r : ReserveRun, EternallyViable r ∨ EventuallyBreaches r

/-- Unbounded-horizon viability dichotomy restricted to monotone non-increasing runs. -/
def MonotoneFloorBreachDichotomy : Prop :=
  ∀ r : ReserveRun, MonotoneNonIncreasing r → EternallyViable r ∨ EventuallyBreaches r

/-- Double-negation refutation dichotomy on arbitrary discrete reserve runs. -/
def NonEternalRefutationDichotomy : Prop :=
  ∀ r : ReserveRun, EternallyViable r ∨ ¬ EternallyViable r

/-- Double-negation refutation dichotomy restricted to monotone non-increasing runs. -/
def MonotoneNonEternalRefutationDichotomy : Prop :=
  ∀ r : ReserveRun, MonotoneNonIncreasing r → EternallyViable r ∨ ¬ EternallyViable r

/-- **Unbounded Eternal Viability Dichotomy is Equivalent to `LPO`
(`eternal_viability_dichotomy_iff_lpo`, `0` axioms).** -/
theorem eternal_viability_dichotomy_iff_lpo :
    EternalViabilityDichotomy ↔ LPO :=
  ⟨fun hDich f => match hDich (monotoneRunOf f) with
     | .inl hEt => .inr ((monotoneRunOf_eternal_iff f).mp hEt)
     | .inr hBr => .inl ((monotoneRunOf_breach_iff f).mp hBr),
   fun hLpo r => match hLpo (breachStepBool r) with
     | .inl ⟨n, hn⟩ => .inr ⟨n, (breachStepBool_true_iff r n).mp hn⟩
     | .inr hAll => .inl fun n => (breachStepBool_false_iff r n).mp (hAll n)⟩

/-- **Monotone Floor-Breach Dichotomy is Equivalent to `LPO`
(`monotone_floor_breach_dichotomy_iff_lpo`, `0` axioms).** -/
theorem monotone_floor_breach_dichotomy_iff_lpo :
    MonotoneFloorBreachDichotomy ↔ LPO :=
  ⟨fun hMono f => match hMono (monotoneRunOf f) (monotoneRunOf_monotone f) with
     | .inl hEt => .inr ((monotoneRunOf_eternal_iff f).mp hEt)
     | .inr hBr => .inl ((monotoneRunOf_breach_iff f).mp hBr),
   fun hLpo r _ => eternal_viability_dichotomy_iff_lpo.mpr hLpo r⟩

/-- **Non-Eternal Refutation Dichotomy is Equivalent to `WLPO`
(`non_eternal_refutation_dichotomy_iff_wlpo`, `0` axioms).** -/
theorem non_eternal_refutation_dichotomy_iff_wlpo :
    NonEternalRefutationDichotomy ↔ WLPO :=
  ⟨fun hRef f => match hRef (monotoneRunOf f) with
     | .inl hEt => .inl ((monotoneRunOf_eternal_iff f).mp hEt)
     | .inr hNot => .inr fun hAll => hNot ((monotoneRunOf_eternal_iff f).mpr hAll),
   fun hWlpo r => match hWlpo (breachStepBool r) with
     | .inl hAll => .inl fun n => (breachStepBool_false_iff r n).mp (hAll n)
     | .inr hNotAll => .inr fun hEt =>
         hNotAll fun n => (breachStepBool_false_iff r n).mpr (hEt n)⟩

/-- **Monotone Non-Eternal Refutation Dichotomy is Equivalent to `WLPO`
(`monotone_non_eternal_refutation_dichotomy_iff_wlpo`, `0` axioms).** -/
theorem monotone_non_eternal_refutation_dichotomy_iff_wlpo :
    MonotoneNonEternalRefutationDichotomy ↔ WLPO :=
  ⟨fun hMono f => match hMono (monotoneRunOf f) (monotoneRunOf_monotone f) with
     | .inl hEt => .inl ((monotoneRunOf_eternal_iff f).mp hEt)
     | .inr hNot => .inr fun hAll => hNot ((monotoneRunOf_eternal_iff f).mpr hAll),
   fun hWlpo r _ => non_eternal_refutation_dichotomy_iff_wlpo.mpr hWlpo r⟩

/-! ## 6. Constructive Bounded-Horizon Decidability Without Any Oracle (`0` Axioms) -/

/-- Computable finite-horizon viability checker over steps `0..H`. -/
def viableUpToBool (r : ReserveRun) : Nat → Bool
  | 0 => leBool r.floor (r.reserve 0)
  | H + 1 => viableUpToBool r H && leBool r.floor (r.reserve (H + 1))

theorem viableUpToBool_true_iff (r : ReserveRun) :
    ∀ H : Nat, viableUpToBool r H = true ↔ ViableUpTo r H
  | 0 =>
    ⟨fun h n hle => match n, hle with
       | 0, _ => (leBool_true_iff r.floor (r.reserve 0)).mp h
       | _ + 1, hle => absurd hle (Nat.not_succ_le_zero _),
     fun hAll => (leBool_true_iff r.floor (r.reserve 0)).mpr (hAll 0 (Nat.le_refl 0))⟩
  | H + 1 =>
    let ih := viableUpToBool_true_iff r H
    ⟨fun h =>
       match hHead : viableUpToBool r H with
       | false =>
         have hF : false = true := (congrArg (· && leBool r.floor (r.reserve (H + 1))) hHead).symm.trans h
         Bool.noConfusion hF
       | true =>
         have hTail : leBool r.floor (r.reserve (H + 1)) = true :=
           (congrArg (· && leBool r.floor (r.reserve (H + 1))) hHead).symm.trans h
         fun n hle => match Nat.lt_or_eq_of_le hle with
           | .inl hlt => ih.mp hHead n (Nat.le_of_lt_succ hlt)
           | .inr heq => heq ▸ (leBool_true_iff r.floor (r.reserve (H + 1))).mp hTail,
     fun hAll =>
       have hHead : viableUpToBool r H = true :=
         ih.mpr fun n hle => hAll n (Nat.le_succ_of_le hle)
       have hTail : leBool r.floor (r.reserve (H + 1)) = true :=
         (leBool_true_iff r.floor (r.reserve (H + 1))).mpr (hAll (H + 1) (Nat.le_refl (H + 1)))
       show (viableUpToBool r H && leBool r.floor (r.reserve (H + 1))) = true from
         (congrArg (· && leBool r.floor (r.reserve (H + 1))) hHead).trans hTail⟩

theorem viableUpToBool_false_iff (r : ReserveRun) :
    ∀ H : Nat, viableUpToBool r H = false ↔ BreachedUpTo r H
  | 0 =>
    ⟨fun h => ⟨0, Nat.le_refl 0, (leBool_false_iff r.floor (r.reserve 0)).mp h⟩,
     fun ⟨n, hle, hBr⟩ => match n, hle, hBr with
       | 0, _, hBr => (leBool_false_iff r.floor (r.reserve 0)).mpr hBr
       | _ + 1, hle, _ => absurd hle (Nat.not_succ_le_zero _)⟩
  | H + 1 =>
    let ih := viableUpToBool_false_iff r H
    ⟨fun h => match hHead : viableUpToBool r H with
       | false => match ih.mp hHead with
         | ⟨n, hle, hBr⟩ => ⟨n, Nat.le_succ_of_le hle, hBr⟩
       | true =>
         have hTail : leBool r.floor (r.reserve (H + 1)) = false :=
           (congrArg (· && leBool r.floor (r.reserve (H + 1))) hHead).symm.trans h
         ⟨H + 1, Nat.le_refl (H + 1), (leBool_false_iff r.floor (r.reserve (H + 1))).mp hTail⟩,
     fun ⟨n, hle, hBr⟩ => match Nat.lt_or_eq_of_le hle with
       | .inl hlt =>
         have hHead : viableUpToBool r H = false := ih.mpr ⟨n, Nat.le_of_lt_succ hlt, hBr⟩
         show (viableUpToBool r H && leBool r.floor (r.reserve (H + 1))) = false from
           congrArg (· && leBool r.floor (r.reserve (H + 1))) hHead
       | .inr heq =>
         have hTail : leBool r.floor (r.reserve (H + 1)) = false :=
           (leBool_false_iff r.floor (r.reserve (H + 1))).mpr (heq ▸ hBr)
         show (viableUpToBool r H && leBool r.floor (r.reserve (H + 1))) = false from
           (congrArg (viableUpToBool r H && ·) hTail).trans
             (match viableUpToBool r H with | false => rfl | true => rfl)⟩

/-- Exact reflection specification for `viableUpToBool`. -/
theorem viableUpToBool_spec (r : ReserveRun) (H : Nat) :
    (viableUpToBool r H = true ↔ ViableUpTo r H) ∧
      (viableUpToBool r H = false ↔ BreachedUpTo r H) :=
  ⟨viableUpToBool_true_iff r H, viableUpToBool_false_iff r H⟩

/-- **Constructive Bounded-Horizon First-Breach Decidability (`0` axioms):**
For every finite horizon `H`, either `ViableUpTo r H` holds or there is a minimal first breach
step `n ≤ H` with `ViableAt r k` for all `k < n`. -/
theorem bounded_horizon_first_breach_decidable (r : ReserveRun) :
    ∀ H : Nat,
      ViableUpTo r H ∨ (∃ n, n ≤ H ∧ BreachedAt r n ∧ ∀ k, k < n → ViableAt r k)
  | 0 => match nat_le_or_gt r.floor (r.reserve 0) with
    | .inl hOk => .inl fun n hle => match n, hle with
      | 0, _ => hOk
      | _ + 1, hle => absurd hle (Nat.not_succ_le_zero _)
    | .inr hBr => .inr ⟨0, Nat.le_refl 0, hBr, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | H + 1 => match bounded_horizon_first_breach_decidable r H with
    | .inr ⟨n, hle, hBr, hBefore⟩ => .inr ⟨n, Nat.le_succ_of_le hle, hBr, hBefore⟩
    | .inl hAll => match nat_le_or_gt r.floor (r.reserve (H + 1)) with
      | .inl hOk => .inl fun n hle => match Nat.lt_or_eq_of_le hle with
        | .inl hlt => hAll n (Nat.le_of_lt_succ hlt)
        | .inr heq => heq ▸ hOk
      | .inr hBr => .inr ⟨H + 1, Nat.le_refl (H + 1), hBr,
          fun k hlt => hAll k (Nat.le_of_lt_succ hlt)⟩

/-- **Bounded-Horizon Viability is Constructively Decidable Without Any Oracle
(`bounded_horizon_viability_decidable_without_oracle`, `0` axioms):**
In pure `Init`, every finite horizon `H` is decided without `LPO` or `WLPO`. -/
theorem bounded_horizon_viability_decidable_without_oracle (r : ReserveRun) (H : Nat) :
    ViableUpTo r H ∨ BreachedUpTo r H :=
  match bounded_horizon_first_breach_decidable r H with
  | .inl hOk => .inl hOk
  | .inr ⟨n, hle, hBr, _⟩ => .inr ⟨n, hle, hBr⟩

/-! ## 7. The Finite–Infinite Phase Boundary Synthesis (`Gate 3b`-Compliant) -/

/-- No finite horizon `H` separates eternally viable monotone runs from runs breaching at `H + 1`. -/
theorem finite_prefix_cannot_certify_eternal_viability (H : Nat) :
    ∃ rGood rBad : ReserveRun,
      MonotoneNonIncreasing rGood ∧
      MonotoneNonIncreasing rBad ∧
      (∀ n, n ≤ H → rGood.reserve n = rBad.reserve n ∧ rGood.floor = rBad.floor) ∧
      EternallyViable rGood ∧
      BreachedAt rBad (H + 1) :=
  let rGood : ReserveRun := { reserve := fun _ => 1, floor := 1 }
  let rBad : ReserveRun := { reserve := fun n => cond (leBool n H) 1 0, floor := 1 }
  ⟨rGood, rBad,
   fun _ => Nat.le_refl 1,
   fun n => match hN : leBool (n + 1) H with
     | true =>
       have hPrev : leBool n H = true :=
         (leBool_true_iff n H).mpr (Nat.le_of_succ_le ((leBool_true_iff (n + 1) H).mp hN))
       show cond (leBool (n + 1) H) 1 0 ≤ cond (leBool n H) 1 0 from
         (congrArg (cond · 1 0) hN).symm ▸ (congrArg (cond · 1 0) hPrev).symm ▸ Nat.le_refl 1
     | false =>
       show cond (leBool (n + 1) H) 1 0 ≤ cond (leBool n H) 1 0 from
         (congrArg (cond · 1 0) hN).symm ▸ match leBool n H with
           | true => Nat.zero_le 1
           | false => Nat.le_refl 0,
   fun n hle =>
     have hLe : leBool n H = true := (leBool_true_iff n H).mpr hle
     ⟨(congrArg (cond · 1 0) hLe).symm, rfl⟩,
   fun _ => Nat.le_refl 1,
   have hOut : leBool (H + 1) H = false :=
     (leBool_false_iff (H + 1) H).mpr (Nat.lt_succ_self H)
   show cond (leBool (H + 1) H) 1 0 < 1 from
     (congrArg (cond · 1 0) hOut).symm ▸ Nat.zero_lt_one⟩

/-- Named `Prop` witness packaging the exact constructive oracle phase boundary. -/
structure OraclePhaseBoundaryWitness : Prop where
  lpo_to_wlpo : LPO → WLPO
  eternal_iff_lpo : EternalViabilityDichotomy ↔ LPO
  monotone_iff_lpo : MonotoneFloorBreachDichotomy ↔ LPO
  refutation_iff_wlpo : NonEternalRefutationDichotomy ↔ WLPO
  monotone_refutation_iff_wlpo : MonotoneNonEternalRefutationDichotomy ↔ WLPO
  bounded_decidable : ∀ (r : ReserveRun) (H : Nat), ViableUpTo r H ∨ BreachedUpTo r H
  finite_prefix_split : ∀ H : Nat, ∃ rGood rBad : ReserveRun,
    MonotoneNonIncreasing rGood ∧
    MonotoneNonIncreasing rBad ∧
    (∀ n, n ≤ H → rGood.reserve n = rBad.reserve n ∧ rGood.floor = rBad.floor) ∧
    EternallyViable rGood ∧
    BreachedAt rBad (H + 1)

/-- **Master Oracle Phase Boundary Calibration (`oracle_phase_boundary_calibration`, `0` axioms):**
Certifies simultaneously that finite horizons are decidable in pure `Init`, unbounded breach
dichotomies require `LPO`, refutation dichotomies require `WLPO`, and no finite prefix suffices
for eternal viability. -/
theorem oracle_phase_boundary_calibration : OraclePhaseBoundaryWitness where
  lpo_to_wlpo := lpo_implies_wlpo
  eternal_iff_lpo := eternal_viability_dichotomy_iff_lpo
  monotone_iff_lpo := monotone_floor_breach_dichotomy_iff_lpo
  refutation_iff_wlpo := non_eternal_refutation_dichotomy_iff_wlpo
  monotone_refutation_iff_wlpo := monotone_non_eternal_refutation_dichotomy_iff_wlpo
  bounded_decidable := bounded_horizon_viability_decidable_without_oracle
  finite_prefix_split := finite_prefix_cannot_certify_eternal_viability

end ConstructiveOracleCalibration
end MetamathematicalMinimalBasis
