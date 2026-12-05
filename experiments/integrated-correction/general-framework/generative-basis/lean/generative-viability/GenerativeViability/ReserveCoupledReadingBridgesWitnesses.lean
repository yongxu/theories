import GenerativeViability.ReserveCoupledReadingBridgesTheory

/-!
# CF2 False-Alarm Hold Tradeoff & Plasticity Sandwich (`GenerativeViability.ReserveCoupledReadingBridgesWitnesses`)

Split leaf for `GenerativeViability.ReserveCoupledReadingBridges`: Gap 5 (`CF2` in `L2` over `ℝ`).
-/

namespace GenerativeViability.ReserveCoupledReadingBridges

open scoped BigOperators
open Classical
open Becoming
open GenerativeViability.Core
open GenerativeViability.ReserveCoupledReading
open GenerativeViability.HoldBeforeSteering
open GenerativeViability.DynamicSubalgebraBoundary

/-! ## 3. Gap 5: `CF2` False-Alarm Precision-Gated Hold Tradeoff in `L2` over `ℝ` -/

noncomputable def bernoulliProb (T_pre : ℕ) (p : ℝ) (w : Fin T_pre → Bool) : ℝ :=
  ∏ i : Fin T_pre, if w i then p else 1 - p

theorem bernoulliProb_nonneg (T_pre : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : Fin T_pre → Bool) : 0 ≤ bernoulliProb T_pre p w :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem sum_bernoulliProb_eq_one (T_pre : ℕ) (p : ℝ) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w = 1 := by
  let g : Fin T_pre → Bool → ℝ := fun _ b => if b then p else 1 - p
  have hEq : (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin T_pre => (Finset.univ : Finset Bool)),
        ∏ i : Fin T_pre, g i (w i) := by
    rw [Fintype.piFinset_univ]
    rfl
  rw [hEq, Finset.sum_prod_piFinset]
  simp [g]

theorem bernoulliProb_single_marginal (T_pre : ℕ) (p : ℝ) (t : Fin T_pre) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * (if w t then (1 : ℝ) else 0) = p := by
  let g : Fin T_pre → Bool → ℝ := fun i b =>
    (if b then p else 1 - p) * (if i = t then (if b then (1 : ℝ) else 0) else 1)
  have hProd : ∀ w : Fin T_pre → Bool,
      bernoulliProb T_pre p w * (if w t then (1 : ℝ) else 0) = ∏ i : Fin T_pre, g i (w i) := by
    intro w
    unfold bernoulliProb
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [hProd]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  have hCol : ∀ i : Fin T_pre, ∑ b : Bool, g i b = if i = t then p else 1 := by
    intro i
    by_cases h : i = t <;> simp [g, h]
  simp_rw [hCol, Finset.prod_ite_eq', Finset.mem_univ, if_true]

theorem bernoulliProb_pair_marginal (T_pre : ℕ) (p : ℝ) {t₁ t₂ : Fin T_pre} (hne : t₁ ≠ t₂) :
    ∑ w : Fin T_pre → Bool,
      bernoulliProb T_pre p w * (if w t₁ && w t₂ then (1 : ℝ) else 0) = p ^ 2 := by
  let g : Fin T_pre → Bool → ℝ := fun i b =>
    (if b then p else 1 - p) * (if i = t₁ ∨ i = t₂ then (if b then (1 : ℝ) else 0) else 1)
  have hProdMask : ∀ w : Fin T_pre → Bool,
      (∏ i : Fin T_pre, (if i = t₁ ∨ i = t₂ then (if w i then (1 : ℝ) else 0) else 1)) =
        if w t₁ && w t₂ then (1 : ℝ) else 0 := by
    intro w
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => if i = t₁ ∨ i = t₂ then (if w i then (1 : ℝ) else 0) else 1) (Finset.mem_univ t₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase t₁)
      (fun i => if i = t₁ ∨ i = t₂ then (if w i then (1 : ℝ) else 0) else 1)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
    have hRest :
        (∏ x ∈ (Finset.univ.erase t₁).erase t₂,
          if x = t₁ ∨ x = t₂ then (if w x then (1 : ℝ) else 0) else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hx2 : x ≠ t₂ := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx1, hx2]
    rw [hRest, mul_one]
    simp only [true_or, or_true, if_true]
    cases w t₁ <;> cases w t₂ <;> simp
  have hProd : ∀ w : Fin T_pre → Bool,
      bernoulliProb T_pre p w * (if w t₁ && w t₂ then (1 : ℝ) else 0) =
        ∏ i : Fin T_pre, g i (w i) := by
    intro w
    unfold bernoulliProb
    simp only [g, Finset.prod_mul_distrib, hProdMask w]
  simp_rw [hProd]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  have hCol : ∀ i : Fin T_pre, ∑ b : Bool, g i b = if i = t₁ ∨ i = t₂ then p else 1 := by
    intro i
    by_cases h1 : i = t₁
    · simp [g, h1]
    · by_cases h2 : i = t₂
      · simp [g, h2]
      · simp [g, h1, h2]
  simp_rw [hCol]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => if i = t₁ ∨ i = t₂ then p else 1) (Finset.mem_univ t₁)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase t₁)
    (fun i => if i = t₁ ∨ i = t₂ then p else 1)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
  have hRest :
      (∏ x ∈ (Finset.univ.erase t₁).erase t₂,
        if x = t₁ ∨ x = t₂ then p else 1) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    have hx2 : x ≠ t₂ := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hx1, hx2]
  rw [hRest, mul_one]
  simp only [true_or, or_true, if_true]
  ring

noncomputable def preHoldDraw_1tick (T_pre : ℕ) (dHoldR : ℝ) (w : Fin T_pre → Bool) : ℝ :=
  (∑ t : Fin T_pre, if w t then (1 : ℝ) else 0) * dHoldR

def cf2Fst (T_pre : ℕ) (i : Fin (T_pre - 1)) : Fin T_pre :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le T_pre 1)⟩

def cf2Snd (T_pre : ℕ) (i : Fin (T_pre - 1)) : Fin T_pre :=
  ⟨i.val + 1, by omega⟩

theorem cf2Fst_ne_cf2Snd (T_pre : ℕ) (i : Fin (T_pre - 1)) :
    cf2Fst T_pre i ≠ cf2Snd T_pre i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cf2Fst, cf2Snd] at hv
  omega

noncomputable def preHoldDraw_2tick (T_pre : ℕ) (dHoldR : ℝ) (w : Fin T_pre → Bool) : ℝ :=
  (∑ i : Fin (T_pre - 1), if w (cf2Fst T_pre i) && w (cf2Snd T_pre i) then (1 : ℝ) else 0) * dHoldR

def resetConfirmCount : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, w =>
    if w 0 then
      if w 1 then 1 + resetConfirmCount n (fun i => w i.succ.succ)
      else resetConfirmCount n (fun i => w i.succ.succ)
    else resetConfirmCount (n + 1) (fun i => w i.succ)

noncomputable def preHoldDraw_2tick_reset (T_pre : ℕ) (dHoldR : ℝ) (w : Fin T_pre → Bool) : ℝ :=
  (resetConfirmCount T_pre w : ℝ) * dHoldR

def expectedResetCount : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, p => (1 - p) * expectedResetCount (n + 1) p + p * expectedResetCount n p + p ^ 2

theorem expectedResetCount_succ_succ (n : ℕ) (p : ℝ) :
    expectedResetCount (n + 2) p =
      (1 - p) * expectedResetCount (n + 1) p + p * expectedResetCount n p + p ^ 2 := rfl

theorem bernoulliProb_succ_eq (n : ℕ) (p : ℝ) (w : Fin (n + 1) → Bool) :
    bernoulliProb (n + 1) p w =
      (if w 0 then p else 1 - p) * bernoulliProb n p (fun i => w i.succ) := by
  unfold bernoulliProb
  exact Fin.prod_univ_succ (fun i => if w i then p else 1 - p)

theorem sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ w : Fin (n + 1) → Bool, f w =
      (∑ w' : Fin n → Bool, f (Fin.cons (α := fun _ => Bool) true w')) +
      (∑ w' : Fin n → Bool, f (Fin.cons (α := fun _ => Bool) false w')) := by
  have hEq : (∑ w : Fin (n + 1) → Bool, f w) =
      ∑ x : Bool × (Fin n → Bool), f (Fin.cons (α := fun _ => Bool) x.1 x.2) := by
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)).symm
      (fun w => f w) (fun x => f (Fin.cons (α := fun _ => Bool) x.1 x.2)) ?_
    intro w
    change f w = f (Fin.cons (α := fun _ => Bool) (w 0) (fun i => w i.succ))
    have hCons : Fin.cons (α := fun _ => Bool) (w 0) (fun i => w i.succ) = w := by
      ext i
      cases i using Fin.cases with
      | zero => exact Fin.cons_zero _ _
      | succ j => exact Fin.cons_succ _ _ j
    rw [hCons]
  rw [hEq, Fintype.sum_prod_type, Fintype.sum_bool]

theorem expected_resetConfirmCount (p : ℝ) :
    ∀ n : ℕ,
      (∑ w : Fin n → Bool, bernoulliProb n p w * (resetConfirmCount n w : ℝ)) =
        expectedResetCount n p
  | 0 => by simp [resetConfirmCount, expectedResetCount]
  | 1 => by simp [resetConfirmCount, expectedResetCount]
  | n + 2 => by
    have ih1 := expected_resetConfirmCount p (n + 1)
    have ih0 := expected_resetConfirmCount p n
    have hSum1 :
        ∑ w' : Fin (n + 1) → Bool,
          bernoulliProb (n + 2) p (Fin.cons (α := fun _ => Bool) true w') *
            (resetConfirmCount (n + 2) (Fin.cons (α := fun _ => Bool) true w') : ℝ) =
        p * (p * (1 + expectedResetCount n p) + (1 - p) * expectedResetCount n p) := by
      have hTerm : ∀ w' : Fin (n + 1) → Bool,
          bernoulliProb (n + 2) p (Fin.cons (α := fun _ => Bool) true w') *
            (resetConfirmCount (n + 2) (Fin.cons (α := fun _ => Bool) true w') : ℝ) =
          p * (bernoulliProb (n + 1) p w' *
            (if w' 0 then 1 + (resetConfirmCount n (fun i => w' i.succ) : ℝ)
             else (resetConfirmCount n (fun i => w' i.succ) : ℝ))) := by
        intro w'
        rw [bernoulliProb_succ_eq (n + 1) p (Fin.cons (α := fun _ => Bool) true w')]
        have h0 : Fin.cons (α := fun _ => Bool) true w' (0 : Fin (n + 2)) = true :=
          Fin.cons_zero _ _
        have h1 : Fin.cons (α := fun _ => Bool) true w' (1 : Fin (n + 2)) = w' 0 :=
          Fin.cons_succ _ _ 0
        have hSucc : (fun i : Fin (n + 1) =>
            Fin.cons (α := fun _ => Bool) true w' i.succ) = w' := by
          ext i; exact Fin.cons_succ _ _ i
        have hSucc2 : (fun i : Fin n =>
            Fin.cons (α := fun _ => Bool) true w' i.succ.succ) = (fun i => w' i.succ) := by
          ext i; exact Fin.cons_succ _ _ i.succ
        rw [hSucc]
        simp only [resetConfirmCount, h0, h1, hSucc2, if_true]
        cases w' 0 <;> simp [Nat.cast_add, Nat.cast_one] <;> ring
      simp_rw [hTerm, ← Finset.mul_sum]
      congr 1
      rw [sum_fin_succ_bool]
      have hT : ∀ w'' : Fin n → Bool,
          bernoulliProb (n + 1) p (Fin.cons (α := fun _ => Bool) true w'') *
            (if Fin.cons (α := fun _ => Bool) true w'' (0 : Fin (n + 1)) then
               1 + (resetConfirmCount n (fun i => Fin.cons (α := fun _ => Bool) true w'' i.succ) : ℝ)
             else (resetConfirmCount n (fun i => Fin.cons (α := fun _ => Bool) true w'' i.succ) : ℝ)) =
          p * (bernoulliProb n p w'' * (1 + (resetConfirmCount n w'' : ℝ))) := by
        intro w''
        rw [bernoulliProb_succ_eq n p (Fin.cons (α := fun _ => Bool) true w'')]
        have h0 : Fin.cons (α := fun _ => Bool) true w'' (0 : Fin (n + 1)) = true :=
          Fin.cons_zero _ _
        have hSucc : (fun i : Fin n =>
            Fin.cons (α := fun _ => Bool) true w'' i.succ) = w'' := by
          ext i; exact Fin.cons_succ _ _ i
        rw [h0, hSucc]
        simp only [if_true]
        ring
      have hF : ∀ w'' : Fin n → Bool,
          bernoulliProb (n + 1) p (Fin.cons (α := fun _ => Bool) false w'') *
            (if Fin.cons (α := fun _ => Bool) false w'' (0 : Fin (n + 1)) then
               1 + (resetConfirmCount n (fun i => Fin.cons (α := fun _ => Bool) false w'' i.succ) : ℝ)
             else (resetConfirmCount n (fun i => Fin.cons (α := fun _ => Bool) false w'' i.succ) : ℝ)) =
          (1 - p) * (bernoulliProb n p w'' * (resetConfirmCount n w'' : ℝ)) := by
        intro w''
        rw [bernoulliProb_succ_eq n p (Fin.cons (α := fun _ => Bool) false w'')]
        have h0 : Fin.cons (α := fun _ => Bool) false w'' (0 : Fin (n + 1)) = false :=
          Fin.cons_zero _ _
        have hSucc : (fun i : Fin n =>
            Fin.cons (α := fun _ => Bool) false w'' i.succ) = w'' := by
          ext i; exact Fin.cons_succ _ _ i
        rw [h0, hSucc]
        simp only [Bool.false_eq_true, if_false]
        ring
      simp_rw [hT, hF, ← Finset.mul_sum, mul_add, mul_one, Finset.sum_add_distrib,
        sum_bernoulliProb_eq_one n p, ih0]
      ring
    have hSum0 :
        ∑ w' : Fin (n + 1) → Bool,
          bernoulliProb (n + 2) p (Fin.cons (α := fun _ => Bool) false w') *
            (resetConfirmCount (n + 2) (Fin.cons (α := fun _ => Bool) false w') : ℝ) =
        (1 - p) * expectedResetCount (n + 1) p := by
      have hTerm : ∀ w' : Fin (n + 1) → Bool,
          bernoulliProb (n + 2) p (Fin.cons (α := fun _ => Bool) false w') *
            (resetConfirmCount (n + 2) (Fin.cons (α := fun _ => Bool) false w') : ℝ) =
          (1 - p) * (bernoulliProb (n + 1) p w' * (resetConfirmCount (n + 1) w' : ℝ)) := by
        intro w'
        rw [bernoulliProb_succ_eq (n + 1) p (Fin.cons (α := fun _ => Bool) false w')]
        dsimp only [resetConfirmCount]
        have h0 : Fin.cons (α := fun _ => Bool) false w' (0 : Fin (n + 2)) = false :=
          Fin.cons_zero _ _
        have hSucc : (fun i : Fin (n + 1) =>
            Fin.cons (α := fun _ => Bool) false w' i.succ) = w' := by
          ext i; exact Fin.cons_succ _ _ i
        rw [h0, hSucc]
        simp only [Bool.false_eq_true, if_false]
        ring
      simp_rw [hTerm, ← Finset.mul_sum, ih1]
    rw [sum_fin_succ_bool, hSum1, hSum0, expectedResetCount_succ_succ]
    ring

theorem expected_preHoldDraw_2tick_reset (T_pre : ℕ) (p dHoldR : ℝ) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick_reset T_pre dHoldR w =
      expectedResetCount T_pre p * dHoldR := by
  unfold preHoldDraw_2tick_reset
  simp_rw [← mul_assoc, ← Finset.sum_mul, expected_resetConfirmCount p T_pre]

theorem expected_preHoldDraw_1tick (T_pre : ℕ) (p dHoldR : ℝ) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w =
      (T_pre : ℝ) * p * dHoldR := by
  simp only [preHoldDraw_1tick, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [bernoulliProb_single_marginal]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem expected_preHoldDraw_2tick (T_pre : ℕ) (p dHoldR : ℝ) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w =
      ((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR := by
  simp only [preHoldDraw_2tick, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hPair : ∀ i : Fin (T_pre - 1),
      ∑ w : Fin T_pre → Bool,
        bernoulliProb T_pre p w * (if w (cf2Fst T_pre i) && w (cf2Snd T_pre i) then (1 : ℝ) else 0) =
      p ^ 2 :=
    fun i => bernoulliProb_pair_marginal T_pre p (cf2Fst_ne_cf2Snd T_pre i)
  simp_rw [hPair]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem expected_preHoldDraw_2tick_le (T_pre : ℕ) (p dHoldR : ℝ) (hdHold : 0 ≤ dHoldR) :
    ((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR ≤ (T_pre : ℝ) * p ^ 2 * dHoldR := by
  have hSub : ((T_pre - 1 : ℕ) : ℝ) ≤ (T_pre : ℝ) := Nat.cast_le.mpr (Nat.sub_le T_pre 1)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hSub (sq_nonneg p)) hdHold

theorem expected_preHoldDraw_2tick_lt_1tick (T_pre : ℕ) (p dHoldR : ℝ)
    (hT : 1 ≤ T_pre) (hp0 : 0 < p) (hp1 : p < 1) (hdHold : 0 < dHoldR) :
    ((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR < (T_pre : ℝ) * p * dHoldR := by
  have hSq : p ^ 2 < p := by nlinarith
  have hTPos : (0 : ℝ) < (T_pre : ℝ) := Nat.cast_pos.mpr hT
  have hStrict : (T_pre : ℝ) * p ^ 2 * dHoldR < (T_pre : ℝ) * p * dHoldR :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hSq hTPos) hdHold
  exact lt_of_le_of_lt (expected_preHoldDraw_2tick_le T_pre p dHoldR hdHold.le) hStrict

noncomputable def hazardHoldDraw_1tick (lag : ℕ) (dFastR dHoldR dGateR : ℝ) : ℝ :=
  dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR

noncomputable def hazardHoldDraw_2tick (lag : ℕ) (dFastR dHoldR dGateR : ℝ) : ℝ :=
  (min lag 2 : ℝ) * dFastR + ((lag - min lag 2 : ℕ) : ℝ) * dHoldR + dGateR

theorem hazardHoldDraw_2tick_eq (lag : ℕ) (dFastR dHoldR dGateR : ℝ) (hLag : 2 ≤ lag) :
    hazardHoldDraw_2tick lag dFastR dHoldR dGateR =
      hazardHoldDraw_1tick lag dFastR dHoldR dGateR + (dFastR - dHoldR) := by
  unfold hazardHoldDraw_2tick hazardHoldDraw_1tick
  have hMinNat : min lag 2 = 2 := min_eq_right hLag
  have hMinReal : min (lag : ℝ) 2 = 2 := min_eq_right (by exact_mod_cast hLag)
  have hLag1 : ((lag - 1 : ℕ) : ℝ) = ((lag - 2 : ℕ) : ℝ) + 1 := by
    have hNat : lag - 1 = (lag - 2) + 1 := by omega
    rw [hNat]
    push_cast
    ring
  rw [hMinNat, hMinReal, hLag1]
  ring

theorem cf2_precision_agility_tradeoff_l2
    (T_pre lag : ℕ) (p dFastR dHoldR dGateR floorR resR : ℝ) :
    ((0 ≤ p → p ≤ 1 →
        (∀ w : Fin T_pre → Bool, 0 ≤ bernoulliProb T_pre p w) ∧
        ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w = 1) ∧
      (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w =
        (T_pre : ℝ) * p * dHoldR) ∧
      (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w =
        ((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR) ∧
      (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick_reset T_pre dHoldR w =
        expectedResetCount T_pre p * dHoldR) ∧
      (1 ≤ T_pre → 0 < p → p < 1 → 0 < dHoldR → 2 ≤ lag →
        dFastR - dHoldR < ((T_pre : ℝ) * p - ((T_pre - 1 : ℕ) : ℝ) * p ^ 2) * dHoldR →
        floorR +
          (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w +
            hazardHoldDraw_2tick lag dFastR dHoldR dGateR) <
        floorR +
          (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w +
            hazardHoldDraw_1tick lag dFastR dHoldR dGateR)) ∧
      ((8 : ℝ) < 1 + (∑ w : Fin 6 → Bool, bernoulliProb 6 (9 / 20 : ℝ) w * preHoldDraw_1tick 6 1 w +
          hazardHoldDraw_1tick 3 3 1 1) ∧
        (∑ w : Fin 6 → Bool, bernoulliProb 6 (9 / 20 : ℝ) w * preHoldDraw_2tick 6 1 w) <
          (∑ w : Fin 6 → Bool, bernoulliProb 6 (9 / 20 : ℝ) w * preHoldDraw_1tick 6 1 w) ∧
        (12 : ℝ) < 1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_1tick 12 1 w +
          hazardHoldDraw_1tick 4 3 1 1) ∧
        1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_2tick 12 1 w +
          hazardHoldDraw_2tick 4 3 1 1) ≤ (13 : ℝ) ∧
        1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_2tick 12 1 w +
          hazardHoldDraw_2tick 4 3 1 1) <
          1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_1tick 12 1 w +
            hazardHoldDraw_1tick 4 3 1 1) ∧
        1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_2tick_reset 12 1 w +
          hazardHoldDraw_2tick 4 3 1 1) ≤ (12 : ℝ))) ∧
    ((0 < dFastR - dHoldR →
        hazardHoldDraw_2tick 2 dFastR dHoldR dGateR = 2 * dFastR + dGateR ∧
        hazardHoldDraw_1tick 2 dFastR dHoldR dGateR = dFastR + dHoldR + dGateR ∧
        hazardHoldDraw_1tick 2 dFastR dHoldR dGateR < hazardHoldDraw_2tick 2 dFastR dHoldR dGateR ∧
        (let resBurst := floorR + dFastR + dHoldR + dGateR
         floorR + hazardHoldDraw_1tick 2 dFastR dHoldR dGateR ≤ resBurst ∧
         resBurst < floorR + hazardHoldDraw_2tick 2 dFastR dHoldR dGateR)) ∧
      ((1 : ℝ) + hazardHoldDraw_1tick 2 3 1 1 ≤ (6 : ℝ) ∧
        (6 : ℝ) < 1 + hazardHoldDraw_2tick 2 3 1 1)) ∧
    (2 ≤ lag →
      ((floorR +
          (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w +
            hazardHoldDraw_2tick lag dFastR dHoldR dGateR) ≤ resR ∧
        resR < floorR +
          (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w +
            hazardHoldDraw_1tick lag dFastR dHoldR dGateR)) ↔
       (((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR + (dFastR - dHoldR) ≤
          resR - (floorR + hazardHoldDraw_1tick lag dFastR dHoldR dGateR) ∧
        resR - (floorR + hazardHoldDraw_1tick lag dFastR dHoldR dGateR) <
          (T_pre : ℝ) * p * dHoldR))) := by
  refine ⟨⟨?_, expected_preHoldDraw_1tick T_pre p dHoldR,
    expected_preHoldDraw_2tick T_pre p dHoldR,
    expected_preHoldDraw_2tick_reset T_pre p dHoldR, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hp0 hp1
    exact ⟨bernoulliProb_nonneg T_pre p hp0 hp1, sum_bernoulliProb_eq_one T_pre p⟩
  · intro _ _ _ _ hLag hGap
    rw [expected_preHoldDraw_2tick, expected_preHoldDraw_1tick,
      hazardHoldDraw_2tick_eq lag dFastR dHoldR dGateR hLag]
    linarith [hGap]
  · rw [expected_preHoldDraw_1tick, expected_preHoldDraw_2tick,
      expected_preHoldDraw_1tick, expected_preHoldDraw_2tick,
      expected_preHoldDraw_2tick_reset]
    unfold hazardHoldDraw_1tick hazardHoldDraw_2tick
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [expectedResetCount]
  · intro hGap
    have h2 : hazardHoldDraw_2tick 2 dFastR dHoldR dGateR = 2 * dFastR + dGateR := by
      unfold hazardHoldDraw_2tick
      norm_num
    have h1 : hazardHoldDraw_1tick 2 dFastR dHoldR dGateR = dFastR + dHoldR + dGateR := by
      unfold hazardHoldDraw_1tick
      norm_num
    refine ⟨h2, h1, by linarith, ?_⟩
    intro resBurst
    exact ⟨by linarith, by linarith⟩
  · unfold hazardHoldDraw_1tick hazardHoldDraw_2tick
    exact ⟨by norm_num, by norm_num⟩
  · intro hLag
    rw [expected_preHoldDraw_2tick, expected_preHoldDraw_1tick,
      hazardHoldDraw_2tick_eq lag dFastR dHoldR dGateR hLag]
    constructor <;> rintro ⟨hL, hR⟩ <;> exact ⟨by linarith, by linarith⟩

theorem l2_stochastic_hold_precision_calibration_iff
    (floorR resR T_pre fpr fnr lagR dFastR dHoldR dGateR : ℝ) :
    let baseHoldDraw : ℝ := dFastR + (lagR - 1) * dHoldR + dGateR
    let expectedDraw : ℝ :=
      T_pre * fpr * dHoldR +
        ((1 - fnr) * baseHoldDraw + fnr * (lagR * dFastR + dGateR))
    (expectedDraw =
      baseHoldDraw + T_pre * fpr * dHoldR + fnr * (lagR - 1) * (dFastR - dHoldR)) ∧
    (floorR + expectedDraw ≤ resR ↔
      T_pre * fpr * dHoldR + fnr * (lagR - 1) * (dFastR - dHoldR) ≤
        resR - (floorR + baseHoldDraw)) ∧
    (fnr = 0 → resR - (floorR + baseHoldDraw) < T_pre * fpr * dHoldR →
      resR < floorR + expectedDraw) ∧
    (fpr = 0 → resR - (floorR + baseHoldDraw) < fnr * (lagR - 1) * (dFastR - dHoldR) →
      resR < floorR + expectedDraw) ∧
    ((8 : ℝ) < 1 + (6 * (9 / 20 : ℝ) * 1 + (3 + (3 - 1) * 1 + 1)) ∧
     1 + (6 * (1 / 6 : ℝ) * 1 + (3 + (3 - 1) * 1 + 1)) = (8 : ℝ) ∧
     1 + (6 * (11 / 20 : ℝ) * ((9 / 20 : ℝ) ^ 2) * 1 + (3 + (3 - 1) * 1 + 1)) ≤ (8 : ℝ)) := by
  intro baseHoldDraw expectedDraw
  have hId : expectedDraw =
      baseHoldDraw + T_pre * fpr * dHoldR + fnr * (lagR - 1) * (dFastR - dHoldR) := by
    dsimp only [expectedDraw, baseHoldDraw]
    ring
  refine ⟨hId, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith [hId]
  · intro hFnr hExc
    have hZero : fnr * (lagR - 1) * (dFastR - dHoldR) = 0 := by rw [hFnr]; ring
    linarith [hId, hZero, hExc]
  · intro hFpr hExc
    have hZero : T_pre * fpr * dHoldR = 0 := by rw [hFpr]; ring
    linarith [hId, hZero, hExc]
  · refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem cf2_calibration_iff_alignment
    (T_pre lag : ℕ) (p dFastR dHoldR dGateR floorR resR : ℝ)
    (hLag1 : 1 ≤ lag) (hLag2 : 2 ≤ lag) :
    (let base1 : ℝ := dFastR + ((lag : ℝ) - 1) * dHoldR + dGateR
     let exp1 : ℝ :=
       (T_pre : ℝ) * p * dHoldR +
         ((1 - (0 : ℝ)) * base1 + (0 : ℝ) * ((lag : ℝ) * dFastR + dGateR))
     exp1 =
       (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w) +
         hazardHoldDraw_1tick lag dFastR dHoldR dGateR ∧
     (floorR + exp1 ≤ resR ↔
       (T_pre : ℝ) * p * dHoldR ≤ resR - (floorR + hazardHoldDraw_1tick lag dFastR dHoldR dGateR))) ∧
    (let base2 : ℝ := dFastR + ((lag : ℝ) - 1) * dHoldR + dGateR
     let fnr2 : ℝ := 1 / ((lag : ℝ) - 1)
     let exp2 : ℝ :=
       ((T_pre - 1 : ℕ) : ℝ) * (p ^ 2) * dHoldR +
         ((1 - fnr2) * base2 + fnr2 * ((lag : ℝ) * dFastR + dGateR))
     exp2 =
       (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w) +
         hazardHoldDraw_2tick lag dFastR dHoldR dGateR ∧
     (floorR + exp2 ≤ resR ↔
       ((T_pre - 1 : ℕ) : ℝ) * (p ^ 2) * dHoldR + (dFastR - dHoldR) ≤
         resR - (floorR + hazardHoldDraw_1tick lag dFastR dHoldR dGateR))) := by
  have hLag1Cast : ((lag - 1 : ℕ) : ℝ) = (lag : ℝ) - 1 := by
    rw [Nat.cast_sub hLag1, Nat.cast_one]
  have hLagPos : (0 : ℝ) < (lag : ℝ) - 1 := by
    have hGe : (2 : ℝ) ≤ (lag : ℝ) := by exact_mod_cast hLag2
    linarith
  have hCal1 := l2_stochastic_hold_precision_calibration_iff
    floorR resR T_pre p 0 lag dFastR dHoldR dGateR
  have hCal2 := l2_stochastic_hold_precision_calibration_iff
    floorR resR ((T_pre - 1 : ℕ) : ℝ) (p ^ 2) (1 / ((lag : ℝ) - 1)) lag dFastR dHoldR dGateR
  refine ⟨?_, ?_⟩
  · intro base1 exp1
    have hHazard1 : base1 = hazardHoldDraw_1tick lag dFastR dHoldR dGateR := by
      unfold hazardHoldDraw_1tick
      dsimp only [base1]
      rw [hLag1Cast]
    have hExp1 : exp1 =
        (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w) +
          hazardHoldDraw_1tick lag dFastR dHoldR dGateR := by
      rw [expected_preHoldDraw_1tick, ← hHazard1]
      dsimp only [exp1]
      ring
    refine ⟨hExp1, ?_⟩
    have hIff := hCal1.2.1
    rw [← hHazard1]
    simpa [base1, exp1] using hIff
  · intro base2 fnr2 exp2
    have hHazard1 : base2 = hazardHoldDraw_1tick lag dFastR dHoldR dGateR := by
      unfold hazardHoldDraw_1tick
      dsimp only [base2]
      rw [hLag1Cast]
    have hNe : (lag : ℝ) - 1 ≠ 0 := ne_of_gt hLagPos
    have hExp2 : exp2 =
        (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w) +
          hazardHoldDraw_2tick lag dFastR dHoldR dGateR := by
      rw [expected_preHoldDraw_2tick, hazardHoldDraw_2tick_eq lag dFastR dHoldR dGateR hLag2,
        ← hHazard1]
      dsimp only [exp2, fnr2]
      field_simp [hNe]
      ring
    refine ⟨hExp2, ?_⟩
    have hIff := hCal2.2.1
    rw [← hHazard1]
    have hMul : ((lag : ℝ) - 1)⁻¹ * ((lag : ℝ) - 1) * (dFastR - dHoldR) = dFastR - dHoldR := by
      rw [inv_mul_cancel₀ hNe, one_mul]
    simpa [base2, exp2, fnr2, hMul] using hIff

theorem l2_plasticity_learning_rate_viability_sandwich
    (L w_star w₀ η floorR plastOverhead resR : ℝ)
    (hL : 0 < L) (hNe : w₀ ≠ w_star) :
    let err (w : ℝ) : ℝ := (L / 2) * (w - w_star) ^ 2
    let gradStep (lr w : ℝ) : ℝ := w - lr * (L * (w - w_star))
    (err (gradStep η w₀) = (1 - η * L) ^ 2 * err w₀) ∧
    (err (gradStep 0 w₀) = err w₀ ∧
      (resR < floorR + plastOverhead + err w₀ →
        resR < floorR + plastOverhead + err (gradStep 0 w₀))) ∧
    (2 < η * L →
      err w₀ < err (gradStep η w₀) ∧
      (resR ≤ floorR + plastOverhead + err w₀ →
        resR < floorR + plastOverhead + err (gradStep η w₀))) ∧
    (0 < η * L → η * L < 2 →
      err (gradStep η w₀) < err w₀) ∧
    ((3 : ℝ) < 1 + 1 + ((2 : ℝ) / 2) * ((2 - 0 * (2 * 2)) - 0) ^ 2 ∧
     1 + 1 + ((2 : ℝ) / 2) * ((2 - (1 / 2 : ℝ) * (2 * 2)) - 0) ^ 2 ≤ (3 : ℝ) ∧
     (3 : ℝ) < 1 + 1 + ((2 : ℝ) / 2) * ((2 - (3 / 2 : ℝ) * (2 * 2)) - 0) ^ 2) := by
  intro err gradStep
  have hDiffPos : 0 < (w₀ - w_star) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hNe)
  have hErrPos : 0 < err w₀ := by
    dsimp only [err]
    nlinarith [hL, hDiffPos]
  have hStepId : err (gradStep η w₀) = (1 - η * L) ^ 2 * err w₀ := by
    dsimp only [err, gradStep]
    ring
  have hZeroId : err (gradStep 0 w₀) = err w₀ := by
    dsimp only [err, gradStep]
    ring
  refine ⟨hStepId, ⟨hZeroId, fun hStarve => by linarith [hZeroId, hStarve]⟩,
    fun hOvershoot => ?_, fun hPos hUnder2 => ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · have hSqGt1 : 1 < (1 - η * L) ^ 2 := by nlinarith [hOvershoot]
    have hAmp : err w₀ < err (gradStep η w₀) := by nlinarith [hStepId, hSqGt1, hErrPos]
    exact ⟨hAmp, fun hCap => by linarith [hAmp, hCap]⟩
  · have hSqLt1 : (1 - η * L) ^ 2 < 1 := by nlinarith [hPos, hUnder2]
    nlinarith [hStepId, hSqLt1, hErrPos]


end GenerativeViability.ReserveCoupledReadingBridges
