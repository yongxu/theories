import WorldModelLanguage.MetaPolarity
import WorldModelLanguage.NeuralToLanguage

/-!
# Grokking Global Phase Transition & Scaling Capacity/Data Phase Diagram (`WM9`, `0` axioms)

AI-written zero-axiom (`WorldModelLanguage.MetaPolarity` + `WorldModelLanguage.NeuralToLanguage`;
`[]` axiom profile, `0` `sorry`, `0` warnings) formalization of Pillars 1 & 2, folded into
`WorldModelLanguage` and strengthened across Round 2 empirical-confrontation gaps:

1. **Part 1 — Exact Welch Bound & `k`-Sparse Capacity Scaling Wall:**
   - Constructive integer Cauchy–Schwarz (`int_cauchy_schwarz_sum_sq`) via `∑_{r,s} (x r - x s)^2 ≥ 0`.
   - Exact Frobenius–Gram trace identity (`frobenius_gram_identity`) and diagonal floor
     (`frobenius_gram_diag_lower`).
   - Exact integer Welch bound `(M - d) * S^2 ≤ d * (M - 1) * μ^2` (`exact_welch_bound`),
     positive coherence forcing (`welch_forces_pos_coherence`), `k`-sparse capacity wall
     (`welch_k_sparse_capacity_wall`), and orthogonal condensation above threshold `d ≥ M`
     (`orthogonal_condensation_above_threshold`).
2. **Part 2 — Data-Fraction Norm Flip (`norm_gap_flips_at_critical_data`):**
   - Exact L2 energy crossover between per-sample lookup memorization (`N * e₀`) and a shared
     structured circuit (`E_circ`), plus concrete `Z₄` modular-addition / shared-frequency
     witnesses (`mod4_shared_freq_exact`, `mod4_norm_flip_witness`).
3. **Part 3 — Two-Timescale Global Crossing (`2δ(t) < S(t)τ`) & Dual Regularization Wall:**
   - Constructive `Nat` Bernoulli inequality (`nat_bernoulli_pow`) and shrinkage crossing
     (`nat_pow_shrinkage_crosses`), `two_timescale_crosses_coherence_threshold`,
     `two_timescale_grokking_recovers_symbols`, and dual regularization walls
     (`zero_wd_never_crosses`, `over_wd_collapses_signal`).
4. **Part 4 — Signed / Cancellation Recovery vs. Worst-Case `L₁`:**
   - `signed_cancellation_recovers_masks` and `signed_recovery_beats_l1_witness`.
5. **Part 5 — Exact Hypercube RMS Concentration & Chebyshev Majority Recovery (Round 2 Gap 1):**
   - `signed_sum_second_moment_eq_l2_sq`, `l1_vs_rms_n_gap`, `chebyshev_sign_tail_bound`,
     `rms_margin_certifies_high_prob_recovery`, and `chebyshev_beats_l1_witness`.
6. **Part 6 — Coupled Ratio Crossing & Precursor Lead-Lag (Round 2 Gap 2):**
   - `coupled_ratio_crosses_threshold`, `precursor_strictly_precedes_tight_margin`, and
     `coupled_lead_lag_witness`.
7. **Part 7 — Joint `(d, f)` Capacity–Data Phase Cone (Round 2 Gap 3):**
   - `joint_capacity_data_phase_cone` and `joint_phase_cone_witness`.
8. **Part 8 — Epistemic Boundaries (`验 ⊭`, `独 ⊭`):**
   - `finite_grok_prefix_undecided` and `grok_phase_eval_indep`.

Not proved and outside this module (Rule 2 limitations): continuous measure spaces,
floating-point AdamW optimization trajectories, empirical `p = 17` or LLM grokking curves,
and normative selection rules derived from dynamical phase laws.
-/

namespace WorldModelLanguage.GrokkingScaling

open WorldModelLanguage.MetaPolarity
open WorldModelLanguage.NeuralToLanguage

/-! ## Part 0: Zero-Axiom `Nat`, `Int`, and `sumIdx` Extensions -/

theorem nat_beq_eq_true_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Becoming.beq_self b

theorem nat_eq_of_beq_eq_true : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq_eq_true h)

theorem nat_pow_pos {a : Nat} (ha : 0 < a) : ∀ t : Nat, 0 < a ^ t
  | 0 => Nat.zero_lt_succ 0
  | t + 1 => Nat.mul_pos (nat_pow_pos ha t) ha

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ t : Nat, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (nat_pow_le_pow_left h t) h

theorem nat_lt_of_mul_lt_mul_left {c a b : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have hMul : c * b ≤ c * a := Nat.mul_le_mul_left c hge
    exact absurd (Nat.lt_of_lt_of_le h hMul) (Nat.lt_irrefl _)

theorem nat_lt_of_ble_eq_false : ∀ {a b : Nat}, Nat.ble a b = false → b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (nat_lt_of_ble_eq_false h)

/-- **Constructive `Nat` Bernoulli Inequality (`nat_bernoulli_pow`):**
For every `x, t : Nat`, `1 + t * x ≤ (1 + x) ^ t`. -/
theorem nat_bernoulli_pow (x : Nat) : ∀ t : Nat, 1 + t * x ≤ (1 + x) ^ t
  | 0 => by rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl 1
  | t + 1 => by
    have ih := nat_bernoulli_pow x t
    have hMul : (1 + t * x) * (1 + x) ≤ (1 + x) ^ t * (1 + x) :=
      Nat.mul_le_mul_right (1 + x) ih
    have hExp : (1 + t * x) * (1 + x) = 1 + (t + 1) * x + t * (x * x) := by
      rw [Nat.mul_add (1 + t * x) 1 x, Nat.mul_one, nat_add_mul 1 (t * x) x, Nat.one_mul,
        Becoming.mul_assoc_nat t x x, nat_add_mul t 1 x, Nat.one_mul]
      rw [Nat.add_assoc 1 (t * x) (x + t * (x * x)), ← Nat.add_assoc (t * x) x (t * (x * x)),
        ← Nat.add_assoc 1 (t * x + x) (t * (x * x))]
    have hDrop : 1 + (t + 1) * x ≤ 1 + (t + 1) * x + t * (x * x) :=
      Nat.le_add_right _ _
    exact Nat.le_trans hDrop (Nat.le_trans (Nat.le_of_eq hExp.symm) hMul)

/-- Auxiliary `Nat` growth lemma: for `q + 1 ≤ p`, `q ^ t * (q + t) ≤ q * p ^ t` for all `t`. -/
theorem nat_pow_linear_gap {q p : Nat} (hqp : q + 1 ≤ p) :
    ∀ t : Nat, q ^ t * (q + t) ≤ q * p ^ t
  | 0 => by rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.mul_one]; exact Nat.le_refl q
  | t + 1 => by
    have ih := nat_pow_linear_gap hqp t
    have h1 : q ^ t * (q + t) * (q + 1) ≤ q * p ^ t * (q + 1) :=
      Nat.mul_le_mul_right (q + 1) ih
    have h2 : q * p ^ t * (q + 1) ≤ q * p ^ t * p :=
      Nat.mul_le_mul_left (q * p ^ t) hqp
    have hR : q * p ^ t * p = q * p ^ (t + 1) := by
      rw [Becoming.mul_assoc_nat q (p ^ t) p]
      rfl
    have hL : q ^ (t + 1) * (q + (t + 1)) ≤ q ^ t * (q + t) * (q + 1) := by
      have hStep : (q + t) * (q + 1) = q * (q + (t + 1)) + t := by
        rw [Nat.mul_add (q + t) q 1, Nat.mul_one, nat_add_mul q t q, Nat.mul_comm t q,
          Nat.mul_add q q (t + 1), Nat.mul_add q t 1, Nat.mul_one]
        rw [← Nat.add_assoc (q * q + q * t) q t]
        apply congrArg (· + t)
        rw [Nat.add_assoc (q * q) (q * t) q, Nat.add_comm (q * t) q, ← Nat.add_assoc (q * q) q (q * t),
          Nat.add_assoc (q * q) q (q * t), Nat.add_comm q (q * t), ← Nat.add_assoc (q * q) (q * t) q]
      have hEq : q ^ t * (q + t) * (q + 1) = q ^ (t + 1) * (q + (t + 1)) + q ^ t * t := by
        rw [Becoming.mul_assoc_nat (q ^ t) (q + t) (q + 1), hStep, Nat.mul_add,
          ← Becoming.mul_assoc_nat (q ^ t) q (q + (t + 1))]
        rfl
      rw [hEq]
      exact Nat.le_add_right _ _
    exact Nat.le_trans hL (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq hR)))

/-- Constructive finite crossing time `T = q * A + 1` for multiplicative `Nat` shrinkage
`q < p`, `0 < B`, yielding `q ^ t * A < p ^ t * B` for all `t ≥ q * A + 1`. -/
theorem nat_pow_shrinkage_crosses {q p A B : Nat} (hqp : q < p) (hB : 0 < B) :
    ∀ t : Nat, q * A + 1 ≤ t → q ^ t * A < p ^ t * B
  | 0, ht => absurd ht (Nat.not_succ_le_zero _)
  | t + 1, ht => by
    cases q with
    | zero =>
      have hZero : 0 ^ (t + 1) * A = 0 := by
        change (0 ^ t * 0) * A = 0
        rw [Nat.mul_zero, Nat.zero_mul]
      rw [hZero]
      exact Nat.mul_pos (nat_pow_pos hqp (t + 1)) hB
    | succ q' =>
      let q := q' + 1
      have hqPos : 0 < q := Nat.zero_lt_succ q'
      have hGap := nat_pow_linear_gap hqp (t + 1)
      have hLt : q * A + 1 ≤ q + (t + 1) := Nat.le_trans ht (Nat.le_add_left (t + 1) q)
      have hPowPos : 0 < q ^ (t + 1) := nat_pow_pos hqPos (t + 1)
      have hMulLt : q ^ (t + 1) * (q * A) < q ^ (t + 1) * (q + (t + 1)) := by
        have hM := Nat.mul_le_mul_left (q ^ (t + 1)) hLt
        rw [Nat.mul_add, Nat.mul_one] at hM
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPowPos) hM
      have hL : q * (q ^ (t + 1) * A) = q ^ (t + 1) * (q * A) := by
        rw [← Becoming.mul_assoc_nat q (q ^ (t + 1)) A, Nat.mul_comm q (q ^ (t + 1)), Becoming.mul_assoc_nat]
      have hR : q * p ^ (t + 1) ≤ q * (p ^ (t + 1) * B) := by
        have hM := Nat.mul_le_mul_left (p ^ (t + 1)) hB
        rw [Nat.mul_one] at hM
        exact Nat.mul_le_mul_left q hM
      have hChain : q * (q ^ (t + 1) * A) < q * (p ^ (t + 1) * B) :=
        Nat.lt_of_lt_of_le (hL ▸ Nat.lt_of_lt_of_le hMulLt hGap) hR
      exact nat_lt_of_mul_lt_mul_left hChain

theorem int_zero_mul (x : Int) : 0 * x = 0 := by
  rw [int_mul_comm, int_mul_zero]

theorem int_one_mul (x : Int) : 1 * x = x := by
  cases x with
  | ofNat n => change Int.ofNat (1 * n) = Int.ofNat n; rw [Nat.one_mul]
  | negSucc n => change -(Int.ofNat (1 * (n + 1))) = Int.negSucc n; rw [Nat.one_mul]; rfl

theorem int_mul_one (x : Int) : x * 1 = x := by
  rw [int_mul_comm, int_one_mul]

theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_mul_comm (x - y) z, int_mul_sub, int_mul_comm z x, int_mul_comm z y]

theorem int_sub_zero (x : Int) : x - 0 = x := by
  change x + -(0 : Int) = x
  exact Int.add_zero x

theorem int_lt_of_lt_of_le {a b c : Int} (hab : a < b) (hbc : b ≤ c) : a < c :=
  int_le_trans hab hbc

theorem int_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) : a < c :=
  int_lt_of_le_of_lt (int_le_of_lt hab) hbc

theorem int_add_lt_add_left {a b : Int} (h : a < b) (c : Int) : c + a < c + b := by
  change (c + a) + 1 ≤ c + b
  rw [int_add_assoc c a 1]
  exact int_add_le_add_left h c

theorem int_add_lt_add_right {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  rw [int_add_comm a c, int_add_comm b c]
  exact int_add_lt_add_left h c

theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  change (b - a - 0).NonNeg at h
  rw [int_sub_zero] at h
  exact h

theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  have h1 := int_add_le_add_right h a
  change 1 + a ≤ b - a + a at h1
  rw [int_sub_add_cancel, int_add_comm 1 a] at h1
  exact h1

theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  have h1 := int_add_le_add_right h (-a)
  change (a + 1) - a ≤ b - a at h1
  have hEq : (a + 1) - a = 1 := by
    change (a + 1) + -a = 1
    rw [int_add_comm a 1, int_add_assoc 1 a (-a), int_add_right_neg, Int.add_zero]
  rw [hEq] at h1
  exact h1

theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  change (a - 1).NonNeg at ha
  change (b - 1).NonNeg at hb
  cases a with
  | negSucc _ => cases ha
  | ofNat m =>
    cases m with
    | zero => cases ha
    | succ m' =>
      cases b with
      | negSucc _ => cases hb
      | ofNat n =>
        cases n with
        | zero => cases hb
        | succ n' =>
          change ((Int.ofNat ((m' + 1) * (n' + 1))) - 1).NonNeg
          have hPos : 0 < (m' + 1) * (n' + 1) :=
            Nat.mul_pos (Nat.zero_lt_succ m') (Nat.zero_lt_succ n')
          rw [int_sub_eq_subNatNat]
          exact subNatNat_nonneg_of_le hPos

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  change (a - 0).NonNeg at ha
  change (b - 0).NonNeg at hb
  rw [int_sub_zero] at ha hb
  cases a with
  | negSucc _ => cases ha
  | ofNat m =>
    cases b with
    | negSucc _ => cases hb
    | ofNat n => exact Int.NonNeg.mk (m * n)

theorem int_mul_lt_mul_of_pos_left {a b c : Int} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hDiff : 0 < b - a := int_sub_pos_of_lt h
  have hProd : 0 < c * (b - a) := int_mul_pos hc hDiff
  rw [int_mul_sub] at hProd
  exact int_lt_of_sub_pos hProd

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_lt_mul_of_pos_left h hc

theorem int_le_of_mul_le_mul_left {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  change (c * b - c * a).NonNeg at h
  rw [← int_mul_sub] at h
  change (b - a).NonNeg
  change (c - 1).NonNeg at hc
  cases c with
  | negSucc _ => cases hc
  | ofNat k =>
    cases k with
    | zero => cases hc
    | succ k' =>
      cases hba : b - a with
      | ofNat m => exact Int.NonNeg.mk m
      | negSucc m =>
        rw [hba] at h
        have hBad : Int.ofNat (k' + 1) * Int.negSucc m =
            Int.negSucc (k' * (m + 1) + m) := by
          change -(Int.ofNat ((k' + 1) * (m + 1))) = Int.negSucc (k' * (m + 1) + m)
          have hEq : (k' + 1) * (m + 1) = (k' * (m + 1) + m) + 1 := by
            rw [nat_add_mul, Nat.one_mul, Nat.add_assoc]
          rw [hEq]; rfl
        rw [hBad] at h
        cases h

theorem int_le_of_mul_le_mul_right {c a b : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rw [int_mul_comm a c, int_mul_comm b c] at h
  exact int_le_of_mul_le_mul_left hc h

theorem int_lt_of_mul_lt_mul_left {c a b : Int} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  have hDiff : 0 < c * b - c * a := int_sub_pos_of_lt h
  rw [← int_mul_sub] at hDiff
  change (c - 1).NonNeg at hc
  change (c * (b - a) - 1).NonNeg at hDiff
  cases c with
  | negSucc _ => cases hc
  | ofNat k =>
    cases k with
    | zero => cases hc
    | succ k' =>
      cases hba : b - a with
      | negSucc m =>
        rw [hba] at hDiff
        have hNeg : Int.ofNat (k' + 1) * Int.negSucc m =
            Int.negSucc (k' * (m + 1) + m) := by
          change -(Int.ofNat ((k' + 1) * (m + 1))) = Int.negSucc (k' * (m + 1) + m)
          have hEq : (k' + 1) * (m + 1) = (k' * (m + 1) + m) + 1 := by
            rw [nat_add_mul, Nat.one_mul, Nat.add_assoc]
          rw [hEq]; rfl
        rw [hNeg] at hDiff
        cases hDiff
      | ofNat m =>
        cases m with
        | zero =>
          have hZ : Int.ofNat (k' + 1) * Int.ofNat 0 = 0 := int_mul_zero _
          rw [hba, hZ] at hDiff
          cases hDiff
        | succ m' =>
          apply int_lt_of_sub_pos
          rw [hba]
          change (Int.ofNat (m' + 1) - 1).NonNeg
          rw [int_sub_eq_subNatNat]
          dsimp only [intPos, intNeg]
          rw [Nat.zero_add, Nat.add_zero]
          exact subNatNat_nonneg_of_le (Nat.zero_lt_succ m')

theorem int_ofNat_lt_of_lt {a b : Nat} (h : a < b) : Int.ofNat a < Int.ofNat b := by
  change (Int.ofNat b - (Int.ofNat a + 1)).NonNeg
  have hEq : Int.ofNat a + 1 = Int.ofNat (a + 1) := rfl
  rw [hEq, int_sub_eq_subNatNat]
  dsimp only [intPos, intNeg]
  rw [Nat.zero_add, Nat.add_zero]
  exact subNatNat_nonneg_of_le h

theorem int_ofNat_le_of_le {a b : Nat} (h : a ≤ b) : Int.ofNat a ≤ Int.ofNat b := by
  change (Int.ofNat b - Int.ofNat a).NonNeg
  rw [int_sub_eq_subNatNat]
  dsimp only [intPos, intNeg]
  rw [Nat.zero_add, Nat.add_zero]
  exact subNatNat_nonneg_of_le h

theorem int_zero_lt_ofNat {n : Nat} (hn : 0 < n) : (0 : Int) < Int.ofNat n :=
  int_ofNat_lt_of_lt hn

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.NonNeg.mk (n * n)
  | negSucc n => exact Int.NonNeg.mk ((n + 1) * (n + 1))

theorem int_of_two_mul_nonneg {z : Int} (h : 0 ≤ 2 * z) : 0 ≤ z := by
  change (2 * z - 0).NonNeg at h
  rw [int_sub_zero] at h
  cases z with
  | ofNat n => exact Int.NonNeg.mk n
  | negSucc n =>
    have hBad : (2 : Int) * Int.negSucc n = Int.negSucc (n + n + 1) := by
      rw [int_two_mul]
      rfl
    rw [hBad] at h
    cases h

theorem int_sq_lt_sq_of_nonneg_lt {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have hb : 0 < b := int_lt_of_le_of_lt ha hab
  have hSumPos : 0 < b + a := by
    have h1 := int_add_lt_add_right hb a
    rw [int_zero_add] at h1
    exact int_lt_of_le_of_lt ha h1
  have hDiffPos : 0 < b - a := int_sub_pos_of_lt hab
  have hProd : 0 < (b - a) * (b + a) := int_mul_pos hDiffPos hSumPos
  have hEq : (b - a) * (b + a) = b * b - a * a := by
    rw [int_sub_mul, int_mul_add, int_mul_add, int_mul_comm a b]
    change (b * b + b * a) + -(b * a + a * a) = b * b + -(a * a)
    rw [int_neg_add, int_add_assoc (b * b) (b * a), ← int_add_assoc (b * a) (-(b * a)),
      int_add_right_neg, int_zero_add]
  rw [hEq] at hProd
  exact int_lt_of_sub_pos hProd

theorem absZ_mul_absZ (x : Int) : absZ x * absZ x = x * x := by
  cases x with
  | ofNat _ => rfl
  | negSucc _ => rfl

theorem int_sq_le_sq_of_nonneg_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := int_le_trans ha hab
  exact int_le_trans (int_mul_le_mul_of_nonneg_left hab ha) (int_mul_le_mul_of_nonneg_right hab hb)

theorem int_sq_le_sq_of_absZ_le {x μ : Int} (h : absZ x ≤ μ) : x * x ≤ μ * μ := by
  rw [← absZ_mul_absZ x]
  exact int_sq_le_sq_of_nonneg_le (absZ_nonneg x) h

theorem sumIdx_sub (n : Nat) (f g : Fin n → Int) :
    sumIdx n (fun i => f i - g i) = sumIdx n f - sumIdx n g := by
  change sumIdx n (fun i => f i + -(g i)) = sumIdx n f + -(sumIdx n g)
  rw [sumIdx_add, sumIdx_neg]

theorem sumIdx_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumIdx n (fun i => f i * c) = sumIdx n f * c := by
  have h : sumIdx n (fun i => f i * c) = sumIdx n (fun i => c * f i) :=
    sumIdx_congr n (fun i => int_mul_comm (f i) c)
  rw [h, sumIdx_mul_left, int_mul_comm]

theorem sumIdx_const : ∀ (n : Nat) (c : Int),
    sumIdx n (fun _ => c) = Int.ofNat n * c
  | 0, c => (int_zero_mul c).symm
  | n + 1, c => by
    show c + sumIdx n (fun _ => c) = Int.ofNat (n + 1) * c
    rw [sumIdx_const n c]
    have hEq : Int.ofNat (n + 1) = 1 + Int.ofNat n := by
      change Int.ofNat (n + 1) = Int.ofNat (1 + n)
      rw [Nat.add_comm 1 n]
    rw [hEq, int_add_mul, int_one_mul]

theorem sumIdx_nonneg (n : Nat) {f : Fin n → Int} (hf : ∀ i, 0 ≤ f i) : 0 ≤ sumIdx n f := by
  have h0 : sumIdx n (fun _ => 0) = 0 := by
    rw [sumIdx_const, int_mul_zero]
  rw [← h0]
  exact sumIdx_le_sumIdx n hf

theorem sumIdx_mul_sumIdx (m n : Nat) (f : Fin m → Int) (g : Fin n → Int) :
    sumIdx m f * sumIdx n g = sumIdx m (fun r => sumIdx n (fun s => f r * g s)) := by
  rw [← sumIdx_mul_right m f (sumIdx n g)]
  exact sumIdx_congr m (fun r => (sumIdx_mul_left n (f r) g).symm)

theorem sumIdx_offDiag_const : ∀ (M : Nat) (i : Fin M) (c : Int),
    sumIdx M (offDiagTerm i (fun _ => c)) = Int.ofNat (M - 1) * c
  | 0, i, _ => Fin.elim0 i
  | M + 1, i, c => by
    have hSplit := sumIdx_split_at (M + 1) i (fun _ => c)
    rw [sumIdx_const (M + 1) c] at hSplit
    have hM1 : Int.ofNat (M + 1) = 1 + Int.ofNat M := by
      change Int.ofNat (M + 1) = Int.ofNat (1 + M)
      rw [Nat.add_comm 1 M]
    rw [hM1, int_add_mul, int_one_mul] at hSplit
    have hSub : c + Int.ofNat M * c - c =
        c + sumIdx (M + 1) (offDiagTerm i (fun _ => c)) - c :=
      congrArg (· - c) hSplit
    rw [int_add_comm c (Int.ofNat M * c), int_add_sub_cancel,
      int_add_comm c (sumIdx (M + 1) _), int_add_sub_cancel] at hSub
    change sumIdx (M + 1) (offDiagTerm i (fun _ => c)) = Int.ofNat M * c
    exact hSub.symm

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | t + 1 => intPow x t * x

theorem intPow_ofNat_eq (n : Nat) : ∀ t : Nat, intPow (Int.ofNat n) t = Int.ofNat (n ^ t)
  | 0 => rfl
  | t + 1 => by
    change intPow (Int.ofNat n) t * Int.ofNat n = Int.ofNat (n ^ t * n)
    rw [intPow_ofNat_eq n t]
    rfl

theorem intPow_pos {p : Int} (hp : 0 < p) : ∀ t : Nat, 0 < intPow p t
  | 0 => int_zero_lt_ofNat (Nat.zero_lt_succ 0)
  | t + 1 => int_mul_pos (intPow_pos hp t) hp

theorem intPow_nonneg {p : Int} (hp : 0 ≤ p) : ∀ t : Nat, 0 ≤ intPow p t
  | 0 => Int.NonNeg.mk 1
  | t + 1 => int_mul_nonneg (intPow_nonneg hp t) hp

theorem intPow_add (x : Int) (m : Nat) : ∀ n : Nat,
    intPow x (m + n) = intPow x m * intPow x n
  | 0 => (int_mul_one (intPow x m)).symm
  | n + 1 => by
    change intPow x (m + n) * x = intPow x m * (intPow x n * x)
    rw [intPow_add x m n, int_mul_assoc]

def signedInterference {M d : Nat} (D : Fin M → Vec d) (a : Fin M → Int) (i : Fin M) : Int :=
  sumIdx M (offDiagTerm i (fun j => a j * dot (D i) (D j)))

/-! ## Part 1: Exact Welch Bound & `k`-Sparse Capacity Scaling Wall -/

/-- **Constructive Integer Cauchy–Schwarz (`int_cauchy_schwarz_sum_sq`):**
For any `x : Fin d → Int`, `(∑_r x r)^2 ≤ d * ∑_r (x r)^2`, proved constructively via
`∑_{r,s} (x r - x s)^2 = 2 * (d * ∑_r (x r)^2 - (∑_r x r)^2) ≥ 0`. -/
theorem int_cauchy_schwarz_sum_sq (d : Nat) (x : Fin d → Int) :
    sumIdx d x * sumIdx d x ≤ Int.ofNat d * sumIdx d (fun r => x r * x r) := by
  have hNonneg : 0 ≤ sumIdx d (fun r => sumIdx d (fun s => (x r - x s) * (x r - x s))) := by
    apply sumIdx_nonneg d
    intro r
    apply sumIdx_nonneg d
    intro s
    exact int_sq_nonneg (x r - x s)
  have hExpand : ∀ r s : Fin d,
      (x r - x s) * (x r - x s) = (x r * x r + x s * x s) - 2 * (x r * x s) := by
    intro r s
    rw [int_sub_mul, int_mul_sub, int_mul_sub, int_mul_comm (x s) (x r), int_two_mul]
    change (x r * x r + -(x r * x s)) + -(x r * x s + -(x s * x s)) =
      (x r * x r + x s * x s) + -(x r * x s + x r * x s)
    rw [int_neg_add, Int.neg_neg, int_neg_add]
    rw [int_add_assoc (x r * x r) (-(x r * x s)), ← int_add_assoc (-(x r * x s)) (-(x r * x s)) (x s * x s),
      int_add_comm (-(x r * x s) + -(x r * x s)) (x s * x s), ← int_add_assoc (x r * x r) (x s * x s)]
  have hDouble : sumIdx d (fun r => sumIdx d (fun s => (x r - x s) * (x r - x s))) =
      2 * (Int.ofNat d * sumIdx d (fun r => x r * x r) - sumIdx d x * sumIdx d x) := by
    have hCong : sumIdx d (fun r => sumIdx d (fun s => (x r - x s) * (x r - x s))) =
        sumIdx d (fun r => sumIdx d (fun s => (x r * x r + x s * x s) - 2 * (x r * x s))) :=
      sumIdx_congr d (fun r => sumIdx_congr d (fun s => hExpand r s))
    rw [hCong]
    have hIn : ∀ r : Fin d,
        sumIdx d (fun s => (x r * x r + x s * x s) - 2 * (x r * x s)) =
        (Int.ofNat d * (x r * x r) + sumIdx d (fun s => x s * x s)) - 2 * (x r * sumIdx d x) := by
      intro r
      rw [sumIdx_sub d (fun s => x r * x r + x s * x s) (fun s => 2 * (x r * x s)),
        sumIdx_add d (fun _ => x r * x r) (fun s => x s * x s),
        sumIdx_const d (x r * x r),
        sumIdx_mul_left d 2 (fun s => x r * x s),
        sumIdx_mul_left d (x r) x]
    rw [sumIdx_congr d hIn,
      sumIdx_sub d (fun r => Int.ofNat d * (x r * x r) + sumIdx d (fun s => x s * x s))
        (fun r => 2 * (x r * sumIdx d x)),
      sumIdx_add d (fun r => Int.ofNat d * (x r * x r)) (fun _ => sumIdx d (fun s => x s * x s)),
      sumIdx_mul_left d (Int.ofNat d) (fun r => x r * x r),
      sumIdx_const d (sumIdx d (fun s => x s * x s)),
      sumIdx_mul_left d 2 (fun r => x r * sumIdx d x),
      sumIdx_mul_right d x (sumIdx d x),
      ← int_two_mul (Int.ofNat d * sumIdx d (fun r => x r * x r)),
      int_mul_sub 2 (Int.ofNat d * sumIdx d (fun r => x r * x r)) (sumIdx d x * sumIdx d x)]
  rw [hDouble] at hNonneg
  exact int_le_of_sub_nonneg (int_of_two_mul_nonneg hNonneg)

/-- **Exact Frobenius–Gram Trace Identity (`frobenius_gram_identity`):**
`∑_{i,j} ⟨D i, D j⟩^2 = ∑_{r,s} (∑_i D i r * D i s)^2`. -/
theorem frobenius_gram_identity {M d : Nat} (D : Fin M → Vec d) :
    sumIdx M (fun i => sumIdx M (fun j => dot (D i) (D j) * dot (D i) (D j))) =
    sumIdx d (fun r => sumIdx d (fun s =>
      sumIdx M (fun i => D i r * D i s) * sumIdx M (fun i => D i r * D i s))) := by
  have hL : sumIdx M (fun i => sumIdx M (fun j => dot (D i) (D j) * dot (D i) (D j))) =
      sumIdx M (fun i => sumIdx M (fun j =>
        sumIdx d (fun r => sumIdx d (fun s => (D i r * D j r) * (D i s * D j s))))) := by
    apply sumIdx_congr M
    intro i
    apply sumIdx_congr M
    intro j
    exact sumIdx_mul_sumIdx d d (fun r => D i r * D j r) (fun s => D i s * D j s)
  have hR : sumIdx d (fun r => sumIdx d (fun s =>
        sumIdx M (fun i => D i r * D i s) * sumIdx M (fun i => D i r * D i s))) =
      sumIdx d (fun r => sumIdx d (fun s =>
        sumIdx M (fun i => sumIdx M (fun j => (D i r * D i s) * (D j r * D j s))))) := by
    apply sumIdx_congr d
    intro r
    apply sumIdx_congr d
    intro s
    exact sumIdx_mul_sumIdx M M (fun i => D i r * D i s) (fun j => D j r * D j s)
  rw [hL, hR]
  have hSwap1 : ∀ i j : Fin M,
      sumIdx d (fun r => sumIdx d (fun s => (D i r * D j r) * (D i s * D j s))) =
      sumIdx d (fun r => sumIdx d (fun s => (D i r * D i s) * (D j r * D j s))) := by
    intro i j
    apply sumIdx_congr d
    intro r
    apply sumIdx_congr d
    intro s
    rw [int_mul_assoc (D i r) (D j r) (D i s * D j s),
      ← int_mul_assoc (D j r) (D i s) (D j s),
      int_mul_comm (D j r) (D i s),
      int_mul_assoc (D i s) (D j r) (D j s),
      ← int_mul_assoc (D i r) (D i s) (D j r * D j s)]
  rw [sumIdx_congr M (fun i => sumIdx_congr M (fun j => hSwap1 i j))]
  have hComm1 : sumIdx M (fun i => sumIdx M (fun j =>
        sumIdx d (fun r => sumIdx d (fun s => (D i r * D i s) * (D j r * D j s))))) =
      sumIdx M (fun i => sumIdx d (fun r =>
        sumIdx M (fun j => sumIdx d (fun s => (D i r * D i s) * (D j r * D j s))))) :=
    sumIdx_congr M (fun i => sumIdx_comm M d (fun j r =>
      sumIdx d (fun s => (D i r * D i s) * (D j r * D j s))))
  rw [hComm1, sumIdx_comm M d]
  apply sumIdx_congr d
  intro r
  have hComm2 : sumIdx M (fun i => sumIdx M (fun j =>
        sumIdx d (fun s => (D i r * D i s) * (D j r * D j s)))) =
      sumIdx M (fun i => sumIdx d (fun s =>
        sumIdx M (fun j => (D i r * D i s) * (D j r * D j s)))) :=
    sumIdx_congr M (fun i => sumIdx_comm M d (fun j s => (D i r * D i s) * (D j r * D j s)))
  rw [hComm2, sumIdx_comm M d]

/-- **Frobenius Diagonal Floor (`frobenius_gram_diag_lower`):**
Dropping off-diagonal `(r ≠ s)` squares yields
`∑_r (∑_i D i r^2)^2 ≤ ∑_{i,j} ⟨D i, D j⟩^2`. -/
theorem frobenius_gram_diag_lower {M d : Nat} (D : Fin M → Vec d) :
    sumIdx d (fun r => sumIdx M (fun i => D i r * D i r) * sumIdx M (fun i => D i r * D i r)) ≤
    sumIdx M (fun i => sumIdx M (fun j => dot (D i) (D j) * dot (D i) (D j))) := by
  rw [frobenius_gram_identity]
  apply sumIdx_le_sumIdx d
  intro r
  let g : Fin d → Int := fun s =>
    sumIdx M (fun i => D i r * D i s) * sumIdx M (fun i => D i r * D i s)
  have hSplit := sumIdx_split_at d r g
  have hOffNonneg : 0 ≤ sumIdx d (offDiagTerm r g) := by
    apply sumIdx_nonneg d
    intro s
    unfold offDiagTerm
    cases Nat.beq s.val r.val
    · exact int_sq_nonneg _
    · exact int_le_refl 0
  have hAdd := int_add_le_add_left hOffNonneg (g r)
  rw [Int.add_zero, ← hSplit] at hAdd
  exact hAdd

/-- **Exact Welch Bound (`exact_welch_bound`):**
For ANY `D : Fin M → Vec d` with `0 < d`, `0 < M`, `⟨D i, D i⟩ = S`, and `|⟨D i, D j⟩| ≤ μ` for
`i ≠ j`, `(M - d) * S^2 ≤ d * (M - 1) * μ^2` (over `Int` so subtraction never truncates). -/
theorem exact_welch_bound {M d : Nat} {D : Fin M → Vec d} {S μ : Int}
    (hd : 0 < d) (hM : 0 < M)
    (hDiag : ∀ i : Fin M, dot (D i) (D i) = S)
    (hOff : ∀ i j : Fin M, i.val ≠ j.val → absZ (dot (D i) (D j)) ≤ μ) :
    (Int.ofNat M - Int.ofNat d) * (S * S) ≤
    Int.ofNat d * Int.ofNat (M - 1) * (μ * μ) := by
  let colSq : Fin d → Int := fun r => sumIdx M (fun i => D i r * D i r)
  have hColSum : sumIdx d colSq = Int.ofNat M * S := by
    unfold colSq
    rw [sumIdx_comm d M (fun r i => D i r * D i r)]
    have hDiagSum : sumIdx M (fun i => sumIdx d (fun r => D i r * D i r)) =
        sumIdx M (fun _ => S) :=
      sumIdx_congr M (fun i => hDiag i)
    rw [hDiagSum, sumIdx_const]
  have hCS := int_cauchy_schwarz_sum_sq d colSq
  rw [hColSum] at hCS
  have hdNonneg : 0 ≤ Int.ofNat d := int_le_of_lt (int_zero_lt_ofNat hd)
  have hFrobLow : Int.ofNat d * sumIdx d (fun r => colSq r * colSq r) ≤
      Int.ofNat d * sumIdx M (fun i => sumIdx M (fun j => dot (D i) (D j) * dot (D i) (D j))) :=
    int_mul_le_mul_of_nonneg_left (frobenius_gram_diag_lower D) hdNonneg
  have hLow : (Int.ofNat M * S) * (Int.ofNat M * S) ≤
      Int.ofNat d * sumIdx M (fun i => sumIdx M (fun j => dot (D i) (D j) * dot (D i) (D j))) :=
    int_le_trans hCS hFrobLow
  have hRowUp : ∀ i : Fin M,
      sumIdx M (fun j => dot (D i) (D j) * dot (D i) (D j)) ≤
      S * S + Int.ofNat (M - 1) * (μ * μ) := by
    intro i
    rw [sumIdx_split_at M i (fun j => dot (D i) (D j) * dot (D i) (D j)), hDiag i]
    apply int_add_le_add_left
    rw [← sumIdx_offDiag_const M i (μ * μ)]
    apply sumIdx_le_sumIdx M
    intro j
    unfold offDiagTerm
    cases hEq : Nat.beq j.val i.val
    · have hNe : i.val ≠ j.val := fun h =>
        Bool.noConfusion (hEq.symm.trans (nat_beq_eq_true_of_eq h.symm))
      exact int_sq_le_sq_of_absZ_le (hOff i j hNe)
    · exact int_le_refl 0
  have hFrobUp : sumIdx M (fun i => sumIdx M (fun j => dot (D i) (D j) * dot (D i) (D j))) ≤
      Int.ofNat M * (S * S + Int.ofNat (M - 1) * (μ * μ)) := by
    rw [← sumIdx_const M (S * S + Int.ofNat (M - 1) * (μ * μ))]
    exact sumIdx_le_sumIdx M hRowUp
  have hUp : Int.ofNat d * sumIdx M (fun i => sumIdx M (fun j => dot (D i) (D j) * dot (D i) (D j))) ≤
      Int.ofNat d * (Int.ofNat M * (S * S + Int.ofNat (M - 1) * (μ * μ))) :=
    int_mul_le_mul_of_nonneg_left hFrobUp hdNonneg
  have hComb := int_le_trans hLow hUp
  have hLHS : (Int.ofNat M * S) * (Int.ofNat M * S) =
      Int.ofNat M * (Int.ofNat M * (S * S)) := by
    rw [int_mul_assoc (Int.ofNat M) S (Int.ofNat M * S),
      ← int_mul_assoc S (Int.ofNat M) S,
      int_mul_comm S (Int.ofNat M),
      int_mul_assoc (Int.ofNat M) S S]
  have hRHS : Int.ofNat d * (Int.ofNat M * (S * S + Int.ofNat (M - 1) * (μ * μ))) =
      Int.ofNat M * (Int.ofNat d * (S * S) + Int.ofNat d * Int.ofNat (M - 1) * (μ * μ)) := by
    rw [← int_mul_assoc (Int.ofNat d) (Int.ofNat M),
      int_mul_comm (Int.ofNat d) (Int.ofNat M),
      int_mul_assoc (Int.ofNat M) (Int.ofNat d),
      int_mul_add (Int.ofNat d) (S * S) (Int.ofNat (M - 1) * (μ * μ)),
      ← int_mul_assoc (Int.ofNat d) (Int.ofNat (M - 1)) (μ * μ)]
  rw [hLHS, hRHS] at hComb
  have hMPos : (0 : Int) < Int.ofNat M := int_zero_lt_ofNat hM
  have hCancel := int_le_of_mul_le_mul_left hMPos hComb
  have hSub : Int.ofNat M * (S * S) - Int.ofNat d * (S * S) ≤
      Int.ofNat d * Int.ofNat (M - 1) * (μ * μ) := by
    have h1 := int_sub_le_sub_right hCancel (Int.ofNat d * (S * S))
    rw [int_add_comm (Int.ofNat d * (S * S)), int_add_sub_cancel] at h1
    exact h1
  rw [← int_sub_mul] at hSub
  exact hSub

/-- **Positive Coherence Forcing (`welch_forces_pos_coherence`):**
Whenever `0 < d < M` and `0 < S`, any coherent dictionary has strictly positive coherence `0 < μ`. -/
theorem welch_forces_pos_coherence {M d : Nat} {D : Fin M → Vec d} {S μ : Int}
    (hd : 0 < d) (hdM : d < M) (hCoh : IsCoherentDict D S μ) :
    0 < μ := by
  have hM : 0 < M := Nat.lt_trans hd hdM
  have hW := exact_welch_bound hd hM hCoh.diag_eq hCoh.off_bound
  have hDiffPos : (0 : Int) < Int.ofNat M - Int.ofNat d :=
    int_sub_pos_of_lt (int_ofNat_lt_of_lt hdM)
  have hSSPos : 0 < S * S := int_mul_pos hCoh.pos_diag hCoh.pos_diag
  have hLHSPos : 0 < (Int.ofNat M - Int.ofNat d) * (S * S) := int_mul_pos hDiffPos hSSPos
  have hRHSPos : 0 < Int.ofNat d * Int.ofNat (M - 1) * (μ * μ) :=
    int_lt_of_lt_of_le hLHSPos hW
  have h2 : 1 < M := Nat.lt_of_le_of_lt hd hdM
  have hMuNonneg : 0 ≤ μ :=
    int_le_trans (absZ_nonneg (dot (D ⟨0, hM⟩) (D ⟨1, h2⟩)))
      (hCoh.off_bound ⟨0, hM⟩ ⟨1, h2⟩ (fun h => Nat.noConfusion h))
  change (μ - 0).NonNeg at hMuNonneg
  rw [int_sub_zero] at hMuNonneg
  cases μ with
  | negSucc _ => cases hMuNonneg
  | ofNat m =>
    cases m with
    | zero =>
      have hZ : (Int.ofNat 0 : Int) * Int.ofNat 0 = 0 := rfl
      rw [hZ, int_mul_zero] at hRHSPos
      exact absurd hRHSPos (int_lt_irrefl 0)
    | succ m' => exact int_zero_lt_ofNat (Nat.zero_lt_succ m')

/-- **`k`-Sparse Capacity Scaling Wall (`welch_k_sparse_capacity_wall`):**
For `k ≥ 2`, `0 < d < M`, and `0 < S`, whenever `d * ((M - 1) + 4 * (k - 1)^2) ≤ 4 * (k - 1)^2 * M`,
NO coherent dictionary satisfies the `k`-sparse coherence margin `2 * (k - 1) * μ < S`. -/
theorem welch_k_sparse_capacity_wall {M d k : Nat} {D : Fin M → Vec d} {S μ : Int}
    (hd : 0 < d) (hdM : d < M) (hk : 2 ≤ k) (hCoh : IsCoherentDict D S μ)
    (hWall : d * ((M - 1) + 4 * (k - 1) * (k - 1)) ≤ 4 * (k - 1) * (k - 1) * M) :
    ¬ (2 * Int.ofNat (k - 1) * μ < S) := by
  intro hMargin
  have hM : 0 < M := Nat.lt_trans hd hdM
  have h2 : 1 < M := Nat.lt_of_le_of_lt hd hdM
  have hMuNonneg : 0 ≤ μ :=
    int_le_trans (absZ_nonneg (dot (D ⟨0, hM⟩) (D ⟨1, h2⟩)))
      (hCoh.off_bound ⟨0, hM⟩ ⟨1, h2⟩ (fun h => Nat.noConfusion h))
  have hk1Pos : 0 < k - 1 := by
    obtain ⟨m, hm⟩ := Nat.le.dest hk
    have hk' : k - 1 = m + 1 := by
      rw [← hm, Nat.add_comm 2 m]
      change (m + 1) + 1 - 1 = m + 1
      rw [nat_add_sub_cancel_right]
    rw [hk']
    exact Nat.zero_lt_succ m
  have hcNonneg : 0 ≤ 2 * Int.ofNat (k - 1) * μ :=
    int_mul_nonneg (int_mul_nonneg (Int.NonNeg.mk 2) (Int.NonNeg.mk (k - 1))) hMuNonneg
  have hSqLt : (2 * Int.ofNat (k - 1) * μ) * (2 * Int.ofNat (k - 1) * μ) < S * S :=
    int_sq_lt_sq_of_nonneg_lt hcNonneg hMargin
  let c : Int := Int.ofNat (k - 1)
  have hc2 : 4 * (c * c) * (μ * μ) < S * S := by
    have hEq : (2 * c * μ) * (2 * c * μ) = 4 * (c * c) * (μ * μ) := by
      rw [int_mul_assoc (2 * c) μ (2 * c * μ),
        ← int_mul_assoc μ (2 * c) μ, int_mul_comm μ (2 * c),
        int_mul_assoc (2 * c) μ μ, ← int_mul_assoc (2 * c) (2 * c) (μ * μ),
        int_mul_assoc 2 c (2 * c), ← int_mul_assoc c 2 c, int_mul_comm c 2,
        int_mul_assoc 2 c c, ← int_mul_assoc 2 2 (c * c)]
      rfl
    rw [← hEq]
    exact hSqLt
  have hDM1Pos : (0 : Int) < Int.ofNat d * Int.ofNat (M - 1) := by
    have hdZ : (0 : Int) < Int.ofNat d := int_zero_lt_ofNat hd
    have hM1 : 0 < M - 1 := by
      obtain ⟨r, hr⟩ := Nat.le.dest h2
      have hEq : M - 1 = r + 1 := by
        rw [← hr, Nat.add_comm 2 r]
        change (r + 1) + 1 - 1 = r + 1
        rw [nat_add_sub_cancel_right]
      rw [hEq]
      exact Nat.zero_lt_succ r
    exact int_mul_pos hdZ (int_zero_lt_ofNat hM1)
  have hDM1Lt := int_mul_lt_mul_of_pos_left hc2 hDM1Pos
  have hW := exact_welch_bound hd hM hCoh.diag_eq hCoh.off_bound
  have hc4Pos : (0 : Int) < 4 * (c * c) := by
    have hcPos : (0 : Int) < c := int_zero_lt_ofNat hk1Pos
    exact int_mul_pos (int_zero_lt_ofNat (Nat.zero_lt_succ 3)) (int_mul_pos hcPos hcPos)
  have hW4 := int_mul_le_mul_of_nonneg_left hW (int_le_of_lt hc4Pos)
  have hSwap : 4 * (c * c) * (Int.ofNat d * Int.ofNat (M - 1) * (μ * μ)) =
      Int.ofNat d * Int.ofNat (M - 1) * (4 * (c * c) * (μ * μ)) := by
    rw [← int_mul_assoc (4 * (c * c)) (Int.ofNat d * Int.ofNat (M - 1)) (μ * μ),
      int_mul_comm (4 * (c * c)) (Int.ofNat d * Int.ofNat (M - 1)),
      int_mul_assoc (Int.ofNat d * Int.ofNat (M - 1)) (4 * (c * c)) (μ * μ)]
  rw [hSwap] at hW4
  have hComb : 4 * (c * c) * ((Int.ofNat M - Int.ofNat d) * (S * S)) <
      Int.ofNat d * Int.ofNat (M - 1) * (S * S) := int_lt_of_le_of_lt hW4 hDM1Lt
  rw [← int_mul_assoc (4 * (c * c)) (Int.ofNat M - Int.ofNat d) (S * S)] at hComb
  rw [int_mul_comm (4 * (c * c) * (Int.ofNat M - Int.ofNat d)) (S * S),
    int_mul_comm (Int.ofNat d * Int.ofNat (M - 1)) (S * S)] at hComb
  have hSSPos : 0 < S * S := int_mul_pos hCoh.pos_diag hCoh.pos_diag
  have hCancel := int_lt_of_mul_lt_mul_left hSSPos hComb
  rw [int_mul_sub, int_mul_comm (4 * (c * c)) (Int.ofNat M),
    int_mul_comm (4 * (c * c)) (Int.ofNat d)] at hCancel
  have hAdd := int_add_lt_add_right hCancel (Int.ofNat d * (4 * (c * c)))
  rw [int_sub_add_cancel, int_add_comm (Int.ofNat d * Int.ofNat (M - 1)),
    ← int_mul_add (Int.ofNat d)] at hAdd
  have hWallZ : Int.ofNat d * (4 * (c * c) + Int.ofNat (M - 1)) ≤
      Int.ofNat M * (4 * (c * c)) := by
    have hL : d * (4 * ((k - 1) * (k - 1)) + (M - 1)) = d * ((M - 1) + 4 * (k - 1) * (k - 1)) := by
      rw [Nat.add_comm (4 * ((k - 1) * (k - 1))) (M - 1), Becoming.mul_assoc_nat 4 (k - 1) (k - 1)]
    have hR : M * (4 * ((k - 1) * (k - 1))) = 4 * (k - 1) * (k - 1) * M := by
      rw [Nat.mul_comm M (4 * ((k - 1) * (k - 1))), Becoming.mul_assoc_nat 4 (k - 1) (k - 1)]
    have hNat : d * (4 * ((k - 1) * (k - 1)) + (M - 1)) ≤ M * (4 * ((k - 1) * (k - 1))) := by
      rw [hL, hR]
      exact hWall
    exact int_ofNat_le_of_le hNat
  exact int_lt_irrefl _ (int_lt_of_lt_of_le hAdd hWallZ)

/-- Standard orthogonal dictionary when `M ≤ d`: coordinate basis vectors achieve `μ = 0`. -/
def orthoStdDict (M d : Nat) : Fin M → Vec d :=
  fun i r => cond (Nat.beq i.val r.val) 1 0

theorem sumIdx_single_one : ∀ (d : Nat) (k : Nat), k < d →
    sumIdx d (fun r => cond (Nat.beq k r.val) (1 : Int) 0) = 1
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | d + 1, 0, _ => by
    show (1 : Int) + sumIdx d (fun r => cond (Nat.beq 0 (r.val + 1)) 1 0) = 1
    have h0 : sumIdx d (fun r => cond (Nat.beq 0 (r.val + 1)) (1 : Int) 0) = 0 :=
      (sumIdx_congr d (fun _ => rfl)).trans ((sumIdx_const d 0).trans (int_mul_zero _))
    rw [h0, Int.add_zero]
  | d + 1, k + 1, hk => by
    have hk' : k < d := Nat.lt_of_succ_lt_succ hk
    show (0 : Int) + sumIdx d (fun r => cond (Nat.beq (k + 1) (r.val + 1)) 1 0) = 1
    rw [int_zero_add]
    have hCong : sumIdx d (fun r => cond (Nat.beq (k + 1) (r.val + 1)) 1 0) =
        sumIdx d (fun r => cond (Nat.beq k r.val) 1 0) :=
      sumIdx_congr d (fun _ => rfl)
    rw [hCong]
    exact sumIdx_single_one d k hk'

theorem orthoStdDict_coherent {M d : Nat} (hMd : M ≤ d) :
    IsCoherentDict (orthoStdDict M d) 1 0 where
  pos_diag := int_zero_lt_ofNat (Nat.zero_lt_succ 0)
  diag_eq := fun i => by
    unfold dot orthoStdDict
    have h1 : sumIdx d (fun r =>
        cond (Nat.beq i.val r.val) (1 : Int) 0 * cond (Nat.beq i.val r.val) 1 0) =
        sumIdx d (fun r => cond (Nat.beq i.val r.val) 1 0) := by
      apply sumIdx_congr d
      intro r
      cases Nat.beq i.val r.val <;> rfl
    rw [h1]
    exact sumIdx_single_one d i.val (Nat.lt_of_lt_of_le i.isLt hMd)
  off_bound := fun i j hij => by
    unfold dot orthoStdDict
    have h0 : sumIdx d (fun r =>
        cond (Nat.beq i.val r.val) (1 : Int) 0 * cond (Nat.beq j.val r.val) 1 0) = 0 := by
      refine (sumIdx_congr d (fun r => ?_)).trans ((sumIdx_const d 0).trans (int_mul_zero _))
      cases h1 : Nat.beq i.val r.val
      · exact int_zero_mul _
      · cases h2 : Nat.beq j.val r.val
        · exact int_mul_zero _
        · have hei := nat_eq_of_beq_eq_true h1
          have hej := nat_eq_of_beq_eq_true h2
          exact absurd (hei.trans hej.symm) hij
    rw [h0]
    exact Int.NonNeg.mk 0

/-- **Orthogonal Condensation Above Threshold (`orthogonal_condensation_above_threshold`):**
Whenever `d ≥ M`, `orthoStdDict M d` achieves `μ = 0`, `S = 1`, and exact `symReadout` recovery
for any positive threshold `τ > 0`. -/
theorem orthogonal_condensation_above_threshold {M d : Nat} (hMd : M ≤ d)
    {tau : Int} (hTau : 0 < tau) (a : Fin M → Int) (hDich : ∀ i, a i = 0 ∨ tau ≤ a i) :
    IsCoherentDict (orthoStdDict M d) 1 0 ∧
    (∀ i : Fin M, symReadout (orthoStdDict M d) tau 1 (superpose (orthoStdDict M d) a) i = true ↔
      tau ≤ a i) := by
  have hCoh := orthoStdDict_coherent hMd
  refine ⟨hCoh, fun i => ?_⟩
  have hDot : dot (orthoStdDict M d i) (superpose (orthoStdDict M d) a) = a i := by
    rw [dot_superpose, sumIdx_split_at M i (fun j => a j * dot (orthoStdDict M d i) (orthoStdDict M d j)),
      hCoh.diag_eq i, int_mul_one]
    have hOff0 : sumIdx M (offDiagTerm i (fun j => a j * dot (orthoStdDict M d i) (orthoStdDict M d j))) = 0 := by
      refine (sumIdx_congr M (fun j => ?_)).trans ((sumIdx_const M 0).trans (int_mul_zero _))
      unfold offDiagTerm
      cases hEq : Nat.beq j.val i.val
      · have hNe : i.val ≠ j.val := fun h =>
          Bool.noConfusion (hEq.symm.trans (nat_beq_eq_true_of_eq h.symm))
        have hAbs0 := hCoh.off_bound i j hNe
        have hZero : dot (orthoStdDict M d i) (orthoStdDict M d j) = 0 := by
          change (0 - absZ (dot (orthoStdDict M d i) (orthoStdDict M d j))).NonNeg at hAbs0
          cases hd : dot (orthoStdDict M d i) (orthoStdDict M d j) with
          | ofNat n =>
            rw [hd] at hAbs0
            cases n with
            | zero => rfl
            | succ _ => cases hAbs0
          | negSucc _ =>
            rw [hd] at hAbs0
            cases hAbs0
        dsimp only [cond]
        rw [hZero, int_mul_zero]
      · rfl
    rw [hOff0, Int.add_zero]
  unfold symReadout
  rw [hDot, int_one_mul]
  constructor
  · intro hBle
    have hGe := intBle_to_le hBle
    cases hDich i with
    | inl hz =>
      rw [hz, int_mul_zero] at hGe
      exact absurd (int_lt_of_lt_of_le hTau hGe) (int_lt_irrefl _)
    | inr ha => exact ha
  · intro ha
    apply intBle_of_le
    have haNonneg : 0 ≤ a i := int_le_trans (int_le_of_lt hTau) ha
    have ha2 : a i ≤ 2 * a i := by
      rw [int_two_mul]
      have hAdd := int_add_le_add_left haNonneg (a i)
      rw [Int.add_zero] at hAdd
      exact hAdd
    exact int_le_trans ha ha2

/-- Non-vacuous Welch & capacity-wall witness (`d = 2, M = 6, k = 2`, `18 ≤ 24`). -/
theorem capacity_wall_concrete_witness {D : Fin 6 → Vec 2} {S μ : Int}
    (hCoh : IsCoherentDict D S μ) :
    0 < μ ∧ ¬ (2 * 1 * μ < S) := by
  have hd : 0 < 2 := Nat.zero_lt_succ 1
  have hdM : 2 < 6 := nat_le_of_ble_eq_true 3 6 rfl
  have hk : 2 ≤ 2 := Nat.le_refl 2
  have hWall : 2 * ((6 - 1) + 4 * (2 - 1) * (2 - 1)) ≤ 4 * (2 - 1) * (2 - 1) * 6 :=
    nat_le_of_ble_eq_true 18 24 rfl
  exact ⟨welch_forces_pos_coherence hd hdM hCoh,
    welch_k_sparse_capacity_wall hd hdM hk hCoh hWall⟩

/-- Concrete Welch bound instantiation on `d = 2, M = 3, S = 25, μ = 15` (`625 ≤ 900`). -/
theorem concrete_welch_bound_witness :
    (Int.ofNat 3 - Int.ofNat 2) * (25 * 25) ≤ Int.ofNat 2 * Int.ofNat (3 - 1) * (15 * 15) :=
  exact_welch_bound (D := aliasDict) (S := 25) (μ := 15)
    (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 2)
    aliasDict_coherent.diag_eq aliasDict_coherent.off_bound

/-- Non-vacuous orthogonal condensation witness (`M = 3 ≤ d = 3`). -/
theorem ortho_condensation_witness (a : Fin 3 → Int) (hDich : ∀ i, a i = 0 ∨ 2 ≤ a i) :
    ∀ i : Fin 3, symReadout (orthoStdDict 3 3) 2 1 (superpose (orthoStdDict 3 3) a) i = true ↔ 2 ≤ a i :=
  (orthogonal_condensation_above_threshold (Nat.le_refl 3) (int_zero_lt_ofNat (Nat.zero_lt_succ 1)) a hDich).2

/-! ## Part 2: Data-Fraction Norm Flip (`norm_gap_flips_at_critical_data`) -/

def lookupEnergy (N : Nat) (e0 : Int) : Int :=
  Int.ofNat N * e0

/-- **Data-Fraction Norm Flip (`norm_gap_flips_at_critical_data`):**
When per-sample lookup memorization uses `e0 > 0` L2 energy per sample (`lookupEnergy N e0 = N * e0`)
and the shared structured circuit has fixed L2 energy `E_circ`:
- Below `N * e0 < E_circ`, lookup memorization has strictly lower L2 energy than the shared circuit.
- Above `E_circ < N * e0`, the shared structured circuit has strictly lower L2 energy than lookup.
- There exist finite training sizes `N_below, N_above : Nat` exhibiting the exact energy sign flip. -/
theorem norm_gap_flips_at_critical_data {e0 E_circ : Int} (he0 : 0 < e0) (hE : 0 < E_circ) :
    (∀ N : Nat, Int.ofNat N * e0 < E_circ → lookupEnergy N e0 < E_circ) ∧
    (∀ N : Nat, E_circ < Int.ofNat N * e0 → E_circ < lookupEnergy N e0) ∧
    (∃ N_below N_above : Nat,
      lookupEnergy N_below e0 < E_circ ∧ E_circ < lookupEnergy N_above e0) := by
  refine ⟨fun _ h => h, fun _ h => h, 0, E_circ.natAbs + 1, ?_, ?_⟩
  · unfold lookupEnergy
    have h0 : (Int.ofNat 0 : Int) * e0 = 0 := int_zero_mul e0
    rw [h0]
    exact hE
  · unfold lookupEnergy
    change (E_circ - 1).NonNeg at hE
    change (e0 - 1).NonNeg at he0
    cases E_circ with
    | negSucc _ => cases hE
    | ofNat m =>
      cases e0 with
      | negSucc _ => cases he0
      | ofNat k =>
        cases k with
        | zero => cases he0
        | succ k' =>
          have hGe : m + 1 ≤ (m + 1) * (k' + 1) := by
            have hM := Nat.mul_le_mul_left (m + 1) (Nat.succ_le_succ (Nat.zero_le k'))
            rw [Nat.mul_one] at hM
            exact hM
          have hLt : m < (m + 1) * (k' + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hGe
          exact int_ofNat_lt_of_lt hLt

def c4 : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 0
  | ⟨k + 4, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 k))

def s4 : Fin 4 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => -1
  | ⟨k + 4, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 k))

def a4 : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1
  | ⟨k + 4, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 k))

def mod4Feat (x : Fin 4) : Vec 3
  | ⟨0, _⟩ => c4 x
  | ⟨1, _⟩ => s4 x
  | ⟨2, _⟩ => a4 x
  | ⟨k + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

def mod4Head (c : Fin 4) : Vec 3
  | ⟨0, _⟩ => 2 * c4 c
  | ⟨1, _⟩ => 2 * s4 c
  | ⟨2, _⟩ => a4 c
  | ⟨k + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

def mod4ProdVec (a b : Fin 4) : Vec 3
  | ⟨0, _⟩ => c4 a * c4 b - s4 a * s4 b
  | ⟨1, _⟩ => s4 a * c4 b + c4 a * s4 b
  | ⟨2, _⟩ => a4 a * a4 b
  | ⟨k + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

def mod4CircuitLogit (a b c : Fin 4) : Int :=
  1 + dot (mod4Head c) (mod4ProdVec a b)

def mod4CircuitEnergy : Int :=
  sumIdx 4 (fun x => dot (mod4Feat x) (mod4Feat x)) +
  sumIdx 4 (fun c => dot (mod4Head c) (mod4Head c))

theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ 3⟩)
    (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩)
    (h2 : P ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩)
    (h3 : P ⟨3, Nat.lt_succ_self 3⟩) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨k + 4, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))))

/-- Exact `Z₄` shared-frequency computation (`mod4_shared_freq_exact`):
The fixed 3-frequency quadratic circuit `mod4CircuitLogit` computes `4 * 1_{(a + b) % 4 = c}`
identically on all `4 × 4 × 4 = 64` modular triples, with fixed L2 energy `mod4CircuitEnergy = 28`. -/
theorem mod4_shared_freq_exact :
    (∀ a b c : Fin 4,
      mod4CircuitLogit a b c = cond (Nat.beq ((a.val + b.val) % 4) c.val) 4 0) ∧
    mod4CircuitEnergy = 28 := by
  refine ⟨fin4_cases
    (fin4_cases (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl)
                (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl))
    (fin4_cases (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl)
                (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl))
    (fin4_cases (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl)
                (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl))
    (fin4_cases (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl)
                (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl)), rfl⟩

/-- Concrete `Z₄` norm-flip witness (`e0 = 4` per memorized pair, `E_circ = 28`):
At `N = 6` (`6/16 = 37.5%`), memorization L2 energy `24 < 28` wins; at `N = 8` (`8/16 = 50%`),
shared-frequency circuit L2 energy `28 < 32` wins. -/
theorem mod4_norm_flip_witness :
    lookupEnergy 6 4 < mod4CircuitEnergy ∧ mod4CircuitEnergy < lookupEnergy 8 4 := by
  have hE : mod4CircuitEnergy = 28 := mod4_shared_freq_exact.2
  rw [hE]
  exact ⟨int_ofNat_lt_of_lt (nat_le_of_ble_eq_true 25 28 rfl),
         int_ofNat_lt_of_lt (nat_le_of_ble_eq_true 29 32 rfl)⟩

/-! ## Part 3: Two-Timescale Global Crossing & Dual Regularization Wall -/

theorem intPow_mul_le_of_step {p q : Int} (hp : 0 < p) (hq : 0 ≤ q) (f : Nat → Int)
    (hStep : ∀ t : Nat, p * f (t + 1) ≤ q * f t) :
    ∀ t : Nat, intPow p t * f t ≤ intPow q t * f 0
  | 0 => by
    change 1 * f 0 ≤ 1 * f 0
    exact int_le_refl _
  | t + 1 => by
    have ih := intPow_mul_le_of_step hp hq f hStep t
    have hP0 : 0 ≤ intPow p t := intPow_nonneg (int_le_of_lt hp) t
    have h1 : intPow p t * (p * f (t + 1)) ≤ intPow p t * (q * f t) :=
      int_mul_le_mul_of_nonneg_left (hStep t) hP0
    have h2 : q * (intPow p t * f t) ≤ q * (intPow q t * f 0) :=
      int_mul_le_mul_of_nonneg_left ih hq
    have hL : intPow p (t + 1) * f (t + 1) = intPow p t * (p * f (t + 1)) :=
      int_mul_assoc (intPow p t) p (f (t + 1))
    have hM : intPow p t * (q * f t) = q * (intPow p t * f t) := by
      rw [← int_mul_assoc (intPow p t) q (f t), int_mul_comm (intPow p t) q, int_mul_assoc]
    have hR : q * (intPow q t * f 0) = intPow q (t + 1) * f 0 := by
      change q * (intPow q t * f 0) = (intPow q t * q) * f 0
      rw [← int_mul_assoc q (intPow q t) (f 0), int_mul_comm q (intPow q t)]
    rw [hL]
    rw [hM] at h1
    rw [hR] at h2
    exact int_le_trans h1 h2

theorem int_pow_shrinkage_crosses {p q : Nat} {f : Nat → Int} {B : Int}
    (hp : 0 < p) (hqp : q < p) (hB : 0 < B)
    (hStep : ∀ t : Nat, Int.ofNat p * f (t + 1) ≤ Int.ofNat q * f t) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → f t < B := by
  have hpZ : (0 : Int) < Int.ofNat p := int_zero_lt_ofNat hp
  have hqZ : (0 : Int) ≤ Int.ofNat q := Int.NonNeg.mk q
  have hPow := intPow_mul_le_of_step hpZ hqZ f hStep
  cases f0 : f 0 with
  | negSucc aNeg =>
    refine ⟨0, fun t _ => ?_⟩
    have hPt := hPow t
    rw [f0] at hPt
    have hQ0 : (0 : Int) ≤ intPow (Int.ofNat q) t := by
      rw [intPow_ofNat_eq]; exact Int.NonNeg.mk (q ^ t)
    have hNeg : intPow (Int.ofNat q) t * Int.negSucc aNeg ≤ 0 := by
      have h0 : intPow (Int.ofNat q) t * 0 = 0 := int_mul_zero _
      rw [← h0]
      have hLe0 : Int.negSucc aNeg ≤ 0 := by
        change (0 + -Int.negSucc aNeg).NonNeg
        rw [int_zero_add]
        exact Int.NonNeg.mk (aNeg + 1)
      exact int_mul_le_mul_of_nonneg_left hLe0 hQ0
    have hPtNeg : intPow (Int.ofNat p) t * f t ≤ 0 := int_le_trans hPt hNeg
    have hPB : 0 < intPow (Int.ofNat p) t * B := int_mul_pos (intPow_pos hpZ t) hB
    exact int_lt_of_mul_lt_mul_left (intPow_pos hpZ t) (int_lt_of_le_of_lt hPtNeg hPB)
  | ofNat a =>
    have hBNat : 0 < B.natAbs := by
      change (B - 1).NonNeg at hB
      cases B with
      | negSucc _ => cases hB
      | ofNat b =>
        cases b with
        | zero => cases hB
        | succ b' => exact Nat.zero_lt_succ b'
    have hBeq : B = Int.ofNat B.natAbs := by
      change (B - 1).NonNeg at hB
      cases B with
      | negSucc _ => cases hB
      | ofNat _ => rfl
    refine ⟨q * a + 1, fun t ht => ?_⟩
    have hNatCross := nat_pow_shrinkage_crosses hqp hBNat t ht
    have hZCross : Int.ofNat (q ^ t * a) < Int.ofNat (p ^ t * B.natAbs) :=
      int_ofNat_lt_of_lt hNatCross
    have hZCross' : intPow (Int.ofNat q) t * Int.ofNat a < intPow (Int.ofNat p) t * B := by
      rw [intPow_ofNat_eq q t, intPow_ofNat_eq p t]
      change Int.ofNat (q ^ t) * Int.ofNat a < Int.ofNat (p ^ t) * B
      rw [hBeq]
      exact hZCross
    have hPt := hPow t
    rw [f0] at hPt
    exact int_lt_of_mul_lt_mul_left (intPow_pos hpZ t) (int_lt_of_le_of_lt hPt hZCross')

/-- **Two-Timescale Global Crossing (`two_timescale_crosses_coherence_threshold`):**
Under multiplicative interference shrinkage `p * δ(t + 1) ≤ q * δ(t)` (`q < p`) and a positive
signal margin floor `S_min ≤ S(t)` with `0 < S_min * τ`, there exists a finite grokking step
`T_grok : Nat` such that `∀ t ≥ T_grok, 2 * δ(t) < S(t) * τ`. -/
theorem two_timescale_crosses_coherence_threshold {p q : Nat} {δ S : Nat → Int} {S_min tau : Int}
    (hp : 0 < p) (hqp : q < p) (hTauPos : 0 < tau) (hFloor : ∀ t, S_min ≤ S t)
    (hMarginFloor : 0 < S_min * tau)
    (hShrink : ∀ t, Int.ofNat p * δ (t + 1) ≤ Int.ofNat q * δ t) :
    ∃ T_grok : Nat, ∀ t : Nat, T_grok ≤ t → 2 * δ t < S t * tau := by
  have h2Shrink : ∀ t : Nat, Int.ofNat p * (2 * δ (t + 1)) ≤ Int.ofNat q * (2 * δ t) := by
    intro t
    rw [← int_mul_assoc (Int.ofNat p) 2 (δ (t + 1)), int_mul_comm (Int.ofNat p) 2,
      int_mul_assoc 2 (Int.ofNat p) (δ (t + 1)),
      ← int_mul_assoc (Int.ofNat q) 2 (δ t), int_mul_comm (Int.ofNat q) 2,
      int_mul_assoc 2 (Int.ofNat q) (δ t)]
    exact int_mul_le_mul_of_nonneg_left (hShrink t) (Int.NonNeg.mk 2)
  obtain ⟨T_grok, hCross⟩ := int_pow_shrinkage_crosses hp hqp hMarginFloor h2Shrink
  refine ⟨T_grok, fun t ht => ?_⟩
  have h1 := hCross t ht
  have h2 : S_min * tau ≤ S t * tau :=
    int_mul_le_mul_of_nonneg_right (hFloor t) (int_le_of_lt hTauPos)
  exact int_lt_of_lt_of_le h1 h2

/-- **Two-Timescale Grokking Recovers Symbols (`two_timescale_grokking_recovers_symbols`):**
Direct composition of `two_timescale_crosses_coherence_threshold` with `coherent_sparse_recovers_masks`
and `coherent_sparse_package_sound`: for all `t ≥ T_grok`, `symReadout` recovers exact feature
masks with zero `FiberSplit`. -/
theorem two_timescale_grokking_recovers_symbols {W : Type} {M d p q : Nat}
    {D : Nat → Fin M → Vec d} {S μ δ : Nat → Int} {S_min tau : Int}
    (hp : 0 < p) (hqp : q < p) (hTauPos : 0 < tau)
    (hCoh : ∀ t, IsCoherentDict (D t) (S t) (μ t))
    (hFloor : ∀ t, S_min ≤ S t) (hMarginFloor : 0 < S_min * tau)
    (hShrink : ∀ t, Int.ofNat p * δ (t + 1) ≤ Int.ofNat q * δ t)
    (feat : W → (Fin M → Int))
    (hDich : ∀ w i, feat w i = 0 ∨ tau ≤ feat w i)
    (hInt : ∀ t w i, μ t * offTargetMass (feat w) i ≤ δ t)
    (WorldViable : W → Prop)
    (hMaskFactors : ∀ w₁ w₂, (∀ i, intBle tau (feat w₁ i) = intBle tau (feat w₂ i)) →
      WorldViable w₁ → WorldViable w₂) :
    ∃ T_grok : Nat, ∀ t : Nat, T_grok ≤ t →
      (∀ w i, symReadout (D t) tau (S t) (superpose (D t) (feat w)) i = true ↔ tau ≤ feat w i) ∧
      ¬ (∃ x y, symReadout (D t) tau (S t) (superpose (D t) (feat x)) =
        symReadout (D t) tau (S t) (superpose (D t) (feat y)) ∧ WorldViable x ∧ ¬ WorldViable y) := by
  obtain ⟨T_grok, hCross⟩ :=
    two_timescale_crosses_coherence_threshold hp hqp hTauPos hFloor hMarginFloor hShrink
  refine ⟨T_grok, fun t ht => ?_⟩
  have hMargin := hCross t ht
  refine ⟨fun w => coherent_sparse_recovers_masks (hCoh t) (feat w) (hDich w) (hInt t w) hMargin,
    (coherent_sparse_package_sound (hCoh t) feat hDich (hInt t) hMargin WorldViable hMaskFactors).1⟩

/-- **Zero-WD Never Crosses (`zero_wd_never_crosses`):**
When interference decay stalls (`q = p`) and initial interference violates the margin
(`S * τ ≤ 2 * δ 0`), `2 * δ(t) ≥ S * τ` holds for ALL steps `t : Nat`. -/
theorem zero_wd_never_crosses {p : Nat} {δ : Nat → Int} {S tau : Int}
    (hp : 0 < p) (hStall : ∀ t, Int.ofNat p * δ t ≤ Int.ofNat p * δ (t + 1))
    (hInit : S * tau ≤ 2 * δ 0) :
    ∀ t : Nat, S * tau ≤ 2 * δ t ∧ ¬ (2 * δ t < S * tau) := by
  have hpZ : (0 : Int) < Int.ofNat p := int_zero_lt_ofNat hp
  have hMono : ∀ t : Nat, δ 0 ≤ δ t := by
    intro t
    induction t with
    | zero => exact int_le_refl _
    | succ k ih => exact int_le_trans ih (int_le_of_mul_le_mul_left hpZ (hStall k))
  intro t
  have hLe : S * tau ≤ 2 * δ t :=
    int_le_trans hInit (int_mul_le_mul_of_nonneg_left (hMono t) (Int.NonNeg.mk 2))
  exact ⟨hLe, fun hLt => int_lt_irrefl _ (int_lt_of_le_of_lt hLe hLt)⟩

/-- **Over-WD Collapses Signal (`over_wd_collapses_signal`):**
When excessive regularization decays the signal (`p * S(t + 1) ≤ q_s * S(t)` with `q_s < p`),
`S(t)` falls strictly below EVERY positive signal floor `S_min > 0` in finite time `T_collapse`. -/
theorem over_wd_collapses_signal {p q_s : Nat} {S : Nat → Int} {S_min : Int}
    (hp : 0 < p) (hqs : q_s < p) (hMin : 0 < S_min)
    (hSigDecay : ∀ t, Int.ofNat p * S (t + 1) ≤ Int.ofNat q_s * S t) :
    ∃ T_collapse : Nat, ∀ t : Nat, T_collapse ≤ t → S t < S_min :=
  int_pow_shrinkage_crosses hp hqs hMin hSigDecay

theorem two_mul_div2_le : ∀ n : Nat, 2 * div2 n ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => by
    change 2 * (div2 n + 1) ≤ n + 2
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (two_mul_div2_le n) 2

def decayNuanceDict (c : Nat → Int) : Nat → Fin 2 → Vec 3 := fun t i r =>
  cond (Nat.beq r.val 0) (c t)
    (cond (Nat.beq i.val 0) (cond (Nat.beq r.val 1) 5 0) (cond (Nat.beq r.val 2) 5 0))

def decayC : Nat → Int
  | 0 => 8
  | t + 1 => Int.ofNat (div2 (decayC t).natAbs)

theorem decayC_nonneg : ∀ t : Nat, 0 ≤ decayC t
  | 0 => Int.NonNeg.mk 8
  | t + 1 => Int.NonNeg.mk (div2 (decayC t).natAbs)

theorem decayC_halves : ∀ t : Nat, 2 * decayC (t + 1) ≤ decayC t := by
  intro t
  have hNonneg := decayC_nonneg t
  change (decayC t - 0).NonNeg at hNonneg
  rw [int_sub_zero] at hNonneg
  cases hC : decayC t with
  | negSucc _ => rw [hC] at hNonneg; cases hNonneg
  | ofNat n =>
    change 2 * Int.ofNat (div2 (decayC t).natAbs) ≤ Int.ofNat n
    rw [hC]
    exact int_ofNat_le_of_le (two_mul_div2_le n)

theorem decayNuance_t0_fails_margin :
    (decayC 0 * decayC 0 + 25) * 1 ≤ 2 * (decayC 0 * decayC 0) :=
  int_ofNat_le_of_le (nat_le_of_ble_eq_true 89 128 rfl)

theorem decayNuance_crosses_witness :
    (∀ t, IsCoherentDict (decayNuanceDict decayC t) (decayC t * decayC t + 25) (decayC t * decayC t)) ∧
    (∀ t, 4 * (decayC (t + 1) * decayC (t + 1)) ≤ 1 * (decayC t * decayC t)) ∧
    (∃ T_grok : Nat, ∀ t, T_grok ≤ t → 2 * (decayC t * decayC t) < (decayC t * decayC t + 25) * 1) := by
  have hCoh : ∀ t, IsCoherentDict (decayNuanceDict decayC t) (decayC t * decayC t + 25) (decayC t * decayC t) := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · have hSq : 0 ≤ decayC t * decayC t := int_sq_nonneg (decayC t)
      have hAdd := int_add_le_add_right hSq 25
      rw [int_zero_add] at hAdd
      exact int_lt_of_lt_of_le (int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 25 rfl)) hAdd
    · refine fin2_cases ?_ ?_
      · unfold dot decayNuanceDict
        show (decayC t * decayC t + (5 * 5 + (0 * 0 + 0))) = decayC t * decayC t + 25
        rfl
      · unfold dot decayNuanceDict
        show (decayC t * decayC t + (0 * 0 + (5 * 5 + 0))) = decayC t * decayC t + 25
        rfl
    · refine fin2_cases
        (fin2_cases (fun h => absurd rfl h) (fun _ => ?_))
        (fin2_cases (fun _ => ?_) (fun h => absurd rfl h))
      · unfold dot decayNuanceDict
        change absZ (decayC t * decayC t + (5 * 0 + (0 * 5 + 0))) ≤ decayC t * decayC t
        rw [int_mul_zero, int_zero_mul, Int.add_zero, Int.add_zero, Int.add_zero]
        have hNonneg := int_sq_nonneg (decayC t)
        change (decayC t * decayC t - 0).NonNeg at hNonneg
        rw [int_sub_zero] at hNonneg
        cases hSq : decayC t * decayC t with
        | negSucc _ => rw [hSq] at hNonneg; cases hNonneg
        | ofNat _ => exact int_le_refl _
      · unfold dot decayNuanceDict
        change absZ (decayC t * decayC t + (0 * 5 + (5 * 0 + 0))) ≤ decayC t * decayC t
        rw [int_mul_zero, int_zero_mul, Int.add_zero, Int.add_zero, Int.add_zero]
        have hNonneg := int_sq_nonneg (decayC t)
        change (decayC t * decayC t - 0).NonNeg at hNonneg
        rw [int_sub_zero] at hNonneg
        cases hSq : decayC t * decayC t with
        | negSucc _ => rw [hSq] at hNonneg; cases hNonneg
        | ofNat _ => exact int_le_refl _
  have hShrink : ∀ t, 4 * (decayC (t + 1) * decayC (t + 1)) ≤ 1 * (decayC t * decayC t) := by
    intro t
    have hHalf := decayC_halves t
    have h2Nonneg : 0 ≤ 2 * decayC (t + 1) := int_mul_nonneg (Int.NonNeg.mk 2) (decayC_nonneg (t + 1))
    have hSq : (2 * decayC (t + 1)) * (2 * decayC (t + 1)) ≤ decayC t * decayC t :=
      int_le_trans (int_mul_le_mul_of_nonneg_left hHalf h2Nonneg)
        (int_mul_le_mul_of_nonneg_right hHalf (decayC_nonneg t))
    have hEq : (2 * decayC (t + 1)) * (2 * decayC (t + 1)) = 4 * (decayC (t + 1) * decayC (t + 1)) := by
      rw [int_mul_assoc 2 (decayC (t + 1)) _,
        ← int_mul_assoc (decayC (t + 1)) 2 (decayC (t + 1)),
        int_mul_comm (decayC (t + 1)) 2,
        int_mul_assoc 2 (decayC (t + 1)) (decayC (t + 1)),
        ← int_mul_assoc 2 2 (decayC (t + 1) * decayC (t + 1))]
      rfl
    rw [hEq] at hSq
    rw [int_one_mul]
    exact hSq
  have hFloor : ∀ t, (25 : Int) ≤ decayC t * decayC t + 25 := fun t => by
    have h1 := int_add_le_add_right (int_sq_nonneg (decayC t)) 25
    rw [int_zero_add] at h1
    exact h1
  have hCross := two_timescale_crosses_coherence_threshold
    (p := 4) (q := 1) (δ := fun t => decayC t * decayC t) (S := fun t => decayC t * decayC t + 25)
    (S_min := 25) (tau := 1)
    (Nat.zero_lt_succ 3) (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
    (int_zero_lt_ofNat (Nat.zero_lt_succ 0)) hFloor
    (int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 25 rfl)) hShrink
  exact ⟨hCoh, hShrink, hCross⟩

theorem zero_wd_stall_witness :
    ∀ _ : Nat, (25 : Int) * 1 ≤ 2 * (20 : Int) ∧ ¬ (2 * (20 : Int) < 25 * 1) :=
  zero_wd_never_crosses (p := 1) (δ := fun _ => 20) (S := 25) (tau := 1)
    (Nat.zero_lt_succ 0) (fun _ => int_le_refl _)
    (int_ofNat_le_of_le (nat_le_of_ble_eq_true 25 40 rfl))

theorem over_wd_collapse_witness :
    ∃ T_collapse : Nat, ∀ t : Nat, T_collapse ≤ t → decayC t < 2 :=
  over_wd_collapses_signal (p := 2) (q_s := 1) (S := decayC) (S_min := 2)
    (Nat.zero_lt_succ 1) (Nat.lt_succ_self 1)
    (int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 2 rfl))
    (fun t => by change 2 * decayC (t + 1) ≤ 1 * decayC t; rw [int_one_mul]; exact decayC_halves t)

/-! ## Part 4: Signed / Cancellation Recovery Strictly Weaker Than Worst-Case `L₁` -/

/-- Shared margin-to-readout helper: whenever `|⟨D i, superpose D a⟩ - a i * S| ≤ bound`
and `2 * bound < S * τ`, `symReadout` recovers `τ ≤ a i` iff `symReadout = true`. -/
theorem recovery_from_abs_bound {M d : Nat} {D : Fin M → Vec d} {S tau bound : Int}
    (hS : 0 < S) (a : Fin M → Int)
    (hDich : ∀ i, a i = 0 ∨ tau ≤ a i)
    (hUp : ∀ i, dot (D i) (superpose D a) ≤ a i * S + bound)
    (hLo : ∀ i, a i * S - bound ≤ dot (D i) (superpose D a))
    (hMargin : 2 * bound < S * tau) :
    ∀ i : Fin M, symReadout D tau S (superpose D a) i = true ↔ tau ≤ a i := by
  intro i
  unfold symReadout
  constructor
  · intro hBle
    have hGe : S * tau ≤ 2 * dot (D i) (superpose D a) := intBle_to_le hBle
    cases hDich i with
    | inl hZero =>
      have hUpI := hUp i
      rw [hZero, int_zero_mul, int_zero_add] at hUpI
      have hTwo : 2 * dot (D i) (superpose D a) ≤ 2 * bound :=
        int_mul_le_mul_of_nonneg_left hUpI (Int.NonNeg.mk 2)
      have hBad : S * tau ≤ 2 * bound := int_le_trans hGe hTwo
      exact absurd (int_lt_of_le_of_lt hBad hMargin) (int_lt_irrefl _)
    | inr hAct => exact hAct
  · intro hAct
    apply intBle_of_le
    have hS0 : 0 ≤ S := int_le_of_lt hS
    have hMul : tau * S ≤ a i * S := int_mul_le_mul_of_nonneg_right hAct hS0
    rw [int_mul_comm tau S] at hMul
    have hSub : S * tau - bound ≤ dot (D i) (superpose D a) :=
      int_le_trans (int_sub_le_sub_right hMul bound) (hLo i)
    have hTwo : 2 * (S * tau - bound) ≤ 2 * dot (D i) (superpose D a) :=
      int_mul_le_mul_of_nonneg_left hSub (Int.NonNeg.mk 2)
    have hGap : S * tau ≤ 2 * (S * tau - bound) := by
      have hEq : 2 * (S * tau - bound) = S * tau + (S * tau - 2 * bound) := by
        rw [int_mul_sub, int_two_mul (S * tau), int_add_sub_assoc]
      rw [hEq]
      have hPos : 0 ≤ S * tau - 2 * bound := int_sub_nonneg_of_le (int_le_of_lt hMargin)
      have hAdd := int_add_le_add_left hPos (S * tau)
      rw [Int.add_zero] at hAdd
      exact hAdd
    exact int_le_trans hGap hTwo

/-- **Signed / Cancellation Recovery (`signed_cancellation_recovers_masks`):**
Exact symbol recovery holds whenever the *signed* off-target sum satisfies
`2 * |∑_{j ≠ i} a j * ⟨D i, D j⟩| < S * τ`, without requiring the worst-case `L₁` bound. -/
theorem signed_cancellation_recovers_masks {M d : Nat} {D : Fin M → Vec d} {S tau δ_signed : Int}
    (hS : 0 < S) (hDiag : ∀ i : Fin M, dot (D i) (D i) = S)
    (a : Fin M → Int) (hDich : ∀ i, a i = 0 ∨ tau ≤ a i)
    (hSigned : ∀ i, absZ (signedInterference D a i) ≤ δ_signed)
    (hMargin : 2 * δ_signed < S * tau) :
    ∀ i : Fin M, symReadout D tau S (superpose D a) i = true ↔ tau ≤ a i := by
  refine recovery_from_abs_bound hS a hDich ?_ ?_ hMargin
  · intro i
    have hEq : dot (D i) (superpose D a) = a i * S + signedInterference D a i := by
      rw [dot_superpose, sumIdx_split_at M i (fun j => a j * dot (D i) (D j)), hDiag i]
      rfl
    rw [hEq]
    exact int_add_le_add_left (int_le_trans (le_absZ (signedInterference D a i)) (hSigned i)) (a i * S)
  · intro i
    have hEq : dot (D i) (superpose D a) = a i * S + signedInterference D a i := by
      rw [dot_superpose, sumIdx_split_at M i (fun j => a j * dot (D i) (D j)), hDiag i]
      rfl
    rw [hEq]
    have hNeg := int_neg_le_neg (int_le_trans (neg_le_absZ (signedInterference D a i)) (hSigned i))
    rw [Int.neg_neg] at hNeg
    exact int_add_le_add_left hNeg (a i * S)

def cancelDict : Fin 3 → Vec 2
  | ⟨0, _⟩ => fun k => cond (Nat.beq k.val 0) 5 0
  | ⟨1, _⟩ => fun k => cond (Nat.beq k.val 0) 3 4
  | ⟨2, _⟩ => fun k => cond (Nat.beq k.val 0) (-3) 4
  | ⟨k + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

def cancelFeat : Fin 3 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨k + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

theorem cancelDict_coherent : IsCoherentDict cancelDict 25 15 where
  pos_diag := int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 25 rfl)
  diag_eq := fin3_cases rfl rfl rfl
  off_bound :=
    fin3_cases
      (fin3_cases (fun h => absurd rfl h) (fun _ => Int.NonNeg.mk 0) (fun _ => Int.NonNeg.mk 0))
      (fin3_cases (fun _ => Int.NonNeg.mk 0) (fun h => absurd rfl h) (fun _ => Int.NonNeg.mk 8))
      (fin3_cases (fun _ => Int.NonNeg.mk 0) (fun _ => Int.NonNeg.mk 8) (fun h => absurd rfl h))

/-- **Signed Recovery Strictly Beats Worst-Case `L₁` (`signed_recovery_beats_l1_witness`):**
On `cancelDict` (`d = 2, M = 3, S = 25, μ = 15`) and sparse vector `cancelFeat = [0, 2, 2]` (`τ = 2`):
worst-case `L₁` fails (`2 * 60 = 120 ≥ 50`), yet signed interference cancels (`≤ 28 < 50`),
yielding exact `symReadout` recovery. -/
theorem signed_recovery_beats_l1_witness :
    (25 * 2 ≤ 2 * (15 * offTargetMass cancelFeat ⟨0, Nat.zero_lt_succ 2⟩)) ∧
    (∀ i : Fin 3,
      symReadout cancelDict 2 25 (superpose cancelDict cancelFeat) i = true ↔ 2 ≤ cancelFeat i) := by
  refine ⟨Int.NonNeg.mk 70, ?_⟩
  refine signed_cancellation_recovers_masks (δ_signed := 14) cancelDict_coherent.pos_diag
    cancelDict_coherent.diag_eq cancelFeat
    (fin3_cases (Or.inl rfl) (Or.inr (Int.NonNeg.mk 0)) (Or.inr (Int.NonNeg.mk 0)))
    (fin3_cases (Int.NonNeg.mk 14) (Int.NonNeg.mk 0) (Int.NonNeg.mk 0))
    (int_ofNat_lt_of_lt (nat_le_of_ble_eq_true 29 50 rfl))

/-! ## Part 5: Hypercube RMS Concentration & Chebyshev Majority Recovery (Gap 1) -/

def signBit (b : Bool) : Int :=
  cond b 1 (-1)

def consSign {N : Nat} (b : Bool) (σ : Fin N → Bool) : Fin (N + 1) → Bool
  | ⟨0, _⟩ => b
  | ⟨k + 1, hk⟩ => σ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def sumSignCube : (N : Nat) → ((Fin N → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | N + 1, f =>
    sumSignCube N (fun σ => f (consSign true σ)) +
    sumSignCube N (fun σ => f (consSign false σ))

def signedSum (N : Nat) (σ : Fin N → Bool) (c : Fin N → Int) : Int :=
  sumIdx N (fun j => signBit (σ j) * c j)

def sumSq (N : Nat) (c : Fin N → Int) : Int :=
  sumIdx N (fun j => c j * c j)

def l1Norm (N : Nat) (c : Fin N → Int) : Int :=
  sumIdx N (fun j => absZ (c j))

def badCount (M : Int) (N : Nat) (c : Fin N → Int) : Int :=
  sumSignCube N (fun σ => cond (intBle M (absZ (signedSum N σ c))) 1 0)

def failCount (S tau : Int) (N : Nat) (c : Fin N → Int) : Int :=
  sumSignCube N (fun σ => cond (intBle (S * tau) (2 * absZ (signedSum N σ c))) 1 0)

theorem sumSignCube_congr : ∀ (N : Nat) {f g : (Fin N → Bool) → Int},
    (∀ σ, f σ = g σ) → sumSignCube N f = sumSignCube N g
  | 0, f, g, h => h _
  | N + 1, f, g, h => by
    show sumSignCube N (fun σ => f (consSign true σ)) +
        sumSignCube N (fun σ => f (consSign false σ)) =
      sumSignCube N (fun σ => g (consSign true σ)) +
        sumSignCube N (fun σ => g (consSign false σ))
    rw [sumSignCube_congr N (fun σ => h (consSign true σ)),
      sumSignCube_congr N (fun σ => h (consSign false σ))]

theorem sumSignCube_add : ∀ (N : Nat) (f g : (Fin N → Bool) → Int),
    sumSignCube N (fun σ => f σ + g σ) = sumSignCube N f + sumSignCube N g
  | 0, _, _ => rfl
  | N + 1, f, g => by
    show (sumSignCube N (fun σ => f (consSign true σ) + g (consSign true σ)) +
          sumSignCube N (fun σ => f (consSign false σ) + g (consSign false σ))) =
      (sumSignCube N (fun σ => f (consSign true σ)) +
          sumSignCube N (fun σ => f (consSign false σ))) +
        (sumSignCube N (fun σ => g (consSign true σ)) +
          sumSignCube N (fun σ => g (consSign false σ)))
    rw [sumSignCube_add N (fun σ => f (consSign true σ)) (fun σ => g (consSign true σ)),
      sumSignCube_add N (fun σ => f (consSign false σ)) (fun σ => g (consSign false σ))]
    rw [int_add_assoc, int_add_assoc]
    apply congrArg (Int.add _)
    rw [← int_add_assoc (sumSignCube N (fun σ => g (consSign true σ))),
      int_add_comm (sumSignCube N (fun σ => g (consSign true σ))) (sumSignCube N (fun σ => f (consSign false σ))),
      int_add_assoc]

theorem sumSignCube_mul_left : ∀ (N : Nat) (k : Int) (f : (Fin N → Bool) → Int),
    sumSignCube N (fun σ => k * f σ) = k * sumSignCube N f
  | 0, _, _ => rfl
  | N + 1, k, f => by
    show sumSignCube N (fun σ => k * f (consSign true σ)) +
        sumSignCube N (fun σ => k * f (consSign false σ)) =
      k * (sumSignCube N (fun σ => f (consSign true σ)) +
        sumSignCube N (fun σ => f (consSign false σ)))
    rw [sumSignCube_mul_left N k (fun σ => f (consSign true σ)),
      sumSignCube_mul_left N k (fun σ => f (consSign false σ)),
      int_mul_add]

theorem sumSignCube_const : ∀ (N : Nat) (k : Int),
    sumSignCube N (fun _ => k) = Int.ofNat (2 ^ N) * k
  | 0, k => (int_one_mul k).symm
  | N + 1, k => by
    show sumSignCube N (fun _ => k) + sumSignCube N (fun _ => k) = Int.ofNat (2 ^ (N + 1)) * k
    rw [sumSignCube_const N k, ← int_two_mul (Int.ofNat (2 ^ N) * k), ← int_mul_assoc]
    have hPow : (2 : Int) * Int.ofNat (2 ^ N) = Int.ofNat (2 ^ (N + 1)) := by
      change Int.ofNat (2 * 2 ^ N) = Int.ofNat (2 ^ N * 2)
      rw [Nat.mul_comm 2 (2 ^ N)]
    rw [hPow]

theorem sumSignCube_le : ∀ (N : Nat) {f g : (Fin N → Bool) → Int},
    (∀ σ, f σ ≤ g σ) → sumSignCube N f ≤ sumSignCube N g
  | 0, _, _, h => h _
  | N + 1, _, _, h =>
    int_add_le_add (sumSignCube_le N (fun σ => h (consSign true σ)))
      (sumSignCube_le N (fun σ => h (consSign false σ)))

theorem sumSignCube_nonneg (N : Nat) {f : (Fin N → Bool) → Int} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ sumSignCube N f := by
  have h0 : sumSignCube N (fun _ => 0) = 0 := by
    rw [sumSignCube_const, int_mul_zero]
  rw [← h0]
  exact sumSignCube_le N hf

theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [int_mul_assoc a b (c * d), ← int_mul_assoc b c d, int_mul_comm b c,
    int_mul_assoc c b d, ← int_mul_assoc a c (b * d)]

theorem int_add_sq_add_neg_add_sq (u r : Int) :
    (u + r) * (u + r) + (-u + r) * (-u + r) = 2 * (u * u) + 2 * (r * r) := by
  rw [int_add_mul, int_mul_add, int_mul_add, int_add_mul, int_mul_add, int_mul_add,
    int_neg_mul, int_mul_neg, int_neg_mul, Int.neg_neg, int_mul_neg r u, int_mul_comm r u]
  rw [int_add_assoc (u * u) (u * r) (u * r + r * r),
    int_add_assoc (u * u) (-(u * r)) (-(u * r) + r * r),
    ← int_add_assoc (u * u + (u * r + (u * r + r * r))) (u * u) (-(u * r) + (-(u * r) + r * r))]
  have h1 : (u * r + (u * r + r * r)) + (-(u * r) + (-(u * r) + r * r)) = r * r + r * r := by
    rw [int_add_assoc (u * r) (u * r + r * r),
      ← int_add_assoc (u * r + r * r) (-(u * r)) (-(u * r) + r * r),
      int_add_comm (u * r) (r * r),
      int_add_assoc (r * r) (u * r) (-(u * r)),
      int_add_right_neg, Int.add_zero,
      ← int_add_assoc (r * r) (-(u * r)) (r * r),
      int_add_comm (r * r) (-(u * r)),
      int_add_assoc (-(u * r)) (r * r) (r * r),
      ← int_add_assoc (u * r) (-(u * r)) (r * r + r * r),
      int_add_right_neg, int_zero_add]
  have h2 : u * u + (u * r + (u * r + r * r)) + u * u = u * u + u * u + (u * r + (u * r + r * r)) := by
    rw [int_add_assoc (u * u) (u * r + (u * r + r * r)) (u * u),
      int_add_comm (u * r + (u * r + r * r)) (u * u),
      ← int_add_assoc (u * u) (u * u) (u * r + (u * r + r * r))]
  have hL : (u * u + (u * r + (u * r + r * r)) + u * u) + (-(u * r) + (-(u * r) + r * r)) =
      (u * u + u * u) + (r * r + r * r) := by
    rw [h2, int_add_assoc (u * u + u * u) (u * r + (u * r + r * r)) (-(u * r) + (-(u * r) + r * r)), h1]
  rw [← int_two_mul (u * u), ← int_two_mul (r * r)] at hL
  exact hL

/-- **Exact Hypercube Second Moment Identity (`signed_sum_second_moment_eq_l2_sq`):**
Summing `(signedSum N σ c)^2` over all `2^N` sign configurations `σ : Fin N → Bool` cancels
every cross-term identically and equals `2^N * sumSq N c`. -/
theorem signed_sum_second_moment_eq_l2_sq : ∀ (N : Nat) (c : Fin N → Int),
    sumSignCube N (fun σ => signedSum N σ c * signedSum N σ c) =
    Int.ofNat (2 ^ N) * sumSq N c
  | 0, c => by
    change 0 * 0 = Int.ofNat 1 * 0
    rw [int_zero_mul, int_mul_zero]
  | N + 1, c => by
    let u : Int := c ⟨0, Nat.zero_lt_succ N⟩
    let cTail : Fin N → Int := fun j => c j.succ
    have hT : ∀ σ : Fin N → Bool, signedSum (N + 1) (consSign true σ) c = u + signedSum N σ cTail := by
      intro σ
      unfold signedSum
      show signBit true * u + sumIdx N (fun j => signBit (consSign true σ j.succ) * c j.succ) =
        u + sumIdx N (fun j => signBit (σ j) * c j.succ)
      change (1 : Int) * u + sumIdx N (fun j => signBit (σ j) * c j.succ) =
        u + sumIdx N (fun j => signBit (σ j) * c j.succ)
      rw [int_one_mul]
    have hF : ∀ σ : Fin N → Bool, signedSum (N + 1) (consSign false σ) c = -u + signedSum N σ cTail := by
      intro σ
      unfold signedSum
      show signBit false * u + sumIdx N (fun j => signBit (consSign false σ j.succ) * c j.succ) =
        -u + sumIdx N (fun j => signBit (σ j) * c j.succ)
      change (-1 : Int) * u + sumIdx N (fun j => signBit (σ j) * c j.succ) =
        -u + sumIdx N (fun j => signBit (σ j) * c j.succ)
      rw [int_neg_mul, int_one_mul]
    show sumSignCube N (fun σ => signedSum (N + 1) (consSign true σ) c *
          signedSum (N + 1) (consSign true σ) c) +
        sumSignCube N (fun σ => signedSum (N + 1) (consSign false σ) c *
          signedSum (N + 1) (consSign false σ) c) =
      Int.ofNat (2 ^ (N + 1)) * sumSq (N + 1) c
    rw [sumSignCube_congr N (fun σ => congrArg (fun z => z * z) (hT σ)),
      sumSignCube_congr N (fun σ => congrArg (fun z => z * z) (hF σ)),
      ← sumSignCube_add N]
    have hQuad : sumSignCube N (fun σ =>
        (u + signedSum N σ cTail) * (u + signedSum N σ cTail) +
        (-u + signedSum N σ cTail) * (-u + signedSum N σ cTail)) =
        sumSignCube N (fun σ => 2 * (u * u) + 2 * (signedSum N σ cTail * signedSum N σ cTail)) :=
      sumSignCube_congr N (fun σ => int_add_sq_add_neg_add_sq u (signedSum N σ cTail))
    rw [hQuad, sumSignCube_add N, sumSignCube_const N (2 * (u * u)),
      sumSignCube_mul_left N 2, signed_sum_second_moment_eq_l2_sq N cTail]
    have hPow : Int.ofNat (2 ^ N) * (2 * (u * u)) = Int.ofNat (2 ^ (N + 1)) * (u * u) := by
      rw [← int_mul_assoc (Int.ofNat (2 ^ N)) 2 (u * u)]
      rfl
    have hPow2 : 2 * (Int.ofNat (2 ^ N) * sumSq N cTail) = Int.ofNat (2 ^ (N + 1)) * sumSq N cTail := by
      rw [← int_mul_assoc 2 (Int.ofNat (2 ^ N)) (sumSq N cTail), int_mul_comm 2 (Int.ofNat (2 ^ N))]
      rfl
    rw [hPow, hPow2, ← int_mul_add]
    rfl

/-- **`L₁` vs. RMS `N`-Fold Separation (`l1_vs_rms_n_gap`):**
For uniform component magnitudes `|c j| = c0`, `l1Norm N c ^ 2 = N^2 * c0^2 = N * sumSq N c`. -/
theorem l1_vs_rms_n_gap (N : Nat) (c : Fin N → Int) (c0 : Int)
    (hUnif : ∀ j : Fin N, absZ (c j) = c0) :
    l1Norm N c * l1Norm N c = Int.ofNat N * (Int.ofNat N * (c0 * c0)) ∧
    sumSq N c = Int.ofNat N * (c0 * c0) ∧
    l1Norm N c * l1Norm N c = Int.ofNat N * sumSq N c := by
  have hL1 : l1Norm N c = Int.ofNat N * c0 := by
    unfold l1Norm
    rw [sumIdx_congr N hUnif, sumIdx_const]
  have hL2 : sumSq N c = Int.ofNat N * (c0 * c0) := by
    unfold sumSq
    have hSq : ∀ j : Fin N, c j * c j = c0 * c0 := fun j => by
      rw [← absZ_mul_absZ (c j), hUnif j]
    rw [sumIdx_congr N hSq, sumIdx_const]
  have hSqEq : (Int.ofNat N * c0) * (Int.ofNat N * c0) = Int.ofNat N * (Int.ofNat N * (c0 * c0)) := by
    rw [int_mul_assoc (Int.ofNat N) c0 (Int.ofNat N * c0), ← int_mul_assoc c0 (Int.ofNat N) c0,
      int_mul_comm c0 (Int.ofNat N), int_mul_assoc (Int.ofNat N) c0 c0]
  refine ⟨hL1 ▸ hSqEq, hL2, ?_⟩
  rw [hL1, hL2, hSqEq]

/-- **Chebyshev Sign Tail Bound (`chebyshev_sign_tail_bound`):**
For any margin `M ≥ 0`, `M^2 * badCount M N c ≤ 2^N * sumSq N c`. -/
theorem chebyshev_sign_tail_bound {M : Int} (hM : 0 ≤ M) (N : Nat) (c : Fin N → Int) :
    (M * M) * badCount M N c ≤ Int.ofNat (2 ^ N) * sumSq N c := by
  unfold badCount
  rw [← sumSignCube_mul_left N (M * M), ← signed_sum_second_moment_eq_l2_sq N c]
  apply sumSignCube_le N
  intro σ
  cases hB : intBle M (absZ (signedSum N σ c))
  · dsimp only [cond]
    rw [int_mul_zero]
    exact int_sq_nonneg _
  · dsimp only [cond]
    rw [int_mul_one, ← absZ_mul_absZ (signedSum N σ c)]
    exact int_sq_le_sq_of_nonneg_le hM (intBle_to_le hB)

/-- **RMS Margin Certifies High-Probability Recovery (`rms_margin_certifies_high_prob_recovery`):**
Whenever `0 < S * tau` and `4 * K * sumSq N c < (S * tau)^2`, the count `failCount` of
sign configurations violating `2 * |signedSum N σ c| < S * tau` satisfies `K * failCount < 2^N`
(strictly less than `1 / K` fraction of sign configurations fail). -/
theorem rms_margin_certifies_high_prob_recovery {S tau K : Int} {N : Nat} {c : Fin N → Int}
    (hMarginPos : 0 < S * tau)
    (hRms : 4 * K * sumSq N c < (S * tau) * (S * tau)) :
    K * failCount S tau N c < Int.ofNat (2 ^ N) := by
  have hFailNonneg : 0 ≤ failCount S tau N c := by
    apply sumSignCube_nonneg N
    intro σ
    cases intBle (S * tau) (2 * absZ (signedSum N σ c))
    · exact Int.NonNeg.mk 0
    · exact Int.NonNeg.mk 1
  have hCheb : (S * tau) * (S * tau) * failCount S tau N c ≤
      4 * Int.ofNat (2 ^ N) * sumSq N c := by
    unfold failCount
    rw [← sumSignCube_mul_left N ((S * tau) * (S * tau)),
      int_mul_assoc 4 (Int.ofNat (2 ^ N)) (sumSq N c),
      ← signed_sum_second_moment_eq_l2_sq N c,
      ← sumSignCube_mul_left N 4]
    apply sumSignCube_le N
    intro σ
    cases hB : intBle (S * tau) (2 * absZ (signedSum N σ c))
    · dsimp only [cond]
      rw [int_mul_zero]
      exact int_mul_nonneg (Int.NonNeg.mk 4) (int_sq_nonneg _)
    · dsimp only [cond]
      rw [int_mul_one]
      have hGe : S * tau ≤ 2 * absZ (signedSum N σ c) := intBle_to_le hB
      have hSq := int_sq_le_sq_of_nonneg_le (int_le_of_lt hMarginPos) hGe
      have hEq : (2 * absZ (signedSum N σ c)) * (2 * absZ (signedSum N σ c)) =
          4 * (signedSum N σ c * signedSum N σ c) := by
        rw [int_mul_assoc 2 (absZ _) (2 * absZ _), ← int_mul_assoc (absZ _) 2 (absZ _),
          int_mul_comm (absZ _) 2, int_mul_assoc 2 (absZ _) (absZ _),
          ← int_mul_assoc 2 2 (absZ _ * absZ _), absZ_mul_absZ]
        rfl
      rw [← hEq]
      exact hSq
  change (failCount S tau N c - 0).NonNeg at hFailNonneg
  rw [int_sub_zero] at hFailNonneg
  cases hFc : failCount S tau N c with
  | negSucc _ => rw [hFc] at hFailNonneg; cases hFailNonneg
  | ofNat m =>
    cases m with
    | zero =>
      have hz : K * Int.ofNat 0 = 0 := int_mul_zero K
      rw [hz]
      exact int_zero_lt_ofNat (nat_pow_pos (Nat.zero_lt_succ 1) N)
    | succ m' =>
      have hmPos : (0 : Int) < Int.ofNat (m' + 1) := int_zero_lt_ofNat (Nat.zero_lt_succ m')
      rw [hFc] at hCheb
      have hL2Nonneg : 0 ≤ sumSq N c := sumIdx_nonneg N (fun j => int_sq_nonneg (c j))
      have hL2Pos : 0 < sumSq N c := by
        change (sumSq N c - 0).NonNeg at hL2Nonneg
        rw [int_sub_zero] at hL2Nonneg
        cases hS2 : sumSq N c with
        | negSucc _ => rw [hS2] at hL2Nonneg; cases hL2Nonneg
        | ofNat s =>
          cases s with
          | zero =>
            have hz : 4 * Int.ofNat (2 ^ N) * Int.ofNat 0 = 0 := int_mul_zero _
            rw [hS2, hz] at hCheb
            have hPos : 0 < (S * tau) * (S * tau) * Int.ofNat (m' + 1) :=
              int_mul_pos (int_mul_pos hMarginPos hMarginPos) hmPos
            exact absurd (int_lt_of_lt_of_le hPos hCheb) (int_lt_irrefl _)
          | succ s' => exact int_zero_lt_ofNat (Nat.zero_lt_succ s')
      have hMul := int_mul_lt_mul_of_pos_right hRms hmPos
      have hComb := int_lt_of_lt_of_le hMul hCheb
      have h4L2Pos : 0 < 4 * sumSq N c := int_mul_pos (int_zero_lt_ofNat (Nat.zero_lt_succ 3)) hL2Pos
      have hLHS : 4 * K * sumSq N c * Int.ofNat (m' + 1) =
          (4 * sumSq N c) * (K * Int.ofNat (m' + 1)) := by
        rw [int_mul_assoc 4 K (sumSq N c), int_mul_comm K (sumSq N c),
          ← int_mul_assoc 4 (sumSq N c) K, int_mul_assoc (4 * sumSq N c) K (Int.ofNat (m' + 1))]
      have hRHS : 4 * Int.ofNat (2 ^ N) * sumSq N c = (4 * sumSq N c) * Int.ofNat (2 ^ N) := by
        rw [int_mul_assoc 4 (Int.ofNat (2 ^ N)) (sumSq N c),
          int_mul_comm (Int.ofNat (2 ^ N)) (sumSq N c),
          ← int_mul_assoc 4 (sumSq N c) (Int.ofNat (2 ^ N))]
      rw [hLHS, hRHS] at hComb
      exact int_lt_of_mul_lt_mul_left h4L2Pos hComb

/-- Concrete witness (`chebyshev_beats_l1_witness`):
With `N = 8` unit interference terms (`c_j = 1`, `S = 13`, `tau = 1`):
worst-case `L₁` fails (`2 * 8 = 16 ≥ 13`), while Chebyshev at `K = 4` (`4 * 4 * 8 = 128 < 169`)
certifies `4 * failCount 13 1 8 c < 256` (`> 75%` recovery across sign configs). -/
theorem chebyshev_beats_l1_witness :
    let c : Fin 8 → Int := fun _ => 1
    (13 * 1 ≤ 2 * l1Norm 8 c) ∧
    (4 * failCount 13 1 8 c < Int.ofNat (2 ^ 8)) := by
  intro c
  refine ⟨int_ofNat_le_of_le (nat_le_of_ble_eq_true 13 16 rfl), ?_⟩
  have hL2 : sumSq 8 c = 8 := rfl
  refine rms_margin_certifies_high_prob_recovery
    (int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 13 rfl)) ?_
  rw [hL2]
  exact int_ofNat_lt_of_lt (nat_le_of_ble_eq_true 129 169 rfl)

/-! ## Part 6: Coupled Ratio Crossing & Precursor Lead-Lag (Gap 2) -/

theorem coupled_ratio_step_pow {p q : Nat} {δ S : Nat → Int}
    (hp : 0 < p) (hq : 0 ≤ Int.ofNat q) (hS : ∀ t, 0 < S t)
    (hStep : ∀ t : Nat, Int.ofNat p * δ (t + 1) * S t ≤ Int.ofNat q * δ t * S (t + 1)) :
    ∀ t : Nat, intPow (Int.ofNat p) t * δ t * S 0 ≤ intPow (Int.ofNat q) t * δ 0 * S t
  | 0 => by
    change 1 * δ 0 * S 0 ≤ 1 * δ 0 * S 0
    exact int_le_refl _
  | t + 1 => by
    have ih := coupled_ratio_step_pow hp hq hS hStep t
    have hP0 : 0 ≤ intPow (Int.ofNat p) t := intPow_nonneg (Int.NonNeg.mk p) t
    have hS0Pos : 0 < S 0 := hS 0
    have hStPos : 0 < S t := hS t
    have hSt1Nonneg : 0 ≤ S (t + 1) := int_le_of_lt (hS (t + 1))
    have h1 : (intPow (Int.ofNat p) t * S 0) * (Int.ofNat p * δ (t + 1) * S t) ≤
        (intPow (Int.ofNat p) t * S 0) * (Int.ofNat q * δ t * S (t + 1)) :=
      int_mul_le_mul_of_nonneg_left (hStep t) (int_mul_nonneg hP0 (int_le_of_lt hS0Pos))
    have h2 : (Int.ofNat q * S (t + 1)) * (intPow (Int.ofNat p) t * δ t * S 0) ≤
        (Int.ofNat q * S (t + 1)) * (intPow (Int.ofNat q) t * δ 0 * S t) :=
      int_mul_le_mul_of_nonneg_left ih (int_mul_nonneg hq hSt1Nonneg)
    have hEq1L : (intPow (Int.ofNat p) t * S 0) * (Int.ofNat p * δ (t + 1) * S t) =
        (intPow (Int.ofNat p) (t + 1) * δ (t + 1) * S 0) * S t := by
      change (intPow (Int.ofNat p) t * S 0) * (Int.ofNat p * δ (t + 1) * S t) =
        ((intPow (Int.ofNat p) t * Int.ofNat p) * δ (t + 1) * S 0) * S t
      rw [← int_mul_assoc (intPow (Int.ofNat p) t * S 0) (Int.ofNat p * δ (t + 1)) (S t),
        int_mul_assoc (intPow (Int.ofNat p) t) (S 0) (Int.ofNat p * δ (t + 1)),
        int_mul_comm (S 0) (Int.ofNat p * δ (t + 1)),
        ← int_mul_assoc (intPow (Int.ofNat p) t) (Int.ofNat p * δ (t + 1)) (S 0),
        ← int_mul_assoc (intPow (Int.ofNat p) t) (Int.ofNat p) (δ (t + 1))]
    have hEq1R : (intPow (Int.ofNat p) t * S 0) * (Int.ofNat q * δ t * S (t + 1)) =
        (Int.ofNat q * S (t + 1)) * (intPow (Int.ofNat p) t * δ t * S 0) := by
      rw [int_mul_assoc (Int.ofNat q) (δ t) (S (t + 1)), int_mul_comm (δ t) (S (t + 1)),
        ← int_mul_assoc (Int.ofNat q) (S (t + 1)) (δ t),
        int_mul_comm (intPow (Int.ofNat p) t * S 0) (Int.ofNat q * S (t + 1) * δ t),
        int_mul_assoc (Int.ofNat q * S (t + 1)) (δ t) (intPow (Int.ofNat p) t * S 0),
        int_mul_comm (δ t) (intPow (Int.ofNat p) t * S 0),
        int_mul_assoc (intPow (Int.ofNat p) t) (S 0) (δ t),
        int_mul_comm (S 0) (δ t),
        ← int_mul_assoc (intPow (Int.ofNat p) t) (δ t) (S 0)]
    have hEq2R : (Int.ofNat q * S (t + 1)) * (intPow (Int.ofNat q) t * δ 0 * S t) =
        (intPow (Int.ofNat q) (t + 1) * δ 0 * S (t + 1)) * S t := by
      change (Int.ofNat q * S (t + 1)) * (intPow (Int.ofNat q) t * δ 0 * S t) =
        ((intPow (Int.ofNat q) t * Int.ofNat q) * δ 0 * S (t + 1)) * S t
      rw [← int_mul_assoc (Int.ofNat q * S (t + 1)) (intPow (Int.ofNat q) t * δ 0) (S t),
        int_mul_assoc (Int.ofNat q) (S (t + 1)) (intPow (Int.ofNat q) t * δ 0),
        int_mul_comm (S (t + 1)) (intPow (Int.ofNat q) t * δ 0),
        ← int_mul_assoc (Int.ofNat q) (intPow (Int.ofNat q) t * δ 0) (S (t + 1)),
        ← int_mul_assoc (Int.ofNat q) (intPow (Int.ofNat q) t) (δ 0),
        int_mul_comm (Int.ofNat q) (intPow (Int.ofNat q) t)]
    rw [hEq1L, hEq1R] at h1
    rw [hEq2R] at h2
    exact int_le_of_mul_le_mul_right hStPos (int_le_trans h1 h2)

/-- **Coupled Ratio Crossing (`coupled_ratio_crosses_threshold`):**
Generalizes static `S_min` to coupled ratio contraction `p * δ(t+1) * S(t) ≤ q * δ(t) * S(t+1)`
(`q < p`, `0 < S(t)`, `0 ≤ δ(t)`): for ANY `K ≥ 1` and `τ > 0`, there exists finite `T_cross`
such that `∀ t ≥ T_cross, 4 * K * δ(t)^2 < (S(t) * τ)^2`. -/
theorem coupled_ratio_crosses_threshold {p q : Nat} {δ S : Nat → Int} {K tau : Int}
    (hp : 0 < p) (hqp : q < p) (hK : 1 ≤ K) (hTau : 0 < tau)
    (hDelta : ∀ t, 0 ≤ δ t) (hS : ∀ t, 0 < S t)
    (hCoupled : ∀ t, Int.ofNat p * δ (t + 1) * S t ≤ Int.ofNat q * δ t * S (t + 1)) :
    ∃ T_cross : Nat, ∀ t : Nat, T_cross ≤ t →
      4 * K * (δ t * δ t) < (S t * tau) * (S t * tau) := by
  have hPow := coupled_ratio_step_pow hp (Int.NonNeg.mk q) hS hCoupled
  have hKPos : 0 < K := int_lt_of_lt_of_le (int_zero_lt_ofNat (Nat.zero_lt_succ 0)) hK
  have hD0 : 0 ≤ δ 0 := hDelta 0
  change (δ 0 - 0).NonNeg at hD0
  rw [int_sub_zero] at hD0
  cases hD0Val : δ 0 with
  | negSucc _ => rw [hD0Val] at hD0; cases hD0
  | ofNat d0 =>
    have hKNat : 0 ≤ K := int_le_of_lt hKPos
    change (K - 0).NonNeg at hKNat
    rw [int_sub_zero] at hKNat
    cases hKVal : K with
    | negSucc _ => rw [hKVal] at hKNat; cases hKNat
    | ofNat kNat =>
      have hS0TauPos : 0 < S 0 * tau := int_mul_pos (hS 0) hTau
      have hBNat : 0 < (S 0 * tau).natAbs := by
        change (S 0 * tau - 1).NonNeg at hS0TauPos
        cases hST : S 0 * tau with
        | negSucc _ => rw [hST] at hS0TauPos; cases hS0TauPos
        | ofNat b =>
          cases b with
          | zero => rw [hST] at hS0TauPos; cases hS0TauPos
          | succ b' => exact Nat.zero_lt_succ b'
      have hBeq : S 0 * tau = Int.ofNat (S 0 * tau).natAbs := by
        change (S 0 * tau - 1).NonNeg at hS0TauPos
        cases hST : S 0 * tau with
        | negSucc _ => rw [hST] at hS0TauPos; cases hS0TauPos
        | ofNat _ => rfl
      let A : Nat := 2 * kNat * d0
      refine ⟨q * A + 1, fun t ht => ?_⟩
      have hNatCross := nat_pow_shrinkage_crosses hqp hBNat t ht
      have hZCross : intPow (Int.ofNat q) t * (2 * K * δ 0) <
          intPow (Int.ofNat p) t * (S 0 * tau) := by
        have h1 : Int.ofNat (q ^ t * A) < Int.ofNat (p ^ t * (S 0 * tau).natAbs) :=
          int_ofNat_lt_of_lt hNatCross
        change Int.ofNat (q ^ t) * (Int.ofNat 2 * Int.ofNat kNat * Int.ofNat d0) <
          Int.ofNat (p ^ t) * Int.ofNat (S 0 * tau).natAbs at h1
        rw [← intPow_ofNat_eq q t, ← intPow_ofNat_eq p t, ← hBeq, ← hKVal, ← hD0Val] at h1
        exact h1
      have hStPos : 0 < S t := hS t
      have hZCrossSt := int_mul_lt_mul_of_pos_right hZCross hStPos
      have hPt := int_mul_le_mul_of_nonneg_left (hPow t)
        (int_mul_nonneg (int_le_of_lt (int_zero_lt_ofNat (Nat.zero_lt_succ 1))) (int_le_of_lt hKPos))
      change (2 * K) * (intPow (Int.ofNat p) t * δ t * S 0) ≤
        (2 * K) * (intPow (Int.ofNat q) t * δ 0 * S t) at hPt
      have hLHS : (2 * K) * (intPow (Int.ofNat p) t * δ t * S 0) =
          (intPow (Int.ofNat p) t * S 0) * (2 * K * δ t) := by
        rw [← int_mul_assoc (2 * K) (intPow (Int.ofNat p) t * δ t) (S 0),
          int_mul_comm (2 * K) (intPow (Int.ofNat p) t * δ t),
          int_mul_assoc (intPow (Int.ofNat p) t) (δ t) (2 * K),
          int_mul_comm (δ t) (2 * K),
          ← int_mul_assoc (intPow (Int.ofNat p) t) (2 * K) (δ t),
          int_mul_assoc (intPow (Int.ofNat p) t) (2 * K) (δ t),
          int_mul_assoc (intPow (Int.ofNat p) t) (2 * K * δ t) (S 0),
          int_mul_comm (2 * K * δ t) (S 0),
          ← int_mul_assoc (intPow (Int.ofNat p) t) (S 0) (2 * K * δ t)]
      have hRHS : (2 * K) * (intPow (Int.ofNat q) t * δ 0 * S t) =
          (intPow (Int.ofNat q) t * (2 * K * δ 0)) * S t := by
        rw [← int_mul_assoc (2 * K) (intPow (Int.ofNat q) t * δ 0) (S t),
          int_mul_comm (2 * K) (intPow (Int.ofNat q) t * δ 0),
          int_mul_assoc (intPow (Int.ofNat q) t) (δ 0) (2 * K),
          int_mul_comm (δ 0) (2 * K),
          ← int_mul_assoc (intPow (Int.ofNat q) t) (2 * K) (δ 0)]
      have hCrossRHS : (intPow (Int.ofNat p) t * (S 0 * tau)) * S t =
          (intPow (Int.ofNat p) t * S 0) * (S t * tau) := by
        rw [← int_mul_assoc (intPow (Int.ofNat p) t) (S 0) tau,
          int_mul_assoc (intPow (Int.ofNat p) t * S 0) tau (S t),
          int_mul_comm tau (S t)]
      rw [hLHS, hRHS] at hPt
      rw [hCrossRHS] at hZCrossSt
      have hpZ : (0 : Int) < Int.ofNat p := int_zero_lt_ofNat hp
      have hPS0Pos : 0 < intPow (Int.ofNat p) t * S 0 := int_mul_pos (intPow_pos hpZ t) (hS 0)
      have hLin : 2 * K * δ t < S t * tau :=
        int_lt_of_mul_lt_mul_left hPS0Pos (int_lt_of_le_of_lt hPt hZCrossSt)
      have hLinNonneg : 0 ≤ 2 * K * δ t :=
        int_mul_nonneg (int_mul_nonneg (Int.NonNeg.mk 2) (int_le_of_lt hKPos)) (hDelta t)
      have hSqLt : (2 * K * δ t) * (2 * K * δ t) < (S t * tau) * (S t * tau) :=
        int_sq_lt_sq_of_nonneg_lt hLinNonneg hLin
      have hKLeKK : 4 * K * (δ t * δ t) ≤ (2 * K * δ t) * (2 * K * δ t) := by
        have hEq : (2 * K * δ t) * (2 * K * δ t) = 4 * (K * K) * (δ t * δ t) := by
          rw [int_mul_assoc (2 * K) (δ t) (2 * K * δ t),
            ← int_mul_assoc (δ t) (2 * K) (δ t), int_mul_comm (δ t) (2 * K),
            int_mul_assoc (2 * K) (δ t) (δ t), ← int_mul_assoc (2 * K) (2 * K) (δ t * δ t),
            int_mul_assoc 2 K (2 * K), ← int_mul_assoc K 2 K, int_mul_comm K 2,
            int_mul_assoc 2 K K, ← int_mul_assoc 2 2 (K * K)]
          rfl
        rw [hEq]
        have hK1 : K ≤ K * K := by
          have hM := int_mul_le_mul_of_nonneg_left hK (int_le_of_lt hKPos)
          rw [int_mul_one] at hM
          exact hM
        have h4K : 4 * K ≤ 4 * (K * K) := int_mul_le_mul_of_nonneg_left hK1 (Int.NonNeg.mk 4)
        exact int_mul_le_mul_of_nonneg_right h4K (int_sq_nonneg (δ t))
      rw [← hKVal]
      exact int_lt_of_le_of_lt hKLeKK hSqLt

theorem coupled_lower_shift_pow {q_lo p : Nat} {δ S : Nat → Int}
    (hq : 0 < q_lo) (hp : 0 < p) (hDelta : ∀ t, 0 < δ t) (hS : ∀ t, 0 < S t)
    (hLower : ∀ t, Int.ofNat q_lo * δ t * S (t + 1) ≤ Int.ofNat p * δ (t + 1) * S t)
    (t0 : Nat) :
    ∀ k : Nat, intPow (Int.ofNat q_lo) k * δ t0 * S (t0 + k) ≤
      intPow (Int.ofNat p) k * δ (t0 + k) * S t0
  | 0 => by
    change 1 * δ t0 * S t0 ≤ 1 * δ t0 * S t0
    exact int_le_refl _
  | k + 1 => by
    have ih := coupled_lower_shift_pow hq hp hDelta hS hLower t0 k
    have hQ0 : 0 ≤ intPow (Int.ofNat q_lo) k := intPow_nonneg (Int.NonNeg.mk q_lo) k
    have hP0 : 0 ≤ intPow (Int.ofNat p) k := intPow_nonneg (Int.NonNeg.mk p) k
    have hSt0Pos : 0 < S t0 := hS t0
    have hStkPos : 0 < S (t0 + k) := hS (t0 + k)
    have h1 : (Int.ofNat q_lo * S (t0 + k + 1)) *
          (intPow (Int.ofNat q_lo) k * δ t0 * S (t0 + k)) ≤
        (Int.ofNat q_lo * S (t0 + k + 1)) *
          (intPow (Int.ofNat p) k * δ (t0 + k) * S t0) :=
      int_mul_le_mul_of_nonneg_left ih
        (int_mul_nonneg (Int.NonNeg.mk q_lo) (int_le_of_lt (hS (t0 + k + 1))))
    have h2 : (intPow (Int.ofNat p) k * S t0) *
          (Int.ofNat q_lo * δ (t0 + k) * S (t0 + k + 1)) ≤
        (intPow (Int.ofNat p) k * S t0) *
          (Int.ofNat p * δ (t0 + k + 1) * S (t0 + k)) :=
      int_mul_le_mul_of_nonneg_left (hLower (t0 + k))
        (int_mul_nonneg hP0 (int_le_of_lt hSt0Pos))
    have hEq1L : (Int.ofNat q_lo * S (t0 + k + 1)) *
          (intPow (Int.ofNat q_lo) k * δ t0 * S (t0 + k)) =
        (intPow (Int.ofNat q_lo) (k + 1) * δ t0 * S (t0 + (k + 1))) * S (t0 + k) := by
      change (Int.ofNat q_lo * S (t0 + k + 1)) * (intPow (Int.ofNat q_lo) k * δ t0 * S (t0 + k)) =
        ((intPow (Int.ofNat q_lo) k * Int.ofNat q_lo) * δ t0 * S (t0 + k + 1)) * S (t0 + k)
      rw [← int_mul_assoc (Int.ofNat q_lo * S (t0 + k + 1)) (intPow (Int.ofNat q_lo) k * δ t0) (S (t0 + k)),
        int_mul_assoc (Int.ofNat q_lo) (S (t0 + k + 1)) (intPow (Int.ofNat q_lo) k * δ t0),
        int_mul_comm (S (t0 + k + 1)) (intPow (Int.ofNat q_lo) k * δ t0),
        ← int_mul_assoc (Int.ofNat q_lo) (intPow (Int.ofNat q_lo) k * δ t0) (S (t0 + k + 1)),
        ← int_mul_assoc (Int.ofNat q_lo) (intPow (Int.ofNat q_lo) k) (δ t0),
        int_mul_comm (Int.ofNat q_lo) (intPow (Int.ofNat q_lo) k)]
    have hEq1R : (Int.ofNat q_lo * S (t0 + k + 1)) *
          (intPow (Int.ofNat p) k * δ (t0 + k) * S t0) =
        (intPow (Int.ofNat p) k * S t0) *
          (Int.ofNat q_lo * δ (t0 + k) * S (t0 + k + 1)) := by
      rw [int_mul_assoc (intPow (Int.ofNat p) k) (δ (t0 + k)) (S t0),
        int_mul_comm (δ (t0 + k)) (S t0),
        ← int_mul_assoc (intPow (Int.ofNat p) k) (S t0) (δ (t0 + k)),
        int_mul_comm (Int.ofNat q_lo * S (t0 + k + 1)) ((intPow (Int.ofNat p) k * S t0) * δ (t0 + k)),
        int_mul_assoc (intPow (Int.ofNat p) k * S t0) (δ (t0 + k)) (Int.ofNat q_lo * S (t0 + k + 1))]
      apply congrArg ((intPow (Int.ofNat p) k * S t0) * ·)
      rw [int_mul_comm (δ (t0 + k)) (Int.ofNat q_lo * S (t0 + k + 1)),
        int_mul_assoc (Int.ofNat q_lo) (S (t0 + k + 1)) (δ (t0 + k)),
        int_mul_comm (S (t0 + k + 1)) (δ (t0 + k)),
        ← int_mul_assoc (Int.ofNat q_lo) (δ (t0 + k)) (S (t0 + k + 1))]
    have hEq2R : (intPow (Int.ofNat p) k * S t0) *
          (Int.ofNat p * δ (t0 + k + 1) * S (t0 + k)) =
        (intPow (Int.ofNat p) (k + 1) * δ (t0 + (k + 1)) * S t0) * S (t0 + k) := by
      change (intPow (Int.ofNat p) k * S t0) * (Int.ofNat p * δ (t0 + k + 1) * S (t0 + k)) =
        ((intPow (Int.ofNat p) k * Int.ofNat p) * δ (t0 + k + 1) * S t0) * S (t0 + k)
      rw [← int_mul_assoc (intPow (Int.ofNat p) k * S t0) (Int.ofNat p * δ (t0 + k + 1)) (S (t0 + k)),
        int_mul_assoc (intPow (Int.ofNat p) k) (S t0) (Int.ofNat p * δ (t0 + k + 1)),
        int_mul_comm (S t0) (Int.ofNat p * δ (t0 + k + 1)),
        ← int_mul_assoc (intPow (Int.ofNat p) k) (Int.ofNat p * δ (t0 + k + 1)) (S t0),
        ← int_mul_assoc (intPow (Int.ofNat p) k) (Int.ofNat p) (δ (t0 + k + 1))]
    rw [hEq1L, hEq1R] at h1
    rw [hEq2R] at h2
    exact int_le_of_mul_le_mul_right hStkPos (int_le_trans h1 h2)

/-- **Precursor Lead-Lag (`precursor_strictly_precedes_tight_margin`):**
Under bounded per-step contraction (`q_lo * δ(t) * S(t+1) ≤ p * δ(t+1) * S(t)` with `0 < q_lo ≤ p`)
and upper contraction (`p * δ(t+1) * S(t) ≤ q * δ(t) * S(t+1)` with `q < p`), if `t_loose` is the
first crossing of the loose precursor `4 * δ(t)^2 < (S(t) * τ)^2`, then for any step lag `lead : Nat`
and any tight threshold `K ≥ 1` satisfying `(p^lead * S(t_loose) * τ)^2 ≤ 4 * K * (q_lo^lead * δ(t_loose))^2`:
1. The tight margin `4 * K * δ(s)^2 < (S(s) * τ)^2` fails for ALL `s ≤ t_loose + lead`;
2. Yet there exists `T_tight` with `t_loose + lead < T_tight` where the tight margin holds for all `t ≥ T_tight`. -/
theorem precursor_strictly_precedes_tight_margin {p q q_lo lead : Nat}
    {δ S : Nat → Int} {K tau : Int} {t_loose : Nat}
    (hp : 0 < p) (hqp : q < p) (hqlo : 0 < q_lo) (hqlop : q_lo ≤ p)
    (hK : 1 ≤ K) (hTau : 0 < tau) (hDelta : ∀ t, 0 < δ t) (hS : ∀ t, 0 < S t)
    (hUpper : ∀ t, Int.ofNat p * δ (t + 1) * S t ≤ Int.ofNat q * δ t * S (t + 1))
    (hLower : ∀ t, Int.ofNat q_lo * δ t * S (t + 1) ≤ Int.ofNat p * δ (t + 1) * S t)
    (hPre : ∀ s, s < t_loose → (S s * tau) * (S s * tau) ≤ 4 * (δ s * δ s))
    (hGapK : (intPow (Int.ofNat p) lead * (S t_loose * tau)) *
        (intPow (Int.ofNat p) lead * (S t_loose * tau)) ≤
      4 * K * ((intPow (Int.ofNat q_lo) lead * δ t_loose) *
        (intPow (Int.ofNat q_lo) lead * δ t_loose))) :
    (∀ s : Nat, s ≤ t_loose + lead →
      (S s * tau) * (S s * tau) ≤ 4 * K * (δ s * δ s)) ∧
    (∃ T_tight : Nat, t_loose + lead < T_tight ∧
      ∀ t : Nat, T_tight ≤ t → 4 * K * (δ t * δ t) < (S t * tau) * (S t * tau)) := by
  have hFail : ∀ s : Nat, s ≤ t_loose + lead →
      (S s * tau) * (S s * tau) ≤ 4 * K * (δ s * δ s) := by
    intro s hs
    cases Nat.lt_or_ge s t_loose with
    | inl hlt =>
      have h1 := hPre s hlt
      have h4K : 4 ≤ 4 * K := by
        have hM := int_mul_le_mul_of_nonneg_left hK
          (int_le_of_lt (int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 4 rfl)))
        rw [int_mul_one] at hM
        exact hM
      have hMul : 4 * (δ s * δ s) ≤ 4 * K * (δ s * δ s) :=
        int_mul_le_mul_of_nonneg_right h4K (int_sq_nonneg (δ s))
      exact int_le_trans h1 hMul
    | inr hge =>
      obtain ⟨m, hm⟩ := Nat.le.dest hge
      have hmLe : m ≤ lead := by
        have hSum : t_loose + m ≤ t_loose + lead := hm ▸ hs
        exact nat_le_of_add_le_add_left hSum
      obtain ⟨r, hr⟩ := Nat.le.dest hmLe
      have hShift := coupled_lower_shift_pow hqlo hp hDelta hS hLower t_loose m
      have hPR : 0 ≤ intPow (Int.ofNat p) r := intPow_nonneg (Int.NonNeg.mk p) r
      have hQR : intPow (Int.ofNat q_lo) r ≤ intPow (Int.ofNat p) r := by
        rw [intPow_ofNat_eq q_lo r, intPow_ofNat_eq p r]
        exact int_ofNat_le_of_le (nat_pow_le_pow_left hqlop r)
      have h1 := int_mul_le_mul_of_nonneg_left hShift (int_mul_nonneg hPR (int_le_of_lt hTau))
      have h2 : intPow (Int.ofNat q_lo) lead * δ t_loose * (S (t_loose + m) * tau) ≤
          (intPow (Int.ofNat p) r * tau) *
            (intPow (Int.ofNat q_lo) m * δ t_loose * S (t_loose + m)) := by
        rw [← hr, intPow_add (Int.ofNat q_lo) m r]
        have hNonneg : 0 ≤ intPow (Int.ofNat q_lo) m * δ t_loose * (S (t_loose + m) * tau) :=
          int_mul_nonneg (int_mul_nonneg (intPow_nonneg (Int.NonNeg.mk q_lo) m) (int_le_of_lt (hDelta t_loose)))
            (int_le_of_lt (int_mul_pos (hS (t_loose + m)) hTau))
        have hL := int_mul_le_mul_of_nonneg_right hQR hNonneg
        have hEqL' : (intPow (Int.ofNat q_lo) m * intPow (Int.ofNat q_lo) r) * δ t_loose *
              (S (t_loose + m) * tau) =
            intPow (Int.ofNat q_lo) r *
              (intPow (Int.ofNat q_lo) m * δ t_loose * (S (t_loose + m) * tau)) := by
          rw [int_mul_comm (intPow (Int.ofNat q_lo) m) (intPow (Int.ofNat q_lo) r),
            int_mul_assoc (intPow (Int.ofNat q_lo) r) (intPow (Int.ofNat q_lo) m) (δ t_loose),
            int_mul_assoc (intPow (Int.ofNat q_lo) r) (intPow (Int.ofNat q_lo) m * δ t_loose) (S (t_loose + m) * tau)]
        have hEqR' : intPow (Int.ofNat p) r *
              (intPow (Int.ofNat q_lo) m * δ t_loose * (S (t_loose + m) * tau)) =
            (intPow (Int.ofNat p) r * tau) *
              (intPow (Int.ofNat q_lo) m * δ t_loose * S (t_loose + m)) := by
          rw [← int_mul_assoc (intPow (Int.ofNat q_lo) m * δ t_loose) (S (t_loose + m)) tau,
            int_mul_comm (intPow (Int.ofNat q_lo) m * δ t_loose * S (t_loose + m)) tau,
            ← int_mul_assoc (intPow (Int.ofNat p) r) tau (intPow (Int.ofNat q_lo) m * δ t_loose * S (t_loose + m))]
        rw [hEqL']
        rw [hEqR'] at hL
        exact hL
      have hEq1R : (intPow (Int.ofNat p) r * tau) *
            (intPow (Int.ofNat p) m * δ (t_loose + m) * S t_loose) =
          (intPow (Int.ofNat p) lead * (S t_loose * tau)) * δ (t_loose + m) := by
        rw [← hr, intPow_add (Int.ofNat p) m r]
        rw [int_mul_assoc (intPow (Int.ofNat p) r) tau (intPow (Int.ofNat p) m * δ (t_loose + m) * S t_loose),
          int_mul_comm tau (intPow (Int.ofNat p) m * δ (t_loose + m) * S t_loose),
          int_mul_assoc (intPow (Int.ofNat p) m * δ (t_loose + m)) (S t_loose) tau,
          ← int_mul_assoc (intPow (Int.ofNat p) r) (intPow (Int.ofNat p) m * δ (t_loose + m)) (S t_loose * tau),
          ← int_mul_assoc (intPow (Int.ofNat p) r) (intPow (Int.ofNat p) m) (δ (t_loose + m)),
          int_mul_comm (intPow (Int.ofNat p) r) (intPow (Int.ofNat p) m),
          int_mul_assoc (intPow (Int.ofNat p) m * intPow (Int.ofNat p) r) (δ (t_loose + m)) (S t_loose * tau),
          int_mul_comm (δ (t_loose + m)) (S t_loose * tau),
          ← int_mul_assoc (intPow (Int.ofNat p) m * intPow (Int.ofNat p) r) (S t_loose * tau) (δ (t_loose + m))]
      have hLin : intPow (Int.ofNat q_lo) lead * δ t_loose * (S (t_loose + m) * tau) ≤
          (intPow (Int.ofNat p) lead * (S t_loose * tau)) * δ (t_loose + m) :=
        int_le_trans h2 (hEq1R ▸ h1)
      have hLinNonneg : 0 ≤ intPow (Int.ofNat q_lo) lead * δ t_loose * (S (t_loose + m) * tau) :=
        int_mul_nonneg (int_mul_nonneg (intPow_nonneg (Int.NonNeg.mk q_lo) lead) (int_le_of_lt (hDelta t_loose)))
          (int_le_of_lt (int_mul_pos (hS (t_loose + m)) hTau))
      have hSq := int_sq_le_sq_of_nonneg_le hLinNonneg hLin
      have hSqEqL : (intPow (Int.ofNat q_lo) lead * δ t_loose * (S (t_loose + m) * tau)) *
            (intPow (Int.ofNat q_lo) lead * δ t_loose * (S (t_loose + m) * tau)) =
          ((intPow (Int.ofNat q_lo) lead * δ t_loose) * (intPow (Int.ofNat q_lo) lead * δ t_loose)) *
            ((S (t_loose + m) * tau) * (S (t_loose + m) * tau)) := by
        rw [int_mul_assoc (intPow (Int.ofNat q_lo) lead * δ t_loose) (S (t_loose + m) * tau),
          ← int_mul_assoc (S (t_loose + m) * tau) (intPow (Int.ofNat q_lo) lead * δ t_loose) (S (t_loose + m) * tau),
          int_mul_comm (S (t_loose + m) * tau) (intPow (Int.ofNat q_lo) lead * δ t_loose),
          int_mul_assoc (intPow (Int.ofNat q_lo) lead * δ t_loose) (S (t_loose + m) * tau) (S (t_loose + m) * tau),
          ← int_mul_assoc (intPow (Int.ofNat q_lo) lead * δ t_loose) (intPow (Int.ofNat q_lo) lead * δ t_loose)
            ((S (t_loose + m) * tau) * (S (t_loose + m) * tau))]
      have hSqEqR : ((intPow (Int.ofNat p) lead * (S t_loose * tau)) * δ (t_loose + m)) *
            ((intPow (Int.ofNat p) lead * (S t_loose * tau)) * δ (t_loose + m)) =
          ((intPow (Int.ofNat p) lead * (S t_loose * tau)) * (intPow (Int.ofNat p) lead * (S t_loose * tau))) *
            (δ (t_loose + m) * δ (t_loose + m)) := by
        rw [int_mul_assoc (intPow (Int.ofNat p) lead * (S t_loose * tau)) (δ (t_loose + m)),
          ← int_mul_assoc (δ (t_loose + m)) (intPow (Int.ofNat p) lead * (S t_loose * tau)) (δ (t_loose + m)),
          int_mul_comm (δ (t_loose + m)) (intPow (Int.ofNat p) lead * (S t_loose * tau)),
          int_mul_assoc (intPow (Int.ofNat p) lead * (S t_loose * tau)) (δ (t_loose + m)) (δ (t_loose + m)),
          ← int_mul_assoc (intPow (Int.ofNat p) lead * (S t_loose * tau)) (intPow (Int.ofNat p) lead * (S t_loose * tau))
            (δ (t_loose + m) * δ (t_loose + m))]
      rw [hSqEqL, hSqEqR] at hSq
      have hKPos : 0 < K := int_lt_of_lt_of_le (int_zero_lt_ofNat (Nat.zero_lt_succ 0)) hK
      have h4KPos : 0 < 4 * K := int_mul_pos (int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 4 rfl)) hKPos
      have hSq4K := int_mul_le_mul_of_nonneg_left hSq (int_le_of_lt h4KPos)
      rw [← int_mul_assoc (4 * K) ((intPow (Int.ofNat q_lo) lead * δ t_loose) *
          (intPow (Int.ofNat q_lo) lead * δ t_loose)) ((S (t_loose + m) * tau) * (S (t_loose + m) * tau))] at hSq4K
      have hSwap4K : 4 * K * (((intPow (Int.ofNat p) lead * (S t_loose * tau)) *
            (intPow (Int.ofNat p) lead * (S t_loose * tau))) * (δ (t_loose + m) * δ (t_loose + m))) =
          ((intPow (Int.ofNat p) lead * (S t_loose * tau)) *
            (intPow (Int.ofNat p) lead * (S t_loose * tau))) * (4 * K * (δ (t_loose + m) * δ (t_loose + m))) := by
        rw [← int_mul_assoc (4 * K) _ (δ (t_loose + m) * δ (t_loose + m)),
          int_mul_comm (4 * K) _,
          int_mul_assoc _ (4 * K) (δ (t_loose + m) * δ (t_loose + m))]
      rw [hSwap4K] at hSq4K
      have hGapMul := int_mul_le_mul_of_nonneg_right hGapK
        (int_mul_nonneg (int_le_of_lt h4KPos) (int_sq_nonneg (δ (t_loose + m))))
      have hComb := int_le_trans hSq4K hGapMul
      have hQPos : 0 < intPow (Int.ofNat q_lo) lead * δ t_loose :=
        int_mul_pos (intPow_pos (int_zero_lt_ofNat hqlo) lead) (hDelta t_loose)
      have h4KQ2Pos : 0 < 4 * K * ((intPow (Int.ofNat q_lo) lead * δ t_loose) *
          (intPow (Int.ofNat q_lo) lead * δ t_loose)) :=
        int_mul_pos h4KPos (int_mul_pos hQPos hQPos)
      have hRes := int_le_of_mul_le_mul_left h4KQ2Pos hComb
      rw [hm] at hRes
      exact hRes
  have hDeltaNonneg : ∀ t, 0 ≤ δ t := fun t => int_le_of_lt (hDelta t)
  obtain ⟨T_tight, hTight⟩ := coupled_ratio_crosses_threshold hp hqp hK hTau hDeltaNonneg hS hUpper
  have hLt : t_loose + lead < T_tight := by
    cases Nat.lt_or_ge (t_loose + lead) T_tight with
    | inl hlt => exact hlt
    | inr hge =>
      have hF := hFail T_tight hge
      have hT := hTight T_tight (Nat.le_refl T_tight)
      exact absurd (int_lt_of_le_of_lt hF hT) (int_lt_irrefl _)
  exact ⟨hFail, T_tight, hLt, hTight⟩

/-- Concrete precursor lead-lag witness (`coupled_lead_lag_witness`):
With growing signal `S(t) = 2^t` and constant `δ(t) = 16`, `τ = 1`, `p = 2, q = 1, q_lo = 1`:
loose precursor `4 * δ(t)^2 < S(t)^2` crosses at `t_loose = 6`, strictly preceding the
`K = 16` tight margin across `lead = 1` (`s ≤ 7` fails, crossing strictly after at `T_tight ≥ 8`). -/
theorem coupled_lead_lag_witness :
    let δ : Nat → Int := fun _ => 16
    let S : Nat → Int := fun t => Int.ofNat (2 ^ t)
    (∀ s : Nat, s ≤ 7 → (S s * 1) * (S s * 1) ≤ 4 * 16 * (δ s * δ s)) ∧
    (∃ T_tight : Nat, 7 < T_tight ∧
      ∀ t : Nat, T_tight ≤ t → 4 * 16 * (δ t * δ t) < (S t * 1) * (S t * 1)) := by
  intro δ S
  have hPow2Mul : ∀ t : Nat, Int.ofNat (2 ^ (t + 1)) = 2 * Int.ofNat (2 ^ t) := fun t => by
    change Int.ofNat (2 ^ t * 2) = Int.ofNat 2 * Int.ofNat (2 ^ t)
    change Int.ofNat (2 ^ t * 2) = Int.ofNat (2 * 2 ^ t)
    rw [Nat.mul_comm 2 (2 ^ t)]
  have hUpper : ∀ t, Int.ofNat 2 * δ (t + 1) * S t ≤ Int.ofNat 1 * δ t * S (t + 1) := by
    intro t
    change 2 * 16 * Int.ofNat (2 ^ t) ≤ 1 * 16 * Int.ofNat (2 ^ (t + 1))
    rw [hPow2Mul t, int_one_mul, int_mul_assoc 2 16 (Int.ofNat (2 ^ t)),
      ← int_mul_assoc 2 16 (Int.ofNat (2 ^ t)), int_mul_comm 2 16,
      int_mul_assoc 16 2 (Int.ofNat (2 ^ t))]
    exact int_le_refl _
  have hLower : ∀ t, Int.ofNat 1 * δ t * S (t + 1) ≤ Int.ofNat 2 * δ (t + 1) * S t := by
    intro t
    change 1 * 16 * Int.ofNat (2 ^ (t + 1)) ≤ 2 * 16 * Int.ofNat (2 ^ t)
    rw [hPow2Mul t, int_one_mul, int_mul_assoc 2 16 (Int.ofNat (2 ^ t)),
      ← int_mul_assoc 2 16 (Int.ofNat (2 ^ t)), int_mul_comm 2 16,
      int_mul_assoc 16 2 (Int.ofNat (2 ^ t))]
    exact int_le_refl _
  have hPre : ∀ s, s < 6 → (S s * 1) * (S s * 1) ≤ 4 * (δ s * δ s) := by
    intro s hs
    have hsLe : s ≤ 5 := Nat.le_of_lt_succ hs
    have hMono : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := by
      intro a b hab
      obtain ⟨k, hk⟩ := Nat.le.dest hab
      have hStep : ∀ m : Nat, 2 ^ a ≤ 2 ^ (a + m) := by
        intro m
        induction m with
        | zero => exact Nat.le_refl _
        | succ m' ih =>
          have hS : 2 ^ (a + m') ≤ 2 ^ (a + m' + 1) := by
            change 2 ^ (a + m') ≤ 2 ^ (a + m') * 2
            have hM := Nat.mul_le_mul_left (2 ^ (a + m')) (nat_le_of_ble_eq_true 1 2 rfl)
            rw [Nat.mul_one] at hM
            exact hM
          exact Nat.le_trans ih hS
      rw [← hk]
      exact hStep k
    have hPowLe : 2 ^ s ≤ 2 ^ 5 := hMono s 5 hsLe
    have hSq : 2 ^ s * 2 ^ s ≤ 2 ^ 5 * 2 ^ 5 := Nat.mul_le_mul hPowLe hPowLe
    have hBound : 2 ^ 5 * 2 ^ 5 ≤ 4 * (16 * 16) := nat_le_of_ble_eq_true 1024 1024 rfl
    have hZ := int_ofNat_le_of_le (Nat.le_trans hSq hBound)
    change Int.ofNat (2 ^ s * 2 ^ s) ≤ Int.ofNat (4 * (16 * 16)) at hZ
    change (Int.ofNat (2 ^ s) * 1) * (Int.ofNat (2 ^ s) * 1) ≤ 4 * (16 * 16)
    rw [int_mul_one]
    exact hZ
  have hGapK : (intPow (Int.ofNat 2) 1 * (S 6 * 1)) *
        (intPow (Int.ofNat 2) 1 * (S 6 * 1)) ≤
      4 * 16 * ((intPow (Int.ofNat 1) 1 * δ 6) *
        (intPow (Int.ofNat 1) 1 * δ 6)) :=
    int_ofNat_le_of_le (nat_le_of_ble_eq_true 16384 16384 rfl)
  exact precursor_strictly_precedes_tight_margin
    (p := 2) (q := 1) (q_lo := 1) (lead := 1) (t_loose := 6) (K := 16) (tau := 1)
    (Nat.zero_lt_succ 1) (Nat.lt_succ_self 1) (Nat.zero_lt_succ 0) (Nat.le_succ 1)
    (int_ofNat_le_of_le (nat_le_of_ble_eq_true 1 16 rfl))
    (int_zero_lt_ofNat (Nat.zero_lt_succ 0))
    (fun _ => int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 16 rfl))
    (fun t => int_zero_lt_ofNat (nat_pow_pos (Nat.zero_lt_succ 1) t))
    hUpper hLower hPre hGapK

/-! ## Part 7: Joint `(d, f)` Capacity–Data Phase Cone (Gap 3) -/

def JointRecoverable {M d : Nat} (D : Fin M → Vec d) (S μ : Int)
    (k N : Nat) (e0 E_circ : Int) : Prop :=
  IsCoherentDict D S μ ∧
  2 * Int.ofNat (k - 1) * μ < S ∧
  E_circ < lookupEnergy N e0

def critDataScan (e0 E n : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 => cond (Nat.ble (n * e0) E) (critDataScan e0 E (n + 1) fuel) n

def critData (e0 E : Nat) : Nat :=
  critDataScan e0 E 0 (E + 1)

theorem critDataScan_spec (e0 E : Nat) (he0 : 0 < e0) :
    ∀ (fuel n : Nat), E < (n + fuel) * e0 → (∀ m, m < n → m * e0 ≤ E) →
      E < critDataScan e0 E n fuel * e0 ∧ ∀ m, m < critDataScan e0 E n fuel → m * e0 ≤ E
  | 0, n, hBound, hMin => by
    rw [Nat.add_zero] at hBound
    exact ⟨hBound, hMin⟩
  | fuel + 1, n, hBound, hMin => by
    change E < cond (Nat.ble (n * e0) E) (critDataScan e0 E (n + 1) fuel) n * e0 ∧
      ∀ m, m < cond (Nat.ble (n * e0) E) (critDataScan e0 E (n + 1) fuel) n → m * e0 ≤ E
    cases hB : Nat.ble (n * e0) E
    · dsimp only [cond]
      exact ⟨nat_lt_of_ble_eq_false hB, hMin⟩
    · dsimp only [cond]
      have hLe : n * e0 ≤ E := nat_le_of_ble_eq_true (n * e0) E hB
      have hBound' : E < (n + 1 + fuel) * e0 := by
        rw [Nat.add_assoc n 1 fuel, Nat.add_comm 1 fuel]
        exact hBound
      have hMin' : ∀ m, m < n + 1 → m * e0 ≤ E := fun m hm => by
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with
        | inl heq => rw [heq]; exact hLe
        | inr hlt => exact hMin m hlt
      exact critDataScan_spec e0 E he0 fuel (n + 1) hBound' hMin'

theorem critData_spec {e0 : Nat} (he0 : 0 < e0) (E : Nat) :
    E < critData e0 E * e0 ∧ ∀ m, m < critData e0 E → m * e0 ≤ E := by
  have hBound : E < (0 + (E + 1)) * e0 := by
    rw [Nat.zero_add]
    have hM := Nat.mul_le_mul_left (E + 1) he0
    rw [Nat.mul_one] at hM
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self E) hM
  exact critDataScan_spec e0 E he0 (E + 1) 0 hBound (fun _ hm => absurd hm (Nat.not_lt_zero _))

theorem critData_monotone {e0 : Nat} (he0 : 0 < e0) {E₁ E₂ : Nat} (hE : E₂ ≤ E₁) :
    critData e0 E₂ ≤ critData e0 E₁ := by
  cases Nat.le_total (critData e0 E₂) (critData e0 E₁) with
  | inl hle => exact hle
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact Nat.le_of_eq heq.symm
    | inr hgt =>
      have h1 := (critData_spec he0 E₁).1
      have h2 := (critData_spec he0 E₂).2 (critData e0 E₁) hgt
      exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 hE)) (Nat.lt_irrefl _)

/-- **Joint `(d, f)` Capacity–Data Phase Cone (`joint_capacity_data_phase_cone`):**
1. Inside the Welch capacity wall (`d * ((M - 1) + 4 * (k - 1)^2) ≤ 4 * (k - 1)^2 * M`), NO
   finite training size `N : Nat` makes `JointRecoverable` hold;
2. Above the wall, whenever structured circuit energy `E_circ d` decreases monotonically with width `d`,
   the critical data flip threshold `critData e0 (E_circ d)` decreases monotonically with `d`, and any
   `N` beating `E_circ d₁` also beats `E_circ d₂` for `d₁ ≤ d₂`. -/
theorem joint_capacity_data_phase_cone {M d k : Nat}
    (hd : 0 < d) (hdM : d < M) (hk : 2 ≤ k)
    (hWall : d * ((M - 1) + 4 * (k - 1) * (k - 1)) ≤ 4 * (k - 1) * (k - 1) * M)
    {e0_nat : Nat} (he0 : 0 < e0_nat) (E_circ : Nat → Nat)
    (hAnti : ∀ d₁ d₂, d₁ ≤ d₂ → E_circ d₂ ≤ E_circ d₁) :
    (∀ (N : Nat) (D : Fin M → Vec d) (S μ e0 E : Int),
      ¬ JointRecoverable D S μ k N e0 E) ∧
    (∀ d₁ d₂, d₁ ≤ d₂ →
      critData e0_nat (E_circ d₂) ≤ critData e0_nat (E_circ d₁) ∧
      (∀ N : Nat, Int.ofNat (E_circ d₁) < lookupEnergy N (Int.ofNat e0_nat) →
        Int.ofNat (E_circ d₂) < lookupEnergy N (Int.ofNat e0_nat))) := by
  refine ⟨fun _ D S μ _ _ ⟨hCoh, hMargin, _⟩ =>
    welch_k_sparse_capacity_wall hd hdM hk hCoh hWall hMargin, ?_⟩
  intro d₁ d₂ hd12
  have hE : E_circ d₂ ≤ E_circ d₁ := hAnti d₁ d₂ hd12
  refine ⟨critData_monotone he0 hE, fun N hN =>
    int_lt_of_le_of_lt (int_ofNat_le_of_le hE) hN⟩

/-- Concrete joint `(d, f)` phase-cone witness:
Inside Welch wall (`d = 2, M = 6, k = 2`), no `N` achieves `JointRecoverable`; above the wall,
for `E_circ 32 = 28` vs `E_circ 64 = 20` (`e0 = 4`), `critData 4 20 = 6 ≤ 8 = critData 4 28`. -/
theorem joint_phase_cone_witness :
    (∀ (N : Nat) (D : Fin 6 → Vec 2) (S μ e0 E : Int),
      ¬ JointRecoverable D S μ 2 N e0 E) ∧
    critData 4 20 < critData 4 28 := by
  let E_w : Nat → Nat := fun d => cond (Nat.ble 64 d) 20 28
  have hAnti : ∀ d₁ d₂, d₁ ≤ d₂ → E_w d₂ ≤ E_w d₁ := fun d₁ d₂ h12 => by
    unfold E_w
    cases h1 : Nat.ble 64 d₁ <;> cases h2 : Nat.ble 64 d₂
    · exact Nat.le_refl 28
    · exact nat_le_of_ble_eq_true 20 28 rfl
    · exact absurd (Nat.le_trans (nat_le_of_ble_eq_true 64 d₁ h1) h12)
        (fun h => Bool.noConfusion (h2.symm.trans (nat_ble_eq_true_of_le h)))
    · exact Nat.le_refl 20
  have hCone := joint_capacity_data_phase_cone
    (M := 6) (d := 2) (k := 2)
    (Nat.zero_lt_succ 1) (nat_le_of_ble_eq_true 3 6 rfl) (Nat.le_refl 2)
    (nat_le_of_ble_eq_true 18 24 rfl)
    (nat_le_of_ble_eq_true 1 4 rfl) E_w hAnti
  exact ⟨hCone.1, nat_le_of_ble_eq_true 7 8 rfl⟩

/-! ## Part 8: Epistemic Boundaries (`验 ⊭`, `独 ⊭`) -/

/-- **Model–World Boundary (`验 ⊭`, `finite_grok_prefix_undecided`):**
For ANY finite horizon `T : Nat`, there exists a sequence of feature-pair probes `seq` and
interference-margin trajectory `(δ, S)` that passes every non-aliasing and coherence-margin check
across steps `0 .. T - 1`, yet at step `T` both breaches the margin (`S(T) * 1 ≤ 2 * δ(T)`) and
collapses to identical activations under `superpose aliasDict`. -/
theorem finite_grok_prefix_undecided (T : Nat) :
    ∃ (seq : Nat → (Bool → Fin 3 → Int)) (δ S : Nat → Int),
      (∀ t, t < T →
        2 * δ t < S t * 1 ∧
        ∃ k : Fin 2, superpose aliasDict (seq t true) k ≠ superpose aliasDict (seq t false) k) ∧
      (S T * 1 ≤ 2 * δ T ∧
        ∀ k : Fin 2, superpose aliasDict (seq T true) k = superpose aliasDict (seq T false) k) := by
  let clearPair : Bool → Fin 3 → Int := fun b => cond b featActive (fun _ => 0)
  let aliasPair : Bool → Fin 3 → Int := fun b => cond b featActive featDistractor
  let seq : Nat → (Bool → Fin 3 → Int) := fun t => cond (Nat.ble T t) aliasPair clearPair
  let δ : Nat → Int := fun t => cond (Nat.ble T t) 20 1
  let S : Nat → Int := fun _ => 25
  refine ⟨seq, δ, S, fun t ht => ?_, ?_⟩
  · have hBle : Nat.ble T t = false := by
      cases h : Nat.ble T t
      · rfl
      · exact absurd (nat_le_of_ble_eq_true T t h) (fun hLe => Nat.not_lt_of_ge hLe ht)
    have hD : δ t = 1 := by
      dsimp only [δ]
      rw [hBle]
      rfl
    rw [hD]
    refine ⟨int_ofNat_lt_of_lt (nat_le_of_ble_eq_true 3 25 rfl), ⟨0, Nat.zero_lt_succ 1⟩, ?_⟩
    show superpose aliasDict (cond (Nat.ble T t) aliasPair clearPair true) ⟨0, Nat.zero_lt_succ 1⟩ ≠
         superpose aliasDict (cond (Nat.ble T t) aliasPair clearPair false) ⟨0, Nat.zero_lt_succ 1⟩
    rw [hBle]
    exact fun h => Int.ofNat.inj h |> Nat.noConfusion
  · have hBle : Nat.ble T T = true := nat_ble_eq_true_of_le (Nat.le_refl T)
    have hD : δ T = 20 := by
      dsimp only [δ]
      rw [hBle]
      rfl
    rw [hD]
    refine ⟨Int.NonNeg.mk 15, fun k => ?_⟩
    show superpose aliasDict (cond (Nat.ble T T) aliasPair clearPair true) k =
         superpose aliasDict (cond (Nat.ble T T) aliasPair clearPair false) k
    rw [hBle]
    exact aliasing_same_activation k

/-- Configuration structure for dynamical grokking & scaling phase transitions. -/
structure GrokPhaseConfig where
  width : Nat
  dataCount : Nat
  marginDiag : Int
  interference : Int
  threshold : Int

def GrokPhaseViable (c : GrokPhaseConfig) : Prop :=
  1 ≤ c.width ∧
  0 < c.marginDiag ∧
  2 * c.interference < c.marginDiag * c.threshold

theorem grokPhaseWitness_viable : ∃ c : GrokPhaseConfig, GrokPhaseViable c :=
  ⟨⟨3, 10, 25, 10, 1⟩, nat_le_of_ble_eq_true 1 3 rfl,
    int_zero_lt_ofNat (nat_le_of_ble_eq_true 1 25 rfl),
    int_ofNat_lt_of_lt (nat_le_of_ble_eq_true 21 25 rfl)⟩

/-- **Law–Value Independence (`独 ⊭`, `grok_phase_eval_indep`):**
Dynamical phase viability `GrokPhaseViable` is `ParamIndep` of external normative significance
`sig : Bool → Prop`, admits a bounded rival, and never entails `Unrestricted`. -/
theorem grok_phase_eval_indep :
    let boundedRival : Bool → Prop := fun b => b = true
    Becoming.Kernel.Modal.ParamIndep (fun (c : GrokPhaseConfig) (_ : Bool → Prop) => GrokPhaseViable c) ∧
    (∃ c : GrokPhaseConfig, GrokPhaseViable c ∧ ¬ Unrestricted boundedRival) ∧
    ¬ (∀ (c : GrokPhaseConfig) (sig : Bool → Prop), GrokPhaseViable c → Unrestricted sig) := by
  intro boundedRival
  have hFail : ¬ Unrestricted boundedRival := fun hU => Bool.noConfusion (hU false)
  obtain ⟨c, hc⟩ := grokPhaseWitness_viable
  exact ⟨fun _ _ _ h => h, ⟨c, hc, hFail⟩, fun hEntails => hFail (hEntails c boundedRival hc)⟩

end WorldModelLanguage.GrokkingScaling

