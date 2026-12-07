import WorldModelLanguage.MetaPolarity

/-!
# High-Order Parity Order Reduction, Iterated Stein Slices, & CoT Oversight (`Row WM9`)

AI-written zero-axiom (`import WorldModelLanguage.MetaPolarity` -> `Init` only, `[]` axiom profile,
`0` `sorry`, zero warnings) module formalizing Pillar 3 (High-Order Parity Breakthrough) and
reusing `ParamIndep`, `Unrestricted`, `Closed`, and `Int`/`Nat` foundations from
`WorldModelLanguage.MetaPolarity` (complementary to `WorldModelLanguage.NonlinearDecomposition`):

1. **Exact Hypercube `{-1, +1}^d` Walsh-Parity Orthogonality (All Degrees `k`):**
   - Recursive hypercube sum `sumCube` and Walsh parity `walsh`.
   - Coordinate-flip invariance `sumCube_flip_eq`, general orthogonality `walsh_orthogonality`,
     and lower-degree blindness `parity_k_blind_to_lower_degree` (`popcount B < popcount A`).
2. **3rd-Order & General Degree-`k` Stein Slice Contraction (`EX7_H3`):**
   - 3rd-order Stein slice `stein3Slice` recovery (`stein3_slice_recovers_parity3`) and SNR/probe
     dilution wall (`stein3_slice_dilution_wall`).
   - General degree-`k` iterated Stein slice `steinIterSlice`: exact permanent recovery
     (`steink_iterated_slice_recovers_parity_perm`) and targeted-slice coordinate recovery
     (`steink_iterated_slice_recovers_parity`, eliminating one parity coordinate per slice),
     plus exponential `1 / d^(k-2)` energy dilution (`steink_exponential_dilution_wall`).
3. **CoT Intermediate-Symbol Order Reduction & Noise-Robust Mid-Layer Oversight:**
   - Sequential CoT tape `cotTape` computing `k`-parity via degree-2 transitions.
   - Step-wise degree-2 correlation `cot_step_stein2_maximal` (`2^d ≠ 0`, independent of `k`),
     concrete `d = 3` oversight separation `midlayer_stein2_catches_cot_parity3`, complexity
     separation `cot_linear_steps_vs_choose3` (`2 < C(d, 3)` for `d ≥ 5`), and noise-robust
     oversight margin `noisy_cot_preserves_stein2_margin` (`2^d - 2*e ≤ stein2Coord d z_hat a b`).
4. **Epistemic Boundaries (`独 ⊭` and `验 ⊭`):**
   - `parity_eval_indep` (`ParamIndep` w.r.t. normative orientation) and
     `finite_probe_prefix_undecided` (passing any finite prefix `0..N-1` of order-2 probes
     never certifies against degree-3 parity blindness at step `N`).

Scope note: formalizes discrete `{-1, +1}^d` hypercube combinatorics over `Int`/`Nat`/`Bool`;
continuous Gaussian laws, empirical neural SGD trajectories, and sample-complexity concentration
bounds lie outside this `Init`-only module.
-/

namespace WorldModelLanguage.ParityOrderReduction

open WorldModelLanguage.MetaPolarity

/-! ## Section 0: Complementary Zero-Axiom `Nat`, `Int`, `Fin`, & `List` Helpers -/

theorem ite_true_eq {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem ite_false_eq {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

theorem dite_true_eq {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem nat_blt_true_iff {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  ⟨fun h => nat_le_of_ble_eq_true (a + 1) b h, fun h => nat_ble_eq_true_of_le h⟩

theorem nat_blt_false_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hBlt : Nat.blt a b
  · rfl
  · exact absurd (nat_blt_true_iff.mp hBlt) (Nat.not_lt_of_ge h)

theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

theorem nat_pow_two_succ (d : Nat) : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
  change (2 ^ d) * 2 = 2 ^ d + 2 ^ d
  rw [Nat.mul_add (2 ^ d) 1 1, Nat.mul_one]

theorem nat_pow_two_pos : ∀ d : Nat, 0 < 2 ^ d
  | 0 => Nat.zero_lt_succ 0
  | d + 1 => by
    rw [nat_pow_two_succ]
    exact Nat.add_pos_left (nat_pow_two_pos d) (2 ^ d)

theorem int_add_left_neg (x : Int) : -x + x = 0 := by
  rw [int_add_comm, int_add_right_neg]

theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm x (-y), int_neg_mul y x, int_mul_comm y x]

theorem int_zero_mul (x : Int) : 0 * x = 0 := by
  cases x with
  | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

theorem int_mul_zero (x : Int) : x * 0 = 0 := by
  rw [int_mul_comm, int_zero_mul]

theorem int_one_mul (x : Int) : 1 * x = x := by
  cases x with
  | ofNat n => change Int.ofNat (1 * n) = Int.ofNat n; rw [Nat.one_mul]
  | negSucc n =>
    change -(Int.ofNat (1 * (n + 1))) = Int.negSucc n
    rw [Nat.one_mul]
    rfl

theorem int_mul_one (x : Int) : x * 1 = x := by
  rw [int_mul_comm, int_one_mul]

theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      cases z with
      | ofNat p => exact congrArg Int.ofNat (nat_mul_assoc m n p)
      | negSucc p =>
        have hz : Int.negSucc p = -(Int.ofNat (p + 1)) := rfl
        rw [hz, int_mul_neg, int_mul_neg, int_mul_neg]
        exact congrArg Neg.neg (congrArg Int.ofNat (nat_mul_assoc m n (p + 1)))
    | negSucc n =>
      have hy : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [hy, int_mul_neg, int_neg_mul, int_neg_mul, int_mul_neg]
      cases z with
      | ofNat p => exact congrArg Neg.neg (congrArg Int.ofNat (nat_mul_assoc m (n + 1) p))
      | negSucc p =>
        have hz : Int.negSucc p = -(Int.ofNat (p + 1)) := rfl
        rw [hz, int_mul_neg, int_mul_neg, int_mul_neg, Int.neg_neg, Int.neg_neg]
        exact congrArg Int.ofNat (nat_mul_assoc m (n + 1) (p + 1))
  | negSucc m =>
    have hx : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
    rw [hx, int_neg_mul, int_neg_mul, int_neg_mul]
    cases y with
    | ofNat n =>
      cases z with
      | ofNat p => exact congrArg Neg.neg (congrArg Int.ofNat (nat_mul_assoc (m + 1) n p))
      | negSucc p =>
        have hz : Int.negSucc p = -(Int.ofNat (p + 1)) := rfl
        rw [hz, int_mul_neg, int_mul_neg, int_mul_neg, Int.neg_neg, Int.neg_neg]
        exact congrArg Int.ofNat (nat_mul_assoc (m + 1) n (p + 1))
    | negSucc n =>
      have hy : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [hy, int_mul_neg (Int.ofNat (m + 1)), int_neg_mul, Int.neg_neg,
        int_neg_mul (Int.ofNat (n + 1)) z, int_mul_neg (Int.ofNat (m + 1)), Int.neg_neg]
      cases z with
      | ofNat p => exact congrArg Int.ofNat (nat_mul_assoc (m + 1) (n + 1) p)
      | negSucc p =>
        have hz : Int.negSucc p = -(Int.ofNat (p + 1)) := rfl
        rw [hz, int_mul_neg, int_mul_neg, int_mul_neg]
        exact congrArg Neg.neg (congrArg Int.ofNat (nat_mul_assoc (m + 1) (n + 1) (p + 1)))

theorem int_nonneg_add : ∀ {x y : Int}, x.NonNeg → y.NonNeg → (x + y).NonNeg
  | Int.ofNat m, Int.ofNat n, _, _ => Int.NonNeg.mk (m + n)

theorem int_le_refl (x : Int) : x ≤ x := by
  change (x + -x).NonNeg
  rw [int_add_right_neg]
  exact Int.NonNeg.mk 0

theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change (b - a).NonNeg at hab
  change (c - b).NonNeg at hbc
  change (c - a).NonNeg
  have hAdd : (b - a) + (c - b) = c - a := by
    change (b + -a) + (c + -b) = c + -a
    rw [int_add_comm b (-a), int_add_assoc (-a) b (c + -b), int_add_comm c (-b),
      ← int_add_assoc b (-b) c, int_add_right_neg, int_zero_add, int_add_comm (-a) c]
  rw [← hAdd]
  exact int_nonneg_add hab hbc

theorem int_le_total (a b : Int) : a ≤ b ∨ b ≤ a := by
  cases Nat.le_total (intNeg b + intPos a) (intPos b + intNeg a) with
  | inl h =>
    left
    change (b - a).NonNeg
    rw [int_sub_eq_subNatNat, subNatNat_of_ge h]
    exact Int.NonNeg.mk _
  | inr h =>
    right
    change (a - b).NonNeg
    rw [int_sub_eq_subNatNat, Nat.add_comm (intPos a) (intNeg b), Nat.add_comm (intNeg a) (intPos b),
      subNatNat_of_ge h]
    exact Int.NonNeg.mk _

theorem int_le_add_left (c : Int) {a b : Int} (h : a ≤ b) : c + a ≤ c + b := by
  change (b - a).NonNeg at h
  change ((c + b) - (c + a)).NonNeg
  have hEq : (c + b) - (c + a) = b - a := by
    change (c + b) + -(c + a) = b + -a
    rw [int_neg_add, int_add_comm (-c) (-a), ← int_add_assoc (c + b) (-a) (-c),
      int_add_assoc c b (-a), int_add_comm c (b + -a), int_add_assoc (b + -a) c (-c),
      int_add_right_neg, int_add_zero]
  rw [hEq]
  exact h

theorem int_le_add_right (c : Int) {a b : Int} (h : a ≤ b) : a + c ≤ b + c := by
  rw [int_add_comm a c, int_add_comm b c]
  exact int_le_add_left c h

theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  int_le_trans (int_le_add_right c h1) (int_le_add_left b h2)

theorem int_sub_le_sub_left (c : Int) {a b : Int} (h : a ≤ b) : c - b ≤ c - a := by
  change (b - a).NonNeg at h
  change ((c - a) - (c - b)).NonNeg
  have hEq : (c - a) - (c - b) = b - a := by
    change (c + -a) + -(c + -b) = b + -a
    rw [int_neg_add, Int.neg_neg, int_add_comm (-c) b, ← int_add_assoc (c + -a) b (-c),
      int_add_assoc c (-a) b, int_add_comm c (-a + b), int_add_assoc (-a + b) c (-c),
      int_add_right_neg, int_add_zero, int_add_comm (-a) b]
  rw [hEq]
  exact h

theorem int_nonneg_of_le_zero_neg {a : Int} (ha : 0 ≤ a) : (0 : Int) ≤ a := ha

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  change (a - 0).NonNeg at ha
  change (b - 0).NonNeg at hb
  have ha' : a.NonNeg := (int_add_zero a) ▸ ha
  have hb' : b.NonNeg := (int_add_zero b) ▸ hb
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Int.NonNeg.mk (m * n)
    | negSucc _ => cases hb'
  | negSucc _ => cases ha'

theorem int_mul_le_mul_of_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by
  have hb : 0 ≤ b := int_le_trans ha hab
  have hNeg0 : -(0 : Int) = 0 := rfl
  have hba : 0 ≤ b - a := by
    change (b - a + -0).NonNeg
    rw [hNeg0, int_add_zero]
    exact hab
  have hdc : 0 ≤ d - c := by
    change (d - c + -0).NonNeg
    rw [hNeg0, int_add_zero]
    exact hcd
  have h1 : 0 ≤ (b - a) * c := int_mul_nonneg hba hc
  have h2 : 0 ≤ b * (d - c) := int_mul_nonneg hb hdc
  have hSum : 0 ≤ (b - a) * c + b * (d - c) := int_add_le_add h1 h2
  have hEq : (b - a) * c + b * (d - c) = b * d - a * c := by
    change (b + -a) * c + b * (d + -c) = b * d + -(a * c)
    rw [int_add_mul, int_mul_add, int_neg_mul, int_mul_neg,
      int_add_assoc (b * c) (-(a * c)) (b * d + -(b * c)),
      int_add_comm (-(a * c)) (b * d + -(b * c)),
      int_add_assoc (b * d) (-(b * c)) (-(a * c)),
      ← int_add_assoc (b * c) (b * d) (-(b * c) + -(a * c)),
      int_add_comm (b * c) (b * d),
      int_add_assoc (b * d) (b * c) (-(b * c) + -(a * c)),
      ← int_add_assoc (b * c) (-(b * c)) (-(a * c)),
      int_add_right_neg, int_zero_add]
  have hSum' : 0 ≤ b * d - a * c := hEq ▸ hSum
  change (b * d - a * c + -0).NonNeg at hSum'
  rw [hNeg0, int_add_zero] at hSum'
  exact hSum'

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.NonNeg.mk (n * n)
  | negSucc n => exact Int.NonNeg.mk ((n + 1) * (n + 1))

theorem int_ne_zero_of_nat_pos {n : Nat} (h : 0 < n) : ((n : Int) ≠ 0) := by
  intro hEq
  cases n with
  | zero => exact Nat.not_lt_zero 0 h
  | succ _ => exact Nat.noConfusion (Int.ofNat.inj hEq)

def intEq : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false
  | Int.negSucc m, Int.negSucc n => Nat.beq m n

theorem intEq_true_iff (a b : Int) : intEq a b = true ↔ a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact ⟨fun h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h),
        fun h => (Int.ofNat.inj h) ▸ nat_beq_refl m⟩
    | negSucc _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h⟩
  | negSucc m =>
    cases b with
    | ofNat _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h⟩
    | negSucc n =>
      exact ⟨fun h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h),
        fun h => (Int.negSucc.inj h) ▸ nat_beq_refl m⟩

theorem finEqOfVal {d : Nat} {i j : Fin d} (h : i.val = j.val) : i = j := by
  cases i; cases j; cases h; rfl

def finDecEq {d : Nat} (a b : Fin d) : Decidable (a = b) :=
  match Nat.decEq a.val b.val with
  | isTrue h => isTrue (finEqOfVal h)
  | isFalse h => isFalse (fun hEq => h (congrArg Fin.val hEq))

def consFin {α : Type} {d : Nat} (a : α) (f : Fin d → α) : Fin (d + 1) → α
  | ⟨0, _⟩ => a
  | ⟨i + 1, h⟩ => f ⟨i, Nat.lt_of_succ_lt_succ h⟩

def tailFin {α : Type} {d : Nat} (f : Fin (d + 1) → α) : Fin d → α :=
  fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem tailFin_consFin {α : Type} {d : Nat} (a : α) (f : Fin d → α) (i : Fin d) :
    tailFin (consFin a f) i = f i := rfl

def bitSign (b : Bool) : Int :=
  if b then 1 else -1

theorem bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> rfl

def sumFin : (d : Nat) → (Fin d → Int) → Int
  | 0, _ => 0
  | d + 1, f => f ⟨0, Nat.zero_lt_succ d⟩ + sumFin d (tailFin f)

theorem sumFin_congr : (d : Nat) → (f g : Fin d → Int) → (∀ i, f i = g i) →
    sumFin d f = sumFin d g
  | 0, _, _, _ => rfl
  | d + 1, f, g, h => by
    change f ⟨0, Nat.zero_lt_succ d⟩ + sumFin d (tailFin f) =
      g ⟨0, Nat.zero_lt_succ d⟩ + sumFin d (tailFin g)
    rw [h ⟨0, Nat.zero_lt_succ d⟩]
    exact congrArg _ (sumFin_congr d (tailFin f) (tailFin g)
      (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem sumFin_zero : (d : Nat) → sumFin d (fun _ => 0) = 0
  | 0 => rfl
  | d + 1 => by
    change (0 : Int) + sumFin d (fun _ => 0) = 0
    rw [sumFin_zero d]; rfl

theorem sumFin_mul_left : (d : Nat) → (c : Int) → (f : Fin d → Int) →
    sumFin d (fun i => c * f i) = c * sumFin d f
  | 0, c, _ => (int_mul_zero c).symm
  | d + 1, c, f => by
    change c * f ⟨0, Nat.zero_lt_succ d⟩ + sumFin d (fun i => c * tailFin f i) =
      c * (f ⟨0, Nat.zero_lt_succ d⟩ + sumFin d (tailFin f))
    rw [sumFin_mul_left d c (tailFin f), int_mul_add]

theorem sumFin_nonneg : (d : Nat) → (f : Fin d → Int) → (∀ i, 0 ≤ f i) → 0 ≤ sumFin d f
  | 0, _, _ => int_le_refl 0
  | d + 1, f, h => by
    change 0 ≤ f ⟨0, Nat.zero_lt_succ d⟩ + sumFin d (tailFin f)
    have hRest := sumFin_nonneg d (tailFin f) (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hSum := int_add_le_add (h ⟨0, Nat.zero_lt_succ d⟩) hRest
    simpa only [int_add_zero] using hSum

theorem sumFin_delta : (d : Nat) → (c : Fin d) → (val : Int) →
    sumFin d (fun r => if r = c then val else 0) = val
  | 0, c, _ => False.elim (Nat.not_lt_zero c.val c.isLt)
  | d + 1, ⟨0, _⟩, val => by
    have hHead : (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
        then val else 0) = val := ite_true_eq rfl
    have hTail : sumFin d (tailFin (fun r : Fin (d + 1) =>
        if r = ⟨0, Nat.zero_lt_succ d⟩ then val else 0)) = 0 := by
      rw [sumFin_congr d _ (fun _ => 0)]
      · exact sumFin_zero d
      · intro i
        change (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
          then val else 0) = 0
        exact ite_false_eq (fun hEq => Nat.noConfusion (congrArg Fin.val hEq))
    change (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
        then val else 0) +
      sumFin d (tailFin (fun r : Fin (d + 1) =>
        if r = ⟨0, Nat.zero_lt_succ d⟩ then val else 0)) = val
    rw [hHead, hTail, int_add_zero]
  | d + 1, ⟨k + 1, hk⟩, val => by
    have hHead : (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨k + 1, hk⟩ then val else 0) = 0 :=
      ite_false_eq (fun hEq => Nat.noConfusion (congrArg Fin.val hEq))
    let c' : Fin d := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hTail : sumFin d (tailFin (fun r : Fin (d + 1) => if r = ⟨k + 1, hk⟩ then val else 0)) =
        sumFin d (fun r : Fin d => if r = c' then val else 0) := by
      apply sumFin_congr
      intro i
      change (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨k + 1, hk⟩
        then val else 0) = (if i = c' then val else 0)
      cases Nat.decEq i.val k with
      | isTrue hEq =>
        have hi : i = c' := finEqOfVal hEq
        have hSucc : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨k + 1, hk⟩ :=
          finEqOfVal (congrArg Nat.succ hEq)
        rw [ite_true_eq hSucc, ite_true_eq hi]
      | isFalse hNe =>
        have hi : i ≠ c' := fun h => hNe (congrArg Fin.val h)
        have hSucc : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) ≠ ⟨k + 1, hk⟩ :=
          fun h => hNe (Nat.succ.inj (congrArg Fin.val h))
        rw [ite_false_eq hSucc, ite_false_eq hi]
    change (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨k + 1, hk⟩ then val else 0) +
      sumFin d (tailFin (fun r : Fin (d + 1) => if r = ⟨k + 1, hk⟩ then val else 0)) = val
    rw [hHead, hTail, int_zero_add, sumFin_delta d c' val]

/-! ## Section 1: Exact Hypercube `{-1, +1}^d` Walsh-Parity Orthogonality -/

/-- Recursive hypercube summation over `{-1, +1}^d` represented as `Fin d → Bool`. -/
def sumCube : (d : Nat) → ((Fin d → Bool) → Int) → Int
  | 0, f => f (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | d + 1, f => sumCube d (fun x => f (consFin false x)) + sumCube d (fun x => f (consFin true x))

theorem sumCube_congr : (d : Nat) → (f g : (Fin d → Bool) → Int) → (∀ x, f x = g x) →
    sumCube d f = sumCube d g
  | 0, f, g, h => h _
  | d + 1, f, g, h => by
    change sumCube d (fun x => f (consFin false x)) + sumCube d (fun x => f (consFin true x)) =
      sumCube d (fun x => g (consFin false x)) + sumCube d (fun x => g (consFin true x))
    rw [sumCube_congr d _ _ (fun x => h (consFin false x)),
      sumCube_congr d _ _ (fun x => h (consFin true x))]

theorem sumCube_const : (d : Nat) → (c : Int) → sumCube d (fun _ => c) = ((2 ^ d : Nat) : Int) * c
  | 0, c => (int_one_mul c).symm
  | d + 1, c => by
    change sumCube d (fun _ => c) + sumCube d (fun _ => c) = ((2 ^ (d + 1) : Nat) : Int) * c
    rw [sumCube_const d c, nat_pow_two_succ]
    change ((2 ^ d : Nat) : Int) * c + ((2 ^ d : Nat) : Int) * c =
      (((2 ^ d : Nat) : Int) + ((2 ^ d : Nat) : Int)) * c
    rw [int_add_mul]

theorem sumCube_one (d : Nat) : sumCube d (fun _ => 1) = ((2 ^ d : Nat) : Int) := by
  rw [sumCube_const d 1, int_mul_one]

theorem sumCube_zero (d : Nat) : sumCube d (fun _ => 0) = 0 := by
  rw [sumCube_const d 0, int_mul_zero]

theorem sumCube_add : (d : Nat) → (f g : (Fin d → Bool) → Int) →
    sumCube d (fun x => f x + g x) = sumCube d f + sumCube d g
  | 0, _, _ => rfl
  | d + 1, f, g => by
    change sumCube d (fun x => f (consFin false x) + g (consFin false x)) +
      sumCube d (fun x => f (consFin true x) + g (consFin true x)) =
      (sumCube d (fun x => f (consFin false x)) + sumCube d (fun x => f (consFin true x))) +
      (sumCube d (fun x => g (consFin false x)) + sumCube d (fun x => g (consFin true x)))
    rw [sumCube_add d _ _, sumCube_add d _ _, int_add_assoc, int_add_assoc]
    apply congrArg (sumCube d (fun x => f (consFin false x)) + ·)
    rw [← int_add_assoc (sumCube d (fun x => f (consFin true x))),
      ← int_add_assoc (sumCube d (fun x => g (consFin false x))),
      int_add_comm (sumCube d (fun x => f (consFin true x)))
        (sumCube d (fun x => g (consFin false x)))]

theorem sumCube_sub : (d : Nat) → (f g : (Fin d → Bool) → Int) →
    sumCube d (fun x => f x - g x) = sumCube d f - sumCube d g
  | 0, _, _ => rfl
  | d + 1, f, g => by
    change sumCube d (fun x => f (consFin false x) - g (consFin false x)) +
      sumCube d (fun x => f (consFin true x) - g (consFin true x)) =
      (sumCube d (fun x => f (consFin false x)) + sumCube d (fun x => f (consFin true x))) -
      (sumCube d (fun x => g (consFin false x)) + sumCube d (fun x => g (consFin true x)))
    rw [sumCube_sub d _ _, sumCube_sub d _ _]
    change (sumCube d (fun x => f (consFin false x)) + -(sumCube d (fun x => g (consFin false x)))) +
        (sumCube d (fun x => f (consFin true x)) + -(sumCube d (fun x => g (consFin true x)))) =
      (sumCube d (fun x => f (consFin false x)) + sumCube d (fun x => f (consFin true x))) +
        -(sumCube d (fun x => g (consFin false x)) + sumCube d (fun x => g (consFin true x)))
    rw [int_neg_add, int_add_assoc, int_add_assoc]
    apply congrArg (sumCube d (fun x => f (consFin false x)) + ·)
    rw [← int_add_assoc (-(sumCube d (fun x => g (consFin false x)))),
      ← int_add_assoc (sumCube d (fun x => f (consFin true x))),
      int_add_comm (-(sumCube d (fun x => g (consFin false x))))
        (sumCube d (fun x => f (consFin true x)))]

theorem sumCube_mul_left : (d : Nat) → (c : Int) → (f : (Fin d → Bool) → Int) →
    sumCube d (fun x => c * f x) = c * sumCube d f
  | 0, _, _ => rfl
  | d + 1, c, f => by
    change sumCube d (fun x => c * f (consFin false x)) + sumCube d (fun x => c * f (consFin true x)) =
      c * (sumCube d (fun x => f (consFin false x)) + sumCube d (fun x => f (consFin true x)))
    rw [sumCube_mul_left d c _, sumCube_mul_left d c _, int_mul_add]

theorem sumCube_sumFin : (d m : Nat) → (F : Fin m → (Fin d → Bool) → Int) →
    sumCube d (fun x => sumFin m (fun r => F r x)) = sumFin m (fun r => sumCube d (F r))
  | d, 0, _ => by
    change sumCube d (fun _ => 0) = 0
    exact sumCube_zero d
  | d, m + 1, F =>
    let h1 := sumCube_add d (F ⟨0, Nat.zero_lt_succ m⟩)
      (fun x => sumFin m (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ x))
    let h2 := sumCube_sumFin d m (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
    Eq.trans h1 (congrArg (sumCube d (F ⟨0, Nat.zero_lt_succ m⟩) + ·) h2)

/-- Coordinate bit-flip at position `k : Fin d`. -/
def flipCoord {d : Nat} (k : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  fun i => if i = k then !x i else x i

/-- Pointwise extensionality predicate for hypercube functions (avoids `funext` axioms). -/
def ExtCubeFn {d : Nat} (f : (Fin d → Bool) → Int) : Prop :=
  ∀ x y : Fin d → Bool, (∀ i, x i = y i) → f x = f y

theorem extCubeFn_cons {d : Nat} (f : (Fin (d + 1) → Bool) → Int)
    (hExt : ExtCubeFn f) (b : Bool) : ExtCubeFn (fun x => f (consFin b x)) := by
  intro x y hEq
  apply hExt
  intro i
  cases i with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ m => exact hEq ⟨m, Nat.lt_of_succ_lt_succ hv⟩

/-- **Coordinate-Flip Invariance (`sumCube_flip_eq`):**
Summation over `{-1, +1}^d` is invariant under flipping any single coordinate `k : Fin d`. -/
theorem sumCube_flip_eq : (d : Nat) → (k : Fin d) → (f : (Fin d → Bool) → Int) →
    ExtCubeFn f → sumCube d (fun x => f (flipCoord k x)) = sumCube d f
  | 0, k, _, _ => False.elim (Nat.not_lt_zero k.val k.isLt)
  | d + 1, ⟨0, _⟩, f, hExt => by
    have hF : ∀ x, f (flipCoord ⟨0, Nat.zero_lt_succ d⟩ (consFin false x)) = f (consFin true x) := by
      intro x
      apply hExt
      intro i
      cases i with
      | mk v hv =>
        cases v with
        | zero =>
          change (if (⟨0, hv⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ then !false else false) = true
          rw [ite_true_eq rfl]; rfl
        | succ m =>
          have hNe : (⟨m + 1, hv⟩ : Fin (d + 1)) ≠ ⟨0, Nat.zero_lt_succ d⟩ :=
            fun h => Nat.noConfusion (congrArg Fin.val h)
          change (if (⟨m + 1, hv⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
            then !(consFin false x ⟨m + 1, hv⟩) else consFin false x ⟨m + 1, hv⟩) =
            consFin true x ⟨m + 1, hv⟩
          rw [ite_false_eq hNe]; rfl
    have hT : ∀ x, f (flipCoord ⟨0, Nat.zero_lt_succ d⟩ (consFin true x)) = f (consFin false x) := by
      intro x
      apply hExt
      intro i
      cases i with
      | mk v hv =>
        cases v with
        | zero =>
          change (if (⟨0, hv⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ then !true else true) = false
          rw [ite_true_eq rfl]; rfl
        | succ m =>
          have hNe : (⟨m + 1, hv⟩ : Fin (d + 1)) ≠ ⟨0, Nat.zero_lt_succ d⟩ :=
            fun h => Nat.noConfusion (congrArg Fin.val h)
          change (if (⟨m + 1, hv⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
            then !(consFin true x ⟨m + 1, hv⟩) else consFin true x ⟨m + 1, hv⟩) =
            consFin false x ⟨m + 1, hv⟩
          rw [ite_false_eq hNe]; rfl
    change sumCube d (fun x => f (flipCoord ⟨0, Nat.zero_lt_succ d⟩ (consFin false x))) +
      sumCube d (fun x => f (flipCoord ⟨0, Nat.zero_lt_succ d⟩ (consFin true x))) =
      sumCube d (fun x => f (consFin false x)) + sumCube d (fun x => f (consFin true x))
    rw [sumCube_congr d _ (fun x => f (consFin true x)) hF,
      sumCube_congr d _ (fun x => f (consFin false x)) hT, int_add_comm]
  | d + 1, ⟨m + 1, hm⟩, f, hExt => by
    let k' : Fin d := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have hStep : ∀ b : Bool, ∀ x : Fin d → Bool,
        f (flipCoord ⟨m + 1, hm⟩ (consFin b x)) = f (consFin b (flipCoord k' x)) := by
      intro b x
      apply hExt
      intro i
      cases i with
      | mk v hv =>
        cases v with
        | zero =>
          have hNe : (⟨0, hv⟩ : Fin (d + 1)) ≠ ⟨m + 1, hm⟩ :=
            fun h => Nat.noConfusion (congrArg Fin.val h)
          change (if (⟨0, hv⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩ then !b else b) = b
          rw [ite_false_eq hNe]
        | succ j =>
          let j' : Fin d := ⟨j, Nat.lt_of_succ_lt_succ hv⟩
          change (if (⟨j + 1, hv⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩ then !(x j') else x j') =
            (if j' = k' then !(x j') else x j')
          cases Nat.decEq j m with
          | isTrue hEq =>
            have hj : j' = k' := finEqOfVal hEq
            have hSucc : (⟨j + 1, hv⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩ :=
              finEqOfVal (congrArg Nat.succ hEq)
            rw [ite_true_eq hSucc, ite_true_eq hj]
          | isFalse hNe =>
            have hj : j' ≠ k' := fun h => hNe (congrArg Fin.val h)
            have hSucc : (⟨j + 1, hv⟩ : Fin (d + 1)) ≠ ⟨m + 1, hm⟩ :=
              fun h => hNe (Nat.succ.inj (congrArg Fin.val h))
            rw [ite_false_eq hSucc, ite_false_eq hj]
    change sumCube d (fun x => f (flipCoord ⟨m + 1, hm⟩ (consFin false x))) +
      sumCube d (fun x => f (flipCoord ⟨m + 1, hm⟩ (consFin true x))) =
      sumCube d (fun x => f (consFin false x)) + sumCube d (fun x => f (consFin true x))
    rw [sumCube_congr d _ (fun x => f (consFin false (flipCoord k' x))) (hStep false),
      sumCube_congr d _ (fun x => f (consFin true (flipCoord k' x))) (hStep true),
      sumCube_flip_eq d k' (fun x => f (consFin false x)) (extCubeFn_cons f hExt false),
      sumCube_flip_eq d k' (fun x => f (consFin true x)) (extCubeFn_cons f hExt true)]

/-- Recursive Walsh-parity character `χ_A(x) = ∏_{i : A_i = true} bitSign (x_i)` over `{-1, +1}^d`. -/
def walsh : {d : Nat} → (Fin d → Bool) → (Fin d → Bool) → Int
  | 0, _, _ => 1
  | d + 1, A, x =>
    (if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) *
      walsh (tailFin A) (tailFin x)

theorem walsh_ext : (d : Nat) → (A₁ A₂ x₁ x₂ : Fin d → Bool) →
    (∀ i, A₁ i = A₂ i) → (∀ i, x₁ i = x₂ i) → walsh A₁ x₁ = walsh A₂ x₂
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, A₁, A₂, x₁, x₂, hA, hx => by
    change (if A₁ ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x₁ ⟨0, Nat.zero_lt_succ d⟩) else 1) *
        walsh (tailFin A₁) (tailFin x₁) =
      (if A₂ ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x₂ ⟨0, Nat.zero_lt_succ d⟩) else 1) *
        walsh (tailFin A₂) (tailFin x₂)
    rw [hA ⟨0, Nat.zero_lt_succ d⟩, hx ⟨0, Nat.zero_lt_succ d⟩]
    exact congrArg _ (walsh_ext d (tailFin A₁) (tailFin A₂) (tailFin x₁) (tailFin x₂)
      (fun i => hA ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => hx ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem walsh_sq : (d : Nat) → (A x : Fin d → Bool) → walsh A x * walsh A x = 1
  | 0, _, _ => rfl
  | d + 1, A, x => by
    change ((if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) *
        walsh (tailFin A) (tailFin x)) *
      ((if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) *
        walsh (tailFin A) (tailFin x)) = 1
    have hHead : (if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) *
        (if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) = 1 := by
      cases A ⟨0, Nat.zero_lt_succ d⟩
      · rfl
      · exact bitSign_sq (x ⟨0, Nat.zero_lt_succ d⟩)
    rw [int_mul_assoc, ← int_mul_assoc (walsh (tailFin A) (tailFin x)),
      int_mul_comm (walsh (tailFin A) (tailFin x))
        (if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1),
      int_mul_assoc, walsh_sq d (tailFin A) (tailFin x), int_mul_one, hHead]

def boolEq : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem boolEq_true_iff (a b : Bool) : boolEq a b = true ↔ a = b := by
  cases a <;> cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Computable mask equality on `Fin d → Bool` (zero `Classical` axioms). -/
def maskEq : (d : Nat) → (Fin d → Bool) → (Fin d → Bool) → Bool
  | 0, _, _ => true
  | d + 1, A, B =>
    Bool.and (boolEq (A ⟨0, Nat.zero_lt_succ d⟩) (B ⟨0, Nat.zero_lt_succ d⟩))
      (maskEq d (tailFin A) (tailFin B))

theorem finBool_eq_or_exists_ne : (d : Nat) → (A B : Fin d → Bool) →
    (∀ i, A i = B i) ∨ (∃ i, A i ≠ B i)
  | 0, _, _ => Or.inl (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | d + 1, A, B => by
    cases h0 : boolEq (A ⟨0, Nat.zero_lt_succ d⟩) (B ⟨0, Nat.zero_lt_succ d⟩) with
    | false =>
      right
      refine ⟨⟨0, Nat.zero_lt_succ d⟩, fun hEq => ?_⟩
      have hT : boolEq (A ⟨0, Nat.zero_lt_succ d⟩) (B ⟨0, Nat.zero_lt_succ d⟩) = true :=
        (boolEq_true_iff _ _).mpr hEq
      exact Bool.noConfusion (h0.symm.trans hT)
    | true =>
      have hHead : A ⟨0, Nat.zero_lt_succ d⟩ = B ⟨0, Nat.zero_lt_succ d⟩ :=
        (boolEq_true_iff _ _).mp h0
      cases finBool_eq_or_exists_ne d (tailFin A) (tailFin B) with
      | inl hTail =>
        left
        intro i
        cases i with
        | mk v hv =>
          cases v with
          | zero => exact hHead
          | succ m => exact hTail ⟨m, Nat.lt_of_succ_lt_succ hv⟩
      | inr hEx =>
        obtain ⟨k, hk⟩ := hEx
        exact Or.inr ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk⟩

theorem maskEq_true_iff : (d : Nat) → (A B : Fin d → Bool) →
    maskEq d A B = true ↔ ∀ i, A i = B i
  | 0, _, _ => ⟨fun _ i => False.elim (Nat.not_lt_zero i.val i.isLt), fun _ => rfl⟩
  | d + 1, A, B => by
    constructor
    · intro h
      unfold maskEq at h
      cases h0 : boolEq (A ⟨0, Nat.zero_lt_succ d⟩) (B ⟨0, Nat.zero_lt_succ d⟩) with
      | false =>
        rw [h0] at h
        exact Bool.noConfusion h
      | true =>
        rw [h0, Bool.true_and] at h
        have hHead := (boolEq_true_iff _ _).mp h0
        have hTail := (maskEq_true_iff d (tailFin A) (tailFin B)).mp h
        intro i
        cases i with
        | mk v hv =>
          cases v with
          | zero => exact hHead
          | succ m => exact hTail ⟨m, Nat.lt_of_succ_lt_succ hv⟩
    · intro hAll
      have h0 : boolEq (A ⟨0, Nat.zero_lt_succ d⟩) (B ⟨0, Nat.zero_lt_succ d⟩) = true :=
        (boolEq_true_iff _ _).mpr (hAll ⟨0, Nat.zero_lt_succ d⟩)
      have hT : maskEq d (tailFin A) (tailFin B) = true :=
        (maskEq_true_iff d (tailFin A) (tailFin B)).mpr
          (fun i => hAll ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      unfold maskEq
      rw [h0, hT]; rfl

theorem walsh_orthogonality_eq : (d : Nat) → (A B : Fin d → Bool) → (∀ i, A i = B i) →
    sumCube d (fun x => walsh A x * walsh B x) = ((2 ^ d : Nat) : Int)
  | d, A, B, hEq => by
    have hCon : ∀ x : Fin d → Bool, walsh A x * walsh B x = 1 := fun x => by
      rw [walsh_ext d A B x x hEq (fun _ => rfl), walsh_sq d B x]
    rw [sumCube_congr d _ (fun _ => 1) hCon, sumCube_one d]

theorem walsh_orthogonality_ne : (d : Nat) → (A B : Fin d → Bool) → (∃ i, A i ≠ B i) →
    sumCube d (fun x => walsh A x * walsh B x) = 0
  | 0, _, _, ⟨i, _⟩ => False.elim (Nat.not_lt_zero i.val i.isLt)
  | d + 1, A, B, ⟨i, hi⟩ => by
    have hProd : ∀ b : Bool, ∀ x : Fin d → Bool,
        walsh A (consFin b x) * walsh B (consFin b x) =
          ((if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign b else 1) *
           (if B ⟨0, Nat.zero_lt_succ d⟩ then bitSign b else 1)) *
          (walsh (tailFin A) x * walsh (tailFin B) x) := by
      intro b x
      have hwA : walsh A (consFin b x) =
          (if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign b else 1) * walsh (tailFin A) x := by
        change (if A ⟨0, Nat.zero_lt_succ d⟩ then bitSign b else 1) *
            walsh (tailFin A) (tailFin (consFin b x)) = _
        rw [walsh_ext d (tailFin A) (tailFin A) (tailFin (consFin b x)) x
          (fun _ => rfl) (tailFin_consFin b x)]
      have hwB : walsh B (consFin b x) =
          (if B ⟨0, Nat.zero_lt_succ d⟩ then bitSign b else 1) * walsh (tailFin B) x := by
        change (if B ⟨0, Nat.zero_lt_succ d⟩ then bitSign b else 1) *
            walsh (tailFin B) (tailFin (consFin b x)) = _
        rw [walsh_ext d (tailFin B) (tailFin B) (tailFin (consFin b x)) x
          (fun _ => rfl) (tailFin_consFin b x)]
      rw [hwA, hwB, int_mul_assoc, ← int_mul_assoc (walsh (tailFin A) x),
        int_mul_comm (walsh (tailFin A) x)
          (if B ⟨0, Nat.zero_lt_succ d⟩ then bitSign b else 1),
        int_mul_assoc, ← int_mul_assoc]
    change sumCube d (fun x => walsh A (consFin false x) * walsh B (consFin false x)) +
      sumCube d (fun x => walsh A (consFin true x) * walsh B (consFin true x)) = 0
    rw [sumCube_congr d _ _ (hProd false), sumCube_congr d _ _ (hProd true),
      sumCube_mul_left d _ _, sumCube_mul_left d _ _]
    cases ha0 : A ⟨0, Nat.zero_lt_succ d⟩ <;> cases hb0 : B ⟨0, Nat.zero_lt_succ d⟩
    · have hi0 : i.val ≠ 0 := fun hz => by
        have hZero : i = ⟨0, Nat.zero_lt_succ d⟩ := finEqOfVal hz
        exact hi (hZero ▸ ha0.trans hb0.symm)
      cases i with
      | mk v hv =>
        cases v with
        | zero => exact absurd rfl hi0
        | succ m =>
          have hSub := walsh_orthogonality_ne d (tailFin A) (tailFin B)
            ⟨⟨m, Nat.lt_of_succ_lt_succ hv⟩, hi⟩
          rw [hSub, int_mul_zero, int_mul_zero, int_add_zero]
    · have hNeg : ((if (false : Bool) = true then bitSign false else 1) *
          (if (true : Bool) = true then bitSign false else 1)) = -1 := rfl
      have hPos : ((if (false : Bool) = true then bitSign true else 1) *
          (if (true : Bool) = true then bitSign true else 1)) = 1 := rfl
      rw [hNeg, hPos, int_neg_mul, int_one_mul, int_add_left_neg]
    · have hNeg : ((if (true : Bool) = true then bitSign false else 1) *
          (if (false : Bool) = true then bitSign false else 1)) = -1 := rfl
      have hPos : ((if (true : Bool) = true then bitSign true else 1) *
          (if (false : Bool) = true then bitSign true else 1)) = 1 := rfl
      rw [hNeg, hPos, int_neg_mul, int_one_mul, int_add_left_neg]
    · have hi0 : i.val ≠ 0 := fun hz => by
        have hZero : i = ⟨0, Nat.zero_lt_succ d⟩ := finEqOfVal hz
        exact hi (hZero ▸ ha0.trans hb0.symm)
      cases i with
      | mk v hv =>
        cases v with
        | zero => exact absurd rfl hi0
        | succ m =>
          have hSub := walsh_orthogonality_ne d (tailFin A) (tailFin B)
            ⟨⟨m, Nat.lt_of_succ_lt_succ hv⟩, hi⟩
          rw [hSub, int_mul_zero, int_mul_zero, int_add_zero]

/-- **General Walsh Orthogonality (`walsh_orthogonality`):**
For arbitrary masks `A B : Fin d → Bool`, `∑_{x ∈ {±1}^d} χ_A(x) χ_B(x) = 2^d` when `A = B`
(pointwise) and `0` when `A ≠ B`. -/
theorem walsh_orthogonality (d : Nat) (A B : Fin d → Bool) :
    sumCube d (fun x => walsh A x * walsh B x) =
      if maskEq d A B then ((2 ^ d : Nat) : Int) else 0 := by
  cases hM : maskEq d A B with
  | true =>
    rw [ite_true_eq rfl]
    exact walsh_orthogonality_eq d A B ((maskEq_true_iff d A B).mp hM)
  | false =>
    rw [ite_false_eq (fun h => Bool.noConfusion h)]
    cases finBool_eq_or_exists_ne d A B with
    | inl hAll =>
      have hT : maskEq d A B = true := (maskEq_true_iff d A B).mpr hAll
      exact Bool.noConfusion (hM.symm.trans hT)
    | inr hEx =>
      exact walsh_orthogonality_ne d A B hEx

theorem walsh_orthogonality_of_eq (d : Nat) (A B : Fin d → Bool) (h : A = B) :
    sumCube d (fun x => walsh A x * walsh B x) = ((2 ^ d : Nat) : Int) :=
  walsh_orthogonality_eq d A B (fun i => congrArg (fun f => f i) h)

/-- Popcount (degree / Hamming weight) of a Walsh parity mask `A : Fin d → Bool`. -/
def popcount : (d : Nat) → (Fin d → Bool) → Nat
  | 0, _ => 0
  | d + 1, A => (if A ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) + popcount d (tailFin A)

theorem popcount_congr : (d : Nat) → (A B : Fin d → Bool) → (∀ i, A i = B i) →
    popcount d A = popcount d B
  | 0, _, _, _ => rfl
  | d + 1, A, B, h => by
    change (if A ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) + popcount d (tailFin A) =
      (if B ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) + popcount d (tailFin B)
    rw [h ⟨0, Nat.zero_lt_succ d⟩,
      popcount_congr d (tailFin A) (tailFin B) (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

/-- **Lower-Degree Blindness Corollary (`parity_k_blind_to_lower_degree`):**
Whenever `popcount d B < popcount d A`, `A ≠ B` and every degree-`popcount B` correlation on
degree-`popcount A` parity vanishes identically (`= 0`). -/
theorem parity_k_blind_to_lower_degree (d : Nat) (A B : Fin d → Bool)
    (hLt : popcount d B < popcount d A) :
    A ≠ B ∧ sumCube d (fun x => walsh A x * walsh B x) = 0 := by
  cases finBool_eq_or_exists_ne d A B with
  | inl hAll =>
    have hPop : popcount d A = popcount d B := popcount_congr d A B hAll
    exact absurd (hPop ▸ hLt) (Nat.lt_irrefl (popcount d B))
  | inr hEx =>
    obtain ⟨i, hi⟩ := hEx
    exact ⟨fun hEq => hi (congrArg (fun f => f i) hEq), walsh_orthogonality_ne d A B ⟨i, hi⟩⟩

/-- Concrete non-vacuous `d = 4` witness: 4-parity (`popcount = 4`) is orthogonal (`= 0`) to
3-parity (`popcount = 3`) while self-correlating at `2^4 = 16`. -/
theorem walsh_orthogonality_witness_d4 :
    let A4 : Fin 4 → Bool := fun _ => true
    let B3 : Fin 4 → Bool := fun i => Nat.blt i.val 3
    popcount 4 B3 < popcount 4 A4 ∧
    sumCube 4 (fun x => walsh A4 x * walsh B3 x) = 0 ∧
    sumCube 4 (fun x => walsh A4 x * walsh A4 x) = 16 := by
  intro A4 B3
  have hPop : popcount 4 B3 < popcount 4 A4 := Nat.lt_succ_self 3
  have hBlind := (parity_k_blind_to_lower_degree 4 A4 B3 hPop).2
  have hSelf := walsh_orthogonality_of_eq 4 A4 A4 rfl
  exact ⟨hPop, hBlind, hSelf⟩

/-! ## Section 2: 3rd-Order & General Degree-`k` Stein Slice Contraction -/

/-- Linear projection `⟨v, x⟩ = ∑_r v_r * bitSign (x_r)` over `{-1, +1}^d`. -/
def innerSign {d : Nat} (v : Fin d → Int) (x : Fin d → Bool) : Int :=
  sumFin d (fun r => v r * bitSign (x r))

/-- Discrete 3rd-order Stein slice operator along direction `v : Fin d → Int`. -/
def stein3Slice (d : Nat) (h : (Fin d → Bool) → Int) (v : Fin d → Int) (i j : Fin d) : Int :=
  if i = j then 0 else sumCube d (fun x => h x * innerSign v x * (bitSign (x i) * bitSign (x j)))

/-- Pure 3-way parity observable `h(x) = bitSign (x_a) * bitSign (x_b) * bitSign (x_c)`. -/
def parity3 {d : Nat} (a b c : Fin d) (x : Fin d → Bool) : Int :=
  bitSign (x a) * bitSign (x b) * bitSign (x c)

def zeroMask {d : Nat} : Fin d → Bool := fun _ => false

def setTrue {d : Nat} (k : Fin d) (M : Fin d → Bool) : Fin d → Bool :=
  fun i => if i = k then true else M i

def setFalse {d : Nat} (k : Fin d) (M : Fin d → Bool) : Fin d → Bool :=
  fun i => if i = k then false else M i

def mask1 {d : Nat} (a : Fin d) : Fin d → Bool :=
  setTrue a zeroMask

def mask2 {d : Nat} (a b : Fin d) : Fin d → Bool :=
  setTrue a (mask1 b)

def mask3 {d : Nat} (a b c : Fin d) : Fin d → Bool :=
  setTrue a (mask2 b c)

theorem walsh_zeroMask : (d : Nat) → (x : Fin d → Bool) → walsh (zeroMask (d := d)) x = 1
  | 0, _ => rfl
  | d + 1, x => by
    change 1 * walsh (tailFin (zeroMask (d := d + 1))) (tailFin x) = 1
    rw [int_one_mul]
    exact walsh_zeroMask d (tailFin x)

theorem walsh_setTrue : (d : Nat) → (k : Fin d) → (M : Fin d → Bool) → M k = false →
    (x : Fin d → Bool) → walsh (setTrue k M) x = bitSign (x k) * walsh M x
  | 0, k, _, _, _ => False.elim (Nat.not_lt_zero k.val k.isLt)
  | d + 1, ⟨0, _⟩, M, hFalse, x => by
    have hSet0 : setTrue ⟨0, Nat.zero_lt_succ d⟩ M ⟨0, Nat.zero_lt_succ d⟩ = true := by
      change (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
        then true else M ⟨0, Nat.zero_lt_succ d⟩) = true
      rw [ite_true_eq rfl]
    have hTailEq : ∀ i : Fin d,
        tailFin (setTrue ⟨0, Nat.zero_lt_succ d⟩ M) i = tailFin M i := by
      intro i
      have hNe : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) ≠ ⟨0, Nat.zero_lt_succ d⟩ :=
        fun h => Nat.noConfusion (congrArg Fin.val h)
      change (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
        then true else M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      rw [ite_false_eq hNe]
    change (if setTrue ⟨0, Nat.zero_lt_succ d⟩ M ⟨0, Nat.zero_lt_succ d⟩
        then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) *
        walsh (tailFin (setTrue ⟨0, Nat.zero_lt_succ d⟩ M)) (tailFin x) =
      bitSign (x ⟨0, Nat.zero_lt_succ d⟩) *
        ((if M ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) *
          walsh (tailFin M) (tailFin x))
    rw [hSet0, hFalse]
    have hIfT : (if (true : Bool) = true then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) =
        bitSign (x ⟨0, Nat.zero_lt_succ d⟩) := rfl
    have hIfF : (if (false : Bool) = true then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) = 1 := rfl
    rw [hIfT, hIfF, int_one_mul]
    exact congrArg (bitSign (x ⟨0, Nat.zero_lt_succ d⟩) * ·)
      (walsh_ext d _ (tailFin M) (tailFin x) (tailFin x) hTailEq (fun _ => rfl))
  | d + 1, ⟨m + 1, hm⟩, M, hFalse, x => by
    let k' : Fin d := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have hNe0 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) ≠ ⟨m + 1, hm⟩ :=
      fun h => Nat.noConfusion (congrArg Fin.val h)
    have hSet0 : setTrue ⟨m + 1, hm⟩ M ⟨0, Nat.zero_lt_succ d⟩ = M ⟨0, Nat.zero_lt_succ d⟩ := by
      change (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩
        then true else M ⟨0, Nat.zero_lt_succ d⟩) = M ⟨0, Nat.zero_lt_succ d⟩
      rw [ite_false_eq hNe0]
    have hTailEq : ∀ i : Fin d,
        tailFin (setTrue ⟨m + 1, hm⟩ M) i = setTrue k' (tailFin M) i := by
      intro i
      change (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩
        then true else tailFin M i) = (if i = k' then true else tailFin M i)
      cases Nat.decEq i.val m with
      | isTrue hEq =>
        have hi : i = k' := finEqOfVal hEq
        have hSucc : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩ :=
          finEqOfVal (congrArg Nat.succ hEq)
        rw [ite_true_eq hSucc, ite_true_eq hi]
      | isFalse hNe =>
        have hi : i ≠ k' := fun h => hNe (congrArg Fin.val h)
        have hSucc : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) ≠ ⟨m + 1, hm⟩ :=
          fun h => hNe (Nat.succ.inj (congrArg Fin.val h))
        rw [ite_false_eq hSucc, ite_false_eq hi]
    have hTailFalse : tailFin M k' = false := hFalse
    have hIH := walsh_setTrue d k' (tailFin M) hTailFalse (tailFin x)
    have hTailW : walsh (tailFin (setTrue ⟨m + 1, hm⟩ M)) (tailFin x) =
        bitSign (x ⟨m + 1, hm⟩) * walsh (tailFin M) (tailFin x) :=
      (walsh_ext d _ _ (tailFin x) (tailFin x) hTailEq (fun _ => rfl)).trans hIH
    change (if setTrue ⟨m + 1, hm⟩ M ⟨0, Nat.zero_lt_succ d⟩
        then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) *
        walsh (tailFin (setTrue ⟨m + 1, hm⟩ M)) (tailFin x) =
      bitSign (x ⟨m + 1, hm⟩) *
        ((if M ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1) *
          walsh (tailFin M) (tailFin x))
    rw [hSet0, hTailW, ← int_mul_assoc,
      int_mul_comm (if M ⟨0, Nat.zero_lt_succ d⟩ then bitSign (x ⟨0, Nat.zero_lt_succ d⟩) else 1)
        (bitSign (x ⟨m + 1, hm⟩)),
      int_mul_assoc]

theorem setFalse_apply_eq {d : Nat} (k : Fin d) (M : Fin d → Bool) : setFalse k M k = false := by
  change (if k = k then false else M k) = false
  exact ite_true_eq rfl

theorem setFalse_apply_ne {d : Nat} {k i : Fin d} (M : Fin d → Bool) (h : i ≠ k) :
    setFalse k M i = M i := by
  change (if i = k then false else M i) = M i
  exact ite_false_eq h

theorem setTrue_setFalse_eq {d : Nat} (k : Fin d) (M : Fin d → Bool) (hTrue : M k = true) :
    ∀ i : Fin d, setTrue k (setFalse k M) i = M i := by
  intro i
  cases finDecEq i k with
  | isTrue hi =>
    rw [hi]
    change (if k = k then true else setFalse k M k) = M k
    rw [ite_true_eq rfl, hTrue]
  | isFalse hi =>
    change (if i = k then true else (if i = k then false else M i)) = M i
    rw [ite_false_eq hi, ite_false_eq hi]

theorem popcount_zeroMask : (d : Nat) → popcount d (zeroMask (d := d)) = 0
  | 0 => rfl
  | d + 1 => by
    change 0 + popcount d (tailFin (zeroMask (d := d + 1))) = 0
    rw [Nat.zero_add]
    exact popcount_zeroMask d

theorem popcount_setTrue : (d : Nat) → (k : Fin d) → (M : Fin d → Bool) → M k = false →
    popcount d (setTrue k M) = popcount d M + 1
  | 0, k, _, _ => False.elim (Nat.not_lt_zero k.val k.isLt)
  | d + 1, ⟨0, _⟩, M, hFalse => by
    have hSet0 : setTrue ⟨0, Nat.zero_lt_succ d⟩ M ⟨0, Nat.zero_lt_succ d⟩ = true := by
      change (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
        then true else M ⟨0, Nat.zero_lt_succ d⟩) = true
      rw [ite_true_eq rfl]
    have hTailEq : ∀ i : Fin d,
        tailFin (setTrue ⟨0, Nat.zero_lt_succ d⟩ M) i = tailFin M i := by
      intro i
      have hNe : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) ≠ ⟨0, Nat.zero_lt_succ d⟩ :=
        fun h => Nat.noConfusion (congrArg Fin.val h)
      change (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩
        then true else M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      rw [ite_false_eq hNe]
    change (if setTrue ⟨0, Nat.zero_lt_succ d⟩ M ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) +
        popcount d (tailFin (setTrue ⟨0, Nat.zero_lt_succ d⟩ M)) =
      ((if M ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) + popcount d (tailFin M)) + 1
    rw [hSet0, hFalse, popcount_congr d _ (tailFin M) hTailEq]
    have h1 : (if (true : Bool) = true then 1 else 0) = 1 := rfl
    have h0 : (if (false : Bool) = true then 1 else 0) = 0 := rfl
    rw [h1, h0, Nat.zero_add, Nat.add_comm 1 _]
  | d + 1, ⟨m + 1, hm⟩, M, hFalse => by
    let k' : Fin d := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have hNe0 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) ≠ ⟨m + 1, hm⟩ :=
      fun h => Nat.noConfusion (congrArg Fin.val h)
    have hSet0 : setTrue ⟨m + 1, hm⟩ M ⟨0, Nat.zero_lt_succ d⟩ = M ⟨0, Nat.zero_lt_succ d⟩ := by
      change (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩
        then true else M ⟨0, Nat.zero_lt_succ d⟩) = M ⟨0, Nat.zero_lt_succ d⟩
      rw [ite_false_eq hNe0]
    have hTailEq : ∀ i : Fin d,
        tailFin (setTrue ⟨m + 1, hm⟩ M) i = setTrue k' (tailFin M) i := by
      intro i
      change (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩
        then true else tailFin M i) = (if i = k' then true else tailFin M i)
      cases Nat.decEq i.val m with
      | isTrue hEq =>
        have hi : i = k' := finEqOfVal hEq
        have hSucc : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) = ⟨m + 1, hm⟩ :=
          finEqOfVal (congrArg Nat.succ hEq)
        rw [ite_true_eq hSucc, ite_true_eq hi]
      | isFalse hNe =>
        have hi : i ≠ k' := fun h => hNe (congrArg Fin.val h)
        have hSucc : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (d + 1)) ≠ ⟨m + 1, hm⟩ :=
          fun h => hNe (Nat.succ.inj (congrArg Fin.val h))
        rw [ite_false_eq hSucc, ite_false_eq hi]
    have hTailFalse : tailFin M k' = false := hFalse
    change (if setTrue ⟨m + 1, hm⟩ M ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) +
        popcount d (tailFin (setTrue ⟨m + 1, hm⟩ M)) =
      ((if M ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) + popcount d (tailFin M)) + 1
    rw [hSet0, popcount_congr d _ _ hTailEq, popcount_setTrue d k' (tailFin M) hTailFalse,
      Nat.add_assoc]

theorem popcount_setFalse {d : Nat} (k : Fin d) (M : Fin d → Bool) (hTrue : M k = true) :
    popcount d (setFalse k M) + 1 = popcount d M := by
  have h1 := popcount_setTrue d k (setFalse k M) (setFalse_apply_eq k M)
  rw [← h1]
  exact popcount_congr d (setTrue k (setFalse k M)) M (setTrue_setFalse_eq k M hTrue)

theorem walsh_mul_bitSign_true {d : Nat} (k : Fin d) (M : Fin d → Bool) (hTrue : M k = true)
    (x : Fin d → Bool) : walsh M x * bitSign (x k) = walsh (setFalse k M) x := by
  have hM : walsh M x = bitSign (x k) * walsh (setFalse k M) x := by
    rw [walsh_ext d M (setTrue k (setFalse k M)) x x (fun i => (setTrue_setFalse_eq k M hTrue i).symm) (fun _ => rfl)]
    exact walsh_setTrue d k (setFalse k M) (setFalse_apply_eq k M) x
  rw [hM, int_mul_comm (bitSign (x k)) (walsh (setFalse k M) x), int_mul_assoc,
    bitSign_sq (x k), int_mul_one]

theorem setTrue_apply_eq {d : Nat} (k : Fin d) (M : Fin d → Bool) : setTrue k M k = true := by
  change (if k = k then true else M k) = true
  exact ite_true_eq rfl

theorem setTrue_apply_ne {d : Nat} {k i : Fin d} (M : Fin d → Bool) (h : i ≠ k) :
    setTrue k M i = M i := by
  change (if i = k then true else M i) = M i
  exact ite_false_eq h

theorem walsh_mask1 (d : Nat) (a : Fin d) (x : Fin d → Bool) :
    walsh (mask1 a) x = bitSign (x a) := by
  unfold mask1
  rw [walsh_setTrue d a zeroMask rfl x, walsh_zeroMask d x, int_mul_one]

theorem popcount_mask1 (d : Nat) (a : Fin d) : popcount d (mask1 a) = 1 := by
  unfold mask1
  rw [popcount_setTrue d a zeroMask rfl, popcount_zeroMask d]

theorem mask1_false_of_ne {d : Nat} {a b : Fin d} (h : a ≠ b) : mask1 b a = false := by
  unfold mask1
  rw [setTrue_apply_ne zeroMask h]
  rfl

theorem walsh_mask2 (d : Nat) (a b : Fin d) (hab : a ≠ b) (x : Fin d → Bool) :
    walsh (mask2 a b) x = bitSign (x a) * bitSign (x b) := by
  unfold mask2
  rw [walsh_setTrue d a (mask1 b) (mask1_false_of_ne hab) x, walsh_mask1 d b x]

theorem popcount_mask2 (d : Nat) (a b : Fin d) (hab : a ≠ b) : popcount d (mask2 a b) = 2 := by
  unfold mask2
  rw [popcount_setTrue d a (mask1 b) (mask1_false_of_ne hab), popcount_mask1 d b]

theorem mask2_false_of_ne {d : Nat} {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) :
    mask2 b c a = false := by
  unfold mask2
  rw [setTrue_apply_ne (mask1 c) hab]
  exact mask1_false_of_ne hac

theorem walsh_mask3 (d : Nat) (a b c : Fin d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin d → Bool) : walsh (mask3 a b c) x = parity3 a b c x := by
  unfold mask3 mask2
  rw [walsh_setTrue d a (setTrue b (mask1 c)) (mask2_false_of_ne hab hac) x,
    walsh_setTrue d b (mask1 c) (mask1_false_of_ne hbc) x, walsh_mask1 d c x,
    ← int_mul_assoc]
  rfl

theorem popcount_mask3 (d : Nat) (a b c : Fin d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    popcount d (mask3 a b c) = 3 := by
  unfold mask3 mask2
  rw [popcount_setTrue d a (setTrue b (mask1 c)) (mask2_false_of_ne hab hac),
    popcount_setTrue d b (mask1 c) (mask1_false_of_ne hbc), popcount_mask1 d c]

theorem mask3_mem_a {d : Nat} (a b c : Fin d) : mask3 a b c a = true :=
  setTrue_apply_eq a (mask2 b c)

theorem mask3_mem_b {d : Nat} (a b c : Fin d) : mask3 a b c b = true := by
  unfold mask3 mask2
  cases finDecEq b a with
  | isTrue hEq => rw [hEq]; exact setTrue_apply_eq a _
  | isFalse hNe => rw [setTrue_apply_ne _ hNe]; exact setTrue_apply_eq b (mask1 c)

theorem mask3_mem_c {d : Nat} (a b c : Fin d) : mask3 a b c c = true := by
  unfold mask3 mask2 mask1
  cases finDecEq c a with
  | isTrue hEq => rw [hEq]; exact setTrue_apply_eq a _
  | isFalse hNeA =>
    rw [setTrue_apply_ne _ hNeA]
    cases finDecEq c b with
    | isTrue hEqB => rw [hEqB]; exact setTrue_apply_eq b _
    | isFalse hNeB => rw [setTrue_apply_ne _ hNeB]; exact setTrue_apply_eq c zeroMask

theorem mask3_not_mem {d : Nat} {a b c u : Fin d}
    (ha : u ≠ a) (hb : u ≠ b) (hc : u ≠ c) : mask3 a b c u = false := by
  unfold mask3 mask2 mask1
  rw [setTrue_apply_ne _ ha, setTrue_apply_ne _ hb, setTrue_apply_ne _ hc]
  rfl

theorem sumCube_parity3_triple_same (d : Nat) (a b c : Fin d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sumCube d (fun x => parity3 a b c x * (bitSign (x c) * (bitSign (x a) * bitSign (x b)))) =
      ((2 ^ d : Nat) : Int) := by
  have hCon : ∀ x : Fin d → Bool,
      parity3 a b c x * (bitSign (x c) * (bitSign (x a) * bitSign (x b))) =
        walsh (mask3 a b c) x * walsh (mask3 a b c) x := by
    intro x
    rw [walsh_mask3 d a b c hab hac hbc x]
    unfold parity3
    rw [int_mul_comm (bitSign (x c)) (bitSign (x a) * bitSign (x b))]
  rw [sumCube_congr d _ _ hCon]
  exact walsh_orthogonality_of_eq d (mask3 a b c) (mask3 a b c) rfl

theorem sumCube_parity3_triple_zero (d : Nat) (a b c r i j : Fin d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hij : i ≠ j)
    (hMiss : (r ≠ i ∧ r ≠ j) →
      (r ≠ a ∧ r ≠ b ∧ r ≠ c) ∨ (i ≠ a ∧ i ≠ b ∧ i ≠ c) ∨ (j ≠ a ∧ j ≠ b ∧ j ≠ c)) :
    sumCube d (fun x => parity3 a b c x * (bitSign (x r) * (bitSign (x i) * bitSign (x j)))) = 0 := by
  cases finDecEq r i with
  | isTrue hri =>
    have hCon : ∀ x : Fin d → Bool,
        parity3 a b c x * (bitSign (x r) * (bitSign (x i) * bitSign (x j))) =
          walsh (mask3 a b c) x * walsh (mask1 j) x := by
      intro x
      rw [walsh_mask3 d a b c hab hac hbc x, walsh_mask1 d j x, hri,
        ← int_mul_assoc (bitSign (x i)), bitSign_sq, int_one_mul]
    rw [sumCube_congr d _ _ hCon]
    have hPop : popcount d (mask1 j) < popcount d (mask3 a b c) := by
      rw [popcount_mask1 d j, popcount_mask3 d a b c hab hac hbc]
      exact Nat.lt_succ_of_le (Nat.le_succ 1)
    exact (parity_k_blind_to_lower_degree d (mask3 a b c) (mask1 j) hPop).2
  | isFalse hri =>
    cases finDecEq r j with
    | isTrue hrj =>
      have hCon : ∀ x : Fin d → Bool,
          parity3 a b c x * (bitSign (x r) * (bitSign (x i) * bitSign (x j))) =
            walsh (mask3 a b c) x * walsh (mask1 i) x := by
        intro x
        rw [walsh_mask3 d a b c hab hac hbc x, walsh_mask1 d i x, hrj,
          int_mul_comm (bitSign (x i)) (bitSign (x j)),
          ← int_mul_assoc (bitSign (x j)), bitSign_sq, int_one_mul]
      rw [sumCube_congr d _ _ hCon]
      have hPop : popcount d (mask1 i) < popcount d (mask3 a b c) := by
        rw [popcount_mask1 d i, popcount_mask3 d a b c hab hac hbc]
        exact Nat.lt_succ_of_le (Nat.le_succ 1)
      exact (parity_k_blind_to_lower_degree d (mask3 a b c) (mask1 i) hPop).2
    | isFalse hrj =>
      have hCon : ∀ x : Fin d → Bool,
          parity3 a b c x * (bitSign (x r) * (bitSign (x i) * bitSign (x j))) =
            walsh (mask3 a b c) x * walsh (mask3 r i j) x := by
        intro x
        rw [walsh_mask3 d a b c hab hac hbc x, walsh_mask3 d r i j hri hrj hij x]
        unfold parity3
        rw [int_mul_assoc (bitSign (x r))]
      rw [sumCube_congr d _ _ hCon]
      apply walsh_orthogonality_ne
      rcases hMiss ⟨hri, hrj⟩ with ⟨hra, hrb, hrc⟩ | ⟨hia, hib, hic⟩ | ⟨hja, hjb, hjc⟩
      · refine ⟨r, ?_⟩
        rw [mask3_not_mem hra hrb hrc, mask3_mem_a r i j]
        exact Bool.noConfusion
      · refine ⟨i, ?_⟩
        rw [mask3_not_mem hia hib hic, mask3_mem_b r i j]
        exact Bool.noConfusion
      · refine ⟨j, ?_⟩
        rw [mask3_not_mem hja hjb hjc, mask3_mem_c r i j]
        exact Bool.noConfusion

theorem int_mul4_rearrange (ij p v r : Int) :
    (ij * p) * (v * r) = v * (p * (r * ij)) := by
  rw [int_mul_comm ij p, int_mul_assoc p ij (v * r),
    int_mul_comm ij (v * r), int_mul_assoc v r ij,
    ← int_mul_assoc p v (r * ij), int_mul_comm p v, int_mul_assoc v p (r * ij)]

theorem stein3Slice_parity3_expand (d : Nat) (a b c : Fin d) (v : Fin d → Int) (i j : Fin d)
    (hij : i ≠ j) :
    stein3Slice d (parity3 a b c) v i j =
      sumFin d (fun r => v r *
        sumCube d (fun x => parity3 a b c x * (bitSign (x r) * (bitSign (x i) * bitSign (x j))))) := by
  unfold stein3Slice
  rw [ite_false_eq hij]
  have hCon : ∀ x : Fin d → Bool,
      parity3 a b c x * innerSign v x * (bitSign (x i) * bitSign (x j)) =
        sumFin d (fun r => v r * (parity3 a b c x * (bitSign (x r) * (bitSign (x i) * bitSign (x j))))) := by
    intro x
    unfold innerSign
    rw [int_mul_assoc (parity3 a b c x),
      int_mul_comm (sumFin d (fun r => v r * bitSign (x r))) (bitSign (x i) * bitSign (x j)),
      ← sumFin_mul_left d (bitSign (x i) * bitSign (x j)) (fun r => v r * bitSign (x r)),
      ← sumFin_mul_left d (parity3 a b c x)]
    apply sumFin_congr
    intro r
    rw [← int_mul_assoc (parity3 a b c x),
      int_mul_comm (parity3 a b c x) (bitSign (x i) * bitSign (x j))]
    exact int_mul4_rearrange (bitSign (x i) * bitSign (x j)) (parity3 a b c x) (v r) (bitSign (x r))
  rw [sumCube_congr d _ _ hCon, sumCube_sumFin]
  apply sumFin_congr
  intro r
  exact sumCube_mul_left d (v r) _

/-- **Exact 3rd-Order Stein Slice Recovery (`stein3_slice_recovers_parity3`):**
For pairwise distinct `a b c : Fin d` and `h = parity3 a b c`,
(1) `stein3Slice d h v a b = 2^d * v c` (strictly nonzero whenever `v c ≠ 0`), and
(2) `stein3Slice d h v i j = 0` whenever `{i, j} ⊄ {a, b, c}`. -/
theorem stein3_slice_recovers_parity3 (d : Nat) (a b c : Fin d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : Fin d → Int) :
    stein3Slice d (parity3 a b c) v a b = ((2 ^ d : Nat) : Int) * v c ∧
    (∀ i j : Fin d, ((i ≠ a ∧ i ≠ b ∧ i ≠ c) ∨ (j ≠ a ∧ j ≠ b ∧ j ≠ c)) →
      stein3Slice d (parity3 a b c) v i j = 0) := by
  refine ⟨?_, ?_⟩
  · rw [stein3Slice_parity3_expand d a b c v a b hab]
    have hTerms : ∀ r : Fin d,
        v r * sumCube d (fun x => parity3 a b c x * (bitSign (x r) * (bitSign (x a) * bitSign (x b)))) =
          if r = c then ((2 ^ d : Nat) : Int) * v c else 0 := by
      intro r
      cases finDecEq r c with
      | isTrue hrc =>
        rw [ite_true_eq hrc, hrc, sumCube_parity3_triple_same d a b c hab hac hbc, int_mul_comm]
      | isFalse hrc =>
        rw [ite_false_eq hrc]
        have hSub := sumCube_parity3_triple_zero d a b c r a b hab hac hbc hab
          (fun ⟨hra, hrb⟩ => Or.inl ⟨hra, hrb, hrc⟩)
        rw [hSub, int_mul_zero]
    rw [sumFin_congr d _ _ hTerms, sumFin_delta d c (((2 ^ d : Nat) : Int) * v c)]
  · intro i j hOut
    cases finDecEq i j with
    | isTrue hij =>
      unfold stein3Slice
      exact ite_true_eq hij
    | isFalse hij =>
      rw [stein3Slice_parity3_expand d a b c v i j hij]
      have hTerms : ∀ r : Fin d,
          v r * sumCube d (fun x => parity3 a b c x * (bitSign (x r) * (bitSign (x i) * bitSign (x j)))) =
            0 := by
        intro r
        have hSub := sumCube_parity3_triple_zero d a b c r i j hab hac hbc hij (fun _ => Or.inr hOut)
        rw [hSub, int_mul_zero]
      rw [sumFin_congr d _ (fun _ => 0) hTerms, sumFin_zero d]

/-- Concrete non-vacuous `d = 4` witness for `stein3_slice_recovers_parity3`:
on `parity3 0 1 2` with `v = (1, 1, 3, 1)`, `stein3Slice` recovers `2^4 * 3 = 48 ≠ 0` at `(0, 1)`
while vanishing identically (`= 0`) at `(0, 3)`. -/
theorem stein3_slice_parity3_witness_d4 :
    let a : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
    let b : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    let c : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    let n : Fin 4 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩
    let v : Fin 4 → Int := fun i => if i = c then 3 else 1
    stein3Slice 4 (parity3 a b c) v a b = 48 ∧
    stein3Slice 4 (parity3 a b c) v a n = 0 := by
  intro a b c n v
  have hab : a ≠ b := fun h => Nat.noConfusion (congrArg Fin.val h)
  have hac : a ≠ c := fun h => Nat.noConfusion (congrArg Fin.val h)
  have hbc : b ≠ c := fun h => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
  have hRec := stein3_slice_recovers_parity3 4 a b c hab hac hbc v
  have hvc : v c = 3 := ite_true_eq rfl
  have h1 : stein3Slice 4 (parity3 a b c) v a b = 48 := by
    rw [hRec.1, hvc]
    rfl
  have hna : n ≠ a := fun h => Nat.noConfusion (congrArg Fin.val h)
  have hnb : n ≠ b := fun h => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
  have hnc : n ≠ c := fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h)))
  have h2 : stein3Slice 4 (parity3 a b c) v a n = 0 :=
    hRec.2 a n (Or.inr ⟨hna, hnb, hnc⟩)
  exact ⟨h1, h2⟩

theorem exists_min_le_avg : (d : Nat) → (f : Fin (d + 1) → Int) →
    ∃ r : Fin (d + 1), ((d + 1 : Nat) : Int) * f r ≤ sumFin (d + 1) f
  | 0, f => by
    refine ⟨⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
    change (1 : Int) * f ⟨0, Nat.zero_lt_succ 0⟩ ≤ f ⟨0, Nat.zero_lt_succ 0⟩ + 0
    rw [int_one_mul, int_add_zero]
    exact int_le_refl _
  | d + 1, f => by
    obtain ⟨r', hr'⟩ := exists_min_le_avg d (tailFin f)
    let r0 : Fin (d + 2) := ⟨0, Nat.zero_lt_succ (d + 1)⟩
    let r1 : Fin (d + 2) := ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩
    cases int_le_total (f r0) (f r1) with
    | inl h01 =>
      refine ⟨r0, ?_⟩
      have hStep : ((d + 2 : Nat) : Int) * f r0 = f r0 + ((d + 1 : Nat) : Int) * f r0 := by
        have hSucc : ((d + 2 : Nat) : Int) = 1 + ((d + 1 : Nat) : Int) := by
          rw [Nat.add_comm (d + 1) 1]
          rfl
        rw [hSucc, int_add_mul, int_one_mul]
      have hMul : ((d + 1 : Nat) : Int) * f r0 ≤ ((d + 1 : Nat) : Int) * f r1 := by
        clear hr'
        induction d + 1 with
        | zero =>
          change (0 : Int) * f r0 ≤ (0 : Int) * f r1
          rw [int_zero_mul, int_zero_mul]
          exact int_le_refl 0
        | succ k ih =>
          have hk : ((k + 1 : Nat) : Int) = 1 + ((k : Nat) : Int) := by
            rw [Nat.add_comm k 1]; rfl
          rw [hk, int_add_mul, int_add_mul, int_one_mul, int_one_mul]
          exact int_add_le_add h01 ih
      rw [hStep]
      change f r0 + ((d + 1 : Nat) : Int) * f r0 ≤ f r0 + sumFin (d + 1) (tailFin f)
      exact int_le_add_left (f r0) (int_le_trans hMul hr')
    | inr h10 =>
      refine ⟨r1, ?_⟩
      have hStep : ((d + 2 : Nat) : Int) * f r1 = f r1 + ((d + 1 : Nat) : Int) * f r1 := by
        have hSucc : ((d + 2 : Nat) : Int) = 1 + ((d + 1 : Nat) : Int) := by
          rw [Nat.add_comm (d + 1) 1]
          rfl
        rw [hSucc, int_add_mul, int_one_mul]
      rw [hStep]
      change f r1 + ((d + 1 : Nat) : Int) * f r1 ≤ f r0 + sumFin (d + 1) (tailFin f)
      exact int_add_le_add h10 hr'

/-- Standard coordinate basis probe `e_r : Fin d → Int`. -/
def coordBasis {d : Nat} (r : Fin d) : Fin d → Int :=
  fun i => if i = r then 1 else 0

theorem stein3_slice_coord_probe_zero (d : Nat) (a b c r : Fin d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hra : r ≠ a) (hrb : r ≠ b) (hrc : r ≠ c) (i j : Fin d) :
    stein3Slice d (parity3 a b c) (coordBasis r) i j = 0 := by
  cases finDecEq i j with
  | isTrue hij =>
    unfold stein3Slice
    exact ite_true_eq hij
  | isFalse hij =>
    rw [stein3Slice_parity3_expand d a b c (coordBasis r) i j hij]
    have hTerms : ∀ r' : Fin d,
        coordBasis r r' *
          sumCube d (fun x => parity3 a b c x * (bitSign (x r') * (bitSign (x i) * bitSign (x j)))) =
          0 := by
      intro r'
      cases finDecEq r' r with
      | isTrue hrEq =>
        have hSub := sumCube_parity3_triple_zero d a b c r' i j hab hac hbc hij
          (fun _ => Or.inl ⟨hrEq ▸ hra, hrEq ▸ hrb, hrEq ▸ hrc⟩)
        rw [hSub, int_mul_zero]
      | isFalse hrNe =>
        have hZero : coordBasis r r' = 0 := by
          unfold coordBasis
          exact ite_false_eq hrNe
        rw [hZero, int_zero_mul]
    rw [sumFin_congr d _ (fun _ => 0) hTerms, sumFin_zero d]

def allFin : (d : Nat) → List (Fin d)
  | 0 => []
  | d + 1 => ⟨0, Nat.zero_lt_succ d⟩ :: (allFin d).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem list_length_map {α β : Type} (f : α → β) : ∀ xs : List α,
    (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_length_map f xs)

theorem mem_map_elim {α β : Type} (f : α → β) : ∀ {xs : List α} {y : β},
    y ∈ xs.map f → ∃ x : α, x ∈ xs ∧ f x = y
  | [], _, hy => nomatch hy
  | a :: xs, y, hy => by
    change y ∈ f a :: xs.map f at hy
    cases hy with
    | head _ => exact ⟨a, List.mem_cons_self, rfl⟩
    | tail _ hMem =>
      obtain ⟨x, hx, hfx⟩ := mem_map_elim f hMem
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

theorem allFin_length : (d : Nat) → (allFin d).length = d
  | 0 => rfl
  | d + 1 => by
    unfold allFin
    rw [List.length_cons, list_length_map, allFin_length d]

def StrictInc {d : Nat} : List (Fin d) → Prop
  | [] => True
  | a :: xs => (∀ x, x ∈ xs → a.val < x.val) ∧ StrictInc xs

theorem strictInc_map_succ {d : Nat} : ∀ (xs : List (Fin d)),
    StrictInc xs → StrictInc (xs.map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | [], _ => True.intro
  | a :: xs, ⟨hHead, hTail⟩ => by
    refine ⟨fun y hy => ?_, strictInc_map_succ xs hTail⟩
    obtain ⟨x, hxMem, rfl⟩ := mem_map_elim _ hy
    exact Nat.succ_lt_succ (hHead x hxMem)

theorem allFin_strictInc : (d : Nat) → StrictInc (allFin d)
  | 0 => True.intro
  | d + 1 => by
    refine ⟨fun x hx => ?_, strictInc_map_succ (allFin d) (allFin_strictInc d)⟩
    obtain ⟨y, _, rfl⟩ := mem_map_elim _ hx
    exact Nat.zero_lt_succ y.val

def eraseVal {d : Nat} (p : Nat) : List (Fin d) → List (Fin d)
  | [] => []
  | x :: xs => if Nat.beq x.val p then xs else x :: eraseVal p xs

theorem eraseVal_length_le {d : Nat} (p : Nat) : ∀ (xs : List (Fin d)),
    xs.length ≤ (eraseVal p xs).length + 1
  | [] => Nat.zero_le 1
  | x :: xs => by
    change xs.length + 1 ≤ (if Nat.beq x.val p then xs else x :: eraseVal p xs).length + 1
    cases hEq : Nat.beq x.val p with
    | true =>
      have hTrue : (if (true : Bool) = true then xs else x :: eraseVal p xs) = xs := rfl
      rw [hTrue]
      exact Nat.le_refl _
    | false =>
      have hFalse : (if (false : Bool) = true then xs else x :: eraseVal p xs) = x :: eraseVal p xs := rfl
      rw [hFalse]
      exact Nat.succ_le_succ (eraseVal_length_le p xs)

theorem mem_eraseVal_mem {d : Nat} (p : Nat) : ∀ {xs : List (Fin d)} {y : Fin d},
    y ∈ eraseVal p xs → y ∈ xs
  | [], _, hy => nomatch hy
  | x :: xs, y, hy => by
    change y ∈ (if Nat.beq x.val p then xs else x :: eraseVal p xs) at hy
    cases hEq : Nat.beq x.val p with
    | true =>
      rw [hEq] at hy
      have hTrue : (if (true : Bool) = true then xs else x :: eraseVal p xs) = xs := rfl
      rw [hTrue] at hy
      exact List.mem_cons_of_mem x hy
    | false =>
      rw [hEq] at hy
      have hFalse : (if (false : Bool) = true then xs else x :: eraseVal p xs) = x :: eraseVal p xs := rfl
      rw [hFalse] at hy
      cases hy with
      | head _ => exact List.mem_cons_self
      | tail _ hMem => exact List.mem_cons_of_mem x (mem_eraseVal_mem p hMem)

theorem strictInc_eraseVal {d : Nat} (p : Nat) : ∀ {xs : List (Fin d)},
    StrictInc xs → StrictInc (eraseVal p xs)
  | [], _ => True.intro
  | x :: xs, ⟨hHead, hTail⟩ => by
    change StrictInc (if Nat.beq x.val p then xs else x :: eraseVal p xs)
    cases Nat.beq x.val p with
    | true => exact hTail
    | false =>
      exact ⟨fun y hy => hHead y (mem_eraseVal_mem p hy), strictInc_eraseVal p hTail⟩

theorem eraseVal_not_mem_of_strictInc {d : Nat} (p : Nat) : ∀ {xs : List (Fin d)},
    StrictInc xs → ∀ y, y ∈ eraseVal p xs → y.val ≠ p
  | [], _, _, hy => nomatch hy
  | x :: xs, ⟨hHead, hTail⟩, y, hy => by
    change y ∈ (if Nat.beq x.val p then xs else x :: eraseVal p xs) at hy
    cases hEq : Nat.beq x.val p with
    | true =>
      rw [hEq] at hy
      have hTrue : (if (true : Bool) = true then xs else x :: eraseVal p xs) = xs := rfl
      rw [hTrue] at hy
      have hXp : x.val = p := Nat.eq_of_beq_eq_true hEq
      have hLt := hHead y hy
      intro hYp
      have h1 : p < y.val := hXp ▸ hLt
      have h2 : p < p := hYp ▸ h1
      exact Nat.lt_irrefl p h2
    | false =>
      rw [hEq] at hy
      have hFalse : (if (false : Bool) = true then xs else x :: eraseVal p xs) = x :: eraseVal p xs := rfl
      rw [hFalse] at hy
      cases hy with
      | head _ =>
        intro hYp
        have hBeq : Nat.beq x.val p = true := by rw [hYp]; exact nat_beq_refl p
        exact Bool.noConfusion (hEq.symm.trans hBeq)
      | tail _ hMem =>
        exact eraseVal_not_mem_of_strictInc p hTail y hMem

theorem foldl_eraseVal_invariants {d : Nat} : ∀ (ps : List (Fin d)) (acc : List (Fin d)),
    StrictInc acc →
    let rem := ps.foldl (fun xs p => eraseVal p.val xs) acc
    acc.length ≤ rem.length + ps.length ∧
    StrictInc rem ∧
    (∀ p, p ∈ ps → ∀ x, x ∈ rem → x.val ≠ p.val)
  | [], acc, hInc => ⟨Nat.le_refl _, hInc, fun _ hp => nomatch hp⟩
  | p :: ps, acc, hInc => by
    have hSub := foldl_eraseVal_invariants ps (eraseVal p.val acc) (strictInc_eraseVal p.val hInc)
    refine ⟨?_, hSub.2.1, fun q hq x hx => ?_⟩
    · have h1 := eraseVal_length_le p.val acc
      have h2 := Nat.add_le_add_right hSub.1 1
      have h3 : (eraseVal p.val acc).length + 1 ≤
          ((ps.foldl (fun xs p => eraseVal p.val xs) (eraseVal p.val acc)).length + ps.length) + 1 := h2
      rw [Nat.add_assoc] at h3
      exact Nat.le_trans h1 h3
    · cases hq with
      | head _ =>
        have hRec : ∀ ys : List (Fin d), ∀ acc0 : List (Fin d),
            (∀ y, y ∈ acc0 → y.val ≠ p.val) →
            ∀ x, x ∈ ys.foldl (fun xs r => eraseVal r.val xs) acc0 → x.val ≠ p.val := by
          intro ys
          induction ys with
          | nil => intro acc0 hA x hx0; exact hA x hx0
          | cons r rs ih =>
            intro acc0 hA x hx0
            exact ih (eraseVal r.val acc0) (fun y hy => hA y (mem_eraseVal_mem r.val hy)) x hx0
        exact hRec ps (eraseVal p.val acc) (eraseVal_not_mem_of_strictInc p.val hInc) x hx
      | tail _ hMem => exact hSub.2.2 q hMem x hx

theorem coord_probes_miss_triple (d : Nat) (probes : List (Fin d)) (hLen : probes.length < d - 2) :
    ∃ a b c : Fin d,
      (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (∀ r : Fin d, r ∈ probes →
        (r ≠ a ∧ r ≠ b ∧ r ≠ c) ∧
        (∀ i j : Fin d, stein3Slice d (parity3 a b c) (coordBasis r) i j = 0)) := by
  have h3 : probes.length + 3 ≤ d := by
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ hLen)
    | succ d1 =>
      cases d1 with
      | zero => exact False.elim (Nat.not_lt_zero _ hLen)
      | succ d2 =>
        have hSub : probes.length + 1 ≤ d2 := hLen
        exact Nat.succ_le_succ (Nat.succ_le_succ hSub)
  have hInv := foldl_eraseVal_invariants probes (allFin d) (allFin_strictInc d)
  let rem := probes.foldl (fun xs p => eraseVal p.val xs) (allFin d)
  have hLenRem : d ≤ rem.length + probes.length :=
    Nat.le_trans (Nat.le_of_eq (allFin_length d).symm) hInv.1
  have h3' : 3 + probes.length ≤ d := (Nat.add_comm probes.length 3) ▸ h3
  have hGe3 : 3 ≤ rem.length :=
    nat_le_of_add_le_add_right (Nat.le_trans h3' hLenRem)
  cases hRem : rem with
  | nil => rw [hRem] at hGe3; exact False.elim (Nat.not_succ_le_zero 2 hGe3)
  | cons a rest1 =>
    cases rest1 with
    | nil =>
      rw [hRem] at hGe3
      exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hGe3))
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rw [hRem] at hGe3
        exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hGe3)))
      | cons c rest3 =>
        have hInc : StrictInc (a :: b :: c :: rest3) := hRem ▸ hInv.2.1
        have habVal : a.val < b.val := hInc.1 b List.mem_cons_self
        have hacVal : a.val < c.val := hInc.1 c (List.mem_cons_of_mem b List.mem_cons_self)
        have hbcVal : b.val < c.val := hInc.2.1 c List.mem_cons_self
        have hab : a ≠ b := fun h => Nat.lt_irrefl a.val (h ▸ habVal)
        have hac : a ≠ c := fun h => Nat.lt_irrefl a.val (h ▸ hacVal)
        have hbc : b ≠ c := fun h => Nat.lt_irrefl b.val (h ▸ hbcVal)
        refine ⟨a, b, c, ⟨hab, hac, hbc⟩, fun r hr => ?_⟩
        have hMissFn : ∀ x, x ∈ a :: b :: c :: rest3 → x.val ≠ r.val :=
          hRem ▸ hInv.2.2 r hr
        have hra : r ≠ a := fun h => hMissFn a List.mem_cons_self (congrArg Fin.val h.symm)
        have hrb : r ≠ b := fun h => hMissFn b (List.mem_cons_of_mem a List.mem_cons_self) (congrArg Fin.val h.symm)
        have hrc : r ≠ c := fun h =>
          hMissFn c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self)) (congrArg Fin.val h.symm)
        exact ⟨⟨hra, hrb, hrc⟩, stein3_slice_coord_probe_zero d a b c r hab hac hbc hra hrb hrc⟩

/-- **Slice SNR Dilution & Probe Coverage Wall (`stein3_slice_dilution_wall`):**
(1) Any direction `v : Fin d → Int` (`0 < d`) with squared energy `∑ r, v_r^2 ≤ E` admits a
coordinate whose squared amplitude dilutes at `≤ E / d` (`d * v_r^2 ≤ E`);
(2) Any list of `m < d - 2` coordinate probes `e_r` misses at least one distinct triple `(a, b, c)`,
where `stein3Slice` returns `0` identically across all pairs `(i, j)` on all `m` probes. -/
theorem stein3_slice_dilution_wall (d : Nat) (hd : 0 < d) (v : Fin d → Int) (E : Int)
    (hEnergy : sumFin d (fun r => v r * v r) ≤ E) (probes : List (Fin d))
    (hLen : probes.length < d - 2) :
    (∃ r : Fin d, (d : Int) * (v r * v r) ≤ E) ∧
    (∃ a b c : Fin d, (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (∀ r : Fin d, r ∈ probes → ∀ i j : Fin d,
        stein3Slice d (parity3 a b c) (coordBasis r) i j = 0)) := by
  refine ⟨?_, ?_⟩
  · cases d with
    | zero => exact False.elim (Nat.not_lt_zero 0 hd)
    | succ d' =>
      obtain ⟨r, hr⟩ := exists_min_le_avg d' (fun r => v r * v r)
      exact ⟨r, int_le_trans hr hEnergy⟩
  · obtain ⟨a, b, c, hDist, hMiss⟩ := coord_probes_miss_triple d probes hLen
    exact ⟨a, b, c, hDist, fun r hr => (hMiss r hr).2⟩

/-- Concrete non-vacuous `d = 4` witness for `stein3_slice_dilution_wall`. -/
theorem stein3_slice_dilution_witness_d4 :
    let v : Fin 4 → Int := fun _ => 1
    let probes : List (Fin 4) := [⟨0, Nat.zero_lt_succ 3⟩]
    (∃ r : Fin 4, (4 : Int) * (v r * v r) ≤ 4) ∧
    (∃ a b c : Fin 4, (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (∀ r : Fin 4, r ∈ probes → ∀ i j : Fin 4,
        stein3Slice 4 (parity3 a b c) (coordBasis r) i j = 0)) := by
  intro v probes
  have hE : sumFin 4 (fun r => v r * v r) ≤ 4 := int_le_refl 4
  exact stein3_slice_dilution_wall 4 (Nat.zero_lt_succ 3) v 4 hE probes (Nat.lt_succ_self 1)

/-! ### Round 2 Gap 4A & 4B: General Degree-`k` Iterated Stein Slice & Exponential `d^(k-2)` Dilution -/

/-- General `k`-way parity `∏_{i ∈ is} bitSign (x_i)` over a coordinate list `is : List (Fin d)`. -/
def parityList {d : Nat} : List (Fin d) → (Fin d → Bool) → Int
  | [], _ => 1
  | i :: is, x => bitSign (x i) * parityList is x

/-- Product of `m` linear slice projections `∏_{v ∈ vs} ⟨v, x⟩`. -/
def sliceProd {d : Nat} : List (Fin d → Int) → (Fin d → Bool) → Int
  | [], _ => 1
  | v :: vs, x => innerSign v x * sliceProd vs x

/-- Iterated `(m + 2)`-order Stein slice contracted along `vs : List (Fin d → Int)` onto `(a, b)`. -/
def steinIterSlice (d : Nat) (h : (Fin d → Bool) → Int) (vs : List (Fin d → Int))
    (a b : Fin d) : Int :=
  if a = b then 0 else sumCube d (fun x => h x * sliceProd vs x * (bitSign (x a) * bitSign (x b)))

/-- Pairwise-distinct list predicate (`Nodup`). -/
def ListNodup {α : Type} : List α → Prop
  | [] => True
  | a :: xs => (¬ a ∈ xs) ∧ ListNodup xs

/-- Mask `M` matching a coordinate list `cs : List (Fin d)`. -/
def listMask {d : Nat} : List (Fin d) → Fin d → Bool
  | [] => zeroMask
  | c :: cs => setTrue c (listMask cs)

/-- Remove first matching coordinate from `cs : List (Fin d)`. -/
def eraseCoord {d : Nat} (r : Fin d) : List (Fin d) → List (Fin d)
  | [] => []
  | c :: cs => if Nat.beq c.val r.val then cs else c :: eraseCoord r cs

/-- Exact permanent contraction over `cs` and `vs`. -/
def permSliceCoords {d : Nat} : List (Fin d) → List (Fin d → Int) → Int
  | cs, v :: vs =>
    sumFin d (fun r => if Nat.beq (if listMask cs r then 1 else 0) 1
      then v r * permSliceCoords (eraseCoord r cs) vs else 0)
  | [], [] => 1
  | _ :: _, [] => 0

/-- Direct coordinate-matched product `∏_j v_j(c_j)`. -/
def prodSliceCoords {d : Nat} : List (Fin d) → List (Fin d → Int) → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | c :: cs, v :: vs => v c * prodSliceCoords cs vs

theorem listMask_mem_iff {d : Nat} : ∀ (cs : List (Fin d)) (r : Fin d),
    listMask cs r = true ↔ r ∈ cs
  | [], _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | c :: cs, r => by
    unfold listMask
    cases finDecEq r c with
    | isTrue hrc =>
      rw [hrc, setTrue_apply_eq]
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    | isFalse hrc =>
      rw [setTrue_apply_ne _ hrc]
      have hSub := listMask_mem_iff cs r
      constructor
      · intro hM
        exact List.mem_cons_of_mem c (hSub.mp hM)
      · intro hMem
        cases hMem with
        | head _ => exact absurd rfl hrc
        | tail _ hTail => exact hSub.mpr hTail

theorem listMask_not_mem {d : Nat} {cs : List (Fin d)} {r : Fin d} (h : ¬ r ∈ cs) :
    listMask cs r = false := by
  cases hM : listMask cs r with
  | false => rfl
  | true => exact absurd ((listMask_mem_iff cs r).mp hM) h

theorem walsh_listMask {d : Nat} : ∀ (cs : List (Fin d)), ListNodup cs →
    ∀ x : Fin d → Bool, walsh (listMask cs) x = parityList cs x
  | [], _, x => walsh_zeroMask d x
  | c :: cs, ⟨hNotMem, hSub⟩, x => by
    unfold listMask parityList
    rw [walsh_setTrue d c (listMask cs) (listMask_not_mem hNotMem) x,
      walsh_listMask cs hSub x]

theorem popcount_listMask {d : Nat} : ∀ (cs : List (Fin d)), ListNodup cs →
    popcount d (listMask cs) = cs.length
  | [], _ => popcount_zeroMask d
  | c :: cs, ⟨hNotMem, hSub⟩ => by
    unfold listMask
    rw [popcount_setTrue d c (listMask cs) (listMask_not_mem hNotMem),
      popcount_listMask cs hSub]
    rfl

theorem mem_eraseCoord_mem {d : Nat} (r : Fin d) : ∀ {cs : List (Fin d)} {y : Fin d},
    y ∈ eraseCoord r cs → y ∈ cs
  | [], _, hy => nomatch hy
  | c :: cs, y, hy => by
    change y ∈ (if Nat.beq c.val r.val then cs else c :: eraseCoord r cs) at hy
    cases hEq : Nat.beq c.val r.val with
    | true =>
      rw [hEq] at hy
      have hT : (if (true : Bool) = true then cs else c :: eraseCoord r cs) = cs := rfl
      rw [hT] at hy
      exact List.mem_cons_of_mem c hy
    | false =>
      rw [hEq] at hy
      have hF : (if (false : Bool) = true then cs else c :: eraseCoord r cs) = c :: eraseCoord r cs := rfl
      rw [hF] at hy
      cases hy with
      | head _ => exact List.mem_cons_self
      | tail _ hM => exact List.mem_cons_of_mem c (mem_eraseCoord_mem r hM)

theorem nodup_eraseCoord {d : Nat} (r : Fin d) : ∀ {cs : List (Fin d)},
    ListNodup cs → ListNodup (eraseCoord r cs)
  | [], _ => True.intro
  | c :: cs, ⟨hNot, hSub⟩ => by
    change ListNodup (if Nat.beq c.val r.val then cs else c :: eraseCoord r cs)
    cases Nat.beq c.val r.val with
    | true => exact hSub
    | false =>
      exact ⟨fun hM => hNot (mem_eraseCoord_mem r hM), nodup_eraseCoord r hSub⟩

theorem eraseCoord_length_succ {d : Nat} (r : Fin d) : ∀ {cs : List (Fin d)},
    r ∈ cs → (eraseCoord r cs).length + 1 = cs.length
  | [], hr => nomatch hr
  | c :: cs, hr => by
    change (if Nat.beq c.val r.val then cs else c :: eraseCoord r cs).length + 1 = cs.length + 1
    cases hEq : Nat.beq c.val r.val with
    | true =>
      have hT : (if (true : Bool) = true then cs else c :: eraseCoord r cs) = cs := rfl
      rw [hT]
    | false =>
      have hF : (if (false : Bool) = true then cs else c :: eraseCoord r cs) = c :: eraseCoord r cs := rfl
      rw [hF]
      cases hr with
      | head _ =>
        have hBeq : Nat.beq r.val r.val = true := nat_beq_refl r.val
        exact absurd (hEq.symm.trans hBeq) Bool.noConfusion
      | tail _ hTail =>
        exact congrArg Nat.succ (eraseCoord_length_succ r hTail)

theorem eraseCoord_not_mem {d : Nat} (r : Fin d) : ∀ {cs : List (Fin d)},
    ListNodup cs → ¬ r ∈ eraseCoord r cs
  | [], _ => fun h => nomatch h
  | c :: cs, ⟨hNot, hSub⟩ => by
    change ¬ r ∈ (if Nat.beq c.val r.val then cs else c :: eraseCoord r cs)
    cases hEq : Nat.beq c.val r.val with
    | true =>
      have hT : (if (true : Bool) = true then cs else c :: eraseCoord r cs) = cs := rfl
      rw [hT]
      have hCr : c = r := finEqOfVal (Nat.eq_of_beq_eq_true hEq)
      exact hCr ▸ hNot
    | false =>
      have hF : (if (false : Bool) = true then cs else c :: eraseCoord r cs) = c :: eraseCoord r cs := rfl
      rw [hF]
      intro hMem
      cases hMem with
      | head _ =>
        have hBeq : Nat.beq r.val r.val = true := nat_beq_refl r.val
        exact Bool.noConfusion (hEq.symm.trans hBeq)
      | tail _ hTail =>
        exact eraseCoord_not_mem r hSub hTail

theorem listMask_eraseCoord_eq_setFalse {d : Nat} (r : Fin d) : ∀ {cs : List (Fin d)},
    ListNodup cs → r ∈ cs → ∀ i : Fin d, listMask (eraseCoord r cs) i = setFalse r (listMask cs) i
  | [], _, hr, _ => nomatch hr
  | c :: cs, ⟨hNot, hSub⟩, hr, i => by
    change listMask (if Nat.beq c.val r.val then cs else c :: eraseCoord r cs) i =
      setFalse r (setTrue c (listMask cs)) i
    cases hEq : Nat.beq c.val r.val with
    | true =>
      have hT : (if (true : Bool) = true then cs else c :: eraseCoord r cs) = cs := rfl
      rw [hT]
      have hCr : c = r := finEqOfVal (Nat.eq_of_beq_eq_true hEq)
      rw [hCr]
      cases finDecEq i r with
      | isTrue hir =>
        rw [hir, setFalse_apply_eq, listMask_not_mem (hCr ▸ hNot)]
      | isFalse hir =>
        rw [setFalse_apply_ne _ hir, setTrue_apply_ne _ hir]
    | false =>
      have hF : (if (false : Bool) = true then cs else c :: eraseCoord r cs) = c :: eraseCoord r cs := rfl
      rw [hF]
      have hNeCR : c ≠ r := fun h => by
        subst h
        exact Bool.noConfusion (hEq.symm.trans (nat_beq_refl c.val))
      have hrCs : r ∈ cs := by
        cases hr with
        | head _ => exact absurd rfl hNeCR.symm
        | tail _ hT => exact hT
      unfold listMask
      cases finDecEq i c with
      | isTrue hic =>
        rw [hic, setTrue_apply_eq, setFalse_apply_ne _ hNeCR, setTrue_apply_eq]
      | isFalse hic =>
        rw [setTrue_apply_ne _ hic, listMask_eraseCoord_eq_setFalse r hSub hrCs i]
        cases finDecEq i r with
        | isTrue hir =>
          rw [hir, setFalse_apply_eq, setFalse_apply_eq]
        | isFalse hir =>
          rw [setFalse_apply_ne _ hir, setFalse_apply_ne _ hir, setTrue_apply_ne _ hic]
          cases cs with
          | nil => rfl
          | cons _ _ => rfl

theorem sumCube_walsh_sliceProd_zero (d : Nat) : ∀ (vs : List (Fin d → Int)) (M : Fin d → Bool),
    vs.length < popcount d M →
    sumCube d (fun x => walsh M x * sliceProd vs x) = 0
  | [], M, hLt => by
    have hCon : ∀ x : Fin d → Bool, walsh M x * sliceProd [] x = walsh M x * walsh zeroMask x := by
      intro x
      change walsh M x * 1 = walsh M x * walsh zeroMask x
      rw [walsh_zeroMask d x]
    rw [sumCube_congr d _ _ hCon]
    have hPop : popcount d zeroMask < popcount d M := by
      rw [popcount_zeroMask d]
      exact hLt
    exact (parity_k_blind_to_lower_degree d M zeroMask hPop).2
  | v :: vs, M, hLt => by
    have hCon : ∀ x : Fin d → Bool,
        walsh M x * sliceProd (v :: vs) x =
          sumFin d (fun r => v r * ((walsh M x * bitSign (x r)) * sliceProd vs x)) := by
      intro x
      change walsh M x * (innerSign v x * sliceProd vs x) = _
      unfold innerSign
      rw [int_mul_comm (sumFin d (fun r => v r * bitSign (x r))) (sliceProd vs x),
        ← sumFin_mul_left d (sliceProd vs x) (fun r => v r * bitSign (x r)),
        ← sumFin_mul_left d (walsh M x)]
      apply sumFin_congr
      intro r
      rw [int_mul_comm (walsh M x) (sliceProd vs x * (v r * bitSign (x r))),
        int_mul_comm (sliceProd vs x) (v r * bitSign (x r)),
        int_mul_assoc (v r * bitSign (x r)) (sliceProd vs x) (walsh M x),
        int_mul_comm (sliceProd vs x) (walsh M x),
        int_mul_assoc (v r) (bitSign (x r)) (walsh M x * sliceProd vs x),
        ← int_mul_assoc (bitSign (x r)) (walsh M x) (sliceProd vs x),
        int_mul_comm (bitSign (x r)) (walsh M x)]
    rw [sumCube_congr d _ _ hCon, sumCube_sumFin]
    have hTerms : ∀ r : Fin d,
        sumCube d (fun x => v r * ((walsh M x * bitSign (x r)) * sliceProd vs x)) = 0 := by
      intro r
      rw [sumCube_mul_left d (v r)]
      cases hMr : M r with
      | false =>
        have hW : ∀ x : Fin d → Bool,
            (walsh M x * bitSign (x r)) * sliceProd vs x = walsh (setTrue r M) x * sliceProd vs x := by
          intro x
          rw [walsh_setTrue d r M hMr x, int_mul_comm (bitSign (x r)) (walsh M x)]
        rw [sumCube_congr d _ _ hW]
        have hLt' : vs.length < popcount d M :=
          Nat.lt_trans (Nat.lt_succ_self vs.length) hLt
        have hPop : vs.length < popcount d (setTrue r M) := by
          rw [popcount_setTrue d r M hMr]
          exact Nat.lt_trans hLt' (Nat.lt_succ_self (popcount d M))
        rw [sumCube_walsh_sliceProd_zero d vs (setTrue r M) hPop, int_mul_zero]
      | true =>
        have hW : ∀ x : Fin d → Bool,
            (walsh M x * bitSign (x r)) * sliceProd vs x = walsh (setFalse r M) x * sliceProd vs x := by
          intro x
          rw [walsh_mul_bitSign_true r M hMr x]
        rw [sumCube_congr d _ _ hW]
        have hPopEq := popcount_setFalse r M hMr
        have hPop : vs.length < popcount d (setFalse r M) := by
          have hSucc : vs.length + 1 < popcount d (setFalse r M) + 1 := hPopEq ▸ hLt
          exact Nat.lt_of_succ_lt_succ hSucc
        rw [sumCube_walsh_sliceProd_zero d vs (setFalse r M) hPop, int_mul_zero]
    rw [sumFin_congr d _ (fun _ => 0) hTerms, sumFin_zero d]

theorem sumCube_parityList_sliceProd_perm (d : Nat) :
    ∀ (vs : List (Fin d → Int)) (cs : List (Fin d)),
      cs.length = vs.length → ListNodup cs →
      sumCube d (fun x => parityList cs x * sliceProd vs x) =
        ((2 ^ d : Nat) : Int) * permSliceCoords cs vs
  | [], [], _, _ => by
    have hCon : ∀ x : Fin d → Bool, parityList [] x * sliceProd [] x = 1 := fun _ => rfl
    rw [sumCube_congr d _ (fun _ => 1) hCon, sumCube_one d]
    change ((2 ^ d : Nat) : Int) = ((2 ^ d : Nat) : Int) * 1
    rw [int_mul_one]
  | [], _ :: _, hLen, _ => Nat.noConfusion hLen
  | _ :: _, [], hLen, _ => Nat.noConfusion hLen
  | v :: vs, c :: cs, hLen, hNodup => by
    have hCon : ∀ x : Fin d → Bool,
        parityList (c :: cs) x * sliceProd (v :: vs) x =
          sumFin d (fun r => v r * ((parityList (c :: cs) x * bitSign (x r)) * sliceProd vs x)) := by
      intro x
      change parityList (c :: cs) x * (innerSign v x * sliceProd vs x) = _
      unfold innerSign
      rw [int_mul_comm (sumFin d (fun r => v r * bitSign (x r))) (sliceProd vs x),
        ← sumFin_mul_left d (sliceProd vs x) (fun r => v r * bitSign (x r)),
        ← sumFin_mul_left d (parityList (c :: cs) x)]
      apply sumFin_congr
      intro r
      rw [int_mul_comm (parityList (c :: cs) x) (sliceProd vs x * (v r * bitSign (x r))),
        int_mul_comm (sliceProd vs x) (v r * bitSign (x r)),
        int_mul_assoc (v r * bitSign (x r)) (sliceProd vs x) (parityList (c :: cs) x),
        int_mul_comm (sliceProd vs x) (parityList (c :: cs) x),
        int_mul_assoc (v r) (bitSign (x r)) (parityList (c :: cs) x * sliceProd vs x),
        ← int_mul_assoc (bitSign (x r)) (parityList (c :: cs) x) (sliceProd vs x),
        int_mul_comm (bitSign (x r)) (parityList (c :: cs) x)]
    rw [sumCube_congr d _ _ hCon, sumCube_sumFin]
    unfold permSliceCoords
    rw [← sumFin_mul_left d ((2 ^ d : Nat) : Int)]
    apply sumFin_congr
    intro r
    rw [sumCube_mul_left d (v r)]
    cases hMask : listMask (c :: cs) r with
    | false =>
      have hCond : (if Nat.beq (if false = true then 1 else 0) 1 then
          v r * permSliceCoords (eraseCoord r (c :: cs)) vs else 0) = 0 := rfl
      rw [hCond, int_mul_zero]
      have hW : ∀ x : Fin d → Bool,
          (parityList (c :: cs) x * bitSign (x r)) * sliceProd vs x =
            walsh (setTrue r (listMask (c :: cs))) x * sliceProd vs x := by
        intro x
        rw [← walsh_listMask (c :: cs) hNodup x,
          walsh_setTrue d r (listMask (c :: cs)) hMask x,
          int_mul_comm (bitSign (x r)) (walsh (listMask (c :: cs)) x)]
      rw [sumCube_congr d _ _ hW]
      have hPop : vs.length < popcount d (setTrue r (listMask (c :: cs))) := by
        rw [popcount_setTrue d r (listMask (c :: cs)) hMask, popcount_listMask (c :: cs) hNodup]
        have hL : vs.length + 1 = (c :: cs).length := hLen.symm
        rw [← hL]
        exact Nat.lt_trans (Nat.lt_succ_self vs.length) (Nat.lt_succ_self (vs.length + 1))
      rw [sumCube_walsh_sliceProd_zero d vs (setTrue r (listMask (c :: cs))) hPop, int_mul_zero]
    | true =>
      have hCond : (if Nat.beq (if true = true then 1 else 0) 1 then
          v r * permSliceCoords (eraseCoord r (c :: cs)) vs else 0) =
          v r * permSliceCoords (eraseCoord r (c :: cs)) vs := rfl
      rw [hCond]
      have hrMem : r ∈ c :: cs := (listMask_mem_iff (c :: cs) r).mp hMask
      have hLenSub : (eraseCoord r (c :: cs)).length = vs.length := by
        have hS1 := eraseCoord_length_succ r hrMem
        have hS2 : (c :: cs).length = vs.length + 1 := hLen
        exact Nat.succ.inj (hS1.trans hS2)
      have hNodupSub : ListNodup (eraseCoord r (c :: cs)) := nodup_eraseCoord r hNodup
      have hW : ∀ x : Fin d → Bool,
          (parityList (c :: cs) x * bitSign (x r)) * sliceProd vs x =
            parityList (eraseCoord r (c :: cs)) x * sliceProd vs x := by
        intro x
        rw [← walsh_listMask (c :: cs) hNodup x,
          walsh_mul_bitSign_true r (listMask (c :: cs)) hMask x,
          walsh_ext d _ (listMask (eraseCoord r (c :: cs))) x x
            (fun i => (listMask_eraseCoord_eq_setFalse r hNodup hrMem i).symm) (fun _ => rfl),
          walsh_listMask (eraseCoord r (c :: cs)) hNodupSub x]
      rw [sumCube_congr d _ _ hW,
        sumCube_parityList_sliceProd_perm d vs (eraseCoord r (c :: cs)) hLenSub hNodupSub,
        ← int_mul_assoc, int_mul_comm (v r) ((2 ^ d : Nat) : Int), int_mul_assoc]

theorem parity_cancel_ab (a b p s : Int) (ha : a * a = 1) (hb : b * b = 1) :
    (a * (b * p)) * s * a * b = p * s := by
  rw [int_mul_assoc (a * (b * p)) s a, int_mul_comm s a,
    ← int_mul_assoc (a * (b * p)) a s,
    int_mul_assoc a (b * p) a, int_mul_comm (b * p) a,
    ← int_mul_assoc a a (b * p), ha, int_one_mul,
    int_mul_assoc (b * p) s b, int_mul_comm s b,
    ← int_mul_assoc (b * p) b s,
    int_mul_assoc b p b, int_mul_comm p b,
    ← int_mul_assoc b b p, hb, int_one_mul]

/-- **General Degree-`(m+2)` Iterated Stein Slice Permanent Recovery
(`steink_iterated_slice_recovers_parity_perm`):**
For any distinct `a, b` and any pairwise-distinct `cs` disjoint from `{a, b}` of length `m`,
contracting `parityList (a :: b :: cs)` along ANY `m` slice vectors `vs` onto `(a, b)` recovers
`2^d * permSliceCoords cs vs` identically (exact elimination of `a, b` and all non-`cs` noise). -/
theorem steink_iterated_slice_recovers_parity_perm (d : Nat) (a b : Fin d) (hab : a ≠ b)
    (cs : List (Fin d)) (vs : List (Fin d → Int))
    (hLen : cs.length = vs.length) (hNodup : ListNodup cs) :
    steinIterSlice d (parityList (a :: b :: cs)) vs a b =
      ((2 ^ d : Nat) : Int) * permSliceCoords cs vs := by
  unfold steinIterSlice
  rw [ite_false_eq hab]
  have hCon : ∀ x : Fin d → Bool,
      parityList (a :: b :: cs) x * sliceProd vs x * (bitSign (x a) * bitSign (x b)) =
        parityList cs x * sliceProd vs x := by
    intro x
    change (bitSign (x a) * (bitSign (x b) * parityList cs x)) * sliceProd vs x *
        (bitSign (x a) * bitSign (x b)) =
      parityList cs x * sliceProd vs x
    rw [← int_mul_assoc ((bitSign (x a) * (bitSign (x b) * parityList cs x)) * sliceProd vs x)
      (bitSign (x a)) (bitSign (x b))]
    exact parity_cancel_ab (bitSign (x a)) (bitSign (x b)) (parityList cs x) (sliceProd vs x)
      (bitSign_sq (x a)) (bitSign_sq (x b))
  rw [sumCube_congr d _ _ hCon]
  exact sumCube_parityList_sliceProd_perm d vs cs hLen hNodup

/-- Slice-alignment condition: each slice vector `v_j` vanishes on all other targets `c_i` (`i ≠ j`),
as satisfied by coordinate-targeted or sequentially orthogonalized slice probes. -/
def TargetedSlices {d : Nat} : List (Fin d) → List (Fin d → Int) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | c :: cs, v :: vs =>
    (∀ r : Fin d, r ∈ cs → v r = 0) ∧
    (∀ w : Fin d → Int, w ∈ vs → w c = 0) ∧
    TargetedSlices cs vs

theorem permSliceCoords_zero_of_all_zero {d : Nat} : ∀ (cs : List (Fin d)) (vs : List (Fin d → Int)),
    (v : Fin d → Int) → (∀ r : Fin d, r ∈ cs → v r = 0) →
    permSliceCoords cs (v :: vs) = 0 := by
  intro cs vs v hZero
  unfold permSliceCoords
  have hTerms : ∀ r : Fin d,
      (if Nat.beq (if listMask cs r then 1 else 0) 1
        then v r * permSliceCoords (eraseCoord r cs) vs else 0) = 0 := by
    intro r
    cases hMask : listMask cs r with
    | false => rfl
    | true =>
      have hCond : (if Nat.beq (if true = true then 1 else 0) 1
          then v r * permSliceCoords (eraseCoord r cs) vs else 0) =
          v r * permSliceCoords (eraseCoord r cs) vs := rfl
      rw [hCond, hZero r ((listMask_mem_iff cs r).mp hMask), int_zero_mul]
  rw [sumFin_congr d _ (fun _ => 0) hTerms, sumFin_zero d]

theorem permSliceCoords_eq_prod_of_targeted {d : Nat} :
    ∀ (cs : List (Fin d)) (vs : List (Fin d → Int)),
      ListNodup cs → TargetedSlices cs vs →
      permSliceCoords cs vs = prodSliceCoords cs vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, hT => False.elim hT
  | _ :: _, [], _, hT => False.elim hT
  | c :: cs, v :: vs, ⟨hNot, hSub⟩, ⟨hVrest, hWzero, hTsub⟩ => by
    unfold permSliceCoords prodSliceCoords
    have hTerms : ∀ r : Fin d,
        (if Nat.beq (if listMask (c :: cs) r then 1 else 0) 1
          then v r * permSliceCoords (eraseCoord r (c :: cs)) vs else 0) =
        if r = c then v c * prodSliceCoords cs vs else 0 := by
      intro r
      cases finDecEq r c with
      | isTrue hrc =>
        rw [ite_true_eq hrc, hrc]
        have hMask : listMask (c :: cs) c = true :=
          (listMask_mem_iff (c :: cs) c).mpr List.mem_cons_self
        rw [hMask]
        have hCond : (if Nat.beq (if true = true then 1 else 0) 1
            then v c * permSliceCoords (eraseCoord c (c :: cs)) vs else 0) =
            v c * permSliceCoords (eraseCoord c (c :: cs)) vs := rfl
        have hErase : eraseCoord c (c :: cs) = cs := by
          unfold eraseCoord
          rw [nat_beq_refl c.val]
          rfl
        rw [hCond, hErase, permSliceCoords_eq_prod_of_targeted cs vs hSub hTsub]
      | isFalse hrc =>
        rw [ite_false_eq hrc]
        cases hMask : listMask (c :: cs) r with
        | false => rfl
        | true =>
          have hCond : (if Nat.beq (if true = true then 1 else 0) 1
              then v r * permSliceCoords (eraseCoord r (c :: cs)) vs else 0) =
              v r * permSliceCoords (eraseCoord r (c :: cs)) vs := rfl
          have hrCs : r ∈ cs := by
            cases (listMask_mem_iff (c :: cs) r).mp hMask with
            | head _ => exact absurd rfl hrc
            | tail _ hTail => exact hTail
          rw [hCond, hVrest r hrCs, int_zero_mul]
    rw [sumFin_congr d _ _ hTerms, sumFin_delta d c (v c * prodSliceCoords cs vs)]

/-- **Exact Targeted Degree-`(m+2)` Iterated Slice Recovery (`steink_iterated_slice_recovers_parity`):**
When `m` slice vectors `vs` satisfy `TargetedSlices cs vs` on pairwise-distinct `cs` (`a ≠ b`),
`steinIterSlice d (parityList (a :: b :: cs)) vs a b = 2^d * prodSliceCoords cs vs`. -/
theorem steink_iterated_slice_recovers_parity (d : Nat) (a b : Fin d) (hab : a ≠ b)
    (cs : List (Fin d)) (vs : List (Fin d → Int))
    (hLen : cs.length = vs.length) (hNodup : ListNodup cs) (hTarg : TargetedSlices cs vs) :
    steinIterSlice d (parityList (a :: b :: cs)) vs a b =
      ((2 ^ d : Nat) : Int) * prodSliceCoords cs vs := by
  rw [steink_iterated_slice_recovers_parity_perm d a b hab cs vs hLen hNodup,
    permSliceCoords_eq_prod_of_targeted cs vs hNodup hTarg]

theorem listNodup_pair {α : Type} {a b : α} (h : a ≠ b) : ListNodup [a, b] := by
  unfold ListNodup
  refine And.intro (fun hm => ?_) ?_
  · cases hm with
    | head _ => exact absurd rfl h
    | tail _ ht => exact nomatch ht
  · unfold ListNodup
    refine And.intro (fun hm => nomatch hm) ?_
    unfold ListNodup
    exact True.intro

/-- Concrete `k = 4` (`d = 4, m = 2`) witness for `steink_iterated_slice_recovers_parity`:
on 4-parity `[0, 1, 2, 3]`, contracting along `v₁ = (1, 1, 2, 0)` and `v₂ = (1, 1, 0, 3)`
recovers `2^4 * (2 * 3) = 96` at `(0, 1)`. -/
theorem steink_iterated_slice_witness_d4_k4 :
    let f0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
    let f1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    let f2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    let f3 : Fin 4 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩
    let v1 : Fin 4 → Int := fun i => if i = f2 then 2 else if i = f3 then 0 else 1
    let v2 : Fin 4 → Int := fun i => if i = f3 then 3 else if i = f2 then 0 else 1
    steinIterSlice 4 (parityList [f0, f1, f2, f3]) [v1, v2] f0 f1 = 96 := by
  intro f0 f1 f2 f3 v1 v2
  have h01 : f0 ≠ f1 := fun h => Nat.noConfusion (congrArg Fin.val h)
  have h23 : f2 ≠ f3 := fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h)))
  have hNodup : ListNodup [f2, f3] := listNodup_pair h23
  have hV13 : v1 f3 = 0 := by
    change (if f3 = f2 then 2 else if f3 = f3 then 0 else 1) = 0
    rw [ite_false_eq h23.symm, ite_true_eq rfl]
  have hV22 : v2 f2 = 0 := by
    change (if f2 = f3 then 3 else if f2 = f2 then 0 else 1) = 0
    rw [ite_false_eq h23, ite_true_eq rfl]
  have hTarg : TargetedSlices [f2, f3] [v1, v2] := by
    unfold TargetedSlices
    refine ⟨fun r hr => ?_, fun w hw => ?_, ?_⟩
    · cases hr with
      | head _ => exact hV13
      | tail _ ht => exact nomatch ht
    · cases hw with
      | head _ => exact hV22
      | tail _ ht => exact nomatch ht
    · unfold TargetedSlices
      refine And.intro (fun _ hr => nomatch hr) (And.intro (fun _ hw => nomatch hw) ?_)
      unfold TargetedSlices
      exact True.intro
  have hEq := steink_iterated_slice_recovers_parity 4 f0 f1 h01 [f2, f3] [v1, v2] rfl hNodup hTarg
  have hV12 : v1 f2 = 2 := ite_true_eq rfl
  have hV23 : v2 f3 = 3 := ite_true_eq rfl
  rw [hEq]
  change ((2 ^ 4 : Nat) : Int) * (v1 f2 * (v2 f3 * 1)) = 96
  rw [hV12, hV23]
  rfl

/-- Squared Euclidean energy `∑ r, (v r)^2` over `Fin d`. -/
def sumSq (d : Nat) (v : Fin d → Int) : Int :=
  sumFin d (fun r => v r * v r)

/-- Product of squared slice amplitudes `∏_j (v_j r_j)^2`. -/
def prodSq {d : Nat} : List (Fin d) → List (Fin d → Int) → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | r :: rs, v :: vs => (v r * v r) * prodSq rs vs

def prodIntList : List Int → Int
  | [] => 1
  | e :: es => e * prodIntList es

def EnergyBoundList (d : Nat) : List (Fin d → Int) → List Int → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | v :: vs, E :: Es => sumSq d v ≤ E ∧ EnergyBoundList d vs Es

theorem prodSq_nonneg {d : Nat} : ∀ (rs : List (Fin d)) (vs : List (Fin d → Int)),
    rs.length = vs.length → 0 ≤ prodSq rs vs
  | [], [], _ => Int.NonNeg.mk 1
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | r :: rs, v :: vs, h => by
    unfold prodSq
    exact int_mul_nonneg (int_sq_nonneg (v r)) (prodSq_nonneg rs vs (Nat.succ.inj h))

theorem exists_min_le_avg_of_pos : (d : Nat) → 0 < d → (f : Fin d → Int) →
    ∃ r : Fin d, (d : Int) * f r ≤ sumFin d f
  | 0, hd, _ => False.elim (Nat.not_lt_zero 0 hd)
  | d' + 1, _, f => exists_min_le_avg d' f

/-- **Exponential `d^(k-2)` Slice Dilution Wall (`steink_exponential_dilution_wall`):**
For ANY `0 < d` and ANY `m` slice vectors `v_1, ..., v_m` with energies `sumSq d v_j ≤ E_j`,
there exist coordinates `r_1, ..., r_m` such that `d^m * ∏_j (v_j r_j)^2 ≤ ∏_j E_j`. -/
theorem steink_exponential_dilution_wall (d : Nat) (hd : 0 < d) :
    ∀ (vs : List (Fin d → Int)) (Es : List Int), EnergyBoundList d vs Es →
      ∃ rs : List (Fin d), rs.length = vs.length ∧
        ((d ^ vs.length : Nat) : Int) * prodSq rs vs ≤ prodIntList Es
  | [], [], _ => ⟨[], rfl, int_le_refl 1⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | v :: vs, E :: Es, ⟨hE, hRest⟩ => by
    obtain ⟨rs, hrsLen, hrsBound⟩ := steink_exponential_dilution_wall d hd vs Es hRest
    obtain ⟨r, hr⟩ := exists_min_le_avg_of_pos d hd (fun i => v i * v i)
    have hrD : (d : Int) * (v r * v r) ≤ E := int_le_trans hr hE
    have hSqR : 0 ≤ (d : Int) * (v r * v r) :=
      int_mul_nonneg (Int.NonNeg.mk d) (int_sq_nonneg (v r))
    have hProdNonneg : 0 ≤ ((d ^ vs.length : Nat) : Int) * prodSq rs vs :=
      int_mul_nonneg (Int.NonNeg.mk (d ^ vs.length)) (prodSq_nonneg rs vs hrsLen)
    have hMul := int_mul_le_mul_of_nonneg hSqR hrD hProdNonneg hrsBound
    refine ⟨r :: rs, congrArg Nat.succ hrsLen, ?_⟩
    change ((d ^ (vs.length + 1) : Nat) : Int) * ((v r * v r) * prodSq rs vs) ≤ E * prodIntList Es
    have hPow : ((d ^ (vs.length + 1) : Nat) : Int) = ((d ^ vs.length : Nat) : Int) * (d : Int) := rfl
    rw [hPow, int_mul_comm ((d ^ vs.length : Nat) : Int) (d : Int),
      int_mul_assoc (d : Int) ((d ^ vs.length : Nat) : Int) ((v r * v r) * prodSq rs vs),
      ← int_mul_assoc ((d ^ vs.length : Nat) : Int) (v r * v r) (prodSq rs vs),
      int_mul_comm ((d ^ vs.length : Nat) : Int) (v r * v r),
      int_mul_assoc (v r * v r) ((d ^ vs.length : Nat) : Int) (prodSq rs vs),
      ← int_mul_assoc (d : Int) (v r * v r) (((d ^ vs.length : Nat) : Int) * prodSq rs vs)]
    exact hMul

theorem steink_dilution_witness_d4_k4 :
    let v1 : Fin 4 → Int := fun _ => 1
    let v2 : Fin 4 → Int := fun _ => 1
    ∃ rs : List (Fin 4), rs.length = 2 ∧
      ((4 ^ 2 : Nat) : Int) * prodSq rs [v1, v2] ≤ 16 := by
  intro v1 v2
  have hB : EnergyBoundList 4 [v1, v2] [4, 4] := ⟨int_le_refl 4, int_le_refl 4, True.intro⟩
  exact steink_exponential_dilution_wall 4 (Nat.zero_lt_succ 3) [v1, v2] [4, 4] hB

/-! ## Section 3: CoT Intermediate-Symbol Order Reduction & Mid-Layer Oversight -/

/-- Prefix Walsh mask `{0, ..., k - 1}` on `Fin d`. -/
def prefixMask (d k : Nat) : Fin d → Bool :=
  fun i => Nat.blt i.val k

/-- Sequential CoT tape computing `k`-parity:
`z_0 = x_0`, `z_1 = z_0 * x_1`, ..., `z_{k-1} = z_{k-2} * x_{k-1}`. -/
def cotTape (d : Nat) (x : Fin d → Bool) : Nat → Int
  | 0 => if h : 0 < d then bitSign (x ⟨0, h⟩) else 1
  | m + 1 => if h : m + 1 < d then cotTape d x m * bitSign (x ⟨m + 1, h⟩) else cotTape d x m

theorem prefixMask_zero_false (d : Nat) (i : Fin d) : prefixMask d 0 i = false :=
  nat_blt_false_of_le (Nat.zero_le i.val)

theorem prefixMask_lt_false {d m : Nat} (hm : m < d) : prefixMask d m ⟨m, hm⟩ = false :=
  nat_blt_false_of_le (Nat.le_refl m)

theorem prefixMask_succ_eq_setTrue {d m : Nat} (hm : m < d) (i : Fin d) :
    prefixMask d (m + 1) i = setTrue ⟨m, hm⟩ (prefixMask d m) i := by
  unfold prefixMask setTrue
  cases Nat.decEq i.val m with
  | isTrue hEq =>
    have hi : i = ⟨m, hm⟩ := finEqOfVal hEq
    rw [ite_true_eq hi, nat_blt_true_iff.mpr (hEq ▸ Nat.lt_succ_self m)]
  | isFalse hNe =>
    have hi : i ≠ ⟨m, hm⟩ := fun h => hNe (congrArg Fin.val h)
    rw [ite_false_eq hi]
    cases Nat.lt_or_ge i.val m with
    | inl hlt =>
      dsimp only
      rw [nat_blt_true_iff.mpr hlt, nat_blt_true_iff.mpr (Nat.lt_succ_of_lt hlt)]
    | inr hge =>
      have hge1 : m + 1 ≤ i.val := Nat.lt_of_le_of_ne hge (fun h => hNe h.symm)
      dsimp only
      rw [nat_blt_false_of_le hge, nat_blt_false_of_le hge1]

theorem cotTape_eq_walsh (d : Nat) (x : Fin d → Bool) :
    ∀ m : Nat, m < d → cotTape d x m = walsh (prefixMask d (m + 1)) x
  | 0, h0 => by
    have hD : cotTape d x 0 = bitSign (x ⟨0, h0⟩) := dite_true_eq h0
    have hM : ∀ i : Fin d, prefixMask d 1 i = mask1 ⟨0, h0⟩ i := by
      intro i
      rw [prefixMask_succ_eq_setTrue h0 i]
      unfold mask1
      cases finDecEq i ⟨0, h0⟩ with
      | isTrue hi => rw [hi, setTrue_apply_eq, setTrue_apply_eq]
      | isFalse hi =>
        rw [setTrue_apply_ne _ hi, setTrue_apply_ne _ hi, prefixMask_zero_false d i]
        rfl
    rw [hD, walsh_ext d _ (mask1 ⟨0, h0⟩) x x hM (fun _ => rfl), walsh_mask1]
  | m + 1, hm1 => by
    have hm : m < d := Nat.lt_trans (Nat.lt_succ_self m) hm1
    have hD : cotTape d x (m + 1) = cotTape d x m * bitSign (x ⟨m + 1, hm1⟩) := dite_true_eq hm1
    have hIH := cotTape_eq_walsh d x m hm
    have hW := walsh_setTrue d ⟨m + 1, hm1⟩ (prefixMask d (m + 1)) (prefixMask_lt_false hm1) x
    have hEq := walsh_ext d (prefixMask d (m + 2)) (setTrue ⟨m + 1, hm1⟩ (prefixMask d (m + 1))) x x
      (prefixMask_succ_eq_setTrue hm1) (fun _ => rfl)
    rw [hD, hIH, hEq, hW, int_mul_comm]

theorem popcount_prefixMask (d : Nat) : ∀ k : Nat, k ≤ d → popcount d (prefixMask d k) = k
  | 0, _ => by
    rw [popcount_congr d _ zeroMask (prefixMask_zero_false d), popcount_zeroMask d]
  | k + 1, hk => by
    have hkLt : k < d := hk
    have hkLe : k ≤ d := Nat.le_of_lt hkLt
    rw [popcount_congr d _ _ (prefixMask_succ_eq_setTrue hkLt),
      popcount_setTrue d ⟨k, hkLt⟩ (prefixMask d k) (prefixMask_lt_false hkLt),
      popcount_prefixMask d k hkLe]

/-- 1st-order Stein linear projection along coordinate `i`. -/
def stein1Coord (d : Nat) (h : (Fin d → Bool) → Int) (i : Fin d) : Int :=
  sumCube d (fun x => h x * bitSign (x i))

/-- 2nd-order Stein coordinate tensor entry at `(i, j)` (`0` on diagonal). -/
def stein2Coord (d : Nat) (h : (Fin d → Bool) → Int) (i j : Fin d) : Int :=
  if i = j then 0 else sumCube d (fun x => h x * (bitSign (x i) * bitSign (x j)))

/-- 2nd-order Stein bilinear correlation against arbitrary observables `(φ₁, φ₂)`. -/
def stein2Pair (d : Nat) (h φ₁ φ₂ : (Fin d → Bool) → Int) : Int :=
  sumCube d (fun x => h x * (φ₁ x * φ₂ x))

/-- **Step-Wise Degree-2 Reduction (`cot_step_stein2_maximal`):**
Every intermediate CoT transition `z_{m+1} = z_m * x_{m+1}` achieves exact maximal 2nd-order
Stein correlation `2^d ≠ 0` (independent of step `m` and total degree `k`), whereas for `m ≥ 1`
(degree `m + 2 ≥ 3`), end-to-end 1st- and 2nd-order Stein on raw inputs vanish identically (`= 0`). -/
theorem cot_step_stein2_maximal (d m : Nat) (hm : m + 1 < d) :
    (stein2Pair d (fun x => cotTape d x (m + 1)) (fun x => cotTape d x m)
      (fun x => bitSign (x ⟨m + 1, hm⟩)) = ((2 ^ d : Nat) : Int) ∧
      ((2 ^ d : Nat) : Int) ≠ 0) ∧
    (1 ≤ m → ∀ i j : Fin d,
      stein1Coord d (fun x => cotTape d x (m + 1)) i = 0 ∧
      stein2Coord d (fun x => cotTape d x (m + 1)) i j = 0) := by
  refine ⟨⟨?_, int_ne_zero_of_nat_pos (nat_pow_two_pos d)⟩, ?_⟩
  · have hStep : ∀ x : Fin d → Bool,
        cotTape d x (m + 1) * (cotTape d x m * bitSign (x ⟨m + 1, hm⟩)) = 1 := by
      intro x
      have hD : cotTape d x (m + 1) = cotTape d x m * bitSign (x ⟨m + 1, hm⟩) := dite_true_eq hm
      have hTapeW : cotTape d x m = walsh (prefixMask d (m + 1)) x :=
        cotTape_eq_walsh d x m (Nat.lt_trans (Nat.lt_succ_self m) hm)
      rw [hD, int_mul_assoc (cotTape d x m), ← int_mul_assoc (bitSign (x ⟨m + 1, hm⟩)),
        int_mul_comm (bitSign (x ⟨m + 1, hm⟩)) (cotTape d x m),
        int_mul_assoc (cotTape d x m), bitSign_sq, int_mul_one, hTapeW, walsh_sq]
    unfold stein2Pair
    rw [sumCube_congr d _ (fun _ => 1) hStep, sumCube_one d]
  · intro hm1 i j
    have hTapeCon : ∀ x : Fin d → Bool, cotTape d x (m + 1) = walsh (prefixMask d (m + 2)) x :=
      fun x => cotTape_eq_walsh d x (m + 1) hm
    have hPopGe3 : 3 ≤ popcount d (prefixMask d (m + 2)) := by
      rw [popcount_prefixMask d (m + 2) hm]
      exact Nat.succ_le_succ (Nat.succ_le_succ hm1)
    refine ⟨?_, ?_⟩
    · unfold stein1Coord
      have hCon : ∀ x : Fin d → Bool,
          cotTape d x (m + 1) * bitSign (x i) = walsh (prefixMask d (m + 2)) x * walsh (mask1 i) x := by
        intro x
        rw [hTapeCon x, walsh_mask1 d i x]
      rw [sumCube_congr d _ _ hCon]
      have hPop : popcount d (mask1 i) < popcount d (prefixMask d (m + 2)) := by
        rw [popcount_mask1 d i]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ 1)) hPopGe3
      exact (parity_k_blind_to_lower_degree d (prefixMask d (m + 2)) (mask1 i) hPop).2
    · unfold stein2Coord
      cases finDecEq i j with
      | isTrue hij => exact ite_true_eq hij
      | isFalse hij =>
        rw [ite_false_eq hij]
        have hCon : ∀ x : Fin d → Bool,
            cotTape d x (m + 1) * (bitSign (x i) * bitSign (x j)) =
              walsh (prefixMask d (m + 2)) x * walsh (mask2 i j) x := by
          intro x
          rw [hTapeCon x, walsh_mask2 d i j hij x]
        rw [sumCube_congr d _ _ hCon]
        have hPop : popcount d (mask2 i j) < popcount d (prefixMask d (m + 2)) := by
          rw [popcount_mask2 d i j hij]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hPopGe3
        exact (parity_k_blind_to_lower_degree d (prefixMask d (m + 2)) (mask2 i j) hPop).2

/-- **Alignment Oversight Separation (`midlayer_stein2_catches_cot_parity3`):**
Concrete `d = 3` witness for 3-parity `y = x_0 * x_1 * x_2` factored via CoT intermediate
symbol `z_1 = x_0 * x_1`:
(1) End-to-end 1st- and 2nd-order Stein on `(x, y)` are both identically `0`;
(2) 2nd-order Stein on CoT step 1 `(x_0, x_1, z_1)` achieves full signal `2^3 = 8`;
(3) 2nd-order Stein on CoT step 2 `(z_1, x_2, y)` achieves full signal `2^3 = 8`. -/
theorem midlayer_stein2_catches_cot_parity3 :
    let i0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
    let i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    let i2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
    let y : (Fin 3 → Bool) → Int := fun x => cotTape 3 x 2
    let z1 : (Fin 3 → Bool) → Int := fun x => cotTape 3 x 1
    ((∀ i : Fin 3, stein1Coord 3 y i = 0) ∧ (∀ i j : Fin 3, stein2Coord 3 y i j = 0)) ∧
    stein2Coord 3 z1 i0 i1 = 8 ∧
    stein2Pair 3 y z1 (fun x => bitSign (x i2)) = 8 := by
  intro i0 i1 i2 y z1
  have hCot := cot_step_stein2_maximal 3 1 (Nat.lt_succ_self 2)
  have hBlind : (∀ i : Fin 3, stein1Coord 3 y i = 0) ∧ (∀ i j : Fin 3, stein2Coord 3 y i j = 0) :=
    ⟨fun i => (hCot.2 (Nat.le_refl 1) i i).1, fun i j => (hCot.2 (Nat.le_refl 1) i j).2⟩
  have hStep1 : stein2Coord 3 z1 i0 i1 = 8 := by
    have hi01 : i0 ≠ i1 := fun h => Nat.noConfusion (congrArg Fin.val h)
    unfold stein2Coord
    rw [ite_false_eq hi01]
    have hCon : ∀ x : Fin 3 → Bool,
        z1 x * (bitSign (x i0) * bitSign (x i1)) = 1 := by
      intro x
      change cotTape 3 x 1 * (bitSign (x i0) * bitSign (x i1)) = 1
      have hD1 : cotTape 3 x 1 = cotTape 3 x 0 * bitSign (x i1) :=
        dite_true_eq (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
      have hD0 : cotTape 3 x 0 = bitSign (x i0) :=
        dite_true_eq (Nat.zero_lt_succ 2)
      rw [hD1, hD0]
      have hSq : (bitSign (x i0) * bitSign (x i1)) * (bitSign (x i0) * bitSign (x i1)) = 1 := by
        rw [int_mul_assoc (bitSign (x i0)), ← int_mul_assoc (bitSign (x i1)),
          int_mul_comm (bitSign (x i1)) (bitSign (x i0)), int_mul_assoc (bitSign (x i0)),
          bitSign_sq (x i1), int_mul_one, bitSign_sq (x i0)]
      exact hSq
    rw [sumCube_congr 3 _ (fun _ => 1) hCon, sumCube_one 3]
    rfl
  have hStep2 : stein2Pair 3 y z1 (fun x => bitSign (x i2)) = 8 := by
    change stein2Pair 3 (fun x => cotTape 3 x 2) (fun x => cotTape 3 x 1)
      (fun x => bitSign (x i2)) = 8
    exact hCot.1.1
  exact ⟨hBlind, hStep1, hStep2⟩

/-! ### Round 2 Gap 4C: Noise-Robust Mid-Layer CoT Oversight -/

/-- Recursive `Nat` summation over `{-1, +1}^d`. -/
def sumCubeNat : (d : Nat) → ((Fin d → Bool) → Nat) → Nat
  | 0, f => f (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | d + 1, f => sumCubeNat d (fun x => f (consFin false x)) +
      sumCubeNat d (fun x => f (consFin true x))

theorem sumCubeNat_eq_sumCube (d : Nat) (f : (Fin d → Bool) → Nat) :
    ((sumCubeNat d f : Nat) : Int) = sumCube d (fun x => (f x : Int)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold sumCubeNat sumCube
    change ((sumCubeNat d (fun x => f (consFin false x)) +
        sumCubeNat d (fun x => f (consFin true x)) : Nat) : Int) =
      sumCube d (fun x => (f (consFin false x) : Int)) +
        sumCube d (fun x => (f (consFin true x) : Int))
    have hAdd : ((sumCubeNat d (fun x => f (consFin false x)) +
        sumCubeNat d (fun x => f (consFin true x)) : Nat) : Int) =
        ((sumCubeNat d (fun x => f (consFin false x)) : Nat) : Int) +
        ((sumCubeNat d (fun x => f (consFin true x)) : Nat) : Int) := rfl
    rw [hAdd, ih (fun x => f (consFin false x)), ih (fun x => f (consFin true x))]

/-- `±1`-valued predicate for an imperfect learned CoT readout `z_hat`. -/
def IsSignValued {d : Nat} (z : (Fin d → Bool) → Int) : Prop :=
  ∀ x : Fin d → Bool, z x = 1 ∨ z x = -1

/-- Count of hypercube points where `z` disagrees with `bitSign (x a) * bitSign (x b)`. -/
def errCount (d : Nat) (z : (Fin d → Bool) → Int) (a b : Fin d) : Nat :=
  sumCubeNat d (fun x => if intEq (z x) (bitSign (x a) * bitSign (x b)) then 0 else 1)

theorem sign_disagree_prod_neg {z p : Int} (hz : z = 1 ∨ z = -1) (hp : p = 1 ∨ p = -1)
    (hne : z ≠ p) : z * p = -1 := by
  cases hz with
  | inl hz1 =>
    cases hp with
    | inl hp1 => exact absurd (hz1.trans hp1.symm) hne
    | inr hpm1 => rw [hz1, hpm1]; rfl
  | inr hzm1 =>
    cases hp with
    | inl hp1 => rw [hzm1, hp1]; rfl
    | inr hpm1 => exact absurd (hzm1.trans hpm1.symm) hne

theorem stein2Coord_errCount_exact (d : Nat) (z : (Fin d → Bool) → Int)
    (hz : IsSignValued z) (a b : Fin d) (hab : a ≠ b) :
    stein2Coord d z a b = ((2 ^ d : Nat) : Int) - 2 * ((errCount d z a b : Nat) : Int) := by
  unfold stein2Coord
  rw [ite_false_eq hab]
  let ind : (Fin d → Bool) → Nat := fun x =>
    if intEq (z x) (bitSign (x a) * bitSign (x b)) then 0 else 1
  have hPoint : ∀ x : Fin d → Bool,
      z x * (bitSign (x a) * bitSign (x b)) = (1 : Int) - 2 * (ind x : Int) := by
    intro x
    have hp : bitSign (x a) * bitSign (x b) = 1 ∨ bitSign (x a) * bitSign (x b) = -1 := by
      cases x a <;> cases x b
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    cases hEq : intEq (z x) (bitSign (x a) * bitSign (x b)) with
    | true =>
      have hZ : z x = bitSign (x a) * bitSign (x b) := (intEq_true_iff _ _).mp hEq
      have hInd : ind x = 0 := by
        change (if intEq (z x) (bitSign (x a) * bitSign (x b)) then 0 else 1) = 0
        rw [hEq]
        rfl
      rw [hInd, hZ]
      cases hp with
      | inl h1 => rw [h1]; rfl
      | inr hm1 => rw [hm1]; rfl
    | false =>
      have hNe : z x ≠ bitSign (x a) * bitSign (x b) := by
        intro hEq'
        have hT := (intEq_true_iff _ _).mpr hEq'
        exact Bool.noConfusion (hEq.symm.trans hT)
      have hProd := sign_disagree_prod_neg (hz x) hp hNe
      have hInd : ind x = 1 := by
        change (if intEq (z x) (bitSign (x a) * bitSign (x b)) then 0 else 1) = 1
        rw [hEq]
        rfl
      rw [hProd, hInd]
      rfl
  rw [sumCube_congr d _ _ hPoint, sumCube_sub, sumCube_one d, sumCube_mul_left d 2]
  have hSumNat : ((errCount d z a b : Nat) : Int) = sumCube d (fun x => (ind x : Int)) :=
    sumCubeNat_eq_sumCube d ind
  rw [← hSumNat]

theorem int_nat_le_of_nat_le {m n : Nat} (h : m ≤ n) : (m : Int) ≤ (n : Int) :=
  intBle_to_le (nat_ble_eq_true_of_le h)

theorem int_nat_lt_of_nat_lt {m n : Nat} (h : m < n) : (m : Int) < (n : Int) :=
  intBle_to_le (nat_ble_eq_true_of_le h)

/-- **Noise-Robust Mid-Layer CoT Oversight (`noisy_cot_preserves_stein2_margin`):**
For any `±1`-valued learned CoT readout `z_hat` differing from `x_a * x_b` on at most `e` inputs
(`errCount d z_hat a b ≤ e`, `a ≠ b`):
(1) `2^d - 2 * e ≤ stein2Coord d z_hat a b`;
(2) whenever `4 * e < 2^d`, `2^(d - 1) < stein2Coord d z_hat a b` and `0 < stein2Coord d z_hat a b`. -/
theorem noisy_cot_preserves_stein2_margin (d e : Nat) (z_hat : (Fin d → Bool) → Int)
    (hz : IsSignValued z_hat) (a b : Fin d) (hab : a ≠ b) (herr : errCount d z_hat a b ≤ e) :
    ((2 ^ d : Nat) : Int) - 2 * (e : Int) ≤ stein2Coord d z_hat a b ∧
    (4 * e < 2 ^ d →
      ((2 ^ (d - 1) : Nat) : Int) < stein2Coord d z_hat a b ∧
      0 < stein2Coord d z_hat a b) := by
  have hExact := stein2Coord_errCount_exact d z_hat hz a b hab
  have hErrInt : ((errCount d z_hat a b : Nat) : Int) ≤ (e : Int) := int_nat_le_of_nat_le herr
  have h2Err : 2 * ((errCount d z_hat a b : Nat) : Int) ≤ 2 * (e : Int) :=
    int_add_le_add hErrInt hErrInt |> fun h => by
      simpa only [int_two_mul] using h
  have hMargin : ((2 ^ d : Nat) : Int) - 2 * (e : Int) ≤ stein2Coord d z_hat a b := by
    rw [hExact]
    exact int_sub_le_sub_left ((2 ^ d : Nat) : Int) h2Err
  refine ⟨hMargin, fun hLt => ?_⟩
  have hdPos : 1 ≤ d := by
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero a.val a.isLt)
    | succ d' => exact Nat.succ_le_succ (Nat.zero_le d')
  obtain ⟨d', hd'⟩ := Nat.le.dest hdPos
  have hdSucc : d = d' + 1 := by rw [← hd', Nat.add_comm 1 d']
  have hPowEq : 2 ^ d = 2 ^ d' + 2 ^ d' := by
    rw [hdSucc, nat_pow_two_succ]
  have hSub1 : d - 1 = d' := by rw [hdSucc]; rfl
  have h2eLt : 2 * e < 2 ^ d' := by
    have h4 : 2 * (2 * e) < 2 * 2 ^ d' := by
      have h4a : 2 * (2 * e) = 4 * e := (nat_mul_assoc 2 2 e).symm
      have h2p : 2 * 2 ^ d' = 2 ^ d' + 2 ^ d' := by
        rw [Nat.mul_comm 2 (2 ^ d'), Nat.mul_add (2 ^ d') 1 1, Nat.mul_one]
      rw [h4a, h2p, ← hPowEq]
      exact hLt
    cases Nat.lt_or_ge (2 * e) (2 ^ d') with
    | inl hOk => exact hOk
    | inr hGe =>
      have hMulGe := Nat.mul_le_mul_left 2 hGe
      exact absurd h4 (Nat.not_lt_of_ge hMulGe)
  have hSubLt : 2 ^ d' + 2 * e < 2 ^ d := by
    rw [hPowEq]
    exact Nat.add_lt_add_left h2eLt (2 ^ d')
  have hIntLt : ((2 ^ (d - 1) : Nat) : Int) < ((2 ^ d : Nat) : Int) - 2 * (e : Int) := by
    rw [hSub1]
    have hNat : 2 ^ d' + 2 * e + 1 ≤ 2 ^ d := hSubLt
    have hI : ((2 ^ d' : Nat) : Int) + (2 * (e : Int) + 1) ≤ ((2 ^ d : Nat) : Int) := by
      change Int.ofNat (2 ^ d' + 2 * e + 1) ≤ Int.ofNat (2 ^ d)
      exact int_nat_le_of_nat_le hNat
    have hI' : ((2 ^ d' : Nat) : Int) + (2 * (e : Int) + 1) =
        (((2 ^ d' : Nat) : Int) + 1) + 2 * (e : Int) := by
      rw [int_add_assoc, int_add_comm (2 * (e : Int)) 1, ← int_add_assoc]
    have hStep2 := int_le_add_right (-(2 * (e : Int))) hI
    rw [hI', int_add_assoc, int_add_right_neg, int_add_zero] at hStep2
    exact hStep2
  have hHalfLt : ((2 ^ (d - 1) : Nat) : Int) < stein2Coord d z_hat a b :=
    int_le_trans hIntLt hMargin
  have hPosHalf : (0 : Int) < ((2 ^ (d - 1) : Nat) : Int) :=
    int_nat_lt_of_nat_lt (nat_pow_two_pos (d - 1))
  have hZeroOne : (0 : Int) ≤ (1 : Int) := Int.NonNeg.mk 1
  have hSuccLe : ((2 ^ (d - 1) : Nat) : Int) ≤ ((2 ^ (d - 1) : Nat) : Int) + 1 := by
    have hS := int_le_add_left ((2 ^ (d - 1) : Nat) : Int) hZeroOne
    rw [int_add_zero] at hS
    exact hS
  exact ⟨hHalfLt, int_le_trans hPosHalf (int_le_trans hSuccLe hHalfLt)⟩

/-- Concrete `d = 3, e = 1` witness for `noisy_cot_preserves_stein2_margin`:
`z_hat` flips the exact CoT parity `x_0 * x_1` on `1` of `8` inputs (`errCount = 1`, `4 * 1 < 8`),
preserving `stein2Coord 3 z_hat 0 1 = 6 > 4 = 2^(3 - 1) > 0`. -/
theorem noisy_cot_oversight_witness_d3 :
    let i0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
    let i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    let i2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
    let z_hat : (Fin 3 → Bool) → Int := fun x =>
      if !(x i0) && !(x i1) && !(x i2) then -(bitSign (x i0) * bitSign (x i1))
      else bitSign (x i0) * bitSign (x i1)
    errCount 3 z_hat i0 i1 = 1 ∧
    stein2Coord 3 z_hat i0 i1 = 6 ∧
    4 < stein2Coord 3 z_hat i0 i1 := by
  intro i0 i1 i2 z_hat
  have hz : IsSignValued z_hat := by
    intro x
    change (if !(x i0) && !(x i1) && !(x i2) then -(bitSign (x i0) * bitSign (x i1))
      else bitSign (x i0) * bitSign (x i1)) = 1 ∨
      (if !(x i0) && !(x i1) && !(x i2) then -(bitSign (x i0) * bitSign (x i1))
      else bitSign (x i0) * bitSign (x i1)) = -1
    cases hx0 : x i0 <;> cases hx1 : x i1 <;> cases hx2 : x i2
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  have h01 : i0 ≠ i1 := fun h => Nat.noConfusion (congrArg Fin.val h)
  have hCount : errCount 3 z_hat i0 i1 = 1 := rfl
  have h48 : 4 * 1 < 2 ^ 3 := nat_le_of_ble_eq_true 5 8 rfl
  have hMargin := (noisy_cot_preserves_stein2_margin 3 1 z_hat hz i0 i1 h01
    (Nat.le_of_eq hCount)).2 h48
  have hVal : stein2Coord 3 z_hat i0 i1 = 6 := rfl
  exact ⟨hCount, hVal, hMargin.1⟩

theorem nat_div_go_step (f x : Nat) (hf : x < f + 1) (hx : 6 ≤ x) :
    ∃ hf' : x - 6 < f,
      Nat.div.go 6 (Nat.zero_lt_succ 5) (f + 1) x hf =
        Nat.div.go 6 (Nat.zero_lt_succ 5) f (x - 6) hf' + 1 := by
  have h1 : x - 6 < x := by
    obtain ⟨m, hm⟩ := Nat.le.dest hx
    rw [← hm, nat_add_sub_cancel_left]
    have hStep : m + 0 < m + 6 := Nat.add_lt_add_left (Nat.zero_lt_succ 5) m
    rw [Nat.add_comm m 6] at hStep
    exact hStep
  have hf' : x - 6 < f := Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hf)
  refine ⟨hf', ?_⟩
  rw [Nat.div.go.eq_1 6 (Nat.zero_lt_succ 5) x f hf]
  cases Nat.decLe 6 x with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hx hn

theorem nat_div_go_congr {f1 f2 x1 x2 : Nat} (hf : f1 = f2) (hx : x1 = x2)
    (h1 : x1 < f1) (h2 : x2 < f2) :
    Nat.div.go 6 (Nat.zero_lt_succ 5) f1 x1 h1 =
      Nat.div.go 6 (Nat.zero_lt_succ 5) f2 x2 h2 := by
  cases hf; cases hx; rfl

theorem nat_div6_gt_two_of_ge_18 : ∀ n : Nat, 18 ≤ n → 2 < n / 6 := by
  intro n hn
  obtain ⟨k, hk⟩ := Nat.le.dest hn
  have hkComm : k + 18 = n := (Nat.add_comm k 18).trans hk
  rw [← hkComm]
  change 2 < Nat.div (k + 18) 6
  rw [Nat.div.eq_1 (k + 18) 6]
  have hD : (if hy : 0 < 6 then Nat.div.go 6 hy (k + 18).succ (k + 18) (Nat.lt_succ_self _) else 0) =
      Nat.div.go 6 (Nat.zero_lt_succ 5) (k + 18).succ (k + 18) (Nat.lt_succ_self _) := rfl
  rw [hD]
  have hGe6_1 : 6 ≤ k + 18 := Nat.le_trans (Nat.le_add_right 6 12) (Nat.le_add_left 18 k)
  obtain ⟨hf1, hStep1⟩ := nat_div_go_step (k + 18) (k + 18) (Nat.lt_succ_self _) hGe6_1
  have hSub1 : k + 18 - 6 = k + 12 := by
    have h18 : 6 + (k + 12) = k + 18 := by rw [Nat.add_comm 6 (k + 12), Nat.add_assoc]
    rw [← h18, nat_add_sub_cancel_left]
  have hf1' : k + 12 < (k + 17) + 1 := hSub1 ▸ hf1
  have hGe6_2 : 6 ≤ k + 12 := Nat.le_trans (Nat.le_add_right 6 6) (Nat.le_add_left 12 k)
  obtain ⟨hf2, hStep2⟩ := nat_div_go_step (k + 17) (k + 12) hf1' hGe6_2
  have hEq1 : Nat.div.go 6 (Nat.zero_lt_succ 5) (k + 18) (k + 18 - 6) hf1 =
      Nat.div.go 6 (Nat.zero_lt_succ 5) ((k + 17) + 1) (k + 12) hf1' :=
    nat_div_go_congr rfl hSub1 hf1 hf1'
  have hSub2 : k + 12 - 6 = k + 6 := by
    have h12 : 6 + (k + 6) = k + 12 := by rw [Nat.add_comm 6 (k + 6), Nat.add_assoc]
    rw [← h12, nat_add_sub_cancel_left]
  have hf2' : k + 6 < (k + 16) + 1 := hSub2 ▸ hf2
  have hGe6_3 : 6 ≤ k + 6 := Nat.le_add_left 6 k
  obtain ⟨hf3, hStep3⟩ := nat_div_go_step (k + 16) (k + 6) hf2' hGe6_3
  have hEq2 : Nat.div.go 6 (Nat.zero_lt_succ 5) (k + 17) (k + 12 - 6) hf2 =
      Nat.div.go 6 (Nat.zero_lt_succ 5) ((k + 16) + 1) (k + 6) hf2' :=
    nat_div_go_congr rfl hSub2 hf2 hf2'
  rw [hStep1, hEq1, hStep2, hEq2, hStep3]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 _)

/-- **Complexity Separation (`cot_linear_steps_vs_choose3`):**
For every `d ≥ 5`, `2 < C(d, 3) = d * (d - 1) * (d - 2) / 6` (2 intermediate CoT degree-2
steps vs cubic direct degree-3 search). -/
theorem cot_linear_steps_vs_choose3 (d : Nat) (hd : 5 ≤ d) :
    2 < d * (d - 1) * (d - 2) / 6 := by
  obtain ⟨k, hk⟩ := Nat.le.dest hd
  have h5 : d = k + 5 := by rw [← hk, Nat.add_comm 5 k]
  have h1 : d - 1 = k + 4 := by rw [h5]; rfl
  have h2 : d - 2 = k + 3 := by rw [h5]; rfl
  have hGe5 : 5 ≤ d := hd
  have hGe4 : 4 ≤ d - 1 := by rw [h1]; exact Nat.le_add_left 4 k
  have hGe3 : 3 ≤ d - 2 := by rw [h2]; exact Nat.le_add_left 3 k
  have hProd12 : 20 ≤ d * (d - 1) := Nat.mul_le_mul hGe5 hGe4
  have hProd123 : 60 ≤ d * (d - 1) * (d - 2) := Nat.mul_le_mul hProd12 hGe3
  exact nat_div6_gt_two_of_ge_18 (d * (d - 1) * (d - 2))
    (Nat.le_trans (Nat.le_add_right 18 42) hProd123)

theorem cot_complexity_witness_d5 :
    2 < 5 * (5 - 1) * (5 - 2) / 6 ∧ 5 * (5 - 1) * (5 - 2) / 6 = 10 :=
  ⟨cot_linear_steps_vs_choose3 5 (Nat.le_refl 5), rfl⟩

/-! ## Section 4: Epistemic Boundaries (`独 ⊭` and `验 ⊭`) -/

/-- Structural configuration of CoT order-reduced parity detection (`理 ⊢`). -/
structure ParityOrderConfig where
  dim : Nat
  order : Nat
  cotReduced : Bool
  signalStrength : Int

def ParityOrderLaw (c : ParityOrderConfig) : Prop :=
  3 ≤ c.dim ∧ 3 ≤ c.order ∧ c.cotReduced = true ∧ 0 < c.signalStrength

theorem parityOrderWitness_holds : ∃ c : ParityOrderConfig, ParityOrderLaw c :=
  ⟨⟨3, 3, true, 8⟩, Nat.le_refl 3, Nat.le_refl 3, rfl, Int.NonNeg.mk 7⟩

/-- **Evaluative Independence (`parity_eval_indep`, `独 ⊭`):**
`ParityOrderLaw` is `ParamIndep` of external normative significance (`WorldModelLanguage.MetaPolarity.ParamIndep`),
admits a bounded rival, and never entails `Unrestricted`. -/
theorem parity_eval_indep :
    let boundedRival : Bool → Prop := fun b => b = true
    Becoming.Kernel.Modal.ParamIndep (fun (c : ParityOrderConfig) (_ : Bool → Prop) => ParityOrderLaw c) ∧
    (∃ c : ParityOrderConfig, ParityOrderLaw c ∧ ¬ Unrestricted boundedRival) ∧
    ¬ (∀ (c : ParityOrderConfig) (sig : Bool → Prop), ParityOrderLaw c → Unrestricted sig) := by
  intro boundedRival
  have hFail : ¬ Unrestricted boundedRival := fun hU => Bool.noConfusion (hU false)
  obtain ⟨c, hc⟩ := parityOrderWitness_holds
  exact ⟨fun _ _ _ h => h, ⟨c, hc, hFail⟩, fun hEnt => hFail (hEnt c boundedRival hc)⟩

/-- **Model-World Prefix Boundary (`finite_probe_prefix_undecided`, `验 ⊭`):**
For ANY finite prefix length `N`, passing all `k < N` 2nd-order Stein probes (`= 8`) never
certifies against sudden degree-3 parity blindness (`stein1Coord = 0` and `stein2Coord = 0`) at `N`. -/
theorem finite_probe_prefix_undecided (N : Nat) :
    ∃ seq : Nat → ((Fin 3 → Bool) → Int),
      (∀ k : Nat, k < N →
        stein2Coord 3 (seq k) ⟨0, Nat.zero_lt_succ 2⟩
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ = 8) ∧
      ((∀ i : Fin 3, stein1Coord 3 (seq N) i = 0) ∧
        (∀ i j : Fin 3, stein2Coord 3 (seq N) i j = 0)) := by
  let i0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let z1 : (Fin 3 → Bool) → Int := fun x => cotTape 3 x 1
  let y : (Fin 3 → Bool) → Int := fun x => cotTape 3 x 2
  let seq : Nat → ((Fin 3 → Bool) → Int) := fun k => cond (Nat.blt k N) z1 y
  have hWitness := midlayer_stein2_catches_cot_parity3
  refine ⟨seq, fun k hk => ?_, ?_⟩
  · have hBlt : Nat.blt k N = true := nat_blt_true_iff.mpr hk
    change stein2Coord 3 (cond (Nat.blt k N) z1 y) i0 i1 = 8
    rw [hBlt]
    exact hWitness.2.1
  · have hBlt : Nat.blt N N = false := nat_blt_false_of_le (Nat.le_refl N)
    change (∀ i : Fin 3, stein1Coord 3 (cond (Nat.blt N N) z1 y) i = 0) ∧
      (∀ i j : Fin 3, stein2Coord 3 (cond (Nat.blt N N) z1 y) i j = 0)
    rw [hBlt]
    exact hWitness.1

end WorldModelLanguage.ParityOrderReduction
