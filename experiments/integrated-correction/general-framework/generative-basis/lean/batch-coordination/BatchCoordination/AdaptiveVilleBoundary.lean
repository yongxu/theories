/-!
# Adaptive EWMA-Ville Operational Oversight Boundary (`BatchCoordination.AdaptiveVilleBoundary`)

AI-written (Row `FC2`, 8 December 2026). Pure `Init`-only, `0`-axiom Lean 4 formalization
for `Row FC2` (`experiments/live-repo-oversight-dogfood-fc2/`), folded into `BatchCoordination`.

Proves two core structural laws with zero axioms (`0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, zero proof placeholders, `0` warnings):
1. **Predictable-Plugin Supermartingale Invariance & Finite-Horizon Ville Maximal Inequality:**
   For any predictable adaptive baseline `muHat : H → Nat` and predictable betting fraction
   `kappa : H → Nat` (`kappa h ≤ scale`), the bounded-mean betting factor
   `((scale - kappa h) * muHat h + kappa h * r x) / (scale * muHat h)` satisfies
   `E_{H0}[factor h | h] ≤ 1` whenever `E_{H0}[r | h] ≤ muHat h`. By finite-horizon induction,
   the stopped wealth process satisfies `expectedStopped ≤ 1` and Ville's maximal inequality
   `thresh * crossingMass ≤ 1` for arbitrary stopping thresholds `thresh` and predictable
   update rules `update : H → Obs → H`.
2. **Adaptation-Bandwidth Failure Wall (`drift_rate > adaptation_bandwidth`):**
   - Scaled EWMA updates obey the per-step slew bound `|nextEst - est| ≤ bandwidth`
     (`ewma_step_slew_le`, both for integer-rounded division and exact `QNonneg` EWMA).
   - When environmental drift exceeds `adaptation_bandwidth` (`drift > B`), tracking lag
     grows monotonically by `(drift - B) * t` (`drift_exceeds_bandwidth_lag`).
   - Under a downward regime shift leaving residual gap `rCluster + B * cutAt < est 0`,
     `rCluster < est t` holds for every `t ≤ cutAt`, forcing every Ville factor strictly
     below `1` and pinning the adaptive Ville CUSUM at `1`, delaying detection past `cutAt`
     (`downward_shift_blindness_wall`).
-/

namespace AdaptiveVilleBoundary

/-! ## 1. Axiom-Free Nat Arithmetic & Exact Nonnegative Rationals (`QNonneg`) -/

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Nat.mul_pos ha hb

theorem fc2_nat_mul_assoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, fc2_nat_mul_assoc a b c, Nat.mul_add]

theorem nat_mul_right_comm (a b c : Nat) : a * b * c = a * c * b := by
  rw [fc2_nat_mul_assoc, Nat.mul_comm b c, ← fc2_nat_mul_assoc]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← fc2_nat_mul_assoc, Nat.mul_comm a b, fc2_nat_mul_assoc]

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.decLe b a with
  | isFalse hNot => exact Nat.gt_of_not_le hNot
  | isTrue hBa =>
    exact False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_right c hBa))

theorem nat_mul_four_swap (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [fc2_nat_mul_assoc a b (c * d), nat_mul_left_comm b c d, ← fc2_nat_mul_assoc a c (b * d)]

theorem fc2_nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (fc2_nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))

theorem fc2_nat_sub_le : ∀ (a b : Nat), a - b ≤ a
  | a, 0 => Nat.le_refl a
  | 0, b + 1 => by
    rw [Nat.zero_sub]
    exact Nat.le_refl 0
  | a + 1, b + 1 => by
    rw [Nat.succ_sub_succ]
    exact Nat.le_trans (fc2_nat_sub_le a b) (Nat.le_succ a)

theorem fc2_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_sub_add_le_cancel {a b c : Nat} (h : a ≤ b) :
    (b - a) * c + a * c = b * c := by
  rw [← fc2_nat_add_mul, fc2_nat_sub_add_cancel b a h]

set_option genInjectivity false in
/-- Exact nonnegative rational `(num / den)` with `0 < den`, requiring zero axioms. -/
structure QNonneg where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace QNonneg

def one : QNonneg := ⟨1, 1, Nat.zero_lt_one⟩
def zero : QNonneg := ⟨0, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QNonneg := ⟨n, 1, Nat.zero_lt_one⟩

def le (a b : QNonneg) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : QNonneg) : Prop := a.num * b.den < b.num * a.den

def add (a b : QNonneg) : QNonneg :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, nat_mul_pos a.den_pos b.den_pos⟩

def mul (a b : QNonneg) : QNonneg :=
  ⟨a.num * b.num, a.den * b.den, nat_mul_pos a.den_pos b.den_pos⟩

def maxOne (a : QNonneg) : QNonneg :=
  match Nat.decLe a.num a.den with
  | isTrue _ => one
  | isFalse _ => a

theorem le_refl (a : QNonneg) : le a a := Nat.le_refl (a.num * a.den)

theorem le_trans {a b c : QNonneg} (hab : le a b) (hbc : le b c) : le a c := by
  dsimp only [le] at hab hbc ⊢
  have h1 : (a.num * c.den) * b.den ≤ (b.num * c.den) * a.den := by
    rw [nat_mul_right_comm a.num c.den b.den, nat_mul_right_comm b.num c.den a.den]
    exact Nat.mul_le_mul_right c.den hab
  have h2 : (b.num * c.den) * a.den ≤ (c.num * a.den) * b.den := by
    rw [nat_mul_right_comm c.num a.den b.den]
    exact Nat.mul_le_mul_right a.den hbc
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) b.den_pos

theorem le_of_lt {a b : QNonneg} (h : lt a b) : le a b := Nat.le_of_lt h

theorem not_le_of_lt {a b : QNonneg} (h : lt a b) : ¬ le b a :=
  Nat.not_le_of_gt h

theorem add_le_add {a b c d : QNonneg} (hac : le a c) (hbd : le b d) :
    le (add a b) (add c d) := by
  dsimp only [le, add] at hac hbd ⊢
  have hleft : (a.num * b.den) * (c.den * d.den) ≤ (c.num * d.den) * (a.den * b.den) := by
    calc (a.num * b.den) * (c.den * d.den)
        = (a.num * c.den) * (b.den * d.den) := nat_mul_four_swap a.num b.den c.den d.den
      _ ≤ (c.num * a.den) * (b.den * d.den) := Nat.mul_le_mul_right _ hac
      _ = (c.num * b.den) * (a.den * d.den) := nat_mul_four_swap c.num a.den b.den d.den
      _ = (c.num * b.den) * (d.den * a.den) := congrArg (c.num * b.den * ·) (Nat.mul_comm a.den d.den)
      _ = (c.num * d.den) * (b.den * a.den) := nat_mul_four_swap c.num b.den d.den a.den
      _ = (c.num * d.den) * (a.den * b.den) := congrArg (c.num * d.den * ·) (Nat.mul_comm b.den a.den)
  have hright : (b.num * a.den) * (c.den * d.den) ≤ (d.num * c.den) * (a.den * b.den) := by
    calc (b.num * a.den) * (c.den * d.den)
        = (b.num * d.den) * (a.den * c.den) := by
          calc (b.num * a.den) * (c.den * d.den)
              = (b.num * c.den) * (a.den * d.den) := nat_mul_four_swap b.num a.den c.den d.den
            _ = (b.num * c.den) * (d.den * a.den) := congrArg (b.num * c.den * ·) (Nat.mul_comm a.den d.den)
            _ = (b.num * d.den) * (c.den * a.den) := nat_mul_four_swap b.num c.den d.den a.den
            _ = (b.num * d.den) * (a.den * c.den) := congrArg (b.num * d.den * ·) (Nat.mul_comm c.den a.den)
      _ ≤ (d.num * b.den) * (a.den * c.den) := Nat.mul_le_mul_right _ hbd
      _ = (d.num * a.den) * (b.den * c.den) := nat_mul_four_swap d.num b.den a.den c.den
      _ = (d.num * a.den) * (c.den * b.den) := congrArg (d.num * a.den * ·) (Nat.mul_comm b.den c.den)
      _ = (d.num * c.den) * (a.den * b.den) := nat_mul_four_swap d.num a.den c.den b.den
  calc (a.num * b.den + b.num * a.den) * (c.den * d.den)
      = (a.num * b.den) * (c.den * d.den) + (b.num * a.den) * (c.den * d.den) := fc2_nat_add_mul _ _ _
    _ ≤ (c.num * d.den) * (a.den * b.den) + (d.num * c.den) * (a.den * b.den) := Nat.add_le_add hleft hright
    _ = (c.num * d.den + d.num * c.den) * (a.den * b.den) := (fc2_nat_add_mul _ _ _).symm

theorem mul_le_mul_left (c : QNonneg) {a b : QNonneg} (h : le a b) :
    le (mul c a) (mul c b) := by
  dsimp only [le, mul] at h ⊢
  calc (c.num * a.num) * (c.den * b.den)
      = (c.num * c.den) * (a.num * b.den) := nat_mul_four_swap c.num a.num c.den b.den
    _ ≤ (c.num * c.den) * (b.num * a.den) := Nat.mul_le_mul_left _ h
    _ = (c.num * b.num) * (c.den * a.den) := nat_mul_four_swap c.num c.den b.num a.den

theorem mul_le_mul_right (c : QNonneg) {a b : QNonneg} (h : le a b) :
    le (mul a c) (mul b c) := by
  dsimp only [le, mul] at h ⊢
  calc (a.num * c.num) * (b.den * c.den)
      = (a.num * b.den) * (c.num * c.den) := nat_mul_four_swap a.num c.num b.den c.den
    _ ≤ (b.num * a.den) * (c.num * c.den) := Nat.mul_le_mul_right _ h
    _ = (b.num * c.num) * (a.den * c.den) := nat_mul_four_swap b.num a.den c.num c.den

theorem mul_one_le (a : QNonneg) : le (mul a one) a := by
  dsimp only [le, mul, one]
  rw [Nat.mul_one, Nat.mul_one]
  exact Nat.le_refl _

theorem mul_comm_le (a b : QNonneg) : le (mul a b) (mul b a) := by
  dsimp only [le, mul]
  rw [Nat.mul_comm a.num b.num, Nat.mul_comm a.den b.den]
  exact Nat.le_refl _

theorem mul_assoc_le (a b c : QNonneg) : le (mul (mul a b) c) (mul a (mul b c)) := by
  dsimp only [le, mul]
  rw [fc2_nat_mul_assoc a.num b.num c.num, fc2_nat_mul_assoc a.den b.den c.den]
  exact Nat.le_refl _

theorem mul_assoc_le_symm (a b c : QNonneg) : le (mul a (mul b c)) (mul (mul a b) c) := by
  dsimp only [le, mul]
  rw [fc2_nat_mul_assoc a.num b.num c.num, fc2_nat_mul_assoc a.den b.den c.den]
  exact Nat.le_refl _

theorem maxOne_of_le_one {a : QNonneg} (h : le a one) : maxOne a = one := by
  dsimp only [le, one] at h
  rw [Nat.mul_one, Nat.one_mul] at h
  dsimp only [maxOne]
  cases hDec : Nat.decLe a.num a.den with
  | isTrue _ => rfl
  | isFalse hFalse => exact False.elim (hFalse h)

theorem mul_maxOne_le_one {a f : QNonneg} (ha : le a one) (hf : le f one) :
    le (maxOne (mul a f)) one := by
  have h1 : le (mul a f) (mul one f) := mul_le_mul_right f ha
  have h2 : le (mul one f) one := by
    dsimp only [le, mul, one]
    rw [Nat.one_mul, Nat.one_mul, Nat.mul_one, Nat.one_mul]
    dsimp only [le, one] at hf
    rw [Nat.mul_one, Nat.one_mul] at hf
    exact hf
  rw [maxOne_of_le_one (le_trans h1 h2)]
  exact le_refl one

end QNonneg

/-! ## 2. Nat Sums & Predictable-Plugin Supermartingale Invariance -/

def sumNat {Obs : Type} : List Obs → (Obs → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumNat xs f

theorem sumNat_congr {Obs : Type} (f g : Obs → Nat) :
    ∀ xs : List Obs, (∀ x, x ∈ xs → f x = g x) → sumNat xs f = sumNat xs g
  | [], _ => rfl
  | x :: xs, h => by
    dsimp only [sumNat]
    rw [h x (List.Mem.head xs), sumNat_congr f g xs (fun y hy => h y (List.Mem.tail x hy))]

theorem sumNat_add {Obs : Type} (f g : Obs → Nat) :
    ∀ xs : List Obs, sumNat xs (fun x => f x + g x) = sumNat xs f + sumNat xs g
  | [] => rfl
  | x :: xs => by
    dsimp only [sumNat]
    rw [sumNat_add f g xs, Nat.add_assoc, Nat.add_assoc]
    exact congrArg (f x + ·) (Nat.add_left_comm (g x) (sumNat xs f) (sumNat xs g))

theorem sumNat_mul_left {Obs : Type} (c : Nat) (f : Obs → Nat) :
    ∀ xs : List Obs, sumNat xs (fun x => c * f x) = c * sumNat xs f
  | [] => (Nat.mul_zero c).symm
  | x :: xs => by
    dsimp only [sumNat]
    rw [sumNat_mul_left c f xs, Nat.mul_add]

theorem sumNat_mul_right {Obs : Type} (c : Nat) (f : Obs → Nat) :
    ∀ xs : List Obs, sumNat xs (fun x => f x * c) = sumNat xs f * c
  | [] => (Nat.zero_mul c).symm
  | x :: xs => by
    dsimp only [sumNat]
    rw [sumNat_mul_right c f xs, fc2_nat_add_mul]

/-- Weighted `QNonneg` sum over a finite outcome list. -/
def qSum {Obs : Type} : List Obs → (Obs → QNonneg) → QNonneg
  | [], _ => QNonneg.zero
  | x :: xs, f => QNonneg.add (f x) (qSum xs f)

theorem qSum_le {Obs : Type} (f g : Obs → QNonneg) :
    ∀ xs : List Obs, (∀ x, x ∈ xs → QNonneg.le (f x) (g x)) →
      QNonneg.le (qSum xs f) (qSum xs g)
  | [], _ => QNonneg.le_refl QNonneg.zero
  | x :: xs, h =>
    QNonneg.add_le_add (h x (List.Mem.head xs))
      (qSum_le f g xs (fun y hy => h y (List.Mem.tail x hy)))

theorem q_distrib_step (c a b : QNonneg) :
    ((c.num * a.num) * (c.den * b.den) + (c.num * b.num) * (c.den * a.den)) *
      (c.den * (a.den * b.den)) =
    (c.num * (a.num * b.den + b.num * a.den)) *
      ((c.den * a.den) * (c.den * b.den)) := by
  have hLHS :
      ((c.num * a.num) * (c.den * b.den) + (c.num * b.num) * (c.den * a.den)) *
        (c.den * (a.den * b.den)) =
      ((c.num * a.num) * (c.den * b.den)) * (c.den * (a.den * b.den)) +
        ((c.num * b.num) * (c.den * a.den)) * (c.den * (a.den * b.den)) :=
    fc2_nat_add_mul _ _ _
  have ha :
      ((c.num * a.num) * (c.den * b.den)) * (c.den * (a.den * b.den)) =
      (c.num * (a.num * b.den)) * ((c.den * a.den) * (c.den * b.den)) := by
    calc ((c.num * a.num) * (c.den * b.den)) * (c.den * (a.den * b.den))
        = (c.num * a.num) * ((c.den * b.den) * (c.den * (a.den * b.den))) := fc2_nat_mul_assoc _ _ _
      _ = (c.num * a.num) * (b.den * ((c.den * c.den) * (a.den * b.den))) := by
          rw [nat_mul_four_swap c.den b.den c.den (a.den * b.den),
              nat_mul_left_comm (c.den * c.den) b.den (a.den * b.den)]
      _ = (c.num * (a.num * b.den)) * ((c.den * c.den) * (a.den * b.den)) := by
          rw [← fc2_nat_mul_assoc (c.num * a.num) b.den, fc2_nat_mul_assoc c.num a.num b.den]
      _ = (c.num * (a.num * b.den)) * ((c.den * a.den) * (c.den * b.den)) := by
          rw [nat_mul_four_swap c.den c.den a.den b.den]
  have hb :
      ((c.num * b.num) * (c.den * a.den)) * (c.den * (a.den * b.den)) =
      (c.num * (b.num * a.den)) * ((c.den * a.den) * (c.den * b.den)) := by
    calc ((c.num * b.num) * (c.den * a.den)) * (c.den * (a.den * b.den))
        = (c.num * b.num) * ((c.den * a.den) * (c.den * (a.den * b.den))) := fc2_nat_mul_assoc _ _ _
      _ = (c.num * b.num) * (a.den * ((c.den * c.den) * (a.den * b.den))) := by
          rw [nat_mul_four_swap c.den a.den c.den (a.den * b.den),
              nat_mul_left_comm (c.den * c.den) a.den (a.den * b.den)]
      _ = (c.num * (b.num * a.den)) * ((c.den * c.den) * (a.den * b.den)) := by
          rw [← fc2_nat_mul_assoc (c.num * b.num) a.den, fc2_nat_mul_assoc c.num b.num a.den]
      _ = (c.num * (b.num * a.den)) * ((c.den * a.den) * (c.den * b.den)) := by
          rw [nat_mul_four_swap c.den c.den a.den b.den]
  have hRHS :
      (c.num * (a.num * b.den) + c.num * (b.num * a.den)) * ((c.den * a.den) * (c.den * b.den)) =
      (c.num * (a.num * b.den + b.num * a.den)) * ((c.den * a.den) * (c.den * b.den)) := by
    rw [← Nat.mul_add c.num (a.num * b.den) (b.num * a.den)]
  calc ((c.num * a.num) * (c.den * b.den) + (c.num * b.num) * (c.den * a.den)) *
        (c.den * (a.den * b.den))
      = ((c.num * a.num) * (c.den * b.den)) * (c.den * (a.den * b.den)) +
        ((c.num * b.num) * (c.den * a.den)) * (c.den * (a.den * b.den)) := hLHS
    _ = (c.num * (a.num * b.den)) * ((c.den * a.den) * (c.den * b.den)) +
        (c.num * (b.num * a.den)) * ((c.den * a.den) * (c.den * b.den)) :=
        congrArg₂_add ha hb
    _ = (c.num * (a.num * b.den) + c.num * (b.num * a.den)) *
        ((c.den * a.den) * (c.den * b.den)) := (fc2_nat_add_mul _ _ _).symm
    _ = (c.num * (a.num * b.den + b.num * a.den)) * ((c.den * a.den) * (c.den * b.den)) := hRHS
where
  congrArg₂_add {x₁ x₂ y₁ y₂ : Nat} (hx : x₁ = x₂) (hy : y₁ = y₂) : x₁ + y₁ = x₂ + y₂ := by
    rw [hx, hy]

theorem qSum_mul_left {Obs : Type} (c : QNonneg) (f : Obs → QNonneg) :
    ∀ xs : List Obs,
      QNonneg.le (qSum xs (fun x => QNonneg.mul c (f x))) (QNonneg.mul c (qSum xs f))
  | [] => by
    dsimp only [qSum, QNonneg.le, QNonneg.mul, QNonneg.zero]
    rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | x :: xs => by
    have ih := qSum_mul_left c f xs
    have h1 : QNonneg.le
        (QNonneg.add (QNonneg.mul c (f x)) (qSum xs (fun y => QNonneg.mul c (f y))))
        (QNonneg.add (QNonneg.mul c (f x)) (QNonneg.mul c (qSum xs f))) :=
      QNonneg.add_le_add (QNonneg.le_refl _) ih
    have h2 : QNonneg.le
        (QNonneg.add (QNonneg.mul c (f x)) (QNonneg.mul c (qSum xs f)))
        (QNonneg.mul c (QNonneg.add (f x) (qSum xs f))) := by
      dsimp only [QNonneg.le, QNonneg.add, QNonneg.mul]
      rw [q_distrib_step c (f x) (qSum xs f)]
      exact Nat.le_refl _
    exact QNonneg.le_trans h1 h2

theorem mul_qSum_le {Obs : Type} (c : QNonneg) (f : Obs → QNonneg) :
    ∀ xs : List Obs,
      QNonneg.le (QNonneg.mul c (qSum xs f)) (qSum xs (fun x => QNonneg.mul c (f x)))
  | [] => by
    dsimp only [qSum, QNonneg.le, QNonneg.mul, QNonneg.zero]
    rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | x :: xs => by
    have ih := mul_qSum_le c f xs
    have h1 : QNonneg.le
        (QNonneg.mul c (QNonneg.add (f x) (qSum xs f)))
        (QNonneg.add (QNonneg.mul c (f x)) (QNonneg.mul c (qSum xs f))) := by
      dsimp only [QNonneg.le, QNonneg.add, QNonneg.mul]
      rw [q_distrib_step c (f x) (qSum xs f)]
      exact Nat.le_refl _
    have h2 : QNonneg.le
        (QNonneg.add (QNonneg.mul c (f x)) (QNonneg.mul c (qSum xs f)))
        (QNonneg.add (QNonneg.mul c (f x)) (qSum xs (fun y => QNonneg.mul c (f y)))) :=
      QNonneg.add_le_add (QNonneg.le_refl _) ih
    exact QNonneg.le_trans h1 h2

theorem qSum_ofNat_div_le {Obs : Type} (w : Obs → Nat) (v : Obs → Nat)
    (denW denV : Nat) (hdW : 0 < denW) (hdV : 0 < denV) :
    ∀ xs : List Obs,
      QNonneg.le
        (qSum xs (fun x => ⟨w x * v x, denW * denV, nat_mul_pos hdW hdV⟩))
        ⟨sumNat xs (fun x => w x * v x), denW * denV, nat_mul_pos hdW hdV⟩
  | [] => by
    dsimp only [qSum, sumNat, QNonneg.le, QNonneg.zero]
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | x :: xs => by
    have ih := qSum_ofNat_div_le w v denW denV hdW hdV xs
    have h1 := QNonneg.add_le_add (QNonneg.le_refl ⟨w x * v x, denW * denV, nat_mul_pos hdW hdV⟩) ih
    have h2 : QNonneg.le
        (QNonneg.add ⟨w x * v x, denW * denV, nat_mul_pos hdW hdV⟩
          ⟨sumNat xs (fun y => w y * v y), denW * denV, nat_mul_pos hdW hdV⟩)
        ⟨w x * v x + sumNat xs (fun y => w y * v y), denW * denV, nat_mul_pos hdW hdV⟩ := by
      dsimp only [QNonneg.le, QNonneg.add]
      rw [← fc2_nat_add_mul, fc2_nat_mul_assoc (w x * v x + sumNat xs (fun y => w y * v y)) (denW * denV)]
      exact Nat.le_refl _
    exact QNonneg.le_trans h1 h2

set_option genInjectivity false in
/-- A predictable adaptive Ville betting plugin over history state `H` and outcome `Obs`. -/
structure PredictableVillePlugin (H Obs : Type) where
  outcomes : List Obs
  weight : H → Obs → Nat
  totalWeight : H → Nat
  totalWeight_pos : ∀ h, 0 < totalWeight h
  weight_sum_le : ∀ h, sumNat outcomes (weight h) ≤ totalWeight h
  r : Obs → Nat
  scale : Nat
  scale_pos : 0 < scale
  muHat : H → Nat
  muHat_pos : ∀ h, 0 < muHat h
  kappa : H → Nat
  kappa_le_scale : ∀ h, kappa h ≤ scale
  update : H → Obs → H

/-- Predictable step factor numerator: `(scale - kappa h) * muHat h + kappa h * r x`. -/
def stepFactorNum {H Obs : Type} (P : PredictableVillePlugin H Obs) (h : H) (x : Obs) : Nat :=
  (P.scale - P.kappa h) * P.muHat h + P.kappa h * P.r x

/-- Predictable step factor in `QNonneg`: `stepFactorNum h x / (scale * muHat h)`. -/
def stepFactor {H Obs : Type} (P : PredictableVillePlugin H Obs) (h : H) (x : Obs) : QNonneg :=
  ⟨stepFactorNum P h x, P.scale * P.muHat h, nat_mul_pos P.scale_pos (P.muHat_pos h)⟩

/-- Normalized conditional null probability `weight h x / totalWeight h`. -/
def nullProb {H Obs : Type} (P : PredictableVillePlugin H Obs) (h : H) (x : Obs) : QNonneg :=
  ⟨P.weight h x, P.totalWeight h, P.totalWeight_pos h⟩

/-- **Theorem 1 (Predictable-Plugin Step Supermartingale Invariance):**
If conditional null expectation at state `h` satisfies `E_{H0}[r | h] ≤ muHat h`,
then the adaptive predictable Ville factor satisfies `E_{H0}[stepFactor h | h] ≤ 1`. -/
theorem predictable_step_supermartingale {H Obs : Type}
    (P : PredictableVillePlugin H Obs) (h : H)
    (hNull : sumNat P.outcomes (fun x => P.weight h x * P.r x) ≤
             P.totalWeight h * P.muHat h) :
    QNonneg.le
      (qSum P.outcomes (fun x => QNonneg.mul (nullProb P h x) (stepFactor P h x)))
      QNonneg.one := by
  have hNumSum :
      sumNat P.outcomes (fun x => P.weight h x * stepFactorNum P h x) ≤
        P.totalWeight h * (P.scale * P.muHat h) := by
    have hEq1 :
        sumNat P.outcomes (fun x => P.weight h x * stepFactorNum P h x) =
          sumNat P.outcomes (fun x => P.weight h x * ((P.scale - P.kappa h) * P.muHat h) +
            P.kappa h * (P.weight h x * P.r x)) := by
      apply sumNat_congr
      intro x _
      dsimp only [stepFactorNum]
      rw [Nat.mul_add, nat_mul_left_comm (P.weight h x) (P.kappa h) (P.r x)]
    rw [hEq1, sumNat_add, sumNat_mul_right, sumNat_mul_left]
    have hPart1 :
        sumNat P.outcomes (P.weight h) * ((P.scale - P.kappa h) * P.muHat h) ≤
          P.totalWeight h * ((P.scale - P.kappa h) * P.muHat h) :=
      Nat.mul_le_mul_right _ (P.weight_sum_le h)
    have hPart2 :
        P.kappa h * sumNat P.outcomes (fun x => P.weight h x * P.r x) ≤
          P.kappa h * (P.totalWeight h * P.muHat h) :=
      Nat.mul_le_mul_left _ hNull
    calc sumNat P.outcomes (P.weight h) * ((P.scale - P.kappa h) * P.muHat h) +
          P.kappa h * sumNat P.outcomes (fun x => P.weight h x * P.r x)
        ≤ P.totalWeight h * ((P.scale - P.kappa h) * P.muHat h) +
          P.kappa h * (P.totalWeight h * P.muHat h) := Nat.add_le_add hPart1 hPart2
      _ = P.totalWeight h * ((P.scale - P.kappa h) * P.muHat h + P.kappa h * P.muHat h) := by
          rw [Nat.mul_add, nat_mul_left_comm (P.kappa h) (P.totalWeight h) (P.muHat h)]
      _ = P.totalWeight h * (P.scale * P.muHat h) := by
          rw [nat_sub_add_le_cancel (P.kappa_le_scale h)]
  have hQSum :=
    qSum_ofNat_div_le (P.weight h) (stepFactorNum P h) (P.totalWeight h) (P.scale * P.muHat h)
      (P.totalWeight_pos h) (nat_mul_pos P.scale_pos (P.muHat_pos h)) P.outcomes
  have hBound :
      QNonneg.le
        ⟨sumNat P.outcomes (fun x => P.weight h x * stepFactorNum P h x),
         P.totalWeight h * (P.scale * P.muHat h),
         nat_mul_pos (P.totalWeight_pos h) (nat_mul_pos P.scale_pos (P.muHat_pos h))⟩
        QNonneg.one := by
    dsimp only [QNonneg.le, QNonneg.one]
    rw [Nat.mul_one, Nat.one_mul]
    exact hNumSum
  exact QNonneg.le_trans hQSum hBound

/-- Expected stopped wealth at horizon `n` starting from history `h` and wealth `cur`,
stopping whenever `thresh ≤ cur`. -/
def expectedStopped {H Obs : Type} (P : PredictableVillePlugin H Obs) (thresh : Nat) :
    Nat → H → QNonneg → QNonneg
  | 0, _, cur => cur
  | n + 1, h, cur =>
    match Nat.decLe (thresh * cur.den) cur.num with
    | isTrue _ => cur
    | isFalse _ => qSum P.outcomes (fun x =>
      QNonneg.mul (nullProb P h x)
        (expectedStopped P thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x))))

/-- Exact null probability mass of paths within horizon `n` crossing `thresh` at some `t ≤ n`. -/
def crossingMass {H Obs : Type} (P : PredictableVillePlugin H Obs) (thresh : Nat) :
    Nat → H → QNonneg → QNonneg
  | 0, _, cur =>
    match Nat.decLe (thresh * cur.den) cur.num with
    | isTrue _ => QNonneg.one
    | isFalse _ => QNonneg.zero
  | n + 1, h, cur =>
    match Nat.decLe (thresh * cur.den) cur.num with
    | isTrue _ => QNonneg.one
    | isFalse _ => qSum P.outcomes (fun x =>
      QNonneg.mul (nullProb P h x)
        (crossingMass P thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x))))

/-- **Theorem 2 (Finite-Horizon Stopped Supermartingale Invariance):**
For any predictable plugin satisfying `E_{H0}[r | h] ≤ muHat h` at every state `h`,
`expectedStopped P thresh n h cur ≤ cur`. -/
theorem stopped_supermartingale_le {H Obs : Type} (P : PredictableVillePlugin H Obs)
    (hNullAll : ∀ h, sumNat P.outcomes (fun x => P.weight h x * P.r x) ≤
                     P.totalWeight h * P.muHat h)
    (thresh : Nat) :
    ∀ (n : Nat) (h : H) (cur : QNonneg),
      QNonneg.le (expectedStopped P thresh n h cur) cur
  | 0, _, cur => QNonneg.le_refl cur
  | n + 1, h, cur => by
    dsimp only [expectedStopped]
    cases Nat.decLe (thresh * cur.den) cur.num with
    | isTrue _ => exact QNonneg.le_refl cur
    | isFalse _ =>
      have hStep :
          QNonneg.le
            (qSum P.outcomes (fun x =>
              QNonneg.mul (nullProb P h x)
                (expectedStopped P thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x)))))
            (qSum P.outcomes (fun x =>
              QNonneg.mul (nullProb P h x) (QNonneg.mul cur (stepFactor P h x)))) := by
        apply qSum_le
        intro x _
        exact QNonneg.mul_le_mul_left _
          (stopped_supermartingale_le P hNullAll thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x)))
      have hSwap :
          QNonneg.le
            (qSum P.outcomes (fun x =>
              QNonneg.mul (nullProb P h x) (QNonneg.mul cur (stepFactor P h x))))
            (qSum P.outcomes (fun x =>
              QNonneg.mul cur (QNonneg.mul (nullProb P h x) (stepFactor P h x)))) := by
        apply qSum_le
        intro x _
        exact QNonneg.le_trans (QNonneg.mul_assoc_le_symm _ _ _)
          (QNonneg.le_trans (QNonneg.mul_le_mul_right _ (QNonneg.mul_comm_le _ _))
            (QNonneg.mul_assoc_le _ _ _))
      have hFactorOut := qSum_mul_left cur (fun x => QNonneg.mul (nullProb P h x) (stepFactor P h x)) P.outcomes
      have hOne := QNonneg.mul_le_mul_left cur (predictable_step_supermartingale P h (hNullAll h))
      exact QNonneg.le_trans hStep
        (QNonneg.le_trans hSwap
          (QNonneg.le_trans hFactorOut (QNonneg.le_trans hOne (QNonneg.mul_one_le cur))))

theorem thresh_mul_crossingMass_le_expectedStopped {H Obs : Type}
    (P : PredictableVillePlugin H Obs) (thresh : Nat) :
    ∀ (n : Nat) (h : H) (cur : QNonneg),
      QNonneg.le (QNonneg.mul (QNonneg.ofNat thresh) (crossingMass P thresh n h cur))
        (expectedStopped P thresh n h cur)
  | 0, _, cur => by
    dsimp only [crossingMass, expectedStopped]
    cases Nat.decLe (thresh * cur.den) cur.num with
    | isTrue hStop =>
      dsimp only [QNonneg.le, QNonneg.mul, QNonneg.ofNat, QNonneg.one]
      rw [Nat.mul_one, Nat.mul_one]
      exact hStop
    | isFalse _ =>
      dsimp only [QNonneg.le, QNonneg.mul, QNonneg.ofNat, QNonneg.zero]
      rw [Nat.mul_zero, Nat.zero_mul]
      exact Nat.zero_le _
  | n + 1, h, cur => by
    dsimp only [crossingMass, expectedStopped]
    cases Nat.decLe (thresh * cur.den) cur.num with
    | isTrue hStop =>
      dsimp only [QNonneg.le, QNonneg.mul, QNonneg.ofNat, QNonneg.one]
      rw [Nat.mul_one, Nat.mul_one]
      exact hStop
    | isFalse _ =>
      have hDist := mul_qSum_le (QNonneg.ofNat thresh)
        (fun x => QNonneg.mul (nullProb P h x)
          (crossingMass P thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x))))
        P.outcomes
      have hSwap :
          QNonneg.le
            (qSum P.outcomes (fun x => QNonneg.mul (QNonneg.ofNat thresh)
              (QNonneg.mul (nullProb P h x)
                (crossingMass P thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x))))))
            (qSum P.outcomes (fun x => QNonneg.mul (nullProb P h x)
              (QNonneg.mul (QNonneg.ofNat thresh)
                (crossingMass P thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x)))))) := by
        apply qSum_le
        intro x _
        exact QNonneg.le_trans (QNonneg.mul_assoc_le_symm _ _ _)
          (QNonneg.le_trans (QNonneg.mul_le_mul_right _ (QNonneg.mul_comm_le _ _))
            (QNonneg.mul_assoc_le _ _ _))
      have hIH :
          QNonneg.le
            (qSum P.outcomes (fun x => QNonneg.mul (nullProb P h x)
              (QNonneg.mul (QNonneg.ofNat thresh)
                (crossingMass P thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x))))))
            (qSum P.outcomes (fun x => QNonneg.mul (nullProb P h x)
              (expectedStopped P thresh n (P.update h x) (QNonneg.mul cur (stepFactor P h x))))) := by
        apply qSum_le
        intro x _
        exact QNonneg.mul_le_mul_left _
          (thresh_mul_crossingMass_le_expectedStopped P thresh n (P.update h x)
            (QNonneg.mul cur (stepFactor P h x)))
      exact QNonneg.le_trans hDist (QNonneg.le_trans hSwap hIH)

/-- **Theorem 3 (Anytime-Valid Finite-Horizon Ville Maximal Inequality for Predictable Plugins):**
Starting from `QNonneg.one`, for any predictable plugin satisfying `E_{H0}[r | h] ≤ muHat h`,
any horizon `n`, and any threshold `thresh`:
`thresh * crossingMass P thresh n h0 QNonneg.one ≤ 1` (`Pr_{H0}(∃ t ≤ n, E_t ≥ thresh) ≤ 1/thresh`). -/
theorem ville_maximal_inequality {H Obs : Type} (P : PredictableVillePlugin H Obs)
    (hNullAll : ∀ h, sumNat P.outcomes (fun x => P.weight h x * P.r x) ≤
                     P.totalWeight h * P.muHat h)
    (thresh n : Nat) (h0 : H) :
    QNonneg.le
      (QNonneg.mul (QNonneg.ofNat thresh) (crossingMass P thresh n h0 QNonneg.one))
      QNonneg.one :=
  QNonneg.le_trans
    (thresh_mul_crossingMass_le_expectedStopped P thresh n h0 QNonneg.one)
    (stopped_supermartingale_le P hNullAll thresh n h0 QNonneg.one)

/-! ## 3. Adaptation-Bandwidth Failure Wall (`drift_rate > adaptation_bandwidth`) -/

/-- Any integer-scaled EWMA update `nextEst` satisfying the Euclidean division interval
`nextEst * D ≤ (D - B) * est + B * obs < (nextEst + 1) * D` obeys the per-step
slew bound `|nextEst - est| ≤ B` whenever `B ≤ D`, `est ≤ D`, and `obs ≤ D`. -/
theorem ewma_step_slew_le (D B est obs nextEst : Nat) (hD : 0 < D)
    (hBD : B ≤ D) (hEst : est ≤ D) (hObs : obs ≤ D)
    (hLower : nextEst * D ≤ (D - B) * est + B * obs)
    (hUpper : (D - B) * est + B * obs < nextEst * D + D) :
    est ≤ nextEst + B ∧ nextEst ≤ est + B := by
  have hLow : est * D ≤ ((D - B) * est + B * obs) + B * D := by
    have hSplit : est * D = (D - B) * est + B * est := by
      rw [Nat.mul_comm est D, ← nat_sub_add_le_cancel hBD]
    have hStep1 : (D - B) * est + B * est ≤ (D - B) * est + B * D :=
      Nat.add_le_add_left (Nat.mul_le_mul_left B hEst) _
    have hStep2 : (D - B) * est + B * D ≤ ((D - B) * est + B * obs) + B * D :=
      Nat.add_le_add_right (Nat.le_add_right ((D - B) * est) (B * obs)) (B * D)
    exact Nat.le_trans (hSplit ▸ hStep1) hStep2
  have hHigh : (D - B) * est + B * obs ≤ (est + B) * D := by
    calc (D - B) * est + B * obs
        ≤ D * est + B * D :=
          Nat.add_le_add (Nat.mul_le_mul_right est (fc2_nat_sub_le D B)) (Nat.mul_le_mul_left B hObs)
      _ = est * D + B * D := by rw [Nat.mul_comm D est]
      _ = (est + B) * D := (fc2_nat_add_mul est B D).symm
  have hDiv1 : est ≤ nextEst + B := by
    have hStep : ((D - B) * est + B * obs) + B * D < (nextEst * D + D) + B * D :=
      Nat.add_lt_add_right hUpper (B * D)
    have hSum : (nextEst * D + D) + B * D = (nextEst + B + 1) * D := by
      rw [fc2_nat_add_mul, fc2_nat_add_mul, Nat.one_mul, Nat.add_assoc,
          Nat.add_comm D (B * D), ← Nat.add_assoc]
    have hMul : est * D < (nextEst + B + 1) * D :=
      Nat.lt_of_le_of_lt hLow (hSum ▸ hStep)
    exact Nat.le_of_lt_succ (nat_lt_of_mul_lt_mul_right hMul)
  have hDiv2 : nextEst ≤ est + B := by
    have hMul : nextEst * D ≤ (est + B) * D := Nat.le_trans hLower hHigh
    exact Nat.le_of_mul_le_mul_right hMul hD
  exact ⟨hDiv1, hDiv2⟩

/-- Exact rational EWMA step `((D - B) * est + B * obs) / D` also satisfies `|nextEst - est| ≤ B`
in `QNonneg`. -/
theorem ewma_qnonneg_slew_le (D B est obs : Nat) (hD : 0 < D)
    (hBD : B ≤ D) (hEst : est ≤ D) (hObs : obs ≤ D) :
    let nextQ : QNonneg := ⟨(D - B) * est + B * obs, D, hD⟩
    QNonneg.le (QNonneg.ofNat est) (QNonneg.add nextQ (QNonneg.ofNat B)) ∧
    QNonneg.le nextQ (QNonneg.ofNat (est + B)) := by
  intro nextQ
  have h1 : QNonneg.le (QNonneg.ofNat est) (QNonneg.add nextQ (QNonneg.ofNat B)) := by
    dsimp only [QNonneg.le, QNonneg.add, QNonneg.ofNat, nextQ]
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_one]
    have hSplit : est * D = (D - B) * est + B * est := by
      rw [Nat.mul_comm est D, ← nat_sub_add_le_cancel hBD]
    have hStep1 : (D - B) * est + B * est ≤ (D - B) * est + B * D :=
      Nat.add_le_add_left (Nat.mul_le_mul_left B hEst) _
    have hStep2 : (D - B) * est + B * D ≤ ((D - B) * est + B * obs) + B * D :=
      Nat.add_le_add_right (Nat.le_add_right ((D - B) * est) (B * obs)) (B * D)
    exact Nat.le_trans (hSplit ▸ hStep1) hStep2
  have h2 : QNonneg.le nextQ (QNonneg.ofNat (est + B)) := by
    dsimp only [QNonneg.le, QNonneg.ofNat, nextQ]
    rw [Nat.mul_one]
    calc (D - B) * est + B * obs
        ≤ D * est + B * D :=
          Nat.add_le_add (Nat.mul_le_mul_right est (fc2_nat_sub_le D B)) (Nat.mul_le_mul_left B hObs)
      _ = est * D + B * D := by rw [Nat.mul_comm D est]
      _ = (est + B) * D := (fc2_nat_add_mul est B D).symm
  exact ⟨h1, h2⟩

/-- **Theorem 4 (Drift-Exceeds-Bandwidth Tracking Lag Wall):**
If tracker `est` has upward bandwidth `B` (`est (t+1) ≤ est t + B`) while `target`
drifts upward at `drift ≥ B` (`target t + drift ≤ target (t+1)`), then tracking lag
grows monotonically by `(drift - B) * t`. -/
theorem drift_exceeds_bandwidth_lag (est target : Nat → Nat) (B drift gap : Nat)
    (hBand : ∀ t, est (t + 1) ≤ est t + B)
    (hDrift : ∀ t, target t + drift ≤ target (t + 1))
    (hOver : B ≤ drift)
    (hInit : est 0 + gap ≤ target 0) :
    ∀ t, est t + gap + (drift - B) * t ≤ target t
  | 0 => by
    rw [Nat.mul_zero, Nat.add_zero]
    exact hInit
  | t + 1 => by
    have ih := drift_exceeds_bandwidth_lag est target B drift gap hBand hDrift hOver hInit t
    calc est (t + 1) + gap + (drift - B) * (t + 1)
        = est (t + 1) + gap + ((drift - B) * t + (drift - B)) := by
          rw [Nat.mul_succ]
      _ ≤ (est t + B) + gap + ((drift - B) * t + (drift - B)) :=
          Nat.add_le_add_right (Nat.add_le_add_right (hBand t) gap) _
      _ = (est t + gap + (drift - B) * t) + (B + (drift - B)) := by
          rw [Nat.add_assoc (est t) B gap, Nat.add_comm B gap, ← Nat.add_assoc (est t) gap B,
              Nat.add_assoc (est t + gap) B _, Nat.add_comm B ((drift - B) * t + (drift - B)),
              Nat.add_assoc ((drift - B) * t) (drift - B) B, Nat.add_comm (drift - B) B,
              ← Nat.add_assoc (est t + gap) ((drift - B) * t) (B + (drift - B)),
              ← Nat.add_assoc (est t + gap + (drift - B) * t)]
      _ = (est t + gap + (drift - B) * t) + drift := by
          rw [Nat.add_comm B (drift - B), fc2_nat_sub_add_cancel drift B hOver]
      _ ≤ target t + drift := Nat.add_le_add_right ih drift
      _ ≤ target (t + 1) := hDrift t

/-- Lower bound on a downward-adapting baseline with per-step bandwidth `B`. -/
theorem bounded_downward_decay (est : Nat → Nat) (B : Nat)
    (hDown : ∀ t, est t ≤ est (t + 1) + B) :
    ∀ t, est 0 ≤ est t + B * t
  | 0 => by
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.le_refl _
  | t + 1 => by
    have ih := bounded_downward_decay est B hDown t
    calc est 0
        ≤ est t + B * t := ih
      _ ≤ (est (t + 1) + B) + B * t := Nat.add_le_add_right (hDown t) (B * t)
      _ = est (t + 1) + (B * t + B) := by
          rw [Nat.add_assoc, Nat.add_comm B (B * t)]
      _ = est (t + 1) + B * (t + 1) := by rw [Nat.mul_succ]

/-- Whenever `rCluster ≤ muHat`, the bounded-mean Ville step factor is `≤ 1`. -/
theorem stepFactor_le_one_of_le (scale muHat kappa rCluster : Nat)
    (hScale : 0 < scale) (hMu : 0 < muHat) (hKap : kappa ≤ scale)
    (hLe : rCluster ≤ muHat) :
    QNonneg.le
      ⟨(scale - kappa) * muHat + kappa * rCluster, scale * muHat, nat_mul_pos hScale hMu⟩
      QNonneg.one := by
  dsimp only [QNonneg.le, QNonneg.one]
  rw [Nat.mul_one, Nat.one_mul]
  calc (scale - kappa) * muHat + kappa * rCluster
      ≤ (scale - kappa) * muHat + kappa * muHat :=
        Nat.add_le_add_left (Nat.mul_le_mul_left kappa hLe) _
    _ = scale * muHat := nat_sub_add_le_cancel hKap

/-- Adaptive Ville e-CUSUM sequence under cluster input `rCluster` with baseline `est t`. -/
def adaptiveCusumAt (est kappa : Nat → Nat) (hEstPos : ∀ t, 0 < est t)
    (scale : Nat) (hScalePos : 0 < scale) (rCluster : Nat) : Nat → QNonneg
  | 0 => QNonneg.one
  | t + 1 =>
    let cur := adaptiveCusumAt est kappa hEstPos scale hScalePos rCluster t
    let fac : QNonneg :=
      ⟨(scale - kappa t) * est t + kappa t * rCluster,
       scale * est t,
       nat_mul_pos hScalePos (hEstPos t)⟩
    QNonneg.maxOne (QNonneg.mul cur fac)

/-- **Theorem 5 (Downward-Shift Adaptation-Bandwidth Blindness Wall):**
If a downward regime shift leaves initial baseline gap `rCluster + B * cutAt < est 0`
above cluster stress `rCluster`, and the baseline adapts downward by at most `B` per step
(`est t ≤ est (t+1) + B`), then for ALL `t ≤ cutAt`:
1. `rCluster < est t` (the baseline stays strictly above the cluster through `cutAt`),
2. `adaptiveCusumAt ... t ≤ 1` (e-CUSUM cannot grow), and
3. For any detection threshold `1 < thresh`, detection is strictly delayed past `cutAt`. -/
theorem downward_shift_blindness_wall (est kappa : Nat → Nat) (hEstPos : ∀ t, 0 < est t)
    (scale : Nat) (hScalePos : 0 < scale) (hKap : ∀ t, kappa t ≤ scale)
    (B cutAt rCluster thresh : Nat)
    (hDown : ∀ t, est t ≤ est (t + 1) + B)
    (hGap : rCluster + B * cutAt < est 0)
    (hThresh : 1 < thresh) :
    ∀ t, t ≤ cutAt →
      rCluster < est t ∧
      QNonneg.le (adaptiveCusumAt est kappa hEstPos scale hScalePos rCluster t) QNonneg.one ∧
      ¬ QNonneg.le (QNonneg.ofNat thresh)
          (adaptiveCusumAt est kappa hEstPos scale hScalePos rCluster t) := by
  have hBaseLag : ∀ s, s ≤ cutAt → rCluster < est s := by
    intro s hs
    have hDec := bounded_downward_decay est B hDown s
    have hMon : B * s ≤ B * cutAt := Nat.mul_le_mul_left B hs
    have hSum : rCluster + B * s < est s + B * s :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left hMon rCluster) hGap) hDec
    exact Nat.lt_of_add_lt_add_right hSum
  have hCusumOne : ∀ t, t ≤ cutAt →
      QNonneg.le (adaptiveCusumAt est kappa hEstPos scale hScalePos rCluster t) QNonneg.one := by
    intro t
    induction t with
    | zero =>
      intro _
      exact QNonneg.le_refl QNonneg.one
    | succ s ih =>
      intro hs
      have hsLe : s ≤ cutAt := Nat.le_trans (Nat.le_succ s) hs
      have hPrev := ih hsLe
      have hLt := hBaseLag s hsLe
      have hFac := stepFactor_le_one_of_le scale (est s) (kappa s) rCluster
        hScalePos (hEstPos s) (hKap s) (Nat.le_of_lt hLt)
      exact QNonneg.mul_maxOne_le_one hPrev hFac
  intro t ht
  have hLt := hBaseLag t ht
  have hOne := hCusumOne t ht
  have hNoCross :
      ¬ QNonneg.le (QNonneg.ofNat thresh)
          (adaptiveCusumAt est kappa hEstPos scale hScalePos rCluster t) := by
    intro hCross
    have hTrans := QNonneg.le_trans hCross hOne
    dsimp only [QNonneg.le, QNonneg.ofNat, QNonneg.one] at hTrans
    rw [Nat.mul_one, Nat.one_mul] at hTrans
    exact Nat.not_le_of_gt hThresh hTrans
  exact ⟨hLt, hOne, hNoCross⟩

end AdaptiveVilleBoundary

#print axioms AdaptiveVilleBoundary.predictable_step_supermartingale
#print axioms AdaptiveVilleBoundary.stopped_supermartingale_le
#print axioms AdaptiveVilleBoundary.ville_maximal_inequality
#print axioms AdaptiveVilleBoundary.ewma_step_slew_le
#print axioms AdaptiveVilleBoundary.ewma_qnonneg_slew_le
#print axioms AdaptiveVilleBoundary.drift_exceeds_bandwidth_lag
#print axioms AdaptiveVilleBoundary.downward_shift_blindness_wall
