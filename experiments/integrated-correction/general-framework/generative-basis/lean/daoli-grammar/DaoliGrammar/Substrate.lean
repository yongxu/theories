import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched

/-!
# DaoliGrammar.Substrate (`CognitiveSubstrate`)

Rule-9 unified `0`-axiom, `Init`-only algebraic substrate collapsing `CognitiveSubstrate.ValueBase`
directly onto `Becoming.Kernel.DissipativeOpen.OrderedScale` (`abbrev`, definitional `rfl`
identity) with canonical instances across `𝒜₀..𝒜₄`.
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u v w

/-- Single minimal preordered unital monotone combining substrate (`OrderedScale`, `0` axioms). -/
abbrev ValueBase (V : Type u) := Becoming.Kernel.DissipativeOpen.OrderedScale V

abbrev ValueBase.le_of_eq {V : Type u} (M : ValueBase V) {a b : V} (h : a = b) : M.le a b :=
  Becoming.Kernel.DissipativeOpen.OrderedScale.le_of_eq M h

/-- Structural phase properties (`Prop` predicates, not extra fields). -/
def Idempotent {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a : V, M.add a a = a

abbrev RightCancellative {V : Type u} (M : ValueBase V) : Prop :=
  Becoming.Kernel.DissipativeOpen.RightCancellative M

abbrev Interchange {V : Type u} (M : ValueBase V) : Prop :=
  Becoming.Kernel.DissipativeOpen.Interchange M

def Associative {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c)

def Commutative {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b : V, M.add a b = M.add b a

def TotalOrder {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b : V, M.le a b ∨ M.le b a

/-! ## Instance 1 (`𝒜₀`): Relational Logic (`boolAndBase`) -/

def boolAndBase : ValueBase Bool where
  zero := true
  add := Bool.and
  le a b := a = true → b = true
  le_refl _ h := h
  le_trans h₁ h₂ ha := h₂ (h₁ ha)
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_le_add {a b c d} hab hcd h := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | exact h | exact absurd (hab rfl) Bool.false_ne_true | exact absurd (hcd rfl) Bool.false_ne_true | cases h

theorem boolAndBase_idempotent : Idempotent boolAndBase := by
  intro a
  cases a <;> rfl

theorem boolAndBase_interchange : Interchange boolAndBase := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-! ## Shared `0`-Axiom `Nat` / `Bool` / `List` Helpers (Consolidated Single Source) -/

theorem bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true :=
  Becoming.ListTests.and_true_iff

def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | m + 1, n + 1 => natEq m n

theorem natEq_refl : ∀ n : Nat, natEq n n = true
  | 0 => rfl
  | n + 1 => natEq_refl n

theorem eq_of_natEq : ∀ {m n : Nat}, natEq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (eq_of_natEq h)

theorem natEq_true_iff : ∀ a b : Nat, natEq a b = true ↔ a = b
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0, _ + 1 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | a + 1, b + 1 =>
    ⟨fun h => congrArg Nat.succ ((natEq_true_iff a b).mp h),
     fun h => (natEq_true_iff a b).mpr (Nat.succ.inj h)⟩

theorem natEq_false_iff {a b : Nat} : natEq a b = false ↔ a ≠ b := by
  cases h : natEq a b with
  | false =>
    refine ⟨fun _ heq => ?_, fun _ => rfl⟩
    exact Bool.noConfusion (h.symm.trans ((natEq_true_iff a b).mpr heq))
  | true =>
    refine ⟨fun hf => Bool.noConfusion hf, fun hne => False.elim (hne ((natEq_true_iff a b).mp h))⟩

def natLe : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natLe m n

theorem natLe_refl : ∀ n : Nat, natLe n n = true
  | 0 => rfl
  | n + 1 => natLe_refl n

theorem natLe_true_iff_le : ∀ (m n : Nat), natLe m n = true ↔ m ≤ n
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | m + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_succ_le_zero m)⟩
  | m + 1, n + 1 =>
    ⟨fun h => Nat.succ_le_succ ((natLe_true_iff_le m n).mp h),
     fun h => (natLe_true_iff_le m n).mpr (Nat.le_of_succ_le_succ h)⟩

theorem natLe_false_le : ∀ (m n : Nat), natLe m n = false → n ≤ m
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_le _
  | m + 1, n + 1, h => Nat.succ_le_succ (natLe_false_le m n h)

theorem natLe_trans {a b c : Nat} (h1 : natLe a b = true) (h2 : natLe b c = true) :
    natLe a c = true :=
  (natLe_true_iff_le a c).mpr
    (Nat.le_trans ((natLe_true_iff_le a b).mp h1) ((natLe_true_iff_le b c).mp h2))

def natMin (a b : Nat) : Nat :=
  match natLe a b with
  | true => a
  | false => b

theorem natLe_min_left (a b : Nat) : natLe (natMin a b) a = true := by
  unfold natMin
  cases h : natLe a b with
  | true => exact natLe_refl a
  | false => exact (natLe_true_iff_le b a).mpr (natLe_false_le a b h)

theorem natLe_min_right (a b : Nat) : natLe (natMin a b) b = true := by
  unfold natMin
  cases h : natLe a b with
  | true => exact h
  | false => exact natLe_refl b

theorem natMin_comm (a b : Nat) : natMin a b = natMin b a := by
  apply Nat.le_antisymm
  · have h1 := (natLe_true_iff_le _ _).mp (natLe_min_left a b)
    have h2 := (natLe_true_iff_le _ _).mp (natLe_min_right a b)
    unfold natMin
    cases natLe b a with
    | true => exact h2
    | false => exact h1
  · have h1 := (natLe_true_iff_le _ _).mp (natLe_min_left b a)
    have h2 := (natLe_true_iff_le _ _).mp (natLe_min_right b a)
    unfold natMin
    cases natLe a b with
    | true => exact h2
    | false => exact h1

theorem natMin_mono {a b c d : Nat} (hab : natLe a b = true) (hcd : natLe c d = true) :
    natLe (natMin a c) (natMin b d) = true := by
  have hab' : a ≤ b := (natLe_true_iff_le a b).mp hab
  have hcd' : c ≤ d := (natLe_true_iff_le c d).mp hcd
  have h1 : natMin a c ≤ a := (natLe_true_iff_le _ _).mp (natLe_min_left a c)
  have h2 : natMin a c ≤ c := (natLe_true_iff_le _ _).mp (natLe_min_right a c)
  unfold natMin
  cases natLe b d with
  | true => exact (natLe_true_iff_le _ _).mpr (Nat.le_trans h1 hab')
  | false => exact (natLe_true_iff_le _ _).mpr (Nat.le_trans h2 hcd')

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

theorem nat_add_succ_left (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_add_succ_left a n)

theorem nat_add_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (nat_zero_add a).symm
  | n + 1 => (congrArg Nat.succ (nat_add_comm a n)).trans (nat_add_succ_left n a).symm

theorem nat_le_of_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b :=
  Becoming.le_of_add_le_add_right c h

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b :=
  Becoming.add_right_cancel c h

theorem nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c :=
  Becoming.Naturals.add_left_cancel h

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | n + 1 => nat_zero_mul n

theorem nat_succ_mul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | n + 1 => by
    change (a + 1) * n + (a + 1) = (a * n + a) + (n + 1)
    rw [nat_succ_mul a n, Nat.add_assoc (a * n) n (a + 1),
        nat_add_comm n (a + 1), ← Nat.add_assoc (a * n) (a + 1) n,
        ← Nat.add_assoc (a * n) a 1, Nat.add_assoc (a * n + a) 1 n, nat_add_comm 1 n]

theorem nat_mul_comm (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (nat_zero_mul a).symm
  | n + 1 => (congrArg (· + a) (nat_mul_comm a n)).trans (nat_succ_mul n a).symm

theorem nat_one_mul (a : Nat) : 1 * a = a :=
  (nat_mul_comm 1 a).trans (nat_zero_add a)

theorem nat_right_distrib (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | n + 1 => by
    change (a + b) * n + (a + b) = (a * n + a) + (b * n + b)
    rw [nat_right_distrib a b n, Nat.add_assoc (a * n) (b * n) (a + b),
        ← Nat.add_assoc (b * n) a b, nat_add_comm (b * n) a,
        Nat.add_assoc a (b * n) b, ← Nat.add_assoc (a * n) a (b * n + b)]

theorem nat_left_distrib (a b c : Nat) : a * (b + c) = a * b + a * c :=
  (nat_mul_comm a (b + c)).trans
    ((nat_right_distrib b c a).trans
      (congr (congrArg Nat.add (nat_mul_comm b a)) (nat_mul_comm c a)))

theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | n + 1 => by
    change (a * b) * n + a * b = a * (b * n + b)
    rw [nat_mul_assoc a b n, nat_left_distrib]

theorem nat_trichotomy : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, _ + 1 => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0 => Or.inr (Or.inr (Nat.zero_lt_succ _))
  | a + 1, b + 1 =>
    match nat_trichotomy a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_lt_succ h))

theorem nat_le_of_mul_le_mul_right : ∀ {a b c : Nat}, 0 < c → a * c ≤ b * c → a ≤ b
  | a, b, c, hc, hmul =>
    match nat_trichotomy a b with
    | Or.inl hlt => Nat.le_of_lt hlt
    | Or.inr (Or.inl heq) => Nat.le_of_eq heq
    | Or.inr (Or.inr hba) =>
      let hlt : b * c < a * c := Nat.mul_lt_mul_of_pos_right hba hc
      False.elim (Nat.not_lt_of_le hmul hlt)

theorem nat_eq_of_mul_eq_mul_right {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b :=
  Nat.le_antisymm
    (nat_le_of_mul_le_mul_right hc (Nat.le_of_eq h))
    (nat_le_of_mul_le_mul_right hc (Nat.le_of_eq h.symm))

theorem listLengthAppend {α : Type u} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
    change ys.length = 0 + ys.length
    rw [nat_zero_add]
  | cons _ xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, nat_add_succ_left]

theorem listAppendAssoc {α : Type u} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: ((xs ++ ys) ++ zs) = x :: (xs ++ (ys ++ zs))
    rw [ih]

/-! ## Instances 2 & 3 (`𝒜₁`): Additive Drawdown & Exact Balance (`natAddBase`, `natEqBase`) -/

abbrev natAddBase : ValueBase Nat :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale

abbrev natAddBase_rightCancellative : RightCancellative natAddBase :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative

abbrev natAddBase_interchange : Interchange natAddBase :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale_interchange

abbrev natEqBase : ValueBase Nat :=
  Becoming.Kernel.DissipativeOpen.natEqScale

theorem natEqBase_rightCancellative : RightCancellative natEqBase := by
  intro a b c h
  exact nat_add_right_cancel h

theorem natEqBase_interchange : Interchange natEqBase :=
  Nat.add_add_add_comm

/-! ## Instance 4 (`𝒜₄`): Worst-Case Clocks & Circuit Depth (`natMaxBase`) -/

def nmax : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => (nmax a b) + 1

theorem nmax_le_left : ∀ a b : Nat, a ≤ nmax a b
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl _
  | a + 1, b + 1 => Nat.succ_le_succ (nmax_le_left a b)

theorem nmax_le_right : ∀ a b : Nat, b ≤ nmax a b
  | _, 0 => Nat.zero_le _
  | 0, _ + 1 => Nat.le_refl _
  | a + 1, b + 1 => Nat.succ_le_succ (nmax_le_right a b)

theorem nmax_le_of : ∀ {a b c : Nat}, a ≤ c → b ≤ c → nmax a b ≤ c
  | 0, _, _, _, hbc => hbc
  | _ + 1, 0, _, hac, _ => hac
  | a + 1, _ + 1, 0, hac, _ => absurd hac (Nat.not_succ_le_zero a)
  | _ + 1, _ + 1, _ + 1, hac, hbc =>
    Nat.succ_le_succ (nmax_le_of (Nat.le_of_succ_le_succ hac) (Nat.le_of_succ_le_succ hbc))

theorem nmax_zero_right : ∀ a : Nat, nmax a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

theorem nmax_idem : ∀ a : Nat, nmax a a = a
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nmax_idem n)

theorem nmax_comm : ∀ a b : Nat, nmax a b = nmax b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => congrArg Nat.succ (nmax_comm a b)

theorem nmax_assoc : ∀ a b c : Nat, nmax (nmax a b) c = nmax a (nmax b c)
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, 0 => rfl
  | a + 1, b + 1, c + 1 => congrArg Nat.succ (nmax_assoc a b c)

def natMaxBase : ValueBase Nat where
  zero := 0
  add := nmax
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := @Nat.le_trans
  zero_add _ := rfl
  add_zero := nmax_zero_right
  add_le_add hab hcd :=
    nmax_le_of (Nat.le_trans hab (nmax_le_left _ _)) (Nat.le_trans hcd (nmax_le_right _ _))

theorem natMaxBase_idempotent : Idempotent natMaxBase :=
  nmax_idem

theorem natMaxBase_interchange : Interchange natMaxBase := by
  intro a b c d
  change nmax (nmax a b) (nmax c d) = nmax (nmax a c) (nmax b d)
  rw [nmax_assoc, ← nmax_assoc b c d, nmax_comm b c, nmax_assoc c b d, ← nmax_assoc]

/-! ## Instance 5 (`𝒜₃`): Non-Commutative 2×2 Operator Monoid (`mat2Base`) -/

def bor_comm : ∀ a b : Bool, (a || b) = (b || a)
  | false, false => rfl | false, true => rfl | true, false => rfl | true, true => rfl

def bor_assoc : ∀ a b c : Bool, ((a || b) || c) = (a || (b || c))
  | false, _, _ => rfl | true, _, _ => rfl

def band_assoc : ∀ a b c : Bool, ((a && b) && c) = (a && (b && c))
  | false, _, _ => rfl | true, _, _ => rfl

def band_bor_left : ∀ a b c : Bool, (a && (b || c)) = ((a && b) || (a && c))
  | false, _, _ => rfl | true, false, _ => rfl | true, true, false => rfl | true, true, true => rfl

def bor_band_right (a b c : Bool) : ((a || b) && c) = ((a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

def bor_quad (a b c d : Bool) : ((a || b) || (c || d)) = ((a || c) || (b || d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def true_band : ∀ a : Bool, (true && a) = a
  | false => rfl | true => rfl

def band_true : ∀ a : Bool, (a && true) = a
  | false => rfl | true => rfl

def false_band : ∀ a : Bool, (false && a) = false
  | false => rfl | true => rfl

def band_false : ∀ a : Bool, (a && false) = false
  | false => rfl | true => rfl

def false_bor : ∀ a : Bool, (false || a) = a
  | false => rfl | true => rfl

def bor_false : ∀ a : Bool, (a || false) = a
  | false => rfl | true => rfl

structure Mat2 where
  a11 : Bool
  a12 : Bool
  a21 : Bool
  a22 : Bool

def mat2Id : Mat2 := ⟨true, false, false, true⟩

def mat2Mul (x y : Mat2) : Mat2 where
  a11 := (x.a11 && y.a11) || (x.a12 && y.a21)
  a12 := (x.a11 && y.a12) || (x.a12 && y.a22)
  a21 := (x.a21 && y.a11) || (x.a22 && y.a21)
  a22 := (x.a21 && y.a12) || (x.a22 && y.a22)

theorem mat2Id_mul (x : Mat2) : mat2Mul mat2Id x = x := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem mul_mat2Id (x : Mat2) : mat2Mul x mat2Id = x := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem mat_entry_assoc (x₁ x₂ y₁₁ y₁₂ y₂₁ y₂₂ z₁ z₂ : Bool) :
    ((((x₁ && y₁₁) || (x₂ && y₂₁)) && z₁) || (((x₁ && y₁₂) || (x₂ && y₂₂)) && z₂)) =
      ((x₁ && ((y₁₁ && z₁) || (y₁₂ && z₂))) || (x₂ && ((y₂₁ && z₁) || (y₂₂ && z₂)))) := by
  rw [bor_band_right, bor_band_right, band_assoc, band_assoc, band_assoc, band_assoc,
      band_bor_left, band_bor_left, bor_quad]

theorem mat2Mul_assoc (x y z : Mat2) : mat2Mul (mat2Mul x y) z = mat2Mul x (mat2Mul y z) := by
  cases x; cases y; cases z
  dsimp [mat2Mul]
  rw [mat_entry_assoc, mat_entry_assoc, mat_entry_assoc, mat_entry_assoc]

def mat2Base : ValueBase Mat2 where
  zero := mat2Id
  add := mat2Mul
  le := Eq
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
  zero_add := mat2Id_mul
  add_zero := mul_mat2Id
  add_le_add h₁ h₂ := by subst h₁; subst h₂; rfl

theorem mat2Base_associative : Associative mat2Base :=
  mat2Mul_assoc

def matA : Mat2 := ⟨true, true, false, false⟩
def matB : Mat2 := ⟨false, false, true, true⟩

theorem matA_mul_matB_ne_matB_mul_matA : mat2Mul matA matB ≠ mat2Mul matB matA := by
  intro h
  have h1 : (mat2Mul matA matB).a11 = (mat2Mul matB matA).a11 := congrArg Mat2.a11 h
  exact Bool.noConfusion h1

/-! ## Instance 6 (`𝒜₂`): Multi-Agent / Multi-Objective Product Fiber (`prodBase`) -/

def prodBase {V₁ : Type u} {V₂ : Type v} (M₁ : ValueBase V₁) (M₂ : ValueBase V₂) :
    ValueBase (V₁ × V₂) where
  zero := (M₁.zero, M₂.zero)
  add p q := (M₁.add p.1 q.1, M₂.add p.2 q.2)
  le p q := M₁.le p.1 q.1 ∧ M₂.le p.2 q.2
  le_refl p := ⟨M₁.le_refl p.1, M₂.le_refl p.2⟩
  le_trans h₁ h₂ := ⟨M₁.le_trans h₁.1 h₂.1, M₂.le_trans h₁.2 h₂.2⟩
  zero_add p := by
    cases p
    exact congr (congrArg Prod.mk (M₁.zero_add _)) (M₂.zero_add _)
  add_zero p := by
    cases p
    exact congr (congrArg Prod.mk (M₁.add_zero _)) (M₂.add_zero _)
  add_le_add h₁ h₂ := ⟨M₁.add_le_add h₁.1 h₂.1, M₂.add_le_add h₁.2 h₂.2⟩

def prodNatBase : ValueBase (Nat × Nat) :=
  prodBase natAddBase natAddBase

end CognitiveSubstrate
