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

/-! ## Shared `0`-Axiom `Nat` / `Bool` / `List` Helpers (Folded onto `Init` + `Becoming.{Prelude,CoreHelpers}`) -/

theorem bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true :=
  Becoming.ListTests.and_true_iff

abbrev natEq : Nat → Nat → Bool := Nat.beq

theorem natEq_refl (n : Nat) : natEq n n = true := Becoming.beq_self n

theorem eq_of_natEq {m n : Nat} : natEq m n = true → m = n := Nat.eq_of_beq_eq_true

theorem natEq_true_iff (a b : Nat) : natEq a b = true ↔ a = b :=
  Becoming.CoreHelpers.natBeq_true_iff

theorem natEq_false_iff {a b : Nat} : natEq a b = false ↔ a ≠ b :=
  Becoming.ListTests.false_iff_not.trans
    ⟨fun h e => h (e ▸ Becoming.beq_self a), fun h e => h (Nat.eq_of_beq_eq_true e)⟩

abbrev natLe : Nat → Nat → Bool := Nat.ble

theorem natLe_refl (n : Nat) : natLe n n = true := Nat.ble_eq_true_of_le (Nat.le_refl n)

theorem natLe_true_iff_le (m n : Nat) : natLe m n = true ↔ m ≤ n :=
  Becoming.CoreHelpers.natBle_true_iff m n

theorem natLe_false_le (m n : Nat) (h : natLe m n = false) : n ≤ m :=
  Nat.le_of_lt ((Becoming.CoreHelpers.natBle_false_iff m n).mp h)

theorem natLe_trans {a b c : Nat} (h1 : natLe a b = true) (h2 : natLe b c = true) :
    natLe a c = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2))

abbrev natMin : Nat → Nat → Nat := Becoming.CoreHelpers.natMin

theorem natLe_min_left (a b : Nat) : natLe (natMin a b) a = true :=
  Nat.ble_eq_true_of_le (Becoming.CoreHelpers.natMin_le_left a b)

theorem natLe_min_right (a b : Nat) : natLe (natMin a b) b = true :=
  Nat.ble_eq_true_of_le (Becoming.CoreHelpers.natMin_le_right a b)

theorem natMin_comm (a b : Nat) : natMin a b = natMin b a :=
  Nat.le_antisymm
    (Becoming.CoreHelpers.le_natMin (Becoming.CoreHelpers.natMin_le_right a b)
      (Becoming.CoreHelpers.natMin_le_left a b))
    (Becoming.CoreHelpers.le_natMin (Becoming.CoreHelpers.natMin_le_right b a)
      (Becoming.CoreHelpers.natMin_le_left b a))

theorem natMin_mono {a b c d : Nat} (hab : natLe a b = true) (hcd : natLe c d = true) :
    natLe (natMin a c) (natMin b d) = true :=
  Nat.ble_eq_true_of_le
    (Becoming.CoreHelpers.le_natMin
      (Nat.le_trans (Becoming.CoreHelpers.natMin_le_left a c) (Nat.le_of_ble_eq_true hab))
      (Nat.le_trans (Becoming.CoreHelpers.natMin_le_right a c) (Nat.le_of_ble_eq_true hcd)))

/-! ## Instances 2 & 3 (`𝒜₁`): Additive Drawdown & Exact Balance (`natAddBase`, `natEqBase`) -/

abbrev natAddBase : ValueBase Nat :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale

abbrev natAddBase_rightCancellative : RightCancellative natAddBase :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative

abbrev natAddBase_interchange : Interchange natAddBase :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale_interchange

abbrev natEqBase : ValueBase Nat :=
  Becoming.Kernel.DissipativeOpen.natEqScale

theorem natEqBase_rightCancellative : RightCancellative natEqBase :=
  fun _ _ c h => Becoming.add_right_cancel c h

theorem natEqBase_interchange : Interchange natEqBase :=
  Nat.add_add_add_comm

/-! ## Instance 4 (`𝒜₄`): Worst-Case Clocks & Circuit Depth (`natMaxBase`) -/

abbrev nmax : Nat → Nat → Nat := Becoming.CoreHelpers.natMax

theorem nmax_le_left : ∀ a b : Nat, a ≤ nmax a b := Becoming.CoreHelpers.le_natMax_left

theorem nmax_le_right : ∀ a b : Nat, b ≤ nmax a b := Becoming.CoreHelpers.le_natMax_right

theorem nmax_le_of : ∀ {a b c : Nat}, a ≤ c → b ≤ c → nmax a b ≤ c :=
  @Becoming.CoreHelpers.natMax_le

theorem nmax_zero_left (b : Nat) : nmax 0 b = b := if_pos (Nat.zero_le b)

theorem nmax_zero_right (a : Nat) : nmax a 0 = a :=
  Nat.le_antisymm (Becoming.CoreHelpers.natMax_le (Nat.le_refl a) (Nat.zero_le a))
    (Becoming.CoreHelpers.le_natMax_left a 0)

theorem nmax_idem (a : Nat) : nmax a a = a := if_pos (Nat.le_refl a)

theorem nmax_comm : ∀ a b : Nat, nmax a b = nmax b a := Becoming.CoreHelpers.natMax_comm

theorem nmax_assoc : ∀ a b c : Nat, nmax (nmax a b) c = nmax a (nmax b c) :=
  Becoming.CoreHelpers.natMax_assoc

def natMaxBase : ValueBase Nat where
  zero := 0
  add := nmax
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := @Nat.le_trans
  zero_add := nmax_zero_left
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

private theorem band_bor_left (a b c : Bool) : (a && (b || c)) = ((a && b) || (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bor_band_right (a b c : Bool) : ((a || b) && c) = ((a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bor_quad (a b c d : Bool) : ((a || b) || (c || d)) = ((a || c) || (b || d)) := by
  rw [Bool.or_assoc, ← Bool.or_assoc b, Bool.or_comm b c, Bool.or_assoc c, ← Bool.or_assoc]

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
  rw [bor_band_right, bor_band_right, Bool.and_assoc, Bool.and_assoc, Bool.and_assoc, Bool.and_assoc,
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
