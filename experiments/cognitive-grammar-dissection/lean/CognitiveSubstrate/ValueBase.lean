import Init

/-!
# CognitiveSubstrate.ValueBase

Priority #1 Breakthrough: One minimal `0`-axiom, `Init`-only algebraic substrate
`ValueBase V` beneath the `𝒜₀..𝒜₄` layers, with 6 canonical instances spanning:
- `boolAndBase` (`𝒜₀`: relational logic),
- `natAddBase` & `natEqBase` (`𝒜₁`: additive resource drawdown & exact balance),
- `natMaxBase` (`𝒜₄`: worst-case clocks & circuit depth),
- `mat2Base` (`𝒜₃`: non-commutative 2×2 operator monoid),
- `prodBase` / `prodNatBase` (`𝒜₂`: multi-agent / multi-objective product fibers).
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u v w

/-- Single minimal preordered unital monotone combining substrate (`0` axioms). -/
structure ValueBase (V : Type u) where
  zero : V
  combine : V → V → V
  le : V → V → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c : V}, le a b → le b c → le a c
  zero_combine : ∀ a, combine zero a = a
  combine_zero : ∀ a, combine a zero = a
  combine_mono : ∀ {a b c d : V}, le a b → le c d → le (combine a c) (combine b d)

theorem ValueBase.le_of_eq {V : Type u} (M : ValueBase V) {a b : V} (h : a = b) : M.le a b :=
  Eq.subst (motive := fun x => M.le a x) h (M.le_refl a)

/-- Structural phase properties (`Prop` predicates, not extra fields). -/
def Idempotent {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a : V, M.combine a a = a

def RightCancellative {V : Type u} (M : ValueBase V) : Prop :=
  ∀ {a b c : V}, M.le (M.combine a c) (M.combine b c) → M.le a b

def Interchange {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b c d : V, M.combine (M.combine a b) (M.combine c d) = M.combine (M.combine a c) (M.combine b d)

def Associative {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b c : V, M.combine (M.combine a b) c = M.combine a (M.combine b c)

def Commutative {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b : V, M.combine a b = M.combine b a

def TotalOrder {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b : V, M.le a b ∨ M.le b a

/-! ## Instance 1 (`𝒜₀`): Relational Logic (`boolAndBase`) -/

def boolAndBase : ValueBase Bool where
  zero := true
  combine := Bool.and
  le a b := a = true → b = true
  le_refl _ h := h
  le_trans h₁ h₂ ha := h₂ (h₁ ha)
  zero_combine a := by cases a <;> rfl
  combine_zero a := by cases a <;> rfl
  combine_mono {a b c d} hab hcd h := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | exact h | exact absurd (hab rfl) Bool.false_ne_true | exact absurd (hcd rfl) Bool.false_ne_true | cases h

theorem boolAndBase_idempotent : Idempotent boolAndBase := by
  intro a
  cases a <;> rfl

theorem boolAndBase_interchange : Interchange boolAndBase := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-! ## Instances 2 & 3 (`𝒜₁`): Additive Drawdown & Exact Balance (`natAddBase`, `natEqBase`) -/

theorem nat_le_of_add_right : ∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_le_of_add_right (Nat.le_of_succ_le_succ h)

def natAddBase : ValueBase Nat where
  zero := 0
  combine := Nat.add
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := @Nat.le_trans
  zero_combine := Nat.zero_add
  combine_zero := Nat.add_zero
  combine_mono := @Nat.add_le_add

theorem natAddBase_rightCancellative : RightCancellative natAddBase :=
  fun h => nat_le_of_add_right h

theorem natAddBase_interchange : Interchange natAddBase :=
  Nat.add_add_add_comm

def natEqBase : ValueBase Nat where
  zero := 0
  combine := Nat.add
  le := Eq
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
  zero_combine := Nat.zero_add
  combine_zero := Nat.add_zero
  combine_mono h₁ h₂ := by subst h₁; subst h₂; rfl

theorem nat_add_right_cancel : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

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
  combine := nmax
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := @Nat.le_trans
  zero_combine _ := rfl
  combine_zero := nmax_zero_right
  combine_mono hab hcd :=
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
  combine := mat2Mul
  le := Eq
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
  zero_combine := mat2Id_mul
  combine_zero := mul_mat2Id
  combine_mono h₁ h₂ := by subst h₁; subst h₂; rfl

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
  combine p q := (M₁.combine p.1 q.1, M₂.combine p.2 q.2)
  le p q := M₁.le p.1 q.1 ∧ M₂.le p.2 q.2
  le_refl p := ⟨M₁.le_refl p.1, M₂.le_refl p.2⟩
  le_trans h₁ h₂ := ⟨M₁.le_trans h₁.1 h₂.1, M₂.le_trans h₁.2 h₂.2⟩
  zero_combine p := by
    cases p
    exact congr (congrArg Prod.mk (M₁.zero_combine _)) (M₂.zero_combine _)
  combine_zero p := by
    cases p
    exact congr (congrArg Prod.mk (M₁.combine_zero _)) (M₂.combine_zero _)
  combine_mono h₁ h₂ := ⟨M₁.combine_mono h₁.1 h₂.1, M₂.combine_mono h₁.2 h₂.2⟩

def prodNatBase : ValueBase (Nat × Nat) :=
  prodBase natAddBase natAddBase

end CognitiveSubstrate
