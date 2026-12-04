import DaoliGrammar.Substrate

/-!
# CognitiveSubstrate.SemiringFieldFiber

Cracks `W_OTHER` two-operation rings/fields (`#012`), multiplicative cross-ratio ordering
(`#022`), and triangular/Cantor pairing arithmetic (`#093`, `#094`) inside the strictly
`0`-axiom `Init`-only microkernel:
1. Pure `0`-axiom `Nat` semiring helpers (`nat_add_comm`, `nat_mul_comm`, `nat_mul_assoc`,
   `nat_left_distrib`, `nat_right_distrib`, `nat_add_left_cancel`).
2. `SemiringFiber V`: extends `ValueBase V` with additive associativity plus multiplicative
   monoid `(one, mul)`, distributivity, and monotonicity, separating `toAddBase` and `toMulBase`.
3. `FieldFiber F`: commutative `SemiringFiber` over exact equality `le := Eq` with `neg`,
   multiplicative `inv` on nonzero elements, and `one ≠ zero` (`gf2Field` witness).
4. Impossibility boundary `idempotent_base_cannot_be_field`: proves why single-monoid
   idempotent `ValueBase` can NEVER carry a nontrivial field (`0` axioms).
5. Gaussian row elimination (`FieldRow`, `rowComb`, `rowEliminate`, `fieldFiber_value_comb`,
   `fieldFiber_eliminate_coef`): absorbs `Becoming.FieldElimination.eliminate_coef` (`#012`).
6. Multiplicative cross-ratio preorder (`SharePair`, `shareLe`, `shareLt`, `shareLe_trans`,
   `paced_margin_rises_strictly`): absorbs `Becoming.RuleCapture.rises_strictly_along` (`#022`).
7. Triangular identity & Cantor pairing injectivity (`tri_twice`, `pairCode_inj`): absorbs
   `GenerativeViability.Core.{tri_twice,pairCode_inj}` (`#093`, `#094`).
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u v

/-! ## 1. Pure `0`-Axiom `Nat` Semiring, Multiplication & Order Helpers -/

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

theorem nat_add_succ_left (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_add_succ_left a n)

theorem nat_add_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (nat_zero_add a).symm
  | n + 1 => (congrArg Nat.succ (nat_add_comm a n)).trans (nat_add_succ_left n a).symm

theorem nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  have h' : b + a = c + a := (nat_add_comm b a).trans (h.trans (nat_add_comm a c))
  exact nat_add_right_cancel h'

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

/-! ## 2. Two-Operation Semiring & Field Fibers -/

/-- Two-operation preordered unital semiring fiber extending `ValueBase V` (`0` axioms). -/
structure SemiringFiber (V : Type u) extends ValueBase V where
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  one : V
  mul : V → V → V
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_mono : ∀ {a b c d : V}, le a b → le c d → le (mul a c) (mul b d)

/-- Additive projection back to `ValueBase`. -/
abbrev SemiringFiber.toValueBase {V : Type u} (S : SemiringFiber V) : ValueBase V :=
  S.toOrderedScale

def SemiringFiber.toAddBase {V : Type u} (S : SemiringFiber V) : ValueBase V :=
  S.toOrderedScale

/-- Multiplicative projection onto `ValueBase` (`zero := one`, `combine := mul`). -/
def SemiringFiber.toMulBase {V : Type u} (S : SemiringFiber V) : ValueBase V where
  zero := S.one
  add := S.mul
  le := S.le
  le_refl := S.le_refl
  le_trans := S.le_trans
  zero_add := S.one_mul
  add_zero := S.mul_one
  add_le_add := S.mul_mono

/-- Canonical `Nat` semiring fiber (`𝒜₁` extended with multiplication, `0` axioms). -/
def natSemiringFiber : SemiringFiber Nat where
  toOrderedScale := natAddBase
  add_assoc := Nat.add_assoc
  one := 1
  mul := Nat.mul
  mul_assoc := nat_mul_assoc
  one_mul := nat_one_mul
  mul_one := nat_zero_add
  zero_mul := nat_zero_mul
  mul_zero := fun _ => rfl
  left_distrib := nat_left_distrib
  right_distrib := nat_right_distrib
  mul_mono h₁ h₂ := Nat.mul_le_mul h₁ h₂

theorem natSemiringFiber_comm_add : Commutative natSemiringFiber.toAddBase :=
  nat_add_comm

theorem natSemiringFiber_comm_mul : Commutative natSemiringFiber.toMulBase :=
  nat_mul_comm

/-- Two-operation commutative field fiber whose order agrees with equality (`0` axioms). -/
structure FieldFiber (F : Type u) extends SemiringFiber F where
  le_eq : ∀ {a b : F}, le a b → a = b
  eq_le : ∀ {a b : F}, a = b → le a b
  add_comm : ∀ a b, add a b = add b a
  mul_comm : ∀ a b, mul a b = mul b a
  neg : F → F
  add_neg : ∀ a, add a (neg a) = zero
  inv : F → F
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  nontrivial : one ≠ zero

/-- Two-element finite field `GF(2)` as an explicit `0`-axiom `FieldFiber Bool`. -/
def gf2Field : FieldFiber Bool where
  zero := false
  add := Bool.xor
  le := Eq
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_le_add h₁ h₂ := by subst h₁; subst h₂; rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := true
  mul := Bool.and
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_mono h₁ h₂ := by subst h₁; subst h₂; rfl
  le_eq h := h
  eq_le h := h
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  neg a := a
  add_neg a := by cases a <;> rfl
  inv a := a
  mul_inv a ha := by
    cases a with
    | false => exact absurd rfl ha
    | true => rfl
  nontrivial h := Bool.noConfusion h

abbrev FieldFiber.toValueBase {F : Type u} (Fd : FieldFiber F) : ValueBase F :=
  Fd.toOrderedScale

theorem FieldFiber.add_cancel {F : Type u} (Fd : FieldFiber F) {a b c : F}
    (h : Fd.add a c = Fd.add b c) : a = b :=
  calc a
      = Fd.add a Fd.zero := (Fd.add_zero a).symm
    _ = Fd.add a (Fd.add c (Fd.neg c)) := congrArg (Fd.add a) (Fd.add_neg c).symm
    _ = Fd.add (Fd.add a c) (Fd.neg c) := (Fd.add_assoc a c (Fd.neg c)).symm
    _ = Fd.add (Fd.add b c) (Fd.neg c) := congrArg (fun x => Fd.add x (Fd.neg c)) h
    _ = Fd.add b (Fd.add c (Fd.neg c)) := Fd.add_assoc b c (Fd.neg c)
    _ = Fd.add b Fd.zero := congrArg (Fd.add b) (Fd.add_neg c)
    _ = b := Fd.add_zero b

theorem FieldFiber.inv_mul {F : Type u} (Fd : FieldFiber F) {a : F} (hne : a ≠ Fd.zero) :
    Fd.mul (Fd.inv a) a = Fd.one :=
  (Fd.mul_comm (Fd.inv a) a).trans (Fd.mul_inv a hne)

/-- Sharp impossibility theorem (`W_OTHER` boundary):
no `FieldFiber F` can have an idempotent additive `ValueBase` (`0` axioms). -/
theorem idempotent_base_cannot_be_field {F : Type u} (Fd : FieldFiber F) :
    ¬ Idempotent Fd.toOrderedScale := by
  intro hIdem
  have h1 : Fd.add Fd.one Fd.one = Fd.one := hIdem Fd.one
  have h2 : Fd.add Fd.one Fd.one = Fd.add Fd.zero Fd.one :=
    h1.trans (Fd.zero_add Fd.one).symm
  exact Fd.nontrivial (Fd.add_cancel h2)

/-! ## 3. Gaussian Row Elimination Over Any `FieldFiber` (`#012`) -/

/-- A linear constraint row over claims `C` and field `F`. -/
structure FieldRow (C : Type u) (F : Type v) where
  coef : C → F
  rhs : F

def FieldFiber.rowComb {C : Type u} {F : Type v} (Fd : FieldFiber F)
    (r p : FieldRow C F) (s : F) : FieldRow C F where
  coef c := Fd.add (r.coef c) (Fd.mul s (p.coef c))
  rhs := Fd.add r.rhs (Fd.mul s p.rhs)

def FieldFiber.listSum {F : Type v} (Fd : FieldFiber F) {C : Type u} (f : C → F) : List C → F
  | [] => Fd.zero
  | c :: cs => Fd.add (f c) (Fd.listSum f cs)

theorem FieldFiber.listSum_add {F : Type v} (Fd : FieldFiber F) {C : Type u}
    (f g : C → F) : ∀ xs : List C,
    Fd.listSum (fun c => Fd.add (f c) (g c)) xs =
      Fd.add (Fd.listSum f xs) (Fd.listSum g xs)
  | [] => (Fd.zero_add Fd.zero).symm
  | x :: xs => by
    dsimp [FieldFiber.listSum]
    rw [Fd.listSum_add f g xs, ← Fd.add_assoc, Fd.add_assoc (f x) (g x) (Fd.listSum f xs),
        Fd.add_comm (g x) (Fd.listSum f xs), ← Fd.add_assoc (f x), Fd.add_assoc]

theorem FieldFiber.listSum_scale {F : Type v} (Fd : FieldFiber F) {C : Type u}
    (s : F) (f : C → F) : ∀ xs : List C,
    Fd.listSum (fun c => Fd.mul s (f c)) xs = Fd.mul s (Fd.listSum f xs)
  | [] => (Fd.mul_zero s).symm
  | x :: xs => by
    dsimp [FieldFiber.listSum]
    rw [Fd.listSum_scale s f xs, ← Fd.left_distrib]

def FieldFiber.rowValue {C : Type u} {F : Type v} (Fd : FieldFiber F)
    (xs : List C) (r : FieldRow C F) (val : C → F) : F :=
  Fd.listSum (fun c => Fd.mul (r.coef c) (val c)) xs

/-- Row combination acts linearly on every evaluation `val`. -/
theorem fieldFiber_value_comb {C : Type u} {F : Type v} (Fd : FieldFiber F)
    (xs : List C) (r p : FieldRow C F) (s : F) (val : C → F) :
    Fd.rowValue xs (Fd.rowComb r p s) val =
      Fd.add (Fd.rowValue xs r val) (Fd.mul s (Fd.rowValue xs p val)) := by
  dsimp [FieldFiber.rowValue, FieldFiber.rowComb]
  have hExt : Fd.listSum (fun c => Fd.mul (Fd.add (r.coef c) (Fd.mul s (p.coef c))) (val c)) xs =
      Fd.listSum (fun c => Fd.add (Fd.mul (r.coef c) (val c)) (Fd.mul s (Fd.mul (p.coef c) (val c)))) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      dsimp [FieldFiber.listSum]
      rw [ih, Fd.right_distrib, Fd.mul_assoc]
  rw [hExt, Fd.listSum_add, Fd.listSum_scale]

def FieldFiber.rowEliminate {C : Type u} {F : Type v} (Fd : FieldFiber F)
    (x : C) (p r : FieldRow C F) : FieldRow C F :=
  Fd.rowComb r p (Fd.neg (Fd.mul (r.coef x) (Fd.inv (p.coef x))))

/-- Pivoting out claim `x` against nonzero pivot `p.coef x` cancels `(rowEliminate x p r).coef x = zero` (`#012`). -/
theorem fieldFiber_eliminate_coef {C : Type u} {F : Type v} (Fd : FieldFiber F)
    (x : C) (p r : FieldRow C F) (hp : p.coef x ≠ Fd.zero) :
    (Fd.rowEliminate x p r).coef x = Fd.zero := by
  dsimp [FieldFiber.rowEliminate, FieldFiber.rowComb]
  have hmul_neg : Fd.mul (Fd.neg (Fd.mul (r.coef x) (Fd.inv (p.coef x)))) (p.coef x) =
      Fd.neg (r.coef x) := by
    have h0 : Fd.add
        (Fd.mul (Fd.neg (Fd.mul (r.coef x) (Fd.inv (p.coef x)))) (p.coef x))
        (r.coef x) = Fd.zero := by
      calc Fd.add (Fd.mul (Fd.neg (Fd.mul (r.coef x) (Fd.inv (p.coef x)))) (p.coef x)) (r.coef x)
          = Fd.add
              (Fd.mul (Fd.neg (Fd.mul (r.coef x) (Fd.inv (p.coef x)))) (p.coef x))
              (Fd.mul (Fd.mul (r.coef x) (Fd.inv (p.coef x))) (p.coef x)) := by
            rw [Fd.mul_assoc, Fd.inv_mul hp, Fd.mul_one]
        _ = Fd.mul
              (Fd.add (Fd.neg (Fd.mul (r.coef x) (Fd.inv (p.coef x))))
                (Fd.mul (r.coef x) (Fd.inv (p.coef x))))
              (p.coef x) := (Fd.right_distrib _ _ _).symm
        _ = Fd.mul Fd.zero (p.coef x) := by
            rw [Fd.add_comm (Fd.neg _), Fd.add_neg]
        _ = Fd.zero := Fd.zero_mul (p.coef x)
    exact Fd.add_cancel (h0.trans (by rw [Fd.add_comm (Fd.neg (r.coef x)), Fd.add_neg]))
  rw [hmul_neg, Fd.add_neg]

/-! ## 4. Multiplicative Cross-Ratio Order & Rule-Capture Acceleration (`#022`) -/

/-- Carrier vs. other count pair with positive denominator `0 < other`. -/
structure SharePair where
  carrier : Nat
  other : Nat
  other_pos : 0 < other

def shareLe (p q : SharePair) : Prop :=
  p.carrier * q.other ≤ q.carrier * p.other

def shareLt (p q : SharePair) : Prop :=
  p.carrier * q.other < q.carrier * p.other

theorem shareLe_refl (p : SharePair) : shareLe p p :=
  Nat.le_refl _

theorem shareLe_trans {p q r : SharePair} (hpq : shareLe p q) (hqr : shareLe q r) :
    shareLe p r := by
  have h1 : p.carrier * q.other * r.other ≤ q.carrier * p.other * r.other :=
    Nat.mul_le_mul_right r.other hpq
  have h2 : q.carrier * r.other * p.other ≤ r.carrier * q.other * p.other :=
    Nat.mul_le_mul_right p.other hqr
  have hmid : q.carrier * p.other * r.other = q.carrier * r.other * p.other := by
    rw [nat_mul_assoc, nat_mul_comm p.other r.other, ← nat_mul_assoc]
  have htop : r.carrier * q.other * p.other = r.carrier * p.other * q.other := by
    rw [nat_mul_assoc, nat_mul_comm q.other p.other, ← nat_mul_assoc]
  have hleft : p.carrier * q.other * r.other = p.carrier * r.other * q.other := by
    rw [nat_mul_assoc, nat_mul_comm q.other r.other, ← nat_mul_assoc]
  have hcomb : p.carrier * r.other * q.other ≤ r.carrier * p.other * q.other := by
    rw [← hleft, ← htop]
    exact Nat.le_trans h1 (hmid ▸ h2)
  exact nat_le_of_mul_le_mul_right q.other_pos hcomb

def selectStep (p : SharePair) (a m : Nat) (ha : 0 < a) : SharePair where
  carrier := p.carrier * (a + m)
  other := p.other * a
  other_pos := Nat.mul_pos p.other_pos ha

/-- Strict share rise along paced margin selection (`#022`: `RuleCapture.rises_strictly_along`). -/
theorem paced_margin_rises_strictly (p : SharePair) (a m : Nat)
    (hc : 0 < p.carrier) (ha : 0 < a) (hm : 0 < m) :
    shareLt p (selectStep p a m ha) := by
  dsimp [shareLt, selectStep]
  have h1 : p.carrier * p.other * a < p.carrier * p.other * (a + m) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right hm) (Nat.mul_pos hc p.other_pos)
  have hl : p.carrier * (p.other * a) = p.carrier * p.other * a := (nat_mul_assoc _ _ _).symm
  have hr : p.carrier * (a + m) * p.other = p.carrier * p.other * (a + m) := by
    rw [nat_mul_assoc, nat_mul_comm (a + m) p.other, ← nat_mul_assoc]
  rw [hl, hr]
  exact h1

/-! ## 5. Triangular Identity & Cantor Pairing Injectivity (`#093`, `#094`) -/

/-- Triangular number `tri n = 0 + 1 + ... + n` (`0` axioms). -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_twice : ∀ n : Nat, tri n * 2 = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    dsimp [tri]
    rw [nat_right_distrib, tri_twice n, nat_mul_comm n (n + 1), ← nat_left_distrib]

theorem tri_mono : ∀ {a b : Nat}, a ≤ b → tri a ≤ tri b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | _ + 1, _ + 1, h =>
    Nat.add_le_add (tri_mono (Nat.le_of_succ_le_succ h)) h

theorem tri_lt_step {s t : Nat} (h : s < t) : tri s + s < tri t := by
  have hs1 : s + 1 ≤ t := h
  have hm : tri (s + 1) ≤ tri t := tri_mono hs1
  have hstep : tri s + s < tri s + (s + 1) := Nat.add_lt_add_left (Nat.lt_succ_self s) (tri s)
  exact Nat.lt_of_lt_of_le hstep hm

/-- Cantor pairing bijection into `Nat` (`0` axioms). -/
def pairCode (a b : Nat) : Nat :=
  tri (a + b) + a

theorem pairCode_lt_of_sum_lt {a b c d : Nat} (hsum : a + b < c + d) :
    pairCode a b < pairCode c d := by
  dsimp [pairCode]
  have ha : a ≤ a + b := Nat.le_add_right a b
  have h1 : tri (a + b) + a ≤ tri (a + b) + (a + b) := Nat.add_le_add_left ha _
  have h2 : tri (a + b) + (a + b) < tri (c + d) := tri_lt_step hsum
  have h3 : tri (c + d) ≤ tri (c + d) + c := Nat.le_add_right _ _
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h2) h3

/-- Injectivity of Cantor `pairCode` (`#094`: `GenerativeViability.Core.pairCode_inj`). -/
theorem pairCode_inj {a b c d : Nat} (h : pairCode a b = pairCode c d) :
    a = c ∧ b = d := by
  match nat_trichotomy (a + b) (c + d) with
  | Or.inl hlt =>
    exact False.elim (Nat.not_lt_of_le (Nat.le_of_eq h.symm) (pairCode_lt_of_sum_lt hlt))
  | Or.inr (Or.inr hgt) =>
    exact False.elim (Nat.not_lt_of_le (Nat.le_of_eq h) (pairCode_lt_of_sum_lt hgt))
  | Or.inr (Or.inl hsum) =>
    have htri : tri (a + b) + a = tri (a + b) + c := by
      have h0 : pairCode a b = tri (c + d) + c := h
      rw [← hsum] at h0
      exact h0
    have hac : a = c := nat_add_left_cancel htri
    have hbd : b = d := by
      have hsum' : a + b = a + d := by rw [← hac] at hsum; exact hsum
      exact nat_add_left_cancel hsum'
    exact ⟨hac, hbd⟩

end CognitiveSubstrate
