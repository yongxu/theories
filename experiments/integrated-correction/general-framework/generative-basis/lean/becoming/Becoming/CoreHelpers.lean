import Becoming.Prelude

/-!
# Shared arithmetic, boolean, division, and subtraction helpers (`Becoming.CoreHelpers`)

Pure `Init` + `Becoming.Prelude` utility layer consolidating duplicated `Nat`/`Bool`/list-max/
division/subtraction helpers across Wave 1–2 `Becoming` modules. Every declaration compiles from
Lean's prelude alone with an empty axiom report (`0` axioms, `0` `sorry`).

Lean Unification Wave U2, 24 November 2026.
-/

namespace Becoming

namespace CoreHelpers

universe u

/-! ## Decidable `Nat` minimum, maximum, and `Bool` helpers -/

/-- Decidable `Nat` maximum without core `Max` typeclass axioms. -/
def natMax (a b : Nat) : Nat := if a ≤ b then b else a

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans le (Nat.le_of_eq (if_pos le).symm)
  | isFalse notLe => Nat.le_of_eq (if_neg notLe).symm

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_of_eq (if_pos le).symm
  | isFalse notLe => Nat.le_trans (Nat.le_of_lt (Nat.gt_of_not_le notLe))
      (Nat.le_of_eq (if_neg notLe).symm)

theorem natMax_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans (Nat.le_of_eq (if_pos le)) hb
  | isFalse notLe => Nat.le_trans (Nat.le_of_eq (if_neg notLe)) ha

theorem natMax_comm (a b : Nat) : natMax a b = natMax b a :=
  Nat.le_antisymm
    (natMax_le (le_natMax_right b a) (le_natMax_left b a))
    (natMax_le (le_natMax_right a b) (le_natMax_left a b))

theorem natMax_assoc (a b c : Nat) : natMax (natMax a b) c = natMax a (natMax b c) :=
  Nat.le_antisymm
    (natMax_le
      (natMax_le (le_natMax_left a (natMax b c))
        (Nat.le_trans (le_natMax_left b c) (le_natMax_right a (natMax b c))))
      (Nat.le_trans (le_natMax_right b c) (le_natMax_right a (natMax b c))))
    (natMax_le
      (Nat.le_trans (le_natMax_left a b) (le_natMax_left (natMax a b) c))
      (natMax_le (Nat.le_trans (le_natMax_right a b) (le_natMax_left (natMax a b) c))
        (le_natMax_right (natMax a b) c)))

theorem natMax_zero_zero : natMax 0 0 = 0 := rfl

theorem natMax_add_le (a b c d : Nat) :
    natMax (a + c) (b + d) ≤ natMax a b + natMax c d :=
  natMax_le
    (Nat.add_le_add (le_natMax_left a b) (le_natMax_left c d))
    (Nat.add_le_add (le_natMax_right a b) (le_natMax_right c d))

theorem natMax_add_max_le (a b c d : Nat) :
    natMax (a + c) (b + d) ≤ natMax a b + natMax c d :=
  natMax_add_le a b c d

/-- Folded maximum of a `Nat`-valued function over a list. -/
def foldNatMax {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun i acc => natMax (f i) acc) 0

theorem le_foldNatMax_of_mem {α : Type} {f : α → Nat} :
    ∀ {xs : List α} {i : α}, i ∈ xs → f i ≤ foldNatMax xs f
  | [], _, mem => absurd mem ListTests.not_mem_nil
  | _ :: _, _, .head _ => le_natMax_left _ _
  | _ :: _, _, .tail _ mem => Nat.le_trans (le_foldNatMax_of_mem mem) (le_natMax_right _ _)

theorem foldNatMax_le_of_all {α : Type} {f : α → Nat} {M : Nat} :
    ∀ {xs : List α}, (∀ i, i ∈ xs → f i ≤ M) → foldNatMax xs f ≤ M
  | [], _ => Nat.zero_le M
  | _ :: _, all => natMax_le (all _ (.head _))
      (foldNatMax_le_of_all fun i mem => all i (.tail _ mem))

theorem foldNatMax_eq_zero {α : Type} {f : α → Nat} :
    ∀ {xs : List α}, (∀ i, i ∈ xs → f i = 0) → foldNatMax xs f = 0
  | [], _ => rfl
  | _ :: _, zero =>
    Nat.le_antisymm
      (natMax_le (Nat.le_of_eq (zero _ (.head _)))
        (Nat.le_of_eq (foldNatMax_eq_zero fun i mem => zero i (.tail _ mem))))
      (Nat.zero_le _)

theorem foldNatMax_succ_le {α : Type} {f : α → Nat} {M : Nat} (pos : 0 < M) :
    ∀ {xs : List α}, (∀ i, i ∈ xs → f i + 1 ≤ M) → foldNatMax xs f + 1 ≤ M
  | [], _ => pos
  | a :: rest, all =>
    have ih := foldNatMax_succ_le pos fun i mem => all i (.tail _ mem)
    have ha := all a (.head _)
    show natMax (f a) (foldNatMax rest f) + 1 ≤ M from
      match Nat.decLe (f a) (foldNatMax rest f) with
      | isTrue le =>
        Nat.le_trans (Nat.le_of_eq (congrArg (· + 1) (if_pos le : natMax (f a) (foldNatMax rest f) = _))) ih
      | isFalse notLe =>
        Nat.le_trans (Nat.le_of_eq (congrArg (· + 1) (if_neg notLe : natMax (f a) (foldNatMax rest f) = _))) ha

/-- Decidable `Nat` minimum without core `Min` typeclass axioms. -/
def natMin (a b : Nat) : Nat := if a ≤ b then a else b

theorem natMin_le_left (a b : Nat) : natMin a b ≤ a :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_of_eq (if_pos le)
  | isFalse notLe => Nat.le_trans (Nat.le_of_eq (if_neg notLe))
      (Nat.le_of_lt (Nat.gt_of_not_le notLe))

theorem natMin_le_right (a b : Nat) : natMin a b ≤ b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans (Nat.le_of_eq (if_pos le)) le
  | isFalse notLe => Nat.le_of_eq (if_neg notLe)

theorem le_natMin {a b c : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ natMin a b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans ha (Nat.le_of_eq (if_pos le).symm)
  | isFalse notLe => Nat.le_trans hb (Nat.le_of_eq (if_neg notLe).symm)

theorem natMin_eq_left {a b : Nat} (le : a ≤ b) : natMin a b = a :=
  if_pos le

theorem natMin_eq_right {a b : Nat} (le : b ≤ a) : natMin a b = b :=
  match Nat.decLe a b with
  | isTrue ab => (if_pos ab).trans (Nat.le_antisymm ab le)
  | isFalse notLe => if_neg notLe

theorem sub_natMin_right (x d : Nat) : x - natMin d x = x - d :=
  match Nat.decLe d x with
  | isTrue dx => congrArg (x - ·) (natMin_eq_left dx)
  | isFalse notDx =>
    have xd : x ≤ d := Nat.le_of_lt (Nat.gt_of_not_le notDx)
    (congrArg (x - ·) (natMin_eq_right xd)).trans
      ((sub_eq_zero_of_le (Nat.le_refl x)).trans (sub_eq_zero_of_le xd).symm)

theorem natBlt_true_iff {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  ⟨fun h => Nat.le_of_ble_eq_true h, fun lt => Nat.ble_eq_true_of_le lt⟩

theorem natBlt_false_iff {a b : Nat} : Nat.blt a b = false ↔ b ≤ a :=
  ⟨fun h => (Nat.lt_or_ge a b).elim (fun lt => Bool.noConfusion ((natBlt_true_iff.mpr lt).symm.trans h)) id,
   fun le => Naturals.ble_false_of_lt (Nat.lt_succ_of_le le)⟩

theorem natBle_true_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem natBle_false_iff (a b : Nat) : Nat.ble a b = false ↔ b < a :=
  ⟨fun h => (Nat.lt_or_ge b a).elim id
      (fun le => Bool.noConfusion ((Nat.ble_eq_true_of_le le).symm.trans h)),
   fun lt => Naturals.ble_false_of_lt lt⟩

theorem natBeq_true_iff {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun same => same ▸ beq_self a⟩

def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

theorem boolEq_refl : ∀ (a : Bool), boolEq a a = true
  | true => rfl
  | false => rfl

theorem boolEq_true_iff : ∀ (a b : Bool), boolEq a b = true ↔ a = b
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem boolEq_false_iff : ∀ (a b : Bool), boolEq a b = false ↔ a ≠ b
  | true, true => ⟨fun h => Bool.noConfusion h, fun ne => absurd rfl ne⟩
  | false, false => ⟨fun h => Bool.noConfusion h, fun ne => absurd rfl ne⟩
  | true, false => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  | false, true => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩

def unitEq (_ _ : Unit) : Bool := true

theorem unitEq_true_iff : ∀ (a b : Unit), unitEq a b = true ↔ a = b
  | (), () => ⟨fun _ => rfl, fun _ => rfl⟩

theorem bool_or_false_left (b : Bool) : (false || b) = b := rfl

theorem bool_or_true_right (a : Bool) : (a || true) = true := by
  cases a <;> rfl

theorem bool_or_assoc (a b c : Bool) : ((a || b) || c) = (a || (b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## `ite`/`dite` and Euclidean `div`/`mod` helpers -/

theorem ite_pos' {c : Prop} [h : Decidable c] (hc : c) {α : Sort u} {t e : α} :
    (if c then t else e) = t :=
  match h with
  | isTrue _ => rfl
  | isFalse hn => absurd hc hn

theorem ite_neg' {c : Prop} [h : Decidable c] (hc : ¬ c) {α : Sort u} {t e : α} :
    (if c then t else e) = e :=
  match h with
  | isTrue ht => absurd ht hc
  | isFalse _ => rfl

theorem dite_pos' {c : Prop} [h : Decidable c] (hc : c) {α : Sort u} {t : c → α} {e : ¬ c → α} :
    (if hc' : c then t hc' else e hc') = t hc :=
  match h with
  | isTrue _ => rfl
  | isFalse hn => absurd hc hn

theorem dite_neg' {c : Prop} [h : Decidable c] (hc : ¬ c) {α : Sort u} {t : c → α} {e : ¬ c → α} :
    (if hc' : c then t hc' else e hc') = e hc :=
  match h with
  | isTrue ht => absurd ht hc
  | isFalse _ => rfl

theorem div_go_irrel (y : Nat) (hy : 0 < y) :
    ∀ (f₁ : Nat) {f₂ x : Nat} (h₁ : x < f₁) (h₂ : x < f₂),
      Nat.div.go y hy f₁ x h₁ = Nat.div.go y hy f₂ x h₂
  | 0, _, _, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | f₁ + 1, 0, _, _, h₂ => absurd h₂ (Nat.not_lt_zero _)
  | f₁ + 1, f₂ + 1, x, h₁, h₂ => by
    rw [Nat.div.go.eq_1, Nat.div.go.eq_1]
    split
    · exact congrArg (· + 1) (div_go_irrel y hy f₁ _ _)
    · rfl

theorem mod_go_irrel (y : Nat) (hy : 0 < y) :
    ∀ (f₁ : Nat) {f₂ x : Nat} (h₁ : x < f₁) (h₂ : x < f₂),
      Nat.modCore.go y hy f₁ x h₁ = Nat.modCore.go y hy f₂ x h₂
  | 0, _, _, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | f₁ + 1, 0, _, _, h₂ => absurd h₂ (Nat.not_lt_zero _)
  | f₁ + 1, f₂ + 1, x, h₁, h₂ => by
    rw [Nat.modCore.go.eq_1, Nat.modCore.go.eq_1]
    split
    · exact mod_go_irrel y hy f₁ _ _
    · rfl

theorem div_add_self (y : Nat) (hy : 0 < y) (x : Nat) : (x + y) / y = x / y + 1 := by
  change (x + y).div y = x.div y + 1
  rw [Nat.div.eq_1 (x + y) y, Nat.div.eq_1 x y]
  split
  · rw [Nat.div.go.eq_1]
    have hle : y ≤ x + y := Nat.le_add_left y x
    split
    · have aux : ∀ {z} (eq : z = x) (hz : z < x + y),
          Nat.div.go y hy (x + y) z hz = Nat.div.go y hy x.succ x (Nat.lt_succ_self x) := by
        intro z eq hz
        cases eq
        exact div_go_irrel y hy (x + y) hz (Nat.lt_succ_self x)
      exact congrArg (· + 1) (aux (Naturals.add_sub_cancel x y) _)
    · exact absurd hle ‹_›
  · exact absurd hy ‹_›

theorem mod_add_self (y : Nat) (hy : 0 < y) (x : Nat) : (x + y) % y = x % y := by
  change (x + y).mod y = x.mod y
  cases y with
  | zero => exact absurd hy (Nat.lt_irrefl 0)
  | succ y' =>
    have hxy : x + y'.succ = (x + y').succ := rfl
    rw [hxy, Nat.mod.eq_2]
    have hle : y'.succ ≤ (x + y').succ := Nat.le_add_left y'.succ x
    rw [ite_pos' hle, Nat.modCore.eq_1, dite_pos' hy, Nat.modCore.go.eq_1, dite_pos' hle]
    have aux : ∀ {z} (eq : z = x) (hz : z < (x + y').succ),
        Nat.modCore.go y'.succ hy (x + y').succ z hz =
          Nat.modCore.go y'.succ hy x.succ x (Nat.lt_succ_self x) := by
      intro z eq hz
      cases eq
      exact mod_go_irrel y'.succ hy (x + y').succ hz (Nat.lt_succ_self x)
    have hsub : (x + y').succ - y'.succ = x := Naturals.add_sub_cancel x y'.succ
    rw [aux hsub _]
    cases x with
    | zero =>
      rw [Nat.mod.eq_1, Nat.modCore.go.eq_1]
      exact dite_neg' (Nat.not_le_of_gt hy)
    | succ x' =>
      rw [Nat.mod.eq_2]
      split
      · rw [Nat.modCore.eq_1, dite_pos' hy]
      · rw [Nat.modCore.go.eq_1]
        exact dite_neg' ‹_›

theorem div_eq_zero_of_lt {r y : Nat} (hy : 0 < y) (hlt : r < y) : r / y = 0 := by
  change r.div y = 0
  rw [Nat.div.eq_1 r y, dite_pos' hy, Nat.div.go.eq_1]
  exact dite_neg' (Nat.not_le_of_gt hlt)

theorem mod_eq_self_of_lt {r y : Nat} (hy : 0 < y) (hlt : r < y) : r % y = r := by
  change r.mod y = r
  cases r with
  | zero => rfl
  | succ r' =>
    cases y with
    | zero => exact absurd hy (Nat.lt_irrefl 0)
    | succ y' =>
      rw [Nat.mod.eq_2, ite_neg' (Nat.not_le_of_gt hlt)]

theorem div_mul_add_rem {y : Nat} (hy : 0 < y) {r : Nat} (hlt : r < y) :
    ∀ q : Nat, (q * y + r) / y = q
  | 0 =>
    (congrArg (fun k => (k + r) / y) (Nat.zero_mul y)).trans
      ((congrArg (· / y) (Nat.zero_add r)).trans (div_eq_zero_of_lt hy hlt))
  | q + 1 => by
    have eq1 : (q + 1) * y + r = (q * y + r) + y :=
      (congrArg (· + r) (Nat.succ_mul q y)).trans (Nat.add_right_comm (q * y) y r)
    rw [eq1, div_add_self y hy (q * y + r), div_mul_add_rem hy hlt q]

theorem div_mod_decomp_bound (y : Nat) (hy : 0 < y) :
    ∀ n a : Nat, a < n → a = (a / y) * y + a % y ∧ a % y < y
  | 0, _, lt => absurd lt (Nat.not_lt_zero _)
  | n + 1, a, lt =>
    match Nat.lt_or_ge a y with
    | .inl ay => by
      refine ⟨?_, ?_⟩
      · rw [div_eq_zero_of_lt hy ay, mod_eq_self_of_lt hy ay, Nat.zero_mul, Nat.zero_add]
      · rw [mod_eq_self_of_lt hy ay]; exact ay
    | .inr ya => by
      have sub_lt : a - y < n := by
        have hpos : a - y + 1 ≤ a := by
          have h1 : 1 ≤ y := hy
          calc a - y + 1 ≤ a - y + y := Nat.add_le_add_left h1 _
            _ = a := Naturals.sub_add_cancel ya
        exact Nat.le_trans hpos (Nat.le_of_succ_le_succ lt)
      obtain ⟨eq, rem⟩ := div_mod_decomp_bound y hy n (a - y) sub_lt
      have ha : a = (a - y) + y := (Naturals.sub_add_cancel ya).symm
      have hdiv : a / y = (a - y) / y + 1 :=
        (congrArg (· / y) ha).trans (div_add_self y hy (a - y))
      have hmod : a % y = (a - y) % y :=
        (congrArg (· % y) ha).trans (mod_add_self y hy (a - y))
      refine ⟨?_, ?_⟩
      · calc a = (a - y) + y := ha
          _ = ((a - y) / y * y + (a - y) % y) + y := congrArg (· + y) eq
          _ = ((a - y) / y * y + y) + (a - y) % y := Nat.add_right_comm _ _ _
          _ = ((a - y) / y + 1) * y + (a - y) % y :=
              congrArg (· + (a - y) % y) (Nat.succ_mul ((a - y) / y) y).symm
          _ = (a / y) * y + a % y := by rw [← hdiv, ← hmod]
      · rw [hmod]
        exact rem

theorem div_mod_decomp {y : Nat} (hy : 0 < y) (a : Nat) :
    a = (a / y) * y + a % y ∧ a % y < y :=
  div_mod_decomp_bound y hy (a + 1) a (Nat.lt_succ_self a)

theorem lt_ceil_div_iff {b : Nat} (hb : 0 < b) :
    ∀ k a : Nat, k * b < a ↔ k < (a + b - 1) / b
  | 0, 0 => by
    have hsub : b - 1 < b := by
      cases b with
      | zero => exact absurd hb (Nat.lt_irrefl 0)
      | succ b' => exact Nat.lt_succ_self b'
    rw [Nat.zero_mul, Nat.zero_add, div_eq_zero_of_lt hb hsub]
  | 0, a' + 1 => by
    have eq1 : a' + 1 + b - 1 = a' + b := by
      calc a' + 1 + b - 1 = (a' + b + 1) - 1 := congrArg (· - 1) (Nat.add_right_comm a' 1 b)
        _ = a' + b := Naturals.add_sub_cancel (a' + b) 1
    rw [Nat.zero_mul, eq1, div_add_self b hb a']
    exact ⟨fun _ => Nat.succ_pos _, fun _ => Nat.succ_pos _⟩
  | k + 1, a =>
    match Nat.lt_or_ge a b with
    | .inl ab => by
      have notLhs : ¬ (k + 1) * b < a :=
        Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_lt ab)
          (Nat.le_trans (Nat.le_add_left b (k * b)) (Nat.le_of_eq (Nat.succ_mul k b).symm)))
      have notRhs : ¬ k + 1 < (a + b - 1) / b := by
        cases a with
        | zero =>
          have hsub : b - 1 < b := by
            cases b with
            | zero => exact absurd hb (Nat.lt_irrefl 0)
            | succ b' => exact Nat.lt_succ_self b'
          rw [Nat.zero_add, div_eq_zero_of_lt hb hsub]
          exact Nat.not_lt_zero _
        | succ a' =>
          have eq1 : a' + 1 + b - 1 = a' + b := by
            calc a' + 1 + b - 1 = (a' + b + 1) - 1 := congrArg (· - 1) (Nat.add_right_comm a' 1 b)
              _ = a' + b := Naturals.add_sub_cancel (a' + b) 1
          have ha' : a' < b := Nat.lt_trans (Nat.lt_succ_self a') ab
          rw [eq1, div_add_self b hb a', div_eq_zero_of_lt hb ha', Nat.zero_add]
          exact Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le k))
      exact ⟨fun lt => absurd lt notLhs, fun lt => absurd lt notRhs⟩
    | .inr ba => by
      let a' := a - b
      have ha : a = a' + b := (Naturals.sub_add_cancel ba).symm
      have eq1 : a + b - 1 = (a' + b - 1) + b := by
        rw [ha]
        cases b with
        | zero => exact absurd hb (Nat.lt_irrefl 0)
        | succ b' =>
          have lhs : a' + (b' + 1) + (b' + 1) - 1 = a' + (b' + 1) + b' := rfl
          have rhs : a' + (b' + 1) - 1 + (b' + 1) = (a' + b') + (b' + 1) := rfl
          rw [lhs, rhs]
          calc a' + (b' + 1) + b' = a' + ((b' + 1) + b') := Nat.add_assoc _ _ _
            _ = a' + (b' + (b' + 1)) := congrArg (a' + ·) (Nat.add_comm (b' + 1) b')
            _ = (a' + b') + (b' + 1) := (Nat.add_assoc _ _ _).symm
      have hdiv : (a + b - 1) / b = (a' + b - 1) / b + 1 :=
        eq1 ▸ div_add_self b hb (a' + b - 1)
      have ih := lt_ceil_div_iff hb k a'
      have lhsIff : (k + 1) * b < a ↔ k * b < a' := by
        rw [ha, Nat.succ_mul, Nat.add_comm (k * b) b, Nat.add_comm a' b]
        exact Naturals.add_lt_add_left_iff
      have rhsIff : k + 1 < (a + b - 1) / b ↔ k < (a' + b - 1) / b := by
        rw [hdiv]
        exact ⟨fun lt => Nat.lt_of_succ_lt_succ lt, fun lt => Nat.succ_lt_succ lt⟩
      exact lhsIff.trans (ih.trans rhsIff.symm)

/-! ## `Nat` subtraction and saturation helpers -/

theorem le_pred_of_succ_le {a b : Nat} (h : a + 1 ≤ b) : a ≤ b - 1 :=
  match b, h with
  | _ + 1, h => Nat.le_of_succ_le_succ h

theorem le_sub_add_nat (a b : Nat) : a ≤ (a - b) + b :=
  match Nat.le_total a b with
  | .inl le => Nat.le_trans le (Nat.le_add_left b (a - b))
  | .inr ge => Nat.le_of_eq (Naturals.sub_add_cancel ge).symm

theorem le_add_sub_self_nat (a b : Nat) : a ≤ b + (a - b) :=
  (Nat.add_comm (a - b) b).symm ▸ le_sub_add_nat a b

theorem sub_le_add_sub_nat (a b c : Nat) : a - c ≤ (a - b) + (b - c) :=
  Naturals.sub_le_of_le_add
    (Nat.le_trans (le_sub_add_nat a b)
      (Nat.le_trans (Nat.add_le_add_left (le_sub_add_nat b c) (a - b))
        (Nat.le_of_eq ((Nat.add_assoc (a - b) (b - c) c).symm.trans
          (Nat.add_comm ((a - b) + (b - c)) c)))))

theorem sub_eq_sub_succ_add_one : ∀ {T t : Nat}, t < T → T - t = (T - (t + 1)) + 1
  | 0, _, lt => absurd lt (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | T + 1, t + 1, lt =>
    (Nat.succ_sub_succ T t).trans
      ((sub_eq_sub_succ_add_one (Nat.lt_of_succ_lt_succ lt)).trans
        (congrArg (· + 1) (Nat.succ_sub_succ T (t + 1)).symm))

theorem sub_sub_mid {m u v : Nat} (hv : v ≤ m) (le : u ≤ v) : (m - u) - (m - v) = v - u := by
  apply add_right_cancel (m - v)
  rw [Naturals.sub_add_cancel (Naturals.sub_antitone m le)]
  apply add_right_cancel u
  calc m - u + u
      = m := Naturals.sub_add_cancel (Nat.le_trans le hv)
    _ = m - v + v := (Naturals.sub_add_cancel hv).symm
    _ = m - v + (v - u + u) := congrArg (m - v + ·) (Naturals.sub_add_cancel le).symm
    _ = m - v + (v - u) + u := (Nat.add_assoc _ _ _).symm
    _ = (v - u + (m - v)) + u := congrArg (· + u) (Nat.add_comm _ _)

theorem add_sub_mid {m x y : Nat} (hx : x ≤ m) : (m + y) - (m - x) = x + y := by
  rw [show m + y = (m - x) + (x + y) by
    rw [← Nat.add_assoc, Naturals.sub_add_cancel hx]]
  exact Naturals.add_sub_cancel_left (m - x) (x + y)

/-- Strict upper bound under saturating subtraction (`0` axioms). -/
theorem sub_lt_of_lt_add {x H d y : Nat} (hHd : H ≤ d) (hdx : d ≤ x) (hlt : x < H + y) :
    x - d < y := by
  have hHs : H ≤ x := Nat.le_trans hHd hdx
  have hSum : H + (x - H) = x := Naturals.add_sub_of_le hHs
  have hltSum : H + (x - H) < H + y := by rw [hSum]; exact hlt
  have hlt1 : H + (x - H).succ ≤ H + y := (Nat.add_succ H (x - H)).symm ▸ hltSum
  have h1 : x - H < y := Naturals.le_of_add_le_add_left hlt1
  exact Nat.lt_of_le_of_lt (Naturals.sub_antitone x hHd) h1

/-- Left distributivity of `Nat` multiplication without `propext`. -/
theorem mul_add_nat (a : Nat) : ∀ b c : Nat, a * (b + c) = a * b + a * c
  | _, 0 => rfl
  | b, c + 1 =>
    (Nat.mul_succ a (b + c)).trans
      ((congrArg (· + a) (mul_add_nat a b c)).trans
        ((Nat.add_assoc (a * b) (a * c) a).trans
          (congrArg (a * b + ·) (Nat.mul_succ a c).symm)))

/-- Monotonicity of Euclidean division on `Nat` without `propext`. -/
theorem div_mono_nat {a b : Nat} (hle : a ≤ b) : ∀ k : Nat, a / k ≤ b / k
  | 0 => by
    change a.div 0 ≤ b.div 0
    rw [Nat.div.eq_1 a 0, Nat.div.eq_1 b 0,
        dite_neg' (Nat.lt_irrefl 0), dite_neg' (Nat.lt_irrefl 0)]
    exact Nat.le_refl 0
  | k + 1 => by
    have hk : 0 < k + 1 := Nat.succ_pos k
    have da := div_mod_decomp hk a
    have db := div_mod_decomp hk b
    cases Nat.lt_or_ge (b / (k + 1)) (a / (k + 1)) with
    | inr ge => exact ge
    | inl lt =>
      have hsucc : b / (k + 1) + 1 ≤ a / (k + 1) := lt
      have hmul : (b / (k + 1)) * (k + 1) + (k + 1) ≤ (a / (k + 1)) * (k + 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right (k + 1) hsucc
      have hlt : b < a := by
        calc b = (b / (k + 1)) * (k + 1) + b % (k + 1) := db.1
          _ < (b / (k + 1)) * (k + 1) + (k + 1) := Nat.add_lt_add_left db.2 _
          _ ≤ (a / (k + 1)) * (k + 1) := hmul
          _ ≤ (a / (k + 1)) * (k + 1) + a % (k + 1) := Nat.le_add_right _ _
          _ = a := da.1.symm
      exact absurd hle (Nat.not_le_of_gt hlt)

/-- Subadditivity of saturating subtraction over sums (`0` axioms). -/
theorem sub_add_le_add_sub_nat (a b c d : Nat) : (a + c) - (b + d) ≤ (a - b) + (c - d) := by
  have ha : a ≤ (a - b) + b := le_sub_add_nat a b
  have hc : c ≤ (c - d) + d := le_sub_add_nat c d
  have hac : a + c ≤ ((a - b) + (c - d)) + (b + d) :=
    Nat.le_trans (Nat.add_le_add ha hc)
      (Nat.le_of_eq (Nat.add_add_add_comm (a - b) b (c - d) d))
  exact Naturals.sub_le_of_le_add (Nat.add_comm ((a - b) + (c - d)) (b + d) ▸ hac)

/-- Difference-of-differences bound under saturating subtraction (`0` axioms). -/
theorem sub_sub_le_add_sub_nat (a b c d : Nat) : (a - c) - (b - d) ≤ (a - b) + (d - c) := by
  have h1 : a ≤ (a - b) + b := le_sub_add_nat a b
  have h2 : b ≤ (b - d) + d := le_sub_add_nat b d
  have h3 : d ≤ (d - c) + c := le_sub_add_nat d c
  have h4 : a ≤ (a - b) + ((b - d) + ((d - c) + c)) :=
    Nat.le_trans h1 (Nat.add_le_add_left (Nat.le_trans h2 (Nat.add_le_add_left h3 (b - d))) (a - b))
  have h5 : a ≤ ((a - b) + (d - c)) + (c + (b - d)) := by
    refine Nat.le_trans h4 (Nat.le_of_eq ?_)
    calc (a - b) + ((b - d) + ((d - c) + c))
        = (a - b) + (((b - d) + (d - c)) + c) := congrArg ((a - b) + ·) (Nat.add_assoc _ _ _).symm
      _ = (a - b) + (((d - c) + (b - d)) + c) := congrArg (fun x => (a - b) + (x + c)) (Nat.add_comm _ _)
      _ = (a - b) + ((d - c) + ((b - d) + c)) := congrArg ((a - b) + ·) (Nat.add_assoc _ _ _)
      _ = ((a - b) + (d - c)) + ((b - d) + c) := (Nat.add_assoc _ _ _).symm
      _ = ((a - b) + (d - c)) + (c + (b - d)) := congrArg (((a - b) + (d - c)) + ·) (Nat.add_comm _ _)
  rw [Naturals.sub_sub a c (b - d)]
  exact Naturals.sub_le_of_le_add (Nat.add_comm ((a - b) + (d - c)) (c + (b - d)) ▸ h5)

/-- Positive floor survival under saturating subtraction (`0` axioms): when `0 < floor`,
`floor ≤ reserve - draw ↔ floor + draw ≤ reserve`. -/
theorem positiveFloor {floor draw reserve : Nat} (hp : 0 < floor) :
    floor ≤ reserve - draw ↔ floor + draw ≤ reserve :=
  ⟨fun hle =>
     match Nat.lt_or_ge reserve draw with
     | .inl hlt =>
       have hz : reserve - draw = 0 := sub_eq_zero_of_le (Nat.le_of_lt hlt)
       have hpos : 0 < reserve - draw := Nat.lt_of_lt_of_le hp hle
       absurd (hz ▸ hpos) (Nat.lt_irrefl 0)
     | .inr hge =>
       (Naturals.sub_add_cancel hge) ▸ Nat.add_le_add_right hle draw,
   fun hle => Naturals.le_sub_of_add_le (Nat.add_comm floor draw ▸ hle)⟩

/-- Actual debit `r - (r - d)` under saturating subtraction never exceeds `d` (`0` axioms). -/
theorem actual_draw_le_draw (r d : Nat) : r - (r - d) ≤ d :=
  Naturals.sub_le_of_le_add (le_sub_add_nat r d)

/-- Strict antitone subtraction below `x` (`0` axioms): `a < b → b ≤ x → x - b < x - a`. -/
theorem sub_lt_sub_of_lt {a b x : Nat} (hlt : a < b) (hle : b ≤ x) : x - b < x - a := by
  have hx : (x - b) + (a + 1) ≤ (x - a) + a :=
    Nat.le_trans (Nat.add_le_add_left hlt (x - b))
      (Nat.le_trans (Nat.le_of_eq (Naturals.sub_add_cancel hle)) (le_sub_add_nat x a))
  have eq1 : (x - b + 1) + a = (x - b) + (a + 1) :=
    (Nat.add_assoc (x - b) 1 a).trans (congrArg ((x - b) + ·) (Nat.add_comm 1 a))
  exact le_of_add_le_add_right a (eq1.symm ▸ hx)

/-- Telescoping saturating differences along `a ≤ b ≤ c` (`0` axioms). -/
theorem sub_sub_cancel_mono {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (c - b) + (b - a) = c - a := by
  have h1 : ((c - b) + (b - a)) + a = c :=
    ((Nat.add_assoc (c - b) (b - a) a).trans
      (congrArg ((c - b) + ·) (Naturals.sub_add_cancel hab))).trans
      (Naturals.sub_add_cancel hbc)
  exact add_right_cancel a (h1.trans (Naturals.sub_add_cancel (Nat.le_trans hab hbc)).symm)

/-- Quotient-remainder decomposition `n = d * q + r` with `r < d` whenever `0 < d` (`0` axioms). -/
theorem div_rem {d : Nat} (hd : 0 < d) (n : Nat) : ∃ q r, n = d * q + r ∧ r < d :=
  let h := div_mod_decomp hd n
  ⟨n / d, n % d, h.1.trans (congrArg (· + n % d) (Nat.mul_comm (n / d) d)), h.2⟩

/-- `(d * q + r) / d = q` whenever `0 < d` and `r < d` (`0` axioms). -/
theorem div_mul_add_of_lt {d r : Nat} (hd : 0 < d) (hr : r < d) (q : Nat) :
    (d * q + r) / d = q :=
  (congrArg (· / d) (congrArg (· + r) (Nat.mul_comm d q))).trans (div_mul_add_rem hd hr q)

/-- `(d * q + r) % d = r` whenever `0 < d` and `r < d` (`0` axioms). -/
theorem mod_mul_add_of_lt {d r : Nat} (hd : 0 < d) (hr : r < d) :
    ∀ q : Nat, (d * q + r) % d = r
  | 0 => (congrArg (· % d) ((congrArg (· + r) (Nat.mul_zero d)).trans (Nat.zero_add r))).trans
      (mod_eq_self_of_lt hd hr)
  | q + 1 =>
    have hEq : d * (q + 1) + r = (d * q + r) + d :=
      (congrArg (· + r) (Nat.mul_succ d q)).trans (Nat.add_right_comm (d * q) d r)
    (congrArg (· % d) hEq).trans ((mod_add_self d hd _).trans (mod_mul_add_of_lt hd hr q))

/-- `(d * a + b) / d = a + b / d` whenever `0 < d` (`0` axioms). -/
theorem div_mul_add_gen {d : Nat} (hd : 0 < d) (b a : Nat) :
    (d * a + b) / d = a + b / d :=
  let h := div_mod_decomp hd b
  have hb : b = d * (b / d) + b % d :=
    h.1.trans (congrArg (· + b % d) (Nat.mul_comm (b / d) d))
  have hSum : d * a + b = d * (a + b / d) + b % d :=
    ((congrArg (d * a + ·) hb).trans (Nat.add_assoc (d * a) (d * (b / d)) (b % d)).symm).trans
      (congrArg (· + b % d) (mul_add_nat d a (b / d)).symm)
  (congrArg (· / d) hSum).trans (div_mul_add_of_lt hd h.2 (a + b / d))

end CoreHelpers

end Becoming
