/-!
# Constructive `0`-Axiom `Init`-Only Arithmetic & List Toolkit (`Dao.Core.Arithmetic`)

Distilled from:
- `Becoming.Prelude` (`fd3b1e5c66`)
- `Becoming.CoreHelpers` (`fd3b1e5c66`)
- `WorldModelLanguage.MetaPolarity` (`032f51f42b`)

Provides constructive `Nat` cancellation, subtraction, division, `min`/`max`, `Int` distance and
triangle inequality helpers, universe-polymorphic `List`/`total`/`steps`/`Distinct` combinators,
pigeonhole (`revisitsWithin`), stretch balances, and the discrete Weierstrass residual floor
(`weierstrassList`, `residualStackUniformFloor`) with strictly `#[]` axioms (`0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`).
-/

namespace Dao.Core.Arithmetic

universe u v

/-! ## 1. Constructive `Nat` Cancellation, Subtraction & Products -/

/-- What is at least `a` is `a` plus some excess `m`. -/
theorem leDest {a b : Nat} (le : a ≤ b) : ∃ m, b = a + m := by
  induction le with
  | refl => exact ⟨0, rfl⟩
  | step _ earlier =>
    exact match earlier with
      | ⟨m, same⟩ => ⟨m + 1, congrArg Nat.succ same⟩

/-- What is at least `c` is some `k` plus `c`. -/
theorem existsAddOfLe {c n : Nat} (le : c ≤ n) : ∃ k, n = k + c :=
  match leDest le with
  | ⟨k, sum⟩ => ⟨k, sum.trans (Nat.add_comm c k)⟩

/-- Right addition cancellation for `Nat` inequalities (`0` axioms). -/
theorem leOfAddLeAddRight : ∀ {a b : Nat} (k : Nat), a + k ≤ b + k → a ≤ b
  | _, _, 0, h => h
  | _, _, k + 1, h => leOfAddLeAddRight k (Nat.le_of_succ_le_succ h)

/-- Left addition cancellation for `Nat` inequalities (`0` axioms). -/
theorem leOfAddLeAddLeft {a b k : Nat} (h : k + a ≤ k + b) : a ≤ b :=
  leOfAddLeAddRight k ((Nat.add_comm a k) ▸ (Nat.add_comm b k) ▸ h)

/-- Right addition cancellation for `Nat` equality (`0` axioms). -/
theorem addRightCancel : ∀ {a b : Nat} (k : Nat), a + k = b + k → a = b
  | _, _, 0, h => h
  | _, _, k + 1, h => addRightCancel k (Nat.succ.inj h)

/-- Left addition cancellation for `Nat` equality (`0` axioms). -/
theorem addLeftCancel {a b k : Nat} (same : k + a = k + b) : a = b :=
  addRightCancel k ((Nat.add_comm a k).trans (same.trans (Nat.add_comm k b)))

/-- Reconstructing `k` from `m ≤ k` (`0` axioms). -/
theorem addSubOfLe : ∀ {m k : Nat}, m ≤ k → m + (k - m) = k
  | 0, k, _ => Nat.zero_add k
  | _ + 1, 0, le => absurd le (Nat.not_succ_le_zero _)
  | m + 1, k + 1, le =>
    (congrArg (m + 1 + ·) (Nat.succ_sub_succ k m)).trans
      ((Nat.add_right_comm m 1 (k - m)).trans
        (congrArg (· + 1) (addSubOfLe (Nat.le_of_succ_le_succ le))))

/-- Cancelling `c` from `a - c + c` when `c ≤ a` (`0` axioms). -/
theorem subAddCancel : ∀ {a c : Nat}, c ≤ a → a - c + c = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, c + 1, h =>
    (congrArg (· + (c + 1)) (Nat.succ_sub_succ a c)).trans
      (congrArg (· + 1) (subAddCancel (Nat.le_of_succ_le_succ h)))

/-- `n - m = 0` whenever `n ≤ m` (`0` axioms). -/
theorem subEqZeroOfLe : ∀ {n m : Nat}, n ≤ m → n - m = 0
  | 0, m, _ => Nat.zero_sub m
  | _ + 1, 0, le => absurd le (Nat.not_succ_le_zero _)
  | n + 1, m + 1, le =>
    (Nat.succ_sub_succ n m).trans (subEqZeroOfLe (Nat.le_of_succ_le_succ le))

/-- `a + c - c = a` (`0` axioms). -/
theorem addSubCancel (a : Nat) : ∀ c : Nat, a + c - c = a
  | 0 => rfl
  | c + 1 => (Nat.succ_sub_succ (a + c) c).trans (addSubCancel a c)

/-- `c + a - c = a` (`0` axioms). -/
theorem addSubCancelLeft (c a : Nat) : c + a - c = a :=
  (congrArg (· - c) (Nat.add_comm c a)).trans (addSubCancel a c)

/-- `(a + c) - (b + c) = a - b` (`0` axioms). -/
theorem natAddSubAddRight (a b : Nat) : ∀ c : Nat, (a + c) - (b + c) = a - b
  | 0 => rfl
  | c + 1 => (Nat.succ_sub_succ (a + c) (b + c)).trans (natAddSubAddRight a b c)

theorem leOfAddLeLeft {a b c : Nat} (h : a + b ≤ c) : b ≤ c :=
  Nat.le_trans (Nat.le_add_left b a) h

theorem leOfAddLeRight {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

/-- `a + b ≤ n → b ≤ n - a` (`0` axioms). -/
theorem leSubOfAddLe {a b n : Nat} (h : a + b ≤ n) : b ≤ n - a :=
  leOfAddLeAddLeft (k := a)
    (Nat.le_trans h (Nat.le_of_eq (addSubOfLe (leOfAddLeRight h)).symm))

/-- `a ≤ n → b ≤ n - a → a + b ≤ n` (`0` axioms). -/
theorem addLeOfLeSub {a b n : Nat} (within : a ≤ n) (h : b ≤ n - a) : a + b ≤ n :=
  Nat.le_trans (Nat.add_le_add_left h a) (Nat.le_of_eq (addSubOfLe within))

/-- Subtracting a larger value leaves no larger remainder (`0` axioms). -/
theorem subAntitone (n : Nat) {a b : Nat} (h : a ≤ b) : n - b ≤ n - a := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (Nat.pred_le _) ih

/-- Iterated subtraction collapses to subtracting the sum (`0` axioms). -/
theorem subSub (n a : Nat) : ∀ b : Nat, n - a - b = n - (a + b)
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (subSub n a b)

/-- Telescoping saturating differences along `a ≤ b ≤ c` (`0` axioms). -/
theorem subSubCancelMono {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (c - b) + (b - a) = c - a := by
  have h1 : ((c - b) + (b - a)) + a = c :=
    ((Nat.add_assoc (c - b) (b - a) a).trans
      (congrArg ((c - b) + ·) (subAddCancel hab))).trans
      (subAddCancel hbc)
  exact addRightCancel a (h1.trans (subAddCancel (Nat.le_trans hab hbc)).symm)

/-- Positive floor survival under saturating subtraction (`0` axioms). -/
theorem positiveFloor {floor draw reserve : Nat} (hp : 0 < floor) :
    floor ≤ reserve - draw ↔ floor + draw ≤ reserve :=
  ⟨fun hle =>
     match Nat.lt_or_ge reserve draw with
     | .inl hlt =>
       have hz : reserve - draw = 0 := subEqZeroOfLe (Nat.le_of_lt hlt)
       have hpos : 0 < reserve - draw := Nat.lt_of_lt_of_le hp hle
       absurd (hz ▸ hpos) (Nat.lt_irrefl 0)
     | .inr hge =>
       (subAddCancel hge) ▸ Nat.add_le_add_right hle draw,
   fun hle => leSubOfAddLe (Nat.add_comm floor draw ▸ hle)⟩

/-- Constructive `Nat` multiplication associativity without `propext`. -/
theorem mulAssocNat : ∀ a b c : Nat, a * b * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    (Nat.mul_succ (a * b) c).trans
      ((congrArg (· + a * b) (mulAssocNat a b c)).trans
        ((Nat.mul_add a (b * c) b).symm.trans (congrArg (a * ·) (Nat.mul_succ b c).symm)))

/-- Right distributivity of `Nat` multiplication (`0` axioms). -/
theorem addMulSplit (a b : Nat) : ∀ c, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => (congrArg (· + (a + b)) (addMulSplit a b c)).trans (Nat.add_add_add_comm _ _ _ _)

/-- Left distributivity of `Nat` multiplication (`0` axioms). -/
theorem mulAddNat (a b c : Nat) : a * (b + c) = a * b + a * c := Nat.mul_add a b c

theorem mulTurn (a b c : Nat) : a * (b * c) = b * (a * c) :=
  (mulAssocNat a b c).symm.trans ((congrArg (· * c) (Nat.mul_comm a b)).trans (mulAssocNat b a c))

theorem mulRightComm (a b c : Nat) : a * b * c = a * c * b :=
  (mulAssocNat a b c).trans ((congrArg (a * ·) (Nat.mul_comm b c)).trans (mulAssocNat a c b).symm)

theorem mulMulMulComm (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) :=
  (mulAssocNat a b (c * d)).trans
    ((congrArg (a * ·) (mulTurn b c d)).trans (mulAssocNat a c (b * d)).symm)

theorem addCongr {a b c d : Nat} (ab : a = b) (cd : c = d) : a + c = b + d :=
  (congrArg (· + c) ab).trans (congrArg (b + ·) cd)

theorem succNeZero (n : Nat) : n + 1 ≠ 0 :=
  fun same => Nat.noConfusion same

theorem subPosOfLt : ∀ {d c : Nat}, d < c → 0 < c - d
  | _, 0, less => absurd less (Nat.not_lt_zero _)
  | 0, c + 1, _ => Nat.succ_pos c
  | d + 1, c + 1, less =>
    Nat.lt_of_lt_of_le (subPosOfLt (Nat.lt_of_succ_lt_succ less))
      (Nat.le_of_eq (Nat.succ_sub_succ c d).symm)

theorem subLeOfLeAdd : ∀ {x y c : Nat}, x ≤ y + c → x - y ≤ c
  | _, 0, _, le => Nat.le_trans le (Nat.le_of_eq (Nat.zero_add _))
  | 0, _ + 1, _, _ => Nat.le_trans (Nat.le_of_eq (Nat.zero_sub _)) (Nat.zero_le _)
  | x + 1, y + 1, _, le =>
    (Nat.succ_sub_succ x y).symm ▸
      subLeOfLeAdd (Nat.le_of_succ_le_succ (Nat.le_trans le (Nat.le_of_eq (Nat.succ_add y _))))

theorem leSubAddNat (a b : Nat) : a ≤ (a - b) + b :=
  match Nat.le_total a b with
  | .inl le => Nat.le_trans le (Nat.le_add_left b (a - b))
  | .inr ge => Nat.le_of_eq (subAddCancel ge).symm

theorem leAddSubSelfNat (a b : Nat) : a ≤ b + (a - b) :=
  (Nat.add_comm (a - b) b).symm ▸ leSubAddNat a b

theorem subLeAddSubNat (a b c : Nat) : a - c ≤ (a - b) + (b - c) :=
  subLeOfLeAdd
    (Nat.le_trans (leSubAddNat a b)
      (Nat.le_trans (Nat.add_le_add_left (leSubAddNat b c) (a - b))
        (Nat.le_of_eq ((Nat.add_assoc (a - b) (b - c) c).symm.trans
          (Nat.add_comm ((a - b) + (b - c)) c)))))

theorem subLtSubOfLt {a b x : Nat} (hlt : a < b) (hle : b ≤ x) : x - b < x - a := by
  have hx : (x - b) + (a + 1) ≤ (x - a) + a :=
    Nat.le_trans (Nat.add_le_add_left hlt (x - b))
      (Nat.le_trans (Nat.le_of_eq (subAddCancel hle)) (leSubAddNat x a))
  have eq1 : (x - b + 1) + a = (x - b) + (a + 1) :=
    (Nat.add_assoc (x - b) 1 a).trans (congrArg ((x - b) + ·) (Nat.add_comm 1 a))
  exact leOfAddLeAddRight a (eq1.symm ▸ hx)

theorem actualDrawLeDraw (r d : Nat) : r - (r - d) ≤ d :=
  subLeOfLeAdd (leSubAddNat r d)

theorem addSubTurn : ∀ x y : Nat, y + (x - y) = x + (y - x)
  | 0, y => (congrArg (y + ·) (Nat.zero_sub y)).trans (Nat.zero_add y).symm
  | x + 1, 0 => (Nat.zero_add (x + 1)).trans (congrArg (x + 1 + ·) (Nat.zero_sub (x + 1))).symm
  | x + 1, y + 1 =>
    (congrArg (y + 1 + ·) (Nat.succ_sub_succ x y)).trans
      ((Nat.add_right_comm y 1 (x - y)).trans
        ((congrArg (· + 1) (addSubTurn x y)).trans
          ((Nat.add_right_comm x (y - x) 1).trans
            (congrArg (x + 1 + ·) (Nat.succ_sub_succ y x).symm))))

theorem addSubTurnAdd (x y u : Nat) : y + (x - y + u) = x + (y - x + u) :=
  (Nat.add_assoc y (x - y) u).symm.trans
    ((congrArg (· + u) (addSubTurn x y)).trans (Nat.add_assoc x (y - x) u))

theorem bookIff {after before taken given taken' given' : Nat}
    (alike : taken + given' = given + taken') :
    after + taken = before + given ↔ after + taken' = before + given' :=
  ⟨fun book =>
     addRightCancel given
       (by
         rw [Nat.add_assoc, Nat.add_comm taken' given, ← alike, ← Nat.add_assoc, book,
           Nat.add_assoc, Nat.add_comm given given', ← Nat.add_assoc]),
   fun book =>
     addRightCancel given'
       (by
         rw [Nat.add_assoc, alike, ← Nat.add_assoc, Nat.add_right_comm after given taken', book,
           Nat.add_right_comm before given' given])⟩

theorem addLtAddLeftIff {k m n : Nat} : k + m < k + n ↔ m < n :=
  ⟨fun h =>
     have h' : k + (m + 1) ≤ k + n :=
       Eq.subst (motive := fun z => z ≤ k + n) (Nat.add_succ k m).symm h
     leOfAddLeAddLeft h',
   fun h => Nat.add_lt_add_left h k⟩

theorem ltOfAddLtAddLeft {k a b : Nat} (lt : k + a < k + b) : a < b :=
  addLtAddLeftIff.mp lt

theorem ltOfMulLtMulRight {a b v : Nat} (lt : a * v < b * v) : a < b :=
  match Nat.decLt a b with
  | isTrue below => below
  | isFalse notBelow =>
    absurd lt (Nat.not_lt_of_le (Nat.mul_le_mul_right _ (Nat.ge_of_not_lt notBelow)))

theorem ltOfMulLtMulLeft {m a b : Nat} (below : m * a < m * b) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl lt => lt
  | .inr ge => absurd (Nat.lt_of_lt_of_le below (Nat.mul_le_mul_left m ge)) (Nat.lt_irrefl _)

theorem leSuccCases {n K : Nat} (le : n ≤ K + 1) : n ≤ K ∨ n = K + 1 :=
  match Nat.lt_or_ge n (K + 1) with
  | .inl lt => Or.inl (Nat.le_of_lt_succ lt)
  | .inr ge => Or.inr (Nat.le_antisymm le ge)

theorem beqSelf : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqSelf n

theorem bleFalseOfLt : ∀ {a b : Nat}, b < a → Nat.ble a b = false
  | 0, _, lt => absurd lt (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, lt => @bleFalseOfLt a b (Nat.lt_of_succ_lt_succ lt)

theorem natBleTrueIff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem natBleFalseIff (a b : Nat) : Nat.ble a b = false ↔ b < a :=
  ⟨fun h => (Nat.lt_or_ge b a).elim id
      (fun le => Bool.noConfusion ((Nat.ble_eq_true_of_le le).symm.trans h)),
   fun lt => bleFalseOfLt lt⟩

theorem natBltTrueIff {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  ⟨fun h => Nat.le_of_ble_eq_true h, fun lt => Nat.ble_eq_true_of_le lt⟩

theorem natBltFalseIff {a b : Nat} : Nat.blt a b = false ↔ b ≤ a :=
  ⟨fun h => (Nat.lt_or_ge a b).elim
      (fun lt => Bool.noConfusion ((natBltTrueIff.mpr lt).symm.trans h)) id,
   fun le => bleFalseOfLt (Nat.lt_succ_of_le le)⟩

theorem natBeqTrueIff {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun same => same ▸ beqSelf a⟩

theorem itePos' {c : Prop} [h : Decidable c] (hc : c) {α : Sort u} {t e : α} :
    (if c then t else e) = t :=
  @if_pos c h hc α t e

theorem iteNeg' {c : Prop} [h : Decidable c] (hc : ¬ c) {α : Sort u} {t e : α} :
    (if c then t else e) = e :=
  @if_neg c h hc α t e

theorem ditePos' {c : Prop} [h : Decidable c] (hc : c) {α : Sort u} {t : c → α} {e : ¬ c → α} :
    (if hc' : c then t hc' else e hc') = t hc :=
  @dif_pos c h hc α t e

theorem diteNeg' {c : Prop} [h : Decidable c] (hc : ¬ c) {α : Sort u} {t : c → α} {e : ¬ c → α} :
    (if hc' : c then t hc' else e hc') = e hc :=
  @dif_neg c h hc α t e

/-! ## 2. Constructive `Nat` Maximum, Minimum & Euclidean Division -/

/-- Decidable `Nat` maximum without core `Max` typeclass axioms. -/
def natMax (a b : Nat) : Nat := if a ≤ b then b else a

theorem leNatMaxLeft (a b : Nat) : a ≤ natMax a b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans le (Nat.le_of_eq (if_pos le).symm)
  | isFalse notLe => Nat.le_of_eq (if_neg notLe).symm

theorem leNatMaxRight (a b : Nat) : b ≤ natMax a b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_of_eq (if_pos le).symm
  | isFalse notLe =>
    Nat.le_trans (Nat.le_of_lt (Nat.gt_of_not_le notLe))
      (Nat.le_of_eq (if_neg notLe).symm)

theorem natMaxLe {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans (Nat.le_of_eq (if_pos le)) hb
  | isFalse notLe => Nat.le_trans (Nat.le_of_eq (if_neg notLe)) ha

theorem natMaxComm (a b : Nat) : natMax a b = natMax b a :=
  Nat.le_antisymm
    (natMaxLe (leNatMaxRight b a) (leNatMaxLeft b a))
    (natMaxLe (leNatMaxRight a b) (leNatMaxLeft a b))

theorem natMaxAssoc (a b c : Nat) : natMax (natMax a b) c = natMax a (natMax b c) :=
  Nat.le_antisymm
    (natMaxLe
      (natMaxLe (leNatMaxLeft a (natMax b c))
        (Nat.le_trans (leNatMaxLeft b c) (leNatMaxRight a (natMax b c))))
      (Nat.le_trans (leNatMaxRight b c) (leNatMaxRight a (natMax b c))))
    (natMaxLe
      (Nat.le_trans (leNatMaxLeft a b) (leNatMaxLeft (natMax a b) c))
      (natMaxLe (Nat.le_trans (leNatMaxRight a b) (leNatMaxLeft (natMax a b) c))
        (leNatMaxRight (natMax a b) c)))

theorem natMaxAddLe (a b c d : Nat) :
    natMax (a + c) (b + d) ≤ natMax a b + natMax c d :=
  natMaxLe
    (Nat.add_le_add (leNatMaxLeft a b) (leNatMaxLeft c d))
    (Nat.add_le_add (leNatMaxRight a b) (leNatMaxRight c d))

/-- Decidable `Nat` minimum without core `Min` typeclass axioms. -/
def natMin (a b : Nat) : Nat := if a ≤ b then a else b

theorem natMinLeLeft (a b : Nat) : natMin a b ≤ a :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_of_eq (if_pos le)
  | isFalse notLe =>
    Nat.le_trans (Nat.le_of_eq (if_neg notLe))
      (Nat.le_of_lt (Nat.gt_of_not_le notLe))

theorem natMinLeRight (a b : Nat) : natMin a b ≤ b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans (Nat.le_of_eq (if_pos le)) le
  | isFalse notLe => Nat.le_of_eq (if_neg notLe)

theorem leNatMin {a b c : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ natMin a b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans ha (Nat.le_of_eq (if_pos le).symm)
  | isFalse notLe => Nat.le_trans hb (Nat.le_of_eq (if_neg notLe).symm)

theorem natMinEqLeft {a b : Nat} (le : a ≤ b) : natMin a b = a :=
  if_pos le

theorem natMinEqRight {a b : Nat} (le : b ≤ a) : natMin a b = b :=
  match Nat.decLe a b with
  | isTrue ab => (if_pos ab).trans (Nat.le_antisymm ab le)
  | isFalse notLe => if_neg notLe

theorem subNatMinRight (x d : Nat) : x - natMin d x = x - d :=
  match Nat.decLe d x with
  | isTrue dx => congrArg (x - ·) (natMinEqLeft dx)
  | isFalse notDx =>
    have xd : x ≤ d := Nat.le_of_lt (Nat.gt_of_not_le notDx)
    (congrArg (x - ·) (natMinEqRight xd)).trans
      ((subEqZeroOfLe (Nat.le_refl x)).trans (subEqZeroOfLe xd).symm)

theorem divGoIrrel (y : Nat) (hy : 0 < y) :
    ∀ (f₁ : Nat) {f₂ x : Nat} (h₁ : x < f₁) (h₂ : x < f₂),
      Nat.div.go y hy f₁ x h₁ = Nat.div.go y hy f₂ x h₂
  | 0, _, _, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | f₁ + 1, 0, _, _, h₂ => absurd h₂ (Nat.not_lt_zero _)
  | f₁ + 1, f₂ + 1, x, h₁, h₂ => by
    rw [Nat.div.go.eq_1, Nat.div.go.eq_1]
    split
    · exact congrArg (· + 1) (divGoIrrel y hy f₁ _ _)
    · rfl

theorem modGoIrrel (y : Nat) (hy : 0 < y) :
    ∀ (f₁ : Nat) {f₂ x : Nat} (h₁ : x < f₁) (h₂ : x < f₂),
      Nat.modCore.go y hy f₁ x h₁ = Nat.modCore.go y hy f₂ x h₂
  | 0, _, _, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | f₁ + 1, 0, _, _, h₂ => absurd h₂ (Nat.not_lt_zero _)
  | f₁ + 1, f₂ + 1, x, h₁, h₂ => by
    rw [Nat.modCore.go.eq_1, Nat.modCore.go.eq_1]
    split
    · exact modGoIrrel y hy f₁ _ _
    · rfl

theorem divAddSelf (y : Nat) (hy : 0 < y) (x : Nat) : (x + y) / y = x / y + 1 := by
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
        exact divGoIrrel y hy (x + y) hz (Nat.lt_succ_self x)
      exact congrArg (· + 1) (aux (addSubCancel x y) _)
    · exact absurd hle ‹_›
  · exact absurd hy ‹_›

theorem modAddSelf (y : Nat) (hy : 0 < y) (x : Nat) : (x + y) % y = x % y := by
  change (x + y).mod y = x.mod y
  cases y with
  | zero => exact absurd hy (Nat.lt_irrefl 0)
  | succ y' =>
    have hxy : x + y'.succ = (x + y').succ := rfl
    rw [hxy, Nat.mod.eq_2]
    have hle : y'.succ ≤ (x + y').succ := Nat.le_add_left y'.succ x
    rw [itePos' hle, Nat.modCore.eq_1, ditePos' hy, Nat.modCore.go.eq_1, ditePos' hle]
    have aux : ∀ {z} (eq : z = x) (hz : z < (x + y').succ),
        Nat.modCore.go y'.succ hy (x + y').succ z hz =
          Nat.modCore.go y'.succ hy x.succ x (Nat.lt_succ_self x) := by
      intro z eq hz
      cases eq
      exact modGoIrrel y'.succ hy (x + y').succ hz (Nat.lt_succ_self x)
    have hsub : (x + y').succ - y'.succ = x := addSubCancel x y'.succ
    rw [aux hsub _]
    cases x with
    | zero =>
      rw [Nat.mod.eq_1, Nat.modCore.go.eq_1]
      exact diteNeg' (Nat.not_le_of_gt hy)
    | succ x' =>
      rw [Nat.mod.eq_2]
      split
      · rw [Nat.modCore.eq_1, ditePos' hy]
      · rw [Nat.modCore.go.eq_1]
        exact diteNeg' ‹_›

theorem divEqZeroOfLt {r y : Nat} (hy : 0 < y) (hlt : r < y) : r / y = 0 := by
  change r.div y = 0
  rw [Nat.div.eq_1 r y, ditePos' hy, Nat.div.go.eq_1]
  exact diteNeg' (Nat.not_le_of_gt hlt)

theorem modEqSelfOfLt {r y : Nat} (hy : 0 < y) (hlt : r < y) : r % y = r := by
  change r.mod y = r
  cases r with
  | zero => rfl
  | succ _ =>
    cases y with
    | zero => exact absurd hy (Nat.lt_irrefl 0)
    | succ _ =>
      rw [Nat.mod.eq_2, iteNeg' (Nat.not_le_of_gt hlt)]

theorem divMulAddRem {y : Nat} (hy : 0 < y) {r : Nat} (hlt : r < y) :
    ∀ q : Nat, (q * y + r) / y = q
  | 0 =>
    (congrArg (fun k => (k + r) / y) (Nat.zero_mul y)).trans
      ((congrArg (· / y) (Nat.zero_add r)).trans (divEqZeroOfLt hy hlt))
  | q + 1 => by
    have eq1 : (q + 1) * y + r = (q * y + r) + y :=
      (congrArg (· + r) (Nat.succ_mul q y)).trans (Nat.add_right_comm (q * y) y r)
    rw [eq1, divAddSelf y hy (q * y + r), divMulAddRem hy hlt q]

theorem divModDecompBound (y : Nat) (hy : 0 < y) :
    ∀ n a : Nat, a < n → a = (a / y) * y + a % y ∧ a % y < y
  | 0, _, lt => absurd lt (Nat.not_lt_zero _)
  | n + 1, a, lt =>
    match Nat.lt_or_ge a y with
    | .inl ay => by
      refine ⟨?_, ?_⟩
      · rw [divEqZeroOfLt hy ay, modEqSelfOfLt hy ay, Nat.zero_mul, Nat.zero_add]
      · rw [modEqSelfOfLt hy ay]; exact ay
    | .inr ya => by
      have subLt : a - y < n := by
        have hpos : a - y + 1 ≤ a := by
          have h1 : 1 ≤ y := hy
          calc a - y + 1 ≤ a - y + y := Nat.add_le_add_left h1 _
            _ = a := subAddCancel ya
        exact Nat.le_trans hpos (Nat.le_of_succ_le_succ lt)
      obtain ⟨eq, rem⟩ := divModDecompBound y hy n (a - y) subLt
      have ha : a = (a - y) + y := (subAddCancel ya).symm
      have hdiv : a / y = (a - y) / y + 1 :=
        (congrArg (· / y) ha).trans (divAddSelf y hy (a - y))
      have hmod : a % y = (a - y) % y :=
        (congrArg (· % y) ha).trans (modAddSelf y hy (a - y))
      refine ⟨?_, ?_⟩
      · calc a = (a - y) + y := ha
          _ = ((a - y) / y * y + (a - y) % y) + y := congrArg (· + y) eq
          _ = ((a - y) / y * y + y) + (a - y) % y := Nat.add_right_comm _ _ _
          _ = ((a - y) / y + 1) * y + (a - y) % y :=
              congrArg (· + (a - y) % y) (Nat.succ_mul ((a - y) / y) y).symm
          _ = (a / y) * y + a % y := by rw [← hdiv, ← hmod]
      · rw [hmod]
        exact rem

theorem divModDecomp {y : Nat} (hy : 0 < y) (a : Nat) :
    a = (a / y) * y + a % y ∧ a % y < y :=
  divModDecompBound y hy (a + 1) a (Nat.lt_succ_self a)

theorem divMonoNat {a b : Nat} (hle : a ≤ b) : ∀ k : Nat, a / k ≤ b / k
  | 0 => by
    change a.div 0 ≤ b.div 0
    rw [Nat.div.eq_1 a 0, Nat.div.eq_1 b 0,
        diteNeg' (Nat.lt_irrefl 0), diteNeg' (Nat.lt_irrefl 0)]
    exact Nat.le_refl 0
  | k + 1 => by
    have hk : 0 < k + 1 := Nat.succ_pos k
    have da := divModDecomp hk a
    have db := divModDecomp hk b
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

theorem modMulAddSelf {m : Nat} (hm : 0 < m) (r : Nat) :
    ∀ k : Nat, (k * m + r) % m = r % m
  | 0 => by rw [Nat.zero_mul, Nat.zero_add]
  | k + 1 =>
    have hEq : (k + 1) * m + r = (k * m + r) + m :=
      (congrArg (· + r) (Nat.succ_mul k m)).trans (Nat.add_right_comm (k * m) m r)
    (congrArg (· % m) hEq).trans ((modAddSelf m hm (k * m + r)).trans (modMulAddSelf hm r k))

theorem diffEqMulOfModEq {m a b : Nat} (hm : 0 < m) (hle : a ≤ b) (hmod : a % m = b % m) :
    ∃ d, b - a = d * m := by
  have ha := (divModDecomp hm a).1
  have hb := (divModDecomp hm b).1
  have hq : a / m ≤ b / m := divMonoNat hle m
  refine ⟨b / m - a / m, ?_⟩
  have hEq : (b - a) + a = (b / m - a / m) * m + a :=
    calc (b - a) + a = b := subAddCancel hle
      _ = (b / m) * m + b % m := hb
      _ = (b / m - a / m + a / m) * m + a % m := by rw [subAddCancel hq, hmod]
      _ = (b / m - a / m) * m + (a / m) * m + a % m := by rw [addMulSplit]
      _ = (b / m - a / m) * m + ((a / m) * m + a % m) := Nat.add_assoc _ _ _
      _ = (b / m - a / m) * m + a := congrArg ((b / m - a / m) * m + ·) ha.symm
  exact addRightCancel a hEq

theorem subMulNat {a b : Nat} (hle : a ≤ b) (p : Nat) :
    b * p - a * p = (b - a) * p := by
  have hAdd : (b * p - a * p) + a * p = (b - a) * p + a * p :=
    calc (b * p - a * p) + a * p
        = b * p := subAddCancel (Nat.mul_le_mul_right p hle)
      _ = (b - a + a) * p := congrArg (· * p) (subAddCancel hle).symm
      _ = (b - a) * p + a * p := addMulSplit _ _ p
  exact addRightCancel (a * p) hAdd

theorem divRem {d : Nat} (hd : 0 < d) (n : Nat) : ∃ q r, n = d * q + r ∧ r < d :=
  let h := divModDecomp hd n
  ⟨n / d, n % d, h.1.trans (congrArg (· + n % d) (Nat.mul_comm (n / d) d)), h.2⟩

theorem divMulAddOfLt {d r : Nat} (hd : 0 < d) (hr : r < d) (q : Nat) :
    (d * q + r) / d = q :=
  (congrArg (· / d) (congrArg (· + r) (Nat.mul_comm d q))).trans (divMulAddRem hd hr q)

theorem modMulAddOfLt {d r : Nat} (hd : 0 < d) (hr : r < d) :
    ∀ q : Nat, (d * q + r) % d = r
  | 0 => (congrArg (· % d) ((congrArg (· + r) (Nat.mul_zero d)).trans (Nat.zero_add r))).trans
      (modEqSelfOfLt hd hr)
  | q + 1 =>
    have hEq : d * (q + 1) + r = (d * q + r) + d :=
      (congrArg (· + r) (Nat.mul_succ d q)).trans (Nat.add_right_comm (d * q) d r)
    (congrArg (· % d) hEq).trans ((modAddSelf d hd _).trans (modMulAddOfLt hd hr q))

theorem divMulAddGen {d : Nat} (hd : 0 < d) (b a : Nat) :
    (d * a + b) / d = a + b / d :=
  let h := divModDecomp hd b
  have hb : b = d * (b / d) + b % d :=
    h.1.trans (congrArg (· + b % d) (Nat.mul_comm (b / d) d))
  have hSum : d * a + b = d * (a + b / d) + b % d :=
    ((congrArg (d * a + ·) hb).trans (Nat.add_assoc (d * a) (d * (b / d)) (b % d)).symm).trans
      (congrArg (· + b % d) (mulAddNat d a (b / d)).symm)
  (congrArg (· / d) hSum).trans (divMulAddOfLt hd h.2 (a + b / d))

theorem twoNeOdd : ∀ a b : Nat, a + a ≠ b + b + 1
  | 0, _, h => nomatch h
  | a + 1, 0, h => nomatch Nat.succ.inj ((congrArg Nat.succ (Nat.succ_add a a)).symm.trans h)
  | a + 1, b + 1, h =>
    twoNeOdd a b (Nat.succ.inj (Nat.succ.inj
      ((congrArg Nat.succ (Nat.succ_add a a)).symm.trans
        (h.trans (congrArg (· + 1) (congrArg Nat.succ (Nat.succ_add b b)))))))

/-! ## 3. Constructive `Int` Helpers -/

/-- Symmetric distance on `Nat`. -/
def distNat (x y : Nat) : Nat := (x - y) + (y - x)

theorem distNatSelf (x : Nat) : distNat x x = 0 := by
  unfold distNat
  rw [subEqZeroOfLe (Nat.le_refl x)]

theorem distNatSymm (x y : Nat) : distNat x y = distNat y x :=
  Nat.add_comm (x - y) (y - x)

theorem distNatOfLe {x y : Nat} (h : x ≤ y) : distNat x y = y - x := by
  unfold distNat
  rw [subEqZeroOfLe h, Nat.zero_add]

theorem distNatOfGe {x y : Nat} (h : y ≤ x) : distNat x y = x - y := by
  unfold distNat
  rw [subEqZeroOfLe h, Nat.add_zero]

theorem distNatTri (x y z : Nat) : distNat x z ≤ distNat x y + distNat y z := by
  unfold distNat
  have h1 := subLeAddSubNat x y z
  have h2 := subLeAddSubNat z y x
  have hSum := Nat.add_le_add h1 h2
  have hEq : ((x - y) + (y - z)) + ((z - y) + (y - x)) =
      ((x - y) + (y - x)) + ((y - z) + (z - y)) := by
    rw [Nat.add_assoc, Nat.add_assoc]
    apply congrArg (fun t => (x - y) + t)
    rw [← Nat.add_assoc (y - z), Nat.add_comm (y - z) (z - y), Nat.add_assoc (z - y) (y - z) (y - x)]
    rw [Nat.add_comm (y - z) (y - x), ← Nat.add_assoc (z - y)]
    rw [Nat.add_comm (z - y) (y - x), Nat.add_assoc (y - x) (z - y) (y - z)]
  exact Nat.le_trans hSum (Nat.le_of_eq hEq)

def intPos : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def intNeg : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem subNatNatOfGe {a b : Nat} (h : b ≤ a) : Int.subNatNat a b = Int.ofNat (a - b) := by
  unfold Int.subNatNat
  cases hSub : b - a with
  | zero => rfl
  | succ _ => exact absurd (hSub ▸ subEqZeroOfLe h) Nat.noConfusion

theorem subNatNatOfLt {a b : Nat} (h : a < b) : Int.subNatNat a b = Int.negSucc (b - a - 1) := by
  unfold Int.subNatNat
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have h1 : b = a + (d + 1) := by
    rw [← hd, Nat.succ_add, Nat.add_comm d 1, ← Nat.add_assoc]
    exact (Nat.succ_add a d).symm
  have hSub : b - a = d + 1 := by rw [h1, addSubCancelLeft]
  rw [hSub]
  rfl

theorem subNatNatLtSucc (a d : Nat) : Int.subNatNat a (a + (d + 1)) = Int.negSucc d := by
  have hlt : a < a + (d + 1) := by
    have h1 : a + 1 ≤ a + 1 + d := Nat.le_add_right (a + 1) d
    have h2 : a + 1 + d = a + (d + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 d]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (h2 ▸ h1)
  rw [subNatNatOfLt hlt, addSubCancelLeft]
  rfl

theorem subNatNatEqIfAddEq : ∀ {a b c d : Nat}, a + d = c + b →
    Int.subNatNat a b = Int.subNatNat c d
  | a, b, c, d, h => by
    cases Nat.le_total b a with
    | inl hba =>
      obtain ⟨k, hk⟩ := Nat.le.dest hba
      have hkd : k + d = c := addLeftCancel (k := b) (by
        rw [← Nat.add_assoc, hk, h, Nat.add_comm c b])
      rw [← hk, ← hkd, subNatNatOfGe (Nat.le_add_right b k),
        subNatNatOfGe (Nat.le_add_left d k), addSubCancelLeft,
        Nat.add_comm k d, addSubCancelLeft]
    | inr hab =>
      cases Nat.eq_or_lt_of_le hab with
      | inl heq =>
        have hcd : d = c := addLeftCancel (k := a) (by rw [h, ← heq, Nat.add_comm c a])
        rw [heq, hcd, subNatNatOfGe (Nat.le_refl b), subNatNatOfGe (Nat.le_refl c),
          Nat.sub_self, Nat.sub_self]
      | inr hlt =>
        obtain ⟨k, hk⟩ := Nat.le.dest hlt
        have hb : a + (k + 1) = b := by
          rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]
          exact Nat.succ_add a k
        have hcd : c + (k + 1) = d := addLeftCancel (k := a) (by
          rw [← Nat.add_assoc, Nat.add_comm a c, Nat.add_assoc c a (k + 1), hb, h])
        rw [← hb, ← hcd, subNatNatLtSucc a k, subNatNatLtSucc c k]

theorem subNatNatPosNeg (x : Int) : Int.subNatNat (intPos x) (intNeg x) = x := by
  cases x with
  | ofNat n => exact subNatNatOfGe (Nat.zero_le n)
  | negSucc n =>
    change Int.subNatNat 0 (n + 1) = Int.negSucc n
    rw [← Nat.zero_add (n + 1)]
    exact subNatNatLtSucc 0 n

theorem subNatNatAdd (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k, hk⟩ := Nat.le.dest hab
    have hb : a + (k + 1) = b := by
      rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]
      exact Nat.succ_add a k
    rw [← hb, subNatNatLtSucc a k]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      obtain ⟨m, hm⟩ := Nat.le.dest hcd
      have hd : c + (m + 1) = d := by
        rw [← hm, Nat.succ_add, Nat.add_comm m 1, ← Nat.add_assoc]
        exact Nat.succ_add c m
      rw [← hd, subNatNatLtSucc c m]
      change Int.negSucc (k + m + 1) = Int.subNatNat (a + c) (a + (k + 1) + (c + (m + 1)))
      have h0 : Int.negSucc (k + m + 1) = Int.subNatNat 0 (k + m + 1 + 1) := by
        rw [← Nat.zero_add (k + m + 1 + 1)]
        exact (subNatNatLtSucc 0 (k + m + 1)).symm
      rw [h0]
      apply subNatNatEqIfAddEq
      rw [Nat.zero_add, Nat.add_add_add_comm a (k + 1) c (m + 1)]
      apply congrArg ((a + c) + ·)
      rw [Nat.add_add_add_comm k 1 m 1, ← Nat.add_assoc (k + m) 1 1]
    | inr hdc =>
      obtain ⟨m, hm⟩ := Nat.le.dest hdc
      rw [← hm, subNatNatOfGe (Nat.le_add_right d m), addSubCancelLeft]
      change Int.subNatNat m (k + 1) = Int.subNatNat (a + (d + m)) (a + (k + 1) + d)
      apply subNatNatEqIfAddEq
      rw [Nat.add_comm m (a + (k + 1) + d), Nat.add_assoc a (k + 1) d,
        Nat.add_comm (k + 1) d, ← Nat.add_assoc a d (k + 1), Nat.add_assoc (a + d) (k + 1) m,
        Nat.add_comm (k + 1) m, ← Nat.add_assoc (a + d) m (k + 1), Nat.add_assoc a d m]
  | inr hba =>
    obtain ⟨k, hk⟩ := Nat.le.dest hba
    rw [← hk, subNatNatOfGe (Nat.le_add_right b k), addSubCancelLeft]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      obtain ⟨m, hm⟩ := Nat.le.dest hcd
      have hd : c + (m + 1) = d := by
        rw [← hm, Nat.succ_add, Nat.add_comm m 1, ← Nat.add_assoc]
        exact Nat.succ_add c m
      rw [← hd, subNatNatLtSucc c m]
      change Int.subNatNat k (m + 1) = Int.subNatNat (b + k + c) (b + (c + (m + 1)))
      apply subNatNatEqIfAddEq
      rw [Nat.add_comm c (m + 1),
        Nat.add_comm k (b + (m + 1 + c)), Nat.add_comm (m + 1) c,
        ← Nat.add_assoc b c (m + 1), Nat.add_assoc (b + c) (m + 1) k, Nat.add_comm (m + 1) k,
        ← Nat.add_assoc (b + c) k (m + 1), Nat.add_assoc b c k, Nat.add_comm c k,
        ← Nat.add_assoc b k c]
    | inr hdc =>
      obtain ⟨m, hm⟩ := Nat.le.dest hdc
      rw [← hm, subNatNatOfGe (Nat.le_add_right d m), addSubCancelLeft]
      change Int.ofNat (k + m) = Int.subNatNat (b + k + (d + m)) (b + d)
      have h0 : Int.ofNat (k + m) = Int.subNatNat (k + m) 0 := by
        have hg := subNatNatOfGe (Nat.zero_le (k + m))
        rw [Nat.sub_zero] at hg
        exact hg.symm
      rw [h0]
      apply subNatNatEqIfAddEq
      rw [Nat.add_zero, Nat.add_comm (k + m) (b + d), Nat.add_add_add_comm b k d m]

theorem subNatNatNeg (a b : Nat) : -Int.subNatNat a b = Int.subNatNat b a := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k, hk⟩ := Nat.le.dest hab
    have hb : a + (k + 1) = b := by
      rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]
      exact Nat.succ_add a k
    rw [← hb, subNatNatLtSucc a k, subNatNatOfGe (Nat.le_add_right a (k + 1)), addSubCancelLeft]
    rfl
  | inr hba =>
    obtain ⟨k, hk⟩ := Nat.le.dest hba
    rw [← hk, subNatNatOfGe (Nat.le_add_right b k), addSubCancelLeft]
    cases k with
    | zero =>
      rw [Nat.add_zero, subNatNatOfGe (Nat.le_refl b), Nat.sub_self]
      rfl
    | succ m =>
      rw [subNatNatLtSucc b m]
      rfl

theorem intAddComm (x y : Int) : x + y = y + x := by
  rw [← subNatNatPosNeg x, ← subNatNatPosNeg y, subNatNatAdd, subNatNatAdd,
    Nat.add_comm (intPos x) (intPos y), Nat.add_comm (intNeg x) (intNeg y)]

theorem intAddAssoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [← subNatNatPosNeg x, ← subNatNatPosNeg y, ← subNatNatPosNeg z,
    subNatNatAdd, subNatNatAdd, subNatNatAdd, subNatNatAdd, Nat.add_assoc, Nat.add_assoc]

theorem intZeroAdd (x : Int) : 0 + x = x := by
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [← subNatNatPosNeg x, h0, subNatNatAdd, Nat.zero_add, Nat.zero_add, subNatNatPosNeg]

theorem intAddRightNeg (x : Int) : x + (-x) = 0 := by
  rw [← subNatNatPosNeg x, subNatNatNeg, subNatNatAdd, Nat.add_comm (intNeg x) (intPos x)]
  exact (subNatNatOfGe (Nat.le_refl _)).trans (congrArg Int.ofNat (Nat.sub_self _))

theorem intNegAdd (x y : Int) : -(x + y) = -x + -y := by
  rw [← subNatNatPosNeg x, ← subNatNatPosNeg y, subNatNatAdd, subNatNatNeg,
    subNatNatNeg, subNatNatNeg, subNatNatAdd]

theorem intNatAbsSubNatNat (a b : Nat) : (Int.subNatNat a b).natAbs = distNat a b := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    rw [subNatNatOfLt hab]
    change (b - a - 1) + 1 = (a - b) + (b - a)
    rw [subEqZeroOfLe (Nat.le_of_lt hab), Nat.zero_add]
    obtain ⟨k, hk⟩ := Nat.le.dest hab
    have hb : a + (k + 1) = b := by
      rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]
      exact Nat.succ_add a k
    rw [← hb, addSubCancelLeft]
    rfl
  | inr hba =>
    rw [subNatNatOfGe hba]
    change a - b = (a - b) + (b - a)
    rw [subEqZeroOfLe hba, Nat.add_zero]

/-- Triangle inequality for `Int.natAbs` (`0` axioms). -/
theorem intNatAbsAddLe (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by
  rw [← subNatNatPosNeg a, ← subNatNatPosNeg b, subNatNatAdd,
    intNatAbsSubNatNat, intNatAbsSubNatNat, intNatAbsSubNatNat]
  have hT := distNatTri (intPos a + intPos b) (intNeg a + intPos b) (intNeg a + intNeg b)
  have h1 : distNat (intPos a + intPos b) (intNeg a + intPos b) = distNat (intPos a) (intNeg a) := by
    unfold distNat
    rw [natAddSubAddRight, natAddSubAddRight]
  have h2 : distNat (intNeg a + intPos b) (intNeg a + intNeg b) = distNat (intPos b) (intNeg b) := by
    unfold distNat
    rw [Nat.add_comm (intNeg a) (intPos b), Nat.add_comm (intNeg a) (intNeg b),
      natAddSubAddRight, natAddSubAddRight]
  rw [h1, h2] at hT
  exact hT

/-- Negation preserves `Int.natAbs` (`0` axioms). -/
theorem intNatAbsNeg (a : Int) : (-a).natAbs = a.natAbs :=
  Int.natAbs_neg a

/-- Residual difference decomposition (`0` axioms). -/
theorem intSubAddDecomp (x y fx fy : Int) :
    x - y = ((x + fx) - (y + fy)) + (-(fx - fy)) := by
  have h1 : (x + fx) - (y + fy) = (x - y) + (fx - fy) := by
    change (x + fx) + (-(y + fy)) = (x + (-y)) + (fx + (-fy))
    rw [intNegAdd, intAddAssoc x fx (-y + -fy), ← intAddAssoc fx (-y) (-fy),
      intAddComm fx (-y), intAddAssoc (-y) fx (-fy), ← intAddAssoc x (-y) (fx + -fy)]
  rw [h1, intAddAssoc, intAddRightNeg, Int.add_zero]

theorem intTwoMul (z : Int) : (2 : Int) * z = z + z := by
  cases z with
  | ofNat n =>
    change Int.ofNat (2 * n) = Int.ofNat (n + n)
    have h2 : 2 * n = n + n := by
      rw [Nat.mul_comm 2 n, Nat.mul_add n 1 1, Nat.mul_one]
    rw [h2]
  | negSucc n =>
    change Int.negSucc (2 * (n + 1) - 1) = Int.negSucc (n + n + 1)
    have hM : 2 * (n + 1) = (n + n + 1) + 1 := by
      rw [Nat.mul_comm 2 (n + 1), Nat.mul_add (n + 1) 1 1, Nat.mul_one,
        ← Nat.add_assoc (n + 1) n 1, Nat.add_assoc n 1 n, Nat.add_comm 1 n, ← Nat.add_assoc n n 1]
    rw [hM]
    rfl

/-! ## 4. Constructive `Bool` Helpers & `List` / `Distinct` Toolkit -/

def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

theorem boolEqRefl : ∀ (a : Bool), boolEq a a = true
  | true => rfl
  | false => rfl

theorem boolEqTrueIff : ∀ (a b : Bool), boolEq a b = true ↔ a = b
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem boolEqFalseIff : ∀ (a b : Bool), boolEq a b = false ↔ a ≠ b
  | true, true => ⟨fun h => Bool.noConfusion h, fun ne => absurd rfl ne⟩
  | false, false => ⟨fun h => Bool.noConfusion h, fun ne => absurd rfl ne⟩
  | true, false => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  | false, true => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩

theorem andTrueIff : ∀ {a b : Bool}, (a && b) = true ↔ a = true ∧ b = true
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  | false, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩

theorem orTrueIff : ∀ {a b : Bool}, (a || b) = true ↔ a = true ∨ b = true
  | true, _ => ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | false, true => ⟨fun _ => .inr rfl, fun _ => rfl⟩
  | false, false =>
    ⟨fun h => Bool.noConfusion h,
     fun h => h.elim (fun e => Bool.noConfusion e) (fun e => Bool.noConfusion e)⟩

theorem notTrueIff : ∀ {a : Bool}, (!a) = true ↔ a = false
  | true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false => ⟨fun _ => rfl, fun _ => rfl⟩

theorem falseIffNot {b : Bool} : b = false ↔ ¬ b = true := Bool.eq_false_iff

theorem decideTrueIff {p : Prop} [Decidable p] : decide p = true ↔ p :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem beqFalseIff {α : Type u} [DecidableEq α] {a b : α} : (a == b) = false ↔ a ≠ b :=
  falseIffNot.trans
    ⟨fun n e => n (decideTrueIff.mpr e), fun n e => n (decideTrueIff.mp e)⟩

theorem notDecideIff {q : Prop} [Decidable q] : (!decide q) = true ↔ ¬ q := by
  cases h : decide q with
  | true => exact ⟨fun f => Bool.noConfusion f, fun n => absurd (of_decide_eq_true h) n⟩
  | false => exact ⟨fun _ => of_decide_eq_false h, fun _ => rfl⟩

theorem boolEqOfIff : ∀ {a b : Bool}, (a = true ↔ b = true) → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, same => Bool.noConfusion (same.mp rfl)
  | false, true, same => Bool.noConfusion (same.mpr rfl)

theorem notMemNil {α : Type u} {a : α} : ¬ a ∈ ([] : List α) := fun m => nomatch m

theorem memConsIff {α : Type u} {a b : α} {l : List α} : a ∈ b :: l ↔ a = b ∨ a ∈ l :=
  ⟨fun m => match m with
     | .head _ => .inl rfl
     | .tail _ m => .inr m,
   fun h => h.elim (fun e => e ▸ .head l) (fun m => .tail b m)⟩

theorem memConsCases {α : Type u} {a b : α} {q : List α} : b ∈ a :: q → b = a ∨ b ∈ q :=
  memConsIff.mp

theorem memSingletonIff {α : Type u} {a b : α} : a ∈ [b] ↔ a = b :=
  memConsIff.trans ⟨fun h => h.elim id (fun m => absurd m notMemNil), .inl⟩

theorem memAppendIff {α : Type u} {a : α} : ∀ {l m : List α}, a ∈ l ++ m ↔ a ∈ l ∨ a ∈ m
  | [], _ => ⟨.inr, fun h => h.elim (fun m => absurd m notMemNil) id⟩
  | _ :: _, _ =>
    memConsIff.trans (Iff.trans (or_congr Iff.rfl memAppendIff)
      ⟨fun h => h.elim (fun e => .inl (memConsIff.mpr (.inl e)))
          (fun h => h.elim (fun x => .inl (memConsIff.mpr (.inr x))) .inr),
       fun h => h.elim (fun x => (memConsIff.mp x).elim .inl (fun y => .inr (.inl y)))
          (fun y => .inr (.inr y))⟩)

theorem memAppendCases {α : Type u} {a : α} {l m : List α} : a ∈ l ++ m → a ∈ l ∨ a ∈ m :=
  memAppendIff.mp

theorem memMapIff {α : Type u} {β : Type v} {f : α → β} {y : β} :
    ∀ {l : List α}, y ∈ l.map f ↔ ∃ x, x ∈ l ∧ f x = y
  | [] => ⟨fun m => absurd m notMemNil, fun ⟨_, m, _⟩ => absurd m notMemNil⟩
  | a :: _ =>
    memConsIff.trans
      ⟨fun h => h.elim (fun e => ⟨a, .head _, e.symm⟩)
         (fun m => match memMapIff.mp m with | ⟨x, m, e⟩ => ⟨x, .tail a m, e⟩),
       fun ⟨x, m, e⟩ => (memConsIff.mp m).elim (fun same => .inl (e ▸ same ▸ rfl))
         (fun m => .inr (memMapIff.mpr ⟨x, m, e⟩))⟩

theorem memMapOf {α : Type u} {β : Type v} {f : α → β} {x : α} {l : List α} (m : x ∈ l) :
    f x ∈ l.map f :=
  memMapIff.mpr ⟨x, m, rfl⟩

theorem lengthAppend {α : Type u} : ∀ (l m : List α), (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add m.length).symm
  | _ :: l, m => (congrArg (· + 1) (lengthAppend l m)).trans (Nat.succ_add l.length m.length).symm

theorem lengthMap {α : Type u} {β : Type v} (g : α → β) :
    ∀ l : List α, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (lengthMap g l)

theorem appendNil {α : Type u} : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (appendNil xs)

theorem appendAssoc {α : Type u} : ∀ l m n : List α, l ++ m ++ n = l ++ (m ++ n)
  | [], _, _ => rfl
  | a :: l, m, n => congrArg (List.cons a) (appendAssoc l m n)

theorem memMiddle {α : Type u} {a : α} {q : List α} : ∀ p : List α, a ∈ p ++ a :: q
  | [] => .head q
  | x :: p => .tail x (memMiddle p)

theorem lengthPosOfMem {α : Type u} {a : α} {l : List α} : a ∈ l → 0 < l.length :=
  List.length_pos_of_mem

theorem nilOfLengthZero {α : Type u} {g : List α} : g.length = 0 → g = [] :=
  List.eq_nil_of_length_eq_zero

/-- The member of a list at index `i`, if any. -/
def nth {β : Type u} : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => nth xs i

/-- Total of a `Nat`-valued quantity over a list (`0` axioms). -/
def total {α : Type u} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: as, q => q a + total as q

theorem totalCongr {α : Type u} {p q : α → Nat} (same : ∀ a, p a = q a) :
    ∀ as : List α, total as p = total as q
  | [] => rfl
  | a :: as => addCongr (same a) (totalCongr same as)

theorem totalCongrOn {α : Type u} {p q : α → Nat} :
    ∀ {as : List α}, (∀ a, a ∈ as → p a = q a) → total as p = total as q
  | [], _ => rfl
  | a :: as, same => addCongr (same a (.head as)) (totalCongrOn fun b mem => same b (.tail a mem))

theorem totalLe {α : Type u} {p q : α → Nat} :
    ∀ as : List α, (∀ a, a ∈ as → p a ≤ q a) → total as p ≤ total as q
  | [], _ => Nat.le_refl 0
  | a :: as, le => Nat.add_le_add (le a (.head as)) (totalLe as fun b mem => le b (.tail a mem))

theorem totalLtOfMem {α : Type u} {f g : α → Nat} {a : α} :
    ∀ {as : List α}, a ∈ as → f a < g a → (∀ b, b ∈ as → f b ≤ g b) → total as f < total as g
  | _ :: bs, .head _, lt, le =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt _)
      (Nat.add_le_add_left (totalLe bs fun b mem => le b (.tail _ mem)) _)
  | b :: _, .tail _ mem, lt, le =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (le b (.head _)) _)
      (Nat.add_lt_add_left (totalLtOfMem mem lt fun c mem' => le c (.tail b mem')) _)

theorem totalAdd {α : Type u} (p q : α → Nat) :
    ∀ as : List α, total as (fun a => p a + q a) = total as p + total as q
  | [] => rfl
  | a :: as =>
    (congrArg (p a + q a + ·) (totalAdd p q as)).trans
      (Nat.add_add_add_comm (p a) (q a) (total as p) (total as q))

theorem totalZero {α : Type u} : ∀ as : List α, total as (fun _ => 0) = 0
  | [] => rfl
  | _ :: as => (Nat.zero_add _).trans (totalZero as)

theorem totalOnes {α : Type u} : ∀ as : List α, total as (fun _ => 1) = as.length
  | [] => rfl
  | _ :: as => (Nat.add_comm 1 _).trans (congrArg (· + 1) (totalOnes as))

theorem totalEqZero {α : Type u} {q : α → Nat} :
    ∀ {as : List α}, (∀ a, a ∈ as → q a = 0) → total as q = 0
  | [], _ => rfl
  | a :: _, zero =>
    (congrArg (· + _) (zero a (.head _))).trans
      ((Nat.zero_add _).trans (totalEqZero fun b mem => zero b (.tail a mem)))

theorem totalPos {α : Type u} {q : α → Nat} :
    ∀ as : List α, 0 < total as q → ∃ a, a ∈ as ∧ 0 < q a
  | [], pos => absurd pos (Nat.lt_irrefl 0)
  | a :: as, pos => match h : q a with
    | 0 =>
      match totalPos as (Nat.lt_of_lt_of_le pos (Nat.le_of_eq
          ((congrArg (· + total as q) h).trans (Nat.zero_add (total as q))))) with
      | ⟨b, mem, positive⟩ => ⟨b, .tail a mem, positive⟩
    | n + 1 => ⟨a, .head as, h ▸ Nat.succ_pos n⟩

theorem totalAppend {α : Type u} (q : α → Nat) (bs : List α) :
    ∀ as : List α, total (as ++ bs) q = total as q + total bs q
  | [] => (Nat.zero_add _).symm
  | a :: as => (congrArg (q a + ·) (totalAppend q bs as)).trans (Nat.add_assoc _ _ _).symm

theorem leTotalOfMem {α : Type u} {q : α → Nat} {a : α} :
    ∀ {as : List α}, a ∈ as → q a ≤ total as q
  | _ :: _, .head _ => Nat.le_add_right _ _
  | b :: _, .tail _ mem => Nat.le_trans (leTotalOfMem mem) (Nat.le_add_left _ (q b))

theorem totalPosOfMem {α : Type u} {q : α → Nat} {a : α} :
    ∀ {as : List α}, a ∈ as → 0 < q a → 0 < total as q
  | _ :: _, .head _, positive => Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _)
  | b :: _, .tail _ mem, positive =>
    Nat.lt_of_lt_of_le (totalPosOfMem mem positive) (Nat.le_add_left _ (q b))

/-- The steps `T`, `T + 1`, …, `T + N - 1`. -/
def steps : Nat → Nat → List Nat
  | _, 0 => []
  | T, N + 1 => T :: steps (T + 1) N

/-- The numbers below `n`, from `n - 1` down. -/
def upto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upto n

theorem uptoLength : ∀ n : Nat, (upto n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (uptoLength n)

theorem memUpto : ∀ {n i : Nat}, i < n → i ∈ upto n
  | 0, _, lt => absurd lt (Nat.not_lt_zero _)
  | n + 1, i, lt => match Nat.lt_or_ge i n with
    | .inl lt' => .tail n (memUpto lt')
    | .inr ge =>
      Eq.subst (motive := fun x => x ∈ n :: upto n)
        (Nat.le_antisymm (Nat.le_of_lt_succ lt) ge).symm (List.Mem.head (upto n))

/-- A list in which no member occurs twice. -/
def Distinct {α : Type u} : List α → Prop
  | [] => True
  | a :: as => ¬ a ∈ as ∧ Distinct as

/-- Two lists without repetition and with no member in common join without repetition. -/
theorem distinctAppend {α : Type u} : ∀ {l m : List α}, Distinct l → Distinct m →
    (∀ a, a ∈ l → ¬ a ∈ m) → Distinct (l ++ m)
  | [], _, _, distinct, _ => distinct
  | a :: l, _, ⟨fresh, distinctL⟩, distinctM, apart =>
    ⟨fun mem => match memAppendIff.mp mem with
       | .inl inside => fresh inside
       | .inr outside => apart a (.head l) outside,
     distinctAppend distinctL distinctM fun b mem => apart b (.tail a mem)⟩

/-- Members of a list pairwise apart under a relation `R`. -/
def DistinctUnder {α : Type u} (R : α → α → Prop) : List α → Prop
  | [] => True
  | x :: s => (∀ y, y ∈ s → ¬ R x y) ∧ DistinctUnder R s

theorem distinctMapOn {α : Type u} {β : Type v} {g : α → β} :
    ∀ {l : List α}, (∀ a b, a ∈ l → b ∈ l → g a = g b → a = b) → Distinct l →
      Distinct (l.map g)
  | [], _, _ => trivial
  | a :: l, inj, ⟨fresh, distinct⟩ =>
    ⟨fun mem => match memMapIff.mp mem with
       | ⟨b, listed, same⟩ =>
         fresh (Eq.subst (motive := (· ∈ l))
           (inj b a (.tail a listed) (.head l) same) listed),
     distinctMapOn (fun x y first second => inj x y (.tail a first) (.tail a second)) distinct⟩

theorem distinctOfMap {α : Type u} {β : Type v} {f : α → β} :
    ∀ {l : List α}, Distinct (l.map f) → Distinct l
  | [], _ => trivial
  | _ :: _, ⟨fresh, rest⟩ => ⟨fun mem => fresh (memMapOf mem), distinctOfMap rest⟩

theorem distinctOfDistinctUnder {α : Type u} {R : α → α → Prop} (hRefl : ∀ x, R x x) :
    ∀ {xs : List α}, DistinctUnder R xs → Distinct xs
  | [], _ => trivial
  | x :: _, ⟨hApart, hRest⟩ =>
    ⟨fun hMem => hApart x hMem (hRefl x), distinctOfDistinctUnder hRefl hRest⟩

theorem eqOfRelOfDistinctUnder {α : Type u} {R : α → α → Prop}
    (hSymm : ∀ {x y}, R x y → R y x) :
    ∀ {xs : List α}, DistinctUnder R xs → ∀ a b, a ∈ xs → b ∈ xs → R a b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, ⟨hApart, hRest⟩, a, b, ha, hb, hRel =>
    match memConsCases ha, memConsCases hb with
    | .inl haHd, .inl hbHd => haHd.trans hbHd.symm
    | .inl haHd, .inr hbTl => absurd (haHd ▸ hRel) (hApart b hbTl)
    | .inr haTl, .inl hbHd => absurd (hSymm (hbHd ▸ hRel)) (hApart a haTl)
    | .inr haTl, .inr hbTl => eqOfRelOfDistinctUnder hSymm hRest a b haTl hbTl hRel

/-- Removing one occurrence of `a` keeps every other member. -/
theorem memRemove {α : Type u} {a b : α} (other : ¬ b = a) :
    ∀ {p q : List α}, b ∈ p ++ a :: q → b ∈ p ++ q
  | [], _, mem => match memConsIff.mp mem with
    | .inl same => absurd same other
    | .inr mem => mem
  | c :: _, _, mem => match memConsIff.mp mem with
    | .inl same => Eq.subst (motive := fun x => x ∈ c :: _) same.symm (.head _)
    | .inr mem => .tail _ (memRemove other mem)

/-- Matched `Distinct` list length bound (`0` axioms). -/
theorem lengthLeOfMatched {α : Type u} {β : Type v} {S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, Distinct l →
    (∀ a, a ∈ l → ∃ b, b ∈ m ∧ S a b) →
    (∀ a a' b, a ∈ l → a' ∈ l → S a b → S a' b → a = a') → l.length ≤ m.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l, m, ⟨fresh, distinct⟩, matched, once => match matched a (.head l) with
    | ⟨b, mem, paired⟩ => match List.append_of_mem mem with
      | ⟨p, q, split⟩ =>
        have inner : l.length ≤ (p ++ q).length :=
          lengthLeOfMatched distinct
            (fun a' mem' => match matched a' (.tail a mem') with
              | ⟨b', memB', paired'⟩ =>
                have other : ¬ b' = b := fun same =>
                  fresh (Eq.subst (motive := fun x => x ∈ l)
                    (once a' a b' (.tail a mem') (.head l) paired'
                      (Eq.subst (motive := fun x => S a x) same.symm paired)) mem')
                ⟨b', memRemove other (split ▸ memB'), paired'⟩)
            (fun x y b' mx my => once x y b' (.tail a mx) (.tail a my))
        have whole : m.length = (p ++ q).length + 1 :=
          (congrArg List.length split).trans ((lengthAppend p (b :: q)).trans
            ((Nat.add_succ _ _).trans (congrArg Nat.succ (lengthAppend p q).symm)))
        whole ▸ Nat.succ_le_succ inner

/-- Doubly negated for each member of a list, doubly negated for all of them. -/
theorem notNotAll {β : Type u} {P : β → Prop} :
    ∀ {E : List β}, (∀ b, b ∈ E → ¬ ¬ P b) → ¬ ¬ ∀ b, b ∈ E → P b
  | [], _ => fun none => none fun _ mem => nomatch mem
  | b :: E, each => fun none =>
    each b (.head E) fun head =>
      notNotAll (E := E) (fun c mem => each c (.tail b mem)) fun rest =>
        none fun c mem => match memConsIff.mp mem with
          | .inl same => Eq.subst (motive := P) same.symm head
          | .inr mem => rest c mem

/-- Positive gap witness from `i < j`. -/
theorem gapOfLt {i j : Nat} (lt : i < j) : ∃ d, j = i + (d + 1) :=
  let ⟨d, same⟩ := leDest lt
  ⟨d, same.trans (Nat.succ_add i d)⟩

/-- The `n`-th number other than `m`, counting from zero. -/
def skipAt : Nat → Nat → Nat
  | 0, n => n + 1
  | _ + 1, 0 => 0
  | m + 1, n + 1 => skipAt m n + 1

theorem skipAtNe : ∀ m n, skipAt m n ≠ m
  | 0, _ => fun same => Nat.noConfusion same
  | _ + 1, 0 => fun same => Nat.noConfusion same
  | m + 1, n + 1 => fun same => skipAtNe m n (Nat.succ.inj same)

theorem skipAtLe : ∀ m n, skipAt m n ≤ n + 1
  | 0, _ => Nat.le_refl _
  | _ + 1, 0 => Nat.zero_le _
  | m + 1, n + 1 => Nat.succ_le_succ (skipAtLe m n)

theorem skipAtLt : ∀ m {i j : Nat}, i < j → skipAt m i < skipAt m j
  | 0, _, _, lt => Nat.succ_lt_succ lt
  | _ + 1, 0, _ + 1, _ => Nat.succ_pos _
  | m + 1, _ + 1, _ + 1, lt => Nat.succ_lt_succ (skipAtLt m (Nat.lt_of_succ_lt_succ lt))
  | _ + 1, _, 0, lt => absurd lt (Nat.not_lt_zero _)

theorem splitAtHead {α : Type u} {g : Nat → α} {a : α} {l : List α} :
    ∀ K, (∀ n, n ≤ K → g n = a ∨ g n ∈ l) →
      (∃ i j, i < j ∧ j ≤ K ∧ g i = g j) ∨ (∀ n, n ≤ K → g n ∈ l) ∨
        (∃ m, m ≤ K ∧ g m = a ∧ ∀ n, n ≤ K → n ≠ m → g n ∈ l)
  | 0, held =>
    match held 0 (Nat.le_refl 0) with
    | .inl atA =>
      Or.inr (Or.inr ⟨0, Nat.le_refl 0, atA,
        fun n le other => absurd (Nat.le_antisymm le (Nat.zero_le n)) other⟩)
    | .inr mem =>
      Or.inr (Or.inl fun n le => by
        have same : n = 0 := Nat.le_antisymm le (Nat.zero_le n)
        subst same
        exact mem)
  | K + 1, held =>
    match splitAtHead K (fun n le => held n (Nat.le_succ_of_le le)) with
    | .inl ⟨i, j, lt, le, same⟩ => Or.inl ⟨i, j, lt, Nat.le_succ_of_le le, same⟩
    | .inr (.inl all) =>
      match held (K + 1) (Nat.le_refl _) with
      | .inl atA =>
        Or.inr (Or.inr ⟨K + 1, Nat.le_refl _, atA, fun n le other =>
          match leSuccCases le with
          | .inl le => all n le
          | .inr same => absurd same other⟩)
      | .inr mem =>
        Or.inr (Or.inl fun n le =>
          match leSuccCases le with
          | .inl le => all n le
          | .inr same => by subst same; exact mem)
    | .inr (.inr ⟨m, leM, atM, rest⟩) =>
      match held (K + 1) (Nat.le_refl _) with
      | .inl atA =>
        Or.inl ⟨m, K + 1, Nat.lt_succ_of_le leM, Nat.le_refl _, atM.trans atA.symm⟩
      | .inr mem =>
        Or.inr (Or.inr ⟨m, Nat.le_succ_of_le leM, atM, fun n le other =>
          match leSuccCases le with
          | .inl le => rest n le other
          | .inr same => by subst same; exact mem⟩)

/-- Constructive `0`-axiom pigeonhole without decidability. -/
theorem revisitsWithin {α : Type u} :
    ∀ (l : List α) (g : Nat → α), (∀ n, n ≤ l.length → g n ∈ l) →
      ∃ i j, i < j ∧ j ≤ l.length ∧ g i = g j
  | [], _, held => nomatch held 0 (Nat.le_refl 0)
  | _ :: l, g, held =>
    match splitAtHead (l.length + 1) (fun n le => memConsCases (held n le)) with
    | .inl found => found
    | .inr (.inl all) =>
      let ⟨i, j, lt, le, same⟩ :=
        revisitsWithin l g (fun n le => all n (Nat.le_succ_of_le le))
      ⟨i, j, lt, Nat.le_succ_of_le le, same⟩
    | .inr (.inr ⟨m, _, _, rest⟩) =>
      let ⟨i, j, lt, le, same⟩ :=
        revisitsWithin l (fun n => g (skipAt m n)) (fun n le =>
          rest (skipAt m n) (Nat.le_trans (skipAtLe m n) (Nat.succ_le_succ le)) (skipAtNe m n))
      ⟨skipAt m i, skipAt m j, skipAtLt m lt,
       Nat.le_trans (skipAtLe m j) (Nat.succ_le_succ le), same⟩

theorem stepsMem : ∀ {T n t : Nat}, t ∈ steps T n → T ≤ t
  | _, 0, _, mem => nomatch mem
  | _, _ + 1, _, .head _ => Nat.le_refl _
  | _, _ + 1, _, .tail _ mem => Nat.le_of_succ_le (stepsMem mem)

theorem stepsLast (q : Nat → Nat) :
    ∀ T n, total (steps T (n + 1)) q = total (steps T n) q + q (T + n)
  | T, 0 => Nat.add_comm (q T) 0
  | T, n + 1 =>
    (congrArg (q T + ·) ((stepsLast q (T + 1) n).trans
      (congrArg (_ + ·) (congrArg q (Nat.add_right_comm T 1 n))))).trans
      (Nat.add_assoc _ _ _).symm

theorem stepsMono (q : Nat → Nat) (T n : Nat) :
    ∀ m, total (steps T n) q ≤ total (steps T (n + m)) q
  | 0 => Nat.le_refl _
  | m + 1 =>
    Nat.le_trans (stepsMono q T n m)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (stepsLast q T (n + m)).symm))

theorem betweenOfMemSteps : ∀ {T N j : Nat}, j ∈ steps T N → T ≤ j ∧ j < T + N
  | _, 0, _, mem => nomatch mem
  | T, N + 1, _, mem => match memConsCases mem with
    | .inl same =>
      ⟨Nat.le_of_eq same.symm,
       Eq.subst (motive := fun x => x < T + (N + 1)) same.symm
         (Nat.lt_add_of_pos_right (Nat.succ_pos N))⟩
    | .inr mem => match betweenOfMemSteps mem with
      | ⟨le, lt⟩ =>
        ⟨Nat.le_of_succ_le le,
         Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.add_right_comm T 1 N))⟩

theorem balanceOverStretchOn {q x y : Nat → Nat} :
    ∀ S n, (∀ t, S ≤ t → t < S + n → q (t + 1) + x t = q t + y t) →
      q (S + n) + total (steps S n) x = q S + total (steps S n) y
  | _, 0, _ => rfl
  | S, n + 1, across =>
    calc q (S + (n + 1)) + (x S + total (steps (S + 1) n) x)
        = x S + (q (S + 1 + n) + total (steps (S + 1) n) x) :=
          (congrArg (· + _) (congrArg q (Nat.add_right_comm S 1 n).symm)).trans
            (Nat.add_left_comm _ _ _)
      _ = x S + (q (S + 1) + total (steps (S + 1) n) y) :=
          congrArg (x S + ·) (balanceOverStretchOn (S + 1) n fun t from_ below =>
            across t (Nat.le_of_succ_le from_)
              (Nat.lt_of_lt_of_le below (Nat.le_of_eq (Nat.add_right_comm S 1 n))))
      _ = (q (S + 1) + x S) + total (steps (S + 1) n) y :=
          (Nat.add_left_comm _ _ _).trans (Nat.add_assoc _ _ _).symm
      _ = (q S + y S) + total (steps (S + 1) n) y :=
          congrArg (· + _) (across S (Nat.le_refl S) (Nat.lt_add_of_pos_right (Nat.succ_pos n)))
      _ = q S + (y S + total (steps (S + 1) n) y) := Nat.add_assoc _ _ _

theorem balanceOverStretch {q x y : Nat → Nat} (across : ∀ t, q (t + 1) + x t = q t + y t)
    (S : Nat) : ∀ n, q (S + n) + total (steps S n) x = q S + total (steps S n) y :=
  fun n => balanceOverStretchOn S n fun t _ _ => across t

theorem leOverStretch {q x y : Nat → Nat} (across : ∀ t, q (t + 1) + x t ≤ q t + y t)
    (S : Nat) : ∀ n, q (S + n) + total (steps S n) x ≤ q S + total (steps S n) y
  | 0 => Nat.le_refl _
  | n + 1 =>
    calc q (S + (n + 1)) + (x S + total (steps (S + 1) n) x)
        = x S + (q (S + 1 + n) + total (steps (S + 1) n) x) :=
          (congrArg (· + _) (congrArg q (Nat.add_right_comm S 1 n).symm)).trans
            (Nat.add_left_comm _ _ _)
      _ ≤ x S + (q (S + 1) + total (steps (S + 1) n) y) :=
          Nat.add_le_add_left (leOverStretch across (S + 1) n) (x S)
      _ = (q (S + 1) + x S) + total (steps (S + 1) n) y :=
          (Nat.add_left_comm _ _ _).trans (Nat.add_assoc _ _ _).symm
      _ ≤ (q S + y S) + total (steps (S + 1) n) y := Nat.add_le_add_right (across S) _
      _ = q S + (y S + total (steps (S + 1) n) y) := Nat.add_assoc _ _ _

theorem geOverStretch {q x y : Nat → Nat} (across : ∀ t, q t + y t ≤ q (t + 1) + x t)
    (S : Nat) : ∀ n, q S + total (steps S n) y ≤ q (S + n) + total (steps S n) x
  | 0 => Nat.le_refl _
  | n + 1 =>
    calc q S + (y S + total (steps (S + 1) n) y)
        = (q S + y S) + total (steps (S + 1) n) y := (Nat.add_assoc _ _ _).symm
      _ ≤ (q (S + 1) + x S) + total (steps (S + 1) n) y := Nat.add_le_add_right (across S) _
      _ = x S + (q (S + 1) + total (steps (S + 1) n) y) :=
          (Nat.add_assoc _ _ _).trans (Nat.add_left_comm _ _ _)
      _ ≤ x S + (q (S + 1 + n) + total (steps (S + 1) n) x) :=
          Nat.add_le_add_left (geOverStretch across (S + 1) n) (x S)
      _ = q (S + (n + 1)) + (x S + total (steps (S + 1) n) x) :=
          (Nat.add_left_comm _ _ _).trans
            (congrArg (· + _) (congrArg q (Nat.add_right_comm S 1 n)))

/-! ## 5. Generic Residual Lower-Bound Floor (Discrete Weierstrass) -/

def natPow (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => k * natPow k n

theorem natPowPos {k : Nat} (hk : 0 < k) : ∀ n : Nat, 0 < natPow k n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => Nat.mul_pos hk (natPowPos hk n)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def prodCompl (k : Nat) : List Nat → Nat
  | [] => 1
  | m :: ms => (k - m) * prodCompl k ms

theorem weierstrassPair {k m s : Nat} (hms : m + s ≤ k) :
    k * (k - (m + s)) ≤ (k - m) * (k - s) := by
  cases Nat.le.dest hms with
  | intro r hr =>
    have hr1 : k - (m + s) = r := by
      rw [← hr]
      exact addSubCancelLeft (m + s) r
    have hkEq : k = m + s + r := hr.symm
    have hkm : k - m = s + r := by
      rw [hkEq, Nat.add_assoc]
      exact addSubCancelLeft m (s + r)
    have hks : k - s = m + r := by
      rw [hkEq, Nat.add_right_comm m s r, Nat.add_comm (m + r) s]
      exact addSubCancelLeft s (m + r)
    rw [hr1, hkm, hks, hkEq]
    rw [addMulSplit (m + s) r r, addMulSplit m s r,
      Nat.mul_add (s + r) m r, addMulSplit s r m, addMulSplit s r r]
    have hcomm : s * m + r * m + (s * r + r * r) =
        (m * r + s * r + r * r) + s * m := by
      rw [Nat.mul_comm r m, Nat.add_assoc (s * m) (m * r) (s * r + r * r),
        Nat.add_comm (s * m) (m * r + (s * r + r * r)), Nat.add_assoc (m * r) (s * r) (r * r)]
    rw [hcomm]
    exact Nat.le_add_right _ _

/-- Discrete Weierstrass inequality over a list of Lipschitz bounds (`0` axioms). -/
theorem weierstrassList (k : Nat) :
    ∀ ms : List Nat, listSum ms ≤ k →
      natPow k ms.length * (k - listSum ms) ≤ k * prodCompl k ms
  | [], _ => by
    change 1 * (k - 0) ≤ k * 1
    rw [Nat.one_mul, Nat.mul_one, Nat.sub_zero]
    exact Nat.le_refl k
  | m :: ms, hle => by
    have hsumLe : listSum ms ≤ k := Nat.le_trans (Nat.le_add_left _ m) hle
    have ih := weierstrassList k ms hsumLe
    have hpair := weierstrassPair hle
    change natPow k (ms.length + 1) * (k - (m + listSum ms)) ≤ k * ((k - m) * prodCompl k ms)
    have hpow : natPow k (ms.length + 1) = natPow k ms.length * k := by
      change k * natPow k ms.length = natPow k ms.length * k
      exact Nat.mul_comm k (natPow k ms.length)
    rw [hpow, mulAssocNat]
    have h1 : natPow k ms.length * (k * (k - (m + listSum ms))) ≤
        natPow k ms.length * ((k - m) * (k - listSum ms)) :=
      Nat.mul_le_mul_left _ hpair
    have h2 : natPow k ms.length * ((k - m) * (k - listSum ms)) =
        (k - m) * (natPow k ms.length * (k - listSum ms)) := by
      rw [← mulAssocNat, Nat.mul_comm (natPow k ms.length) (k - m), mulAssocNat]
    have h3 : (k - m) * (natPow k ms.length * (k - listSum ms)) ≤
        (k - m) * (k * prodCompl k ms) :=
      Nat.mul_le_mul_left _ ih
    have h4 : (k - m) * (k * prodCompl k ms) = k * ((k - m) * prodCompl k ms) := by
      rw [← mulAssocNat, Nat.mul_comm (k - m) k, mulAssocNat]
    exact Nat.le_trans h1
      (Eq.subst (motive := fun n => _ ≤ n) h4 (Eq.subst (motive := fun n => n ≤ _) h2.symm h3))

/-- Scaled integer Lipschitz bound: `k * |f x - f y| ≤ m * |x - y|` for `f : Int → Int`.
Note: because the domain is `Int`, testing adjacent points `x + 1, x` gives
`k * (f (x + 1) - f x).natAbs ≤ m`; whenever `m < k`, `f` is constant on `Int`. -/
def LipBound (k m : Nat) (f : Int → Int) : Prop :=
  ∀ x y : Int, k * (f x - f y).natAbs ≤ m * (x - y).natAbs

/-- A single residual layer `x ↦ x + fn x` with Lipschitz bound `m ≤ k`. -/
structure ResidualShaper (k : Nat) where
  fn : Int → Int
  m : Nat
  mLeK : m ≤ k
  lip : LipBound k m fn

def applyResidual (k : Nat) (L : ResidualShaper k) (x : Int) : Int :=
  x + L.fn x

def applyStack (k : Nat) : List (ResidualShaper k) → Int → Int
  | [], x => x
  | L :: ls, x => applyStack k ls (applyResidual k L x)

def stackBounds (k : Nat) : List (ResidualShaper k) → List Nat
  | [] => []
  | L :: ls => L.m :: stackBounds k ls

theorem stackBoundsLength (k : Nat) :
    ∀ ls : List (ResidualShaper k), (stackBounds k ls).length = ls.length
  | [] => rfl
  | _ :: ls => congrArg Nat.succ (stackBoundsLength k ls)

theorem residualPassthroughLower {k m : Nat} {f : Int → Int}
    (hLip : LipBound k m f) (hm : m ≤ k) (x y : Int) :
    (k - m) * (x - y).natAbs ≤ k * ((x + f x) - (y + f y)).natAbs := by
  have htri : (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + (-(f x - f y)).natAbs := by
    have hEq := intSubAddDecomp x y (f x) (f y)
    have h := intNatAbsAddLe ((x + f x) - (y + f y)) (-(f x - f y))
    exact Eq.subst (motive := fun n => n ≤ _) (congrArg Int.natAbs hEq).symm h
  have hneg : (-(f x - f y)).natAbs = (f x - f y).natAbs := intNatAbsNeg (f x - f y)
  have htri' : (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + (f x - f y).natAbs :=
    Eq.subst (motive := fun n => (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + n) hneg htri
  have hmul : k * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + k * (f x - f y).natAbs := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left k htri'
  have hstep : k * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + m * (x - y).natAbs :=
    Nat.le_trans hmul (Nat.add_le_add_left (hLip x y) _)
  have hsplit : (k - m) * (x - y).natAbs + m * (x - y).natAbs = k * (x - y).natAbs := by
    rw [← addMulSplit, subAddCancel hm]
  have hstep' : (k - m) * (x - y).natAbs + m * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + m * (x - y).natAbs :=
    Eq.subst (motive := fun n => n ≤ _) hsplit.symm hstep
  exact leOfAddLeAddRight (m * (x - y).natAbs) hstep'

theorem residualStackProdLower (k : Nat) :
    ∀ (ls : List (ResidualShaper k)) (x y : Int),
      prodCompl k (stackBounds k ls) * (x - y).natAbs ≤
        natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs
  | [], x, y => by
    change 1 * (x - y).natAbs ≤ 1 * (x - y).natAbs
    exact Nat.le_refl _
  | L :: ls, x, y => by
    have hTail := residualStackProdLower k ls (applyResidual k L x) (applyResidual k L y)
    have hHead := residualPassthroughLower L.lip L.mLeK x y
    change ((k - L.m) * prodCompl k (stackBounds k ls)) * (x - y).natAbs ≤
      (k * natPow k ls.length) *
        (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs
    have h1 : ((k - L.m) * prodCompl k (stackBounds k ls)) * (x - y).natAbs =
        prodCompl k (stackBounds k ls) * ((k - L.m) * (x - y).natAbs) := by
      rw [mulAssocNat, Nat.mul_comm (k - L.m) (prodCompl k (stackBounds k ls) * (x - y).natAbs),
        mulAssocNat, Nat.mul_comm (x - y).natAbs (k - L.m)]
    have h2 : prodCompl k (stackBounds k ls) * ((k - L.m) * (x - y).natAbs) ≤
        prodCompl k (stackBounds k ls) * (k * (applyResidual k L x - applyResidual k L y).natAbs) :=
      Nat.mul_le_mul_left _ hHead
    have h3 : prodCompl k (stackBounds k ls) * (k * (applyResidual k L x - applyResidual k L y).natAbs) =
        k * (prodCompl k (stackBounds k ls) * (applyResidual k L x - applyResidual k L y).natAbs) := by
      rw [← mulAssocNat, Nat.mul_comm (prodCompl k (stackBounds k ls)) k, mulAssocNat]
    have h4 : k * (prodCompl k (stackBounds k ls) * (applyResidual k L x - applyResidual k L y).natAbs) ≤
        k * (natPow k ls.length *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs) :=
      Nat.mul_le_mul_left k hTail
    have h5 : k * (natPow k ls.length *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs) =
        (k * natPow k ls.length) *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs := by
      rw [← mulAssocNat]
    exact Nat.le_trans (Eq.subst (motive := fun n => n ≤ _) h1.symm h2)
      (Eq.subst (motive := fun n => _ ≤ n) h5
        (Eq.subst (motive := fun n => n ≤ _) h3.symm h4))

/-- Discrete Weierstrass lower bound for an integer residual stack `ls` whose Lipschitz numerators
sum to at most `k` (`0` axioms).

Scope note (integer rigidity): because `ResidualShaper.fn : Int → Int` acts on `Int`,
evaluating `LipBound k m f` at adjacent integers `x + 1, x` yields `k * (f (x + 1) - f x).natAbs ≤ m`.
Hence whenever `m < k`, `f` is constant on `Int` (so each strictly contractive integer layer
is just a translation, and `applyStack k ls` is a translation whenever `listSum (stackBounds k ls) < k`);
when `listSum (stackBounds k ls) = k`, the lower bound `(k - k) * |x - y| = 0` is zero. -/
theorem residualStackUniformFloor {k : Nat} (hk : 0 < k)
    (ls : List (ResidualShaper k)) (hSum : listSum (stackBounds k ls) ≤ k) (x y : Int) :
    (k - listSum (stackBounds k ls)) * (x - y).natAbs ≤
      k * (applyStack k ls x - applyStack k ls y).natAbs := by
  have hWeier := weierstrassList k (stackBounds k ls) hSum
  rw [stackBoundsLength] at hWeier
  have hProd := residualStackProdLower k ls x y
  have h1 : (natPow k ls.length * (k - listSum (stackBounds k ls))) * (x - y).natAbs ≤
      (k * prodCompl k (stackBounds k ls)) * (x - y).natAbs :=
    Nat.mul_le_mul_right _ hWeier
  have h2 : (k * prodCompl k (stackBounds k ls)) * (x - y).natAbs =
      k * (prodCompl k (stackBounds k ls) * (x - y).natAbs) := by
    rw [mulAssocNat]
  have h3 : k * (prodCompl k (stackBounds k ls) * (x - y).natAbs) ≤
      k * (natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs) :=
    Nat.mul_le_mul_left k hProd
  have hPowPos : 0 < natPow k ls.length := natPowPos hk ls.length
  have hCombine : natPow k ls.length * ((k - listSum (stackBounds k ls)) * (x - y).natAbs) ≤
      natPow k ls.length * (k * (applyStack k ls x - applyStack k ls y).natAbs) := by
    have hL : natPow k ls.length * ((k - listSum (stackBounds k ls)) * (x - y).natAbs) =
        (natPow k ls.length * (k - listSum (stackBounds k ls))) * (x - y).natAbs := by
      rw [← mulAssocNat]
    have hR : natPow k ls.length * (k * (applyStack k ls x - applyStack k ls y).natAbs) =
        k * (natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs) := by
      rw [← mulAssocNat, Nat.mul_comm (natPow k ls.length) k, mulAssocNat]
    rw [hL, hR]
    exact Nat.le_trans h1 (Eq.subst (motive := fun n => n ≤ _) h2.symm h3)
  exact Nat.le_of_mul_le_mul_left hCombine hPowPos

end Dao.Core.Arithmetic
