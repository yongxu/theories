import Dao.Core.Arithmetic

/-!
# What must be kept when two populations can later be joined?

The first count is the number of X groups, the second the number of Y groups.
The supplied survival table is X only under the common loss of site 2, Y only
under the common loss of site 3. Groups do not interact. A separate loss budget
can delete up to k whole groups altogether, in any allocation across types.
The question is about one shock, including after adding any further population.
-/

namespace SharedShock

open Dao.Core.Arithmetic

abbrev Population := Nat × Nat

def join (x y : Population) : Population := (x.1 + y.1, x.2 + y.2)

inductive Shock where
  | removeTwo
  | removeThree

def survivors (x d : Population) : Shock → Nat
  | .removeTwo => x.1 - d.1
  | .removeThree => x.2 - d.2

/-- The same deletion vector is tested against both common shocks. -/
def Guarantee (k : Nat) (x : Population) : Prop :=
  ∀ d : Population, d.1 ≤ x.1 → d.2 ≤ x.2 → d.1 + d.2 ≤ k →
    ∀ s, 0 < survivors x d s

theorem guaranteeIff (k : Nat) (x : Population) :
    Guarantee k x ↔ k+1 ≤ x.1 ∧ k+1 ≤ x.2 := by
  constructor
  · intro h
    constructor
    · cases Nat.lt_or_ge k x.1 with
      | inl enough => exact enough
      | inr few =>
        have live : 0 < x.1 - x.1 :=
          h (x.1, 0) (Nat.le_refl _) (Nat.zero_le _) few .removeTwo
        rw [subEqZeroOfLe (Nat.le_refl _)] at live
        exact False.elim (Nat.lt_irrefl 0 live)
    · cases Nat.lt_or_ge k x.2 with
      | inl enough => exact enough
      | inr few =>
        have cost : 0 + x.2 ≤ k := (Nat.zero_add x.2).symm ▸ few
        have live : 0 < x.2 - x.2 :=
          h (0, x.2) (Nat.zero_le _) (Nat.le_refl _) cost .removeThree
        rw [subEqZeroOfLe (Nat.le_refl _)] at live
        exact False.elim (Nat.lt_irrefl 0 live)
  · intro h d _ _ cost s
    cases s with
    | removeTwo => exact subPosOfLt (Nat.lt_of_le_of_lt (leOfAddLeRight cost) h.1)
    | removeThree => exact subPosOfLt (Nat.lt_of_le_of_lt (leOfAddLeLeft cost) h.2)

/-- Keep counts only up to the number needed to withstand k removals. -/
def q (k : Nat) (x : Population) : Population :=
  (natMin (k+1) x.1, natMin (k+1) x.2)

private theorem capAdd (t a b : Nat) :
    natMin t (a+b) = natMin t (natMin t a + natMin t b) := by
  cases Nat.le_total t a with
  | inl large =>
    rw [natMinEqLeft large, natMinEqLeft (Nat.le_trans large (Nat.le_add_right a b)),
        natMinEqLeft (Nat.le_add_right t (natMin t b))]
  | inr small =>
    rw [natMinEqRight small]
    cases Nat.le_total t b with
    | inl large =>
      rw [natMinEqLeft large, natMinEqLeft (Nat.le_trans large (Nat.le_add_left b a)),
          natMinEqLeft (Nat.le_add_left t a)]
    | inr small' => rw [natMinEqRight small']

/-- Both inputs may be summarized before joining. -/
theorem qJoin (k : Nat) (x y : Population) :
    q k (join x y) = q k (join (q k x) (q k y)) := by
  change (natMin (k+1) (x.1+y.1), natMin (k+1) (x.2+y.2)) = _
  rw [capAdd (k+1) x.1 y.1, capAdd (k+1) x.2 y.2]
  rfl

theorem readQ (k : Nat) (x : Population) : Guarantee k x ↔ q k x = (k+1,k+1) := by
  refine (guaranteeIff k x).trans ?_
  constructor
  · intro h
    change (natMin (k+1) x.1, natMin (k+1) x.2) = _
    rw [natMinEqLeft h.1, natMinEqLeft h.2]
  · intro e
    exact ⟨Nat.le_trans (Nat.le_of_eq (congrArg Prod.fst e).symm) (natMinLeRight _ _),
      Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd e).symm) (natMinLeRight _ _)⟩

/-- Top up the first count by its exact shortfall. If every successful top-up
also works for the second count, its capped value must be at least as large. -/
private theorem capLe {t a b : Nat} (h : ∀ z, t ≤ a + z → t ≤ b + z) :
    natMin t a ≤ natMin t b := by
  have upper := natMinLeLeft t a
  have tight := addSubOfLe upper
  have reach : t ≤ a + (t - natMin t a) :=
    Nat.le_trans (Nat.le_of_eq tight.symm) (Nat.add_le_add_right (natMinLeRight t a) _)
  exact leNatMin upper (leOfAddLeAddRight (t - natMin t a)
    (Nat.le_trans (Nat.le_of_eq tight) (h _ reach)))

private theorem capped {k : Nat} {x y : Population}
    (h : ∀ z, Guarantee k (join x z) → Guarantee k (join y z)) :
    (q k x).1 ≤ (q k y).1 ∧ (q k x).2 ≤ (q k y).2 := by
  constructor
  · apply capLe
    intro z reach
    let extra := (z, k+1)
    have good := (guaranteeIff k (join x extra)).mpr ⟨reach, Nat.le_add_left _ _⟩
    exact ((guaranteeIff k (join y extra)).mp (h extra good)).1
  · apply capLe
    intro z reach
    let extra := (k+1, z)
    have good := (guaranteeIff k (join x extra)).mpr ⟨Nat.le_add_left _ _, reach⟩
    exact ((guaranteeIff k (join y extra)).mp (h extra good)).2

/-- Equal capped counts are necessary and sufficient for agreement after
every possible addition, including the empty addition. -/
theorem contextIff (k : Nat) (x y : Population) :
    q k x = q k y ↔ ∀ z, Guarantee k (join x z) ↔ Guarantee k (join y z) := by
  constructor
  · intro eq z
    have same : q k (join x z) = q k (join y z) := by
      rw [qJoin k x z, qJoin k y z, eq]
    refine (readQ _ _).trans (Iff.trans ?_ (readQ _ _).symm)
    exact ⟨fun h => same.symm.trans h, fun h => same.trans h⟩
  · intro h
    have f := capped (k := k) (x := x) (y := y) (fun z => (h z).mp)
    have g := capped (k := k) (x := y) (y := x) (fun z => (h z).mpr)
    exact Prod.ext (Nat.le_antisymm f.1 g.1) (Nat.le_antisymm f.2 g.2)

/-- Each coordinate ranges over the k+2 values from 0 to k+1. -/
abbrev Code (k : Nat) := Fin (k+2) × Fin (k+2)

def pack (k : Nat) (x : Population) : Code k :=
  (⟨(q k x).1, Nat.succ_le_succ (natMinLeLeft _ _)⟩,
   ⟨(q k x).2, Nat.succ_le_succ (natMinLeLeft _ _)⟩)

def unpack {k : Nat} (c : Code k) : Population := (c.1.val, c.2.val)

theorem unpackPack (k : Nat) (x : Population) : unpack (pack k x) = q k x := rfl

theorem allCodes {k : Nat} (c : Code k) : q k (unpack c) = unpack c := by
  change (natMin (k+1) c.1.val, natMin (k+1) c.2.val) = _
  rw [natMinEqRight (Nat.le_of_lt_succ c.1.isLt), natMinEqRight (Nat.le_of_lt_succ c.2.isLt)]
  rfl

/-- Every sufficient encoding, regardless of alphabet, separates all these codes. -/
theorem needsAll {A : Type u} (k : Nat) (encode : Population → A)
    (sound : ∀ x y, encode x = encode y → ∀ z,
      Guarantee k (join x z) ↔ Guarantee k (join y z))
    (c d : Code k) (e : encode (unpack c) = encode (unpack d)) : c = d := by
  have eq := (contextIff k _ _).mpr (sound _ _ e)
  rw [allCodes, allCodes] at eq
  exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

#print axioms guaranteeIff
#print axioms qJoin
#print axioms readQ
#print axioms contextIff
#print axioms unpackPack
#print axioms allCodes
#print axioms needsAll

end SharedShock
