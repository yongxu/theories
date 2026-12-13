import Contact

/-! The same field can be read from different sites, with different time
budgets and moduli. No vertex is fixed as an individual or a boundary. -/
namespace Contact
variable {V : Type} {G : V → V → Prop}

structure View (V : Type) where
  sites : V → Prop
  time : Nat
  modulus : Int

def silent (G : V → V → Prop) (q : View V) (i : V) (d : Int) : Prop :=
  ∀ t, q.sites t → ∀ k, Path G i t k → k ≤ q.time → q.modulus ∣ (2:Int)^k * d

variable [DecidableEq V]
def alike (G : V → V → Prop) (q : View V) (x y : V → Int) :=
  ∀ t, q.sites t → within G q.modulus t q.time x y

variable {q r : View V} {x y : V → Int}

theorem pointwise :
    alike G q x y ↔ ∀ i, silent G q i (x i - y i) :=
  ⟨fun h i t ht k p lim => criterion.mp (h t ht) i k p lim,
   fun h t ht => criterion.mpr (fun i k p lim => h i t ht k p lim)⟩

omit [DecidableEq V] in
private theorem nullAt (G : V → V → Prop) (q : View V) (i : V) :
    silent G q i 0 := by
  intro t _ k _ _
  rw [Int.mul_zero]
  exact Int.dvd_zero _

/-- Necessity needs a field pair actually realizable in the domain.
Here we explicitly allow all initial fields and give a single-site pair. -/
theorem oneSite (i : V) (d : Int) :
    alike G q (fun v => if v = i then d else 0) (fun _ => 0) ↔ silent G q i d := by
  rw [pointwise]
  constructor
  · intro h
    simpa using h i
  · intro h v
    by_cases e : v = i
    · subst v; simpa using h
    · simpa only [if_neg e, Int.sub_zero] using nullAt G q v

/-- When one view suffices, in principle, to determine all the answers
of another view, even if the observed sites overlap or are disjoint. -/
theorem translate :
    (∀ a b, alike G q a b → alike G r a b) ↔
    ∀ i d, silent G q i d → silent G r i d := by
  constructor
  · intro h i d hi
    exact (oneSite i d).mp (h _ _ ((oneSite i d).mpr hi))
  · intro h a b hab
    exact pointwise.mpr fun i => h i _ (pointwise.mp hab i)

/-- A collection of sites is sufficient raw input for all the requested
observations iff every site which can transmit a unit difference is in it. -/
theorem sufficient (keep : V → Prop) :
    (∀ a b : V → Int, (∀ i, keep i → a i = b i) → alike G q a b) ↔
    ∀ i, ¬ silent G q i 1 → keep i := by
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro missing
    apply hi
    apply (oneSite i 1).mp
    apply h
    intro j hj
    have ne : j ≠ i := fun e => missing (e ▸ hj)
    exact if_neg ne
  · intro h a b eq
    apply pointwise.mpr
    intro i
    by_cases quiet : silent G q i 1
    · intro t ht k path lim
      have u := quiet t ht k path lim
      rw [Int.mul_one] at u
      exact Int.dvd_mul_of_dvd_left u
    · rw [eq i (h i quiet), Int.sub_self]
      exact nullAt G q i

/-- Reading later cannot hide a difference when the earlier queries
are retained. This says nothing about sampling only the final instant. -/
theorem moreTime (le : q.time ≤ r.time) (sites : ∀ t, q.sites t → r.sites t)
    (res : q.modulus ∣ r.modulus) (h : alike G r x y) : alike G q x y :=
  pointwise.mpr fun i t ht k p lt =>
    Int.dvd_trans res (pointwise.mp h i t (sites t ht) k p (Nat.le_trans lt le))

#print axioms pointwise
#print axioms oneSite
#print axioms translate
#print axioms sufficient
#print axioms moreTime
end Contact
