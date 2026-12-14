import Reaction

namespace Division.Return
variable {I K : Type} [Fintype K] {s : Stock I K} {m b a i j : I}

/-- A property of measured responses, never consulted by the rule. -/
structure Hub (s : Stock I K) (m : I) : Prop where
  large : 1 < size (s m)
  unit : ∀ b, b ≠ m → size (s b) = 1
  link : ∀ b, b ≠ m → gain (s m) (s b) = 1
  apart : ∀ a b, a ≠ m → b ≠ m → a ≠ b → gain (s a) (s b) = 0

theorem Hub.forward (h : Hub s m) (bm : b ≠ m) : Ready s m b :=
  ⟨bm.symm,h.link _ bm,fit (h.unit _ bm) (h.link _ bm)⟩

theorem Ready.reverse (h : Ready s i j) : Ready s j i := by
  refine ⟨h.1.symm,(swap _ _).trans h.2.1,?_⟩
  intro k
  have := h.2.2 k
  omega

theorem Hub.exact (h : Hub s m) (ne : i ≠ j) :
    Ready s i j ↔ i = m ∨ j = m := by
  constructor
  · intro r
    by_cases e : i = m
    · exact Or.inl e
    by_cases f : j = m
    · exact Or.inr f
    exact False.elim (r.on.2 (h.apart _ _ e f ne))
  · rintro (rfl|rfl)
    · exact h.forward ne.symm
    · exact (h.forward ne).reverse

variable [DecidableEq I]

theorem Hub.changes (h : Hub s m) (r : Ready s i j) :
    step s i j ≠ s ↔ i = m := by
  constructor
  · intro e
    by_contra ne
    exact e (still r (h.unit i ne))
  · rintro rfl eq
    have e := (restored r).2.1
    rw [eq] at e
    exact h.large.ne e.symm

theorem Hub.moves (h : Hub s m) (bm : b ≠ m) : Hub (step s m b) b := by
  have r := h.forward bm
  have t := restored r
  have x (i : I) (a : i ≠ m) (c : i ≠ b) :=
    third r (h.unit b bm) a c (h.apart i b a bm c)
  constructor
  · have w := t.2.2.2
    rw [t.2.1,h.unit b bm] at w
    have := h.large
    omega
  · intro i ne
    by_cases e : i = m
    · subst i; exact t.2.1
    rw [outside _ e ne,h.unit i e]
  · intro i ne
    rw [swap]
    by_cases e : i = m
    · subst i; exact t.2.2.1
    rw [(x _ e ne).2,swap,h.link _ e]
  · intro i j l q ne
    by_cases e : i = m
    · subst i; rw [swap]; exact (x _ ne.symm q).1
    by_cases f : j = m
    · subst j; exact (x _ e l).1
    rw [outside _ e l,outside _ f q,h.apart i j e f ne]

theorem Hub.persists (h : Hub s m) (r : Ready s i j) :
    Hub (step s i j) (if i = m then j else m) := by
  by_cases e : i = m
  · subst i; rw [if_pos rfl]; exact h.moves r.1.symm
  rw [if_neg e,still r (h.unit i e)]
  exact h

/-- A recipient that has just become effective can immediately initiate
the old paid transfer to every other previously disjoint leaf. -/
theorem Hub.delivers (h : Hub s m) (bm : b ≠ m) (am : a ≠ m) (ab : a ≠ b)
    (v : Values I) (x : ℤ) :
    ¬Meets s b a ∧ Ready (step s m b) b a ∧
    exchange (step s m b) (adjust v b x) [(b,a)] a =
      exchange (step s m b) v [(b,a)] a + x := by
  have e := open_route (h.forward bm) (h.unit b bm) am ab (h.apart _ _ am bm ab)
    ((swap _ _).trans (h.link a am)) v x
  exact ⟨e.1,(h.moves bm).forward ab,e.2.2⟩

end Division.Return
