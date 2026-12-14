import Renew

/-! A pulse can move old access but cannot reach across an initial
partition with disjoint support. A completed, inactive row stays inactive. -/
namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I]
variable {s t : Stock I K} {i j k : I}

def Separated (s : Stock I K) (side : I → Bool) :=
  ∀ a b l, s a l ≠ 0 → s b l ≠ 0 → side a = side b

omit [DecidableEq I] in
theorem Separated.same {side : I → Bool} (h : Separated s side) (on : Meets s i j) :
    side i = side j := by
  obtain ⟨l,p⟩ := witness on.2
  exact h i j l (left_ne_zero_of_mul p) (right_ne_zero_of_mul p)

theorem React.inactive (r : React s i j t) (z : s k = fun _ => 0) :
    t k = fun _ => 0 := by
  have on := r.ready.on
  have x : k ≠ i := by rintro rfl; exact no_meeting z _ on
  have y : k ≠ j := by rintro rfl; exact no_meeting z _ on.rev
  rw [(react_iff.mp r).2.2,outside _ x y,z]

theorem Separated.next {side : I → Bool} (h : Separated s side)
    (r : React s i j t) : Separated t side := by
  have e := h.same r.ready.on
  have old (k : I) (l : K) (nz : t k l ≠ 0) :
      ∃ a, s a l ≠ 0 ∧ side k = side a := by
    rw [(react_iff.mp r).2.2] at nz
    by_cases x : k = i
    · subst k; rw [source,(compute _ _ l).1] at nz
      split at nz
      · exact ⟨i,nz,rfl⟩
      · contradiction
    by_cases y : k = j
    · subst k
      by_cases p : s i l = 0
      · by_cases q : s j l = 0
        · rw [target _ r.ready.1,(compute _ _ l).2,(compute _ _ l).1,p,q] at nz
          simp at nz
        exact ⟨j,q,rfl⟩
      exact ⟨i,p,e.symm⟩
    exact ⟨k,by rwa [outside _ x y] at nz,rfl⟩
  intro a b l p q
  obtain ⟨u,m,w⟩ := old a l p
  obtain ⟨v,n,z⟩ := old b l q
  exact w.trans ((h u v l m n).trans z.symm)

/-- The outcome requires information inside the contact. It cannot
be appended as another old payment to the already spent state. -/
theorem no_late_rescue (h : React s i j t) (L : Plan I) (ok : Allowed (pay s i j) L) :
    t i ≠ issued (pay s i j) L i := by
  have preserve (s : Stock I K) (z : s i = fun _ => 0) (a : Allowed s L) :
      issued s L i = fun _ => 0 := by
    clear ok
    induction L generalizing s with
    | nil => exact z
    | cons p L ih =>
      obtain ⟨m,b⟩ := p
      exact ih _ (no_revival z a.1) a.2
  rw [preserve _ (spent h.ready.2.1) ok]
  obtain ⟨_,_,nz⟩ := h
  exact nz

end Division.Return
