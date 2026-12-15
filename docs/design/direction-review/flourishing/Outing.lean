import Meeting
import Mathlib.Data.Fintype.Card

/-! One home and one independently chosen destination.
    Losing a site wipes the whole file, not just one link. -/
set_option autoImplicit false
namespace Meeting

variable {P : Type}
def visits (f : P → P) (i j : P) := i = j ∨ f i = j

inductive Follows (f : P → P) (a : P) : P → Prop
  | start : Follows f a a
  | next {b} : Follows f a b → Follows f a (f b)

def OneOrbit (f : P → P) := ∀ a b, Follows f a b

theorem Follows.trans {f : P → P} {a b d : P}
    (ab : Follows f a b) (bd : Follows f b d) : Follows f a d := by
  induction bd with
  | start => exact ab
  | next _ h => exact h.next

private theorem leaves {f : P → P} {a b : P} (r : Follows f a b) (c : P → Bool)
    (ne : c a ≠ c b) : ∃ i, c i = c a ∧ c (f i) = c b := by
  induction r with
  | start => exact (ne rfl).elim
  | @next i _ ih =>
    by_cases hi : c a = c i
    · exact ⟨i,hi.symm,rfl⟩
    · obtain ⟨k,u,w⟩ := ih hi
      exact ⟨k,u,w.trans (by cases x : c a <;> simp_all)⟩

def Protected (f : P → P) (a b : P) := ∀ j, Can (lose (visits f) j) a b

theorem Follows.first {f : P → P} {a b : P} (r : Follows f a b) :
    a = b ∨ Follows f (f a) b := by
  induction r with
  | start => exact Or.inl rfl
  | next _ ih =>
    right
    rcases ih with rfl | h
    · exact .start
    · exact h.next

/-- Those whose forward path reaches b can have only one exit, at f b. -/
theorem protectedPath {f : P → P} {a b : P} (h : Protected f a b) : Follows f a b := by
  classical
  by_contra missing
  let c := fun i => decide (Follows f i b)
  have same (i j : P) (hi : lose (visits f) (f b) i j) : c i = c j := by
    rcases hi with ⟨e|e,ne⟩
    · exact congrArg c e
    · have diff : i ≠ b := fun eq => ne (e.symm.trans (congrArg f eq))
      subst j
      apply Bool.eq_iff_iff.mpr
      constructor
      · exact fun hit => decide_eq_true ((Follows.first (of_decide_eq_true hit)).resolve_left diff)
      · exact fun hit => decide_eq_true (Follows.trans (.next .start) (of_decide_eq_true hit))
  obtain ⟨j,i,k,vi,vk,d⟩ := cuts.mp (h (f b)) c
    (by simp [c,missing,show Follows f b b from .start])
  exact d ((same i j vi).trans (same k j vk).symm)

theorem protectedIff {f : P → P} {a b : P} :
    Protected f a b ↔ Follows f a b ∧ Follows f b a := by
  constructor
  · intro h
    exact ⟨protectedPath h,protectedPath (fun j =>
      cuts.mpr (fun c d => cuts.mp (h j) c (Ne.symm d)))⟩
  rintro ⟨ab,ba⟩ lost
  apply cuts.mpr
  intro c ne
  obtain ⟨i,u,w⟩ := leaves ab c ne
  obtain ⟨k,s,t⟩ := leaves ba c (Ne.symm ne)
  by_cases hi : f i = lost
  · have hk : f k ≠ lost := by
      intro eq
      exact ne (t.symm.trans ((congrArg c (eq.trans hi.symm)).trans w))
    exact ⟨f k,k,f k,⟨Or.inr rfl,hk⟩,⟨Or.inl rfl,hk⟩,by rw [s,t]; exact Ne.symm ne⟩
  · exact ⟨f i,i,f i,⟨Or.inr rfl,hi⟩,⟨Or.inl rfl,hi⟩,by rw [u,w]; exact ne⟩

theorem orbitSuffices {f : P → P} (one : OneOrbit f) : Robust (visits f) :=
  fun lost a b => protectedIff.mpr ⟨one a b, one b a⟩ lost

theorem arrivals {f : P → P} [Nontrivial P] (h : Robust (visits f)) :
    Function.Surjective f := by
  classical
  intro a
  obtain ⟨b,ne⟩ := exists_ne a
  have cross := cuts.mp (h (f a) a b) (fun i => decide (i = a)) (by simp [ne])
  obtain ⟨j,i,k,⟨vi,nj⟩,⟨vk,_⟩,diff⟩ := cross
  by_cases ia : i = a
  · subst i
    have ja : a = j := vi.resolve_right (Ne.symm nj)
    have ka : k ≠ a := fun e => diff (by rw [e])
    exact ⟨k,(vk.resolve_left (fun e => ka (e.trans ja.symm))).trans ja.symm⟩
  · have ka : k = a := by by_contra hk; simp [ia,hk] at diff
    subst k
    have ja : a = j := vk.resolve_right (Ne.symm nj)
    exact ⟨i,(vi.resolve_left (fun e => ia (e.trans ja.symm))).trans ja.symm⟩

/-- Only a and b can change their destinations and nobody else goes to them.
    Protecting the pair against every erasure then blocks *all* outside contact,
    even before erasure. No finite-population assumption. -/
theorem priceOfIsolation {f : P → P} {a b k : P} (ab : a ≠ b)
    (others : ∀ i, i ≠ a → i ≠ b → f i ≠ a ∧ f i ≠ b)
    (ka : k ≠ a) (kb : k ≠ b) (safe : Protected f a b) :
    ¬ Can (visits f) a k := by
  classical
  have stay {i j : P} (r : Follows f i j) (ia : i ≠ a) (ib : i ≠ b) :
      j ≠ a ∧ j ≠ b := by
    induction r with
    | start => exact ⟨ia,ib⟩
    | next _ ih => exact others _ ih.1 ih.2
  obtain ⟨ha,hb⟩ := protectedIff.mp safe
  let c := fun i => decide (i = a ∨ i = b)
  have same (i : P) : c i = c (f i) := by
    by_cases ia : i = a
    · subst i
      have hit : f a = a ∨ f a = b := by
        by_contra no
        exact (stay (ha.first.resolve_left ab) (fun h => no (.inl h))
          (fun h => no (.inr h))).2 rfl
      simp [c,hit]
    by_cases ib : i = b
    · subst i
      have hit : f b = a ∨ f b = b := by
        by_contra no
        exact (stay (hb.first.resolve_left (Ne.symm ab)) (fun h => no (.inl h))
          (fun h => no (.inr h))).1 rfl
      simp [c,hit]
    simp [c,ia,ib,(others i ia ib).1,(others i ia ib).2]
  have site (i j : P) (v : visits f i j) : c i = c j := by
    rcases v with rfl|rfl
    · rfl
    · exact same i
  apply split c (by simp [c,ka,kb])
  rintro j ⟨i,u,vi,vu,ne⟩
  exact ne ((site i j vi).trans (site u j vu).symm)

theorem robustIffOrbit (f : P → P) : Robust (visits f) ↔ OneOrbit f :=
  ⟨fun h a b => protectedPath (fun j => h j a b),orbitSuffices⟩

/-- At a fixed hub, a crowd cannot buy protection against loss of that hub. -/
theorem crowdFails {f : P → P} [Finite P] [Nontrivial P]
    {a b : P} (d : a ≠ b) (same : f a = f b) : ¬ Robust (visits f) :=
  fun h => d (Finite.injective_iff_surjective.mpr (arrivals h) same)

/-- Historical records choose an outing, before fresh clocks are assigned.
    The requests are alternative uses of the same budget. -/
theorem policyIff {H : Type} (readPast : H → P → P)
    (allowed : H → Prop) :
    (∀ h, allowed h → ∀ lost a b, Can (lose (visits (readPast h)) lost) a b) ↔
    ∀ h, allowed h → OneOrbit (readPast h) :=
  ⟨fun w h t => (robustIffOrbit _).mp (w h t),fun w h t => orbitSuffices (w h t)⟩

end Meeting
