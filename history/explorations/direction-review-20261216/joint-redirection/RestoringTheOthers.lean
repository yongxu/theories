import OneAttemptLater

/-! When z first becomes possible at d, isolate its presence
without any other net change in exactly 2d-1 calls. If one more
item must leave as well, the lower bound rises to 2d. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t goal : State G}
    {z b : G} {d n : ℕ} {L : Script G}

structure FirstAt (s : State G) (z : G) (d : ℕ) : Prop where
  can : within s {z} d
  limit : ∀ m, within s {z} m → d ≤ m

def exactly (s goal : State G) (n : ℕ) :=
  ∃ L : Script G, L.length ≤ n ∧ run s L = goal

/-- In reverse every item in s has been seen at the end. Running
the harvest from s counts each distinct new product just once.
Any that is not z has to disappear again. -/
theorem FirstAt.bill (h : FirstAt s z d) (out : z ∉ s) (sub : goal ⊆ s)
    (done : run (insert z s) L = goal) :
    2*d + s.card ≤ L.length + goal.card + 1 := by
  have back : run goal L.reverse = insert z s := by rw [← done,rewind]
  have all := endSub goal L.reverse
  rw [back] at all
  obtain ⟨M,adds,_,eq⟩ := harvest sub L.reverse
  rw [union_eq_right.mpr ((subset_insert ..).trans all)] at eq
  have low := h.limit M.length ⟨M,le_rfl,by
    rw [eq,singleton_subset_iff]
    exact all (mem_insert_self ..)⟩
  have size := (sizeOf adds).1
  rw [eq] at size
  have work := changes goal L.reverse
  rw [List.length_reverse,back,card_insert_of_notMem out] at work
  omega

/-- Replay the growth up to z's first birth. Undo the preceding
contacts in reverse order, leaving their product z in place. -/
theorem isolate (out : z ∉ s) (grows : adding s L) (made : z ∈ run s L) :
    ∃ M : Script G, M.length+1 ≤ 2*L.length ∧ run s M = insert z s := by
  induction L generalizing s with
  | nil => exact (out made).elim
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,new,tail⟩ := grows
    rw [run,inserted on new] at made
    by_cases hit : x*y = z
    · refine ⟨[(x,y)],by simp,?_⟩
      rw [run,run,inserted on new,hit]
    have next := outOfWay out on hit
    rw [inserted on new] at next
    obtain ⟨M,len,eq⟩ := ih next.2 tail made
    refine ⟨(x,y)::(M ++ [(x,y)]),by simp;omega,?_⟩
    rw [run,inserted on new,Composite.append,eq,← next.1,run,run,Composite.undo]

theorem withoutResidue (out : z ∉ s) (h : within s {z} d) :
    ∃ M : Script G, M.length+1 ≤ 2*d ∧ run s M = insert z s := by
  obtain ⟨L,b,yes⟩ := h
  obtain ⟨M,f,len,eq⟩ := harvest (Subset.refl s) L
  have made : z ∈ run s M := by
    rw [eq]
    exact mem_union.mpr (.inr (endSub _ _ (yes (mem_singleton_self _))))
  obtain ⟨R,time,hit⟩ := isolate out f made
  exact ⟨R,by omega,hit⟩

theorem FirstAt.clean (h : FirstAt s z d) (out : z ∉ s) (n : ℕ) :
    exactly (insert z s) s n ↔ 2*d ≤ n+1 := by
  constructor
  · rintro ⟨L,len,e⟩
    have := h.bill out (Subset.refl s) e
    omega
  intro fits
  obtain ⟨L,len,e⟩ := withoutResidue out h.can
  exact ⟨L.reverse,by rw [List.length_reverse];omega,by rw [← e,rewind]⟩

/-- In particular, a later choice that must also withdraw b,
when its withdrawal alone takes one contact in s. -/
theorem FirstAt.withdraw (h : FirstAt s z d) (out : z ∉ s) (present : b ∈ s)
    (one : exactly s (s.erase b) 1) (n : ℕ) :
    exactly (insert z s) (s.erase b) n ↔ 2*d ≤ n := by
  constructor
  · rintro ⟨L,len,e⟩
    have work := h.bill out (erase_subset ..) e
    rw [card_erase_of_mem present] at work
    have pos := card_pos.mpr ⟨b,present⟩
    omega
  intro fits
  obtain ⟨L,len,e⟩ := withoutResidue out h.can
  obtain ⟨R,bound,act⟩ := one
  refine ⟨L.reverse ++ R,by rw [List.length_append,List.length_reverse];omega,?_⟩
  rw [Composite.append,← e,rewind,act]

/-- Uncertainty and exact withdrawal are measured on the very
same contact system. No assumption on action names or group rank. -/
theorem FirstAt.together (h : FirstAt s z d) (out : z ∉ s) (n : ℕ) :
    (allKept s z n ↔ n < d) ∧ (common s z {z} n ↔ d < n) ∧
    (exactly (insert z s) s n ↔ 2*d ≤ n+1) := by
  refine ⟨?_,?_,h.clean out n⟩
  · rw [boundary out]
    refine ⟨fun no => Nat.lt_of_not_ge fun e => ?_,fun e can => (not_le.mpr e) (h.limit n can)⟩
    obtain ⟨L,b,yes⟩ := h.can
    exact no ⟨L,b.trans e,yes⟩
  rw [commonIff out]
  constructor
  · rintro (⟨L,_,yes,absent⟩|⟨L,len,yes⟩)
    · exact (absent (endSub _ _ (yes (mem_singleton_self _)))).elim
    exact lt_of_le_of_lt (h.limit _ ⟨L,le_rfl,yes⟩) len
  intro more
  obtain ⟨L,b,yes⟩ := h.can
  exact .inr ⟨L,lt_of_le_of_lt b more,yes⟩

end JointDecision.Attempts.Futures
