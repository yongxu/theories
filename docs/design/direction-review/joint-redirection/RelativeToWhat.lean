import AfterTheChoice

/-! The common stock itself can change. For an older base S,
C ⊇ S known to be present, and one unresolved z, find the first loss
relative to S without scanning for a collection of favored goals. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
    {s t goal : State G} {z : G} {n : ℕ} {L : Script G}

/-- Can z arise in the old stock without first bringing in
anything that was added to the common stock? -/
def apart (s t : State G) (z : G) (n : ℕ) :=
  ∃ L, adding s L ∧ L.length ≤ n ∧ z ∈ run s L ∧ t ∩ run s L ⊆ s

def retainsUpTo (s t u : State G) (n : ℕ) :=
  ∀ goal, ∀ m ≤ n, within s goal m → serves t u goal m

theorem addingSeen (h : adding s L) : seen s L = run s L := by
  have e := (sizeOf h).1
  have a := changes s L
  exact (eq_of_subset_of_card_le (endSub ..) (by omega)).symm

/-- Every item on an independent growth path can be requested
together. There is no room for an extra test on this whole goal. -/
theorem witnessLoss (out : z ∉ t) (grows : adding s L)
    (made : z ∈ run s L) (indep : t ∩ run s L ⊆ s) :
    ¬common t z (run s L) L.length := by
  intro yes
  rcases forcedChoice out yes with ⟨A,_,has,miss⟩|⟨A,short,has⟩
  · exact miss (endSub _ _ (has made))
  obtain ⟨B,ok,b,eq⟩ := harvest (Subset.refl t) A
  have sub : t ∪ run s L ⊆ run t B := by
    rw [eq]
    exact union_subset_union (Subset.refl _) (has.trans (endSub ..))
  have larger := card_le_card sub
  have small := card_le_card indep
  have split := card_union_add_card_inter t (run s L)
  have one := (sizeOf grows).1
  have two := (sizeOf ok).1
  omega

theorem canSkip (sub : s ⊆ t) (grows : adding s L) (meet : ¬ t ∩ run s L ⊆ s)
    (has : goal ⊆ run s L) : sooner t goal L.length := by
  obtain ⟨A,adds,_,e⟩ := harvest sub L
  rw [addingSeen grows] at e
  have lc := (sizeOf adds).1
  have rc := (sizeOf grows).1
  rw [e] at lc
  have more := card_lt_card (show s ⊂ t ∩ run s L from
    ⟨subset_inter sub (sizeOf grows).2,meet⟩)
  have split := card_union_add_card_inter t (run s L)
  exact ⟨A,by omega,by rw [e];exact has.trans subset_union_right⟩

/-- The first failure relative to S is exactly the first time z
can arise in S while the additions in C are bypassed. -/
theorem relative (sub : s ⊆ t) (out : z ∉ t) :
    retainsUpTo s t (insert z t) n ↔ ¬apart s t z n := by
  constructor
  · rintro ok ⟨L,add,b,has,avoid⟩
    exact witnessLoss out add has avoid (ok _ _ b ⟨L,le_rfl,Subset.rfl⟩)
  rintro no goal m b ⟨L,len,yes⟩
  obtain ⟨A,add,time,eq⟩ := harvest (Subset.refl s) L
  have meet : goal ⊆ run s A := by
    rw [eq];exact (yes.trans (endSub ..)).trans subset_union_right
  apply (commonIff out).mpr
  by_cases used : z ∈ run s A
  · have clash : ¬ t ∩ run s A ⊆ s := fun agree =>
      no ⟨A,add,(time.trans len).trans b,used,agree⟩
    obtain ⟨R,short,works⟩ := canSkip sub add clash meet
    exact .inr ⟨R,short.trans_le (time.trans len),works⟩
  obtain ⟨B,grow,cost,e⟩ := harvest sub A
  rw [addingSeen add] at e
  left
  refine ⟨B,(cost.trans time).trans len,by rw [e];exact meet.trans subset_union_right,?_⟩
  rw [addingSeen grow,e,mem_union]
  exact not_or.mpr ⟨out,used⟩

end JointDecision.Attempts.Futures
