import RecoveryWithoutAList

/-! An unreported loss need not be the event that gives anyone a turn.
This limitation is shared by local positive enabling laws. -/
namespace Composite.Invitation
open Finset

section General
variable {I V A : Type*}

/-- Any number of participants, any local memories. A move needs its
participants to be present and depends on just their local values.
Its footprint may also include witnesses who are not the actors. -/
def Positive (need : A → I → Prop)
    (offer : (I → Prop) → (I → V) → A → Prop) :=
  (∀ s m a, offer s m a → ∀ i, need a i → s i) ∧
  ∀ s t m n a, (∀ i, need a i → s i ∧ t i ∧ m i = n i) →
    (offer s m a ↔ offer t n a)

theorem no_new_move {need : A → I → Prop}
    {offer : (I → Prop) → (I → V) → A → Prop} (p : Positive need offer)
    {s t : I → Prop} {m n : I → V} (less : ∀ i, t i → s i ∧ m i = n i)
    {a : A} (h : offer t n a) : offer s m a := by
  apply (p.2 s t m n a _).mpr h
  intro i b
  have live := p.1 _ _ _ h i b
  exact ⟨(less i live).1,live,(less i live).2⟩
end General

variable {H : Type*} [Group H] [DecidableEq H] {s : World H} {i u : H}

theorem silent (s : World H) (u i : H) :
    Open (drop s u) i ↔ Open s i ∧ i ≠ u ∧ s.partner i ≠ u := by
  by_cases e : i = u
  · subst i
    simp [Open,drop]
  have a : (drop s u).partner i = s.partner i := by simp [World.partner,drop,e]
  unfold Open
  rw [a]
  simp only [pending_iff,drop,mem_erase,if_neg e]
  tauto

theorem silent_rest (t : Stopped s) (u : H) : Stopped (drop s u) :=
  fun i h => t i ((silent s u i).mp h).1

/-- An offer at the lost site itself is irrelevant. If the survivors
can immediately recreate u after its silent loss, the identical action
is already live in the intact state, where it removes u. -/
theorem preemption (m : u ∈ s.here) (h : Open (drop s u) i)
    (p : (drop s u).out i = u) :
    Open s i ∧ (advance s i).here = (drop s u).here := by
  obtain ⟨a,e,_⟩ := (silent s u i).mp h
  have q : s.out i = u := by
    simpa only [World.out,World.pair,World.partner,drop,if_neg e] using p
  exact ⟨a,by rw [matter a,q,flip,if_pos m]; rfl⟩

/-- No longer sequence from a stopped state can cure this. -/
theorem stays_lost {l : List H} (t : Stopped s) (h : Follows (drop s u) l) :
    l = [] ∧ u ∉ (follow (drop s u) l).here := by
  cases l
  · exact ⟨rfl,by simp [follow,drop]⟩
  · exact (silent_rest t _ _ h.1).elim

end Composite.Invitation

namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

theorem earlier_than_needed (d : Bool) :
    let i := traceItem d
    Open (startAt d false) i ∧
    (advance (startAt d false) i).here = (startAt d true).here := by
  have o : Open (startAt d true) (traceItem d) :=
    ((only_opening d).1 (traceItem d)).mpr rfl
  dsimp only
  rw [exactly] at o
  rw [exactly,exactly]
  have e : Invitation.drop (readyAt d false) U = readyAt d true := by
    rw [← exactly,← exactly]
    simp only [startAt,if_true,Bool.false_eq_true,if_false]
  have m : U ∈ (readyAt d false).here := by cases d <;> decide
  have p : (readyAt d true).out (traceItem d) = U := by cases d <;> decide
  rw [← e] at o p ⊢
  exact preemption (s := readyAt d false) (i := traceItem d) m o p

private theorem no_use (d : Bool) (s : Local)
    (same : s.here = (prepared d).here) (link : s.note (traceItem d) = Mark.ask (!d) (traceItem d))
    (a : s.note T = Mark.ask true U) (b : s.note K = Mark.ask false U)
    (c : s.note J = Mark.blank) : Stopped (Invitation.drop s U) := by
  intro i h
  obtain ⟨⟨p,_,ne⟩,n,u⟩ := (silent s U i).mp h
  obtain ⟨m,v⟩ := pending_iff.mp p
  rw [same] at m
  change i ∈ insert (traceItem d) {T,U,K,J} at m
  unfold World.partner at u ne
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · rw [link] at ne; exact ne rfl
  · rw [a] at u; exact u rfl
  · exact n rfl
  · rw [b] at u; exact u rfl
  · rw [c] at v; exact Bool.false_ne_true v

/-- The two histories have the same physical options, including the
same one-step repair. But the other referral points to its holder. -/
theorem no_one_starts (d : Bool) :
    let s := Invitation.drop (late d) U
    s.here = (startAt d true).here ∧ Stopped s ∧
    enabled s.here (firstPair d).1 (firstPair d).2 ∧
    step s.here (firstPair d).1 (firstPair d).2 = insert (traceItem d) base := by
  have same : (Invitation.drop (late d) U).here = (startAt d true).here := by
    change (late d).here.erase U = (arrived d).here.erase U
    rw [(same_members d).1]
  dsimp only
  refine ⟨same,?_,?_⟩
  · obtain ⟨t,_,k,j⟩ := agreed false d
    have e : late d = meet (waitingX false d) U K := same_last false d
    refine no_use d (late d) ?_ (lost_link d) ?_ ?_ ?_
    · rw [(same_members d).1,at_handoff]
    · rw [e,t]
    · rw [e,k]
    · rw [e,j]
  · rw [same,exactly]
    cases d <;> decide

end Composite.Possibility.Four.Echo
