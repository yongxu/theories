import TwoPrivateUpdates

/-! An exact test for the two present occurrences. Earlier bearers
of either name can disappear and an arbitrary number of other
events can intervene. No bound on the gap, passivity, spare channel
or choice of a successful continuation is used in the proof. -/
namespace Composite.Ties.Return.Interval
open Finset Composite.Invitation
variable {H : Type*} [Group H] [DecidableEq H]

def senderAfter (k c : H) (f : Call H) (s : Scene H) (was : Bool) : Script H → Bool
  | [] => was
  | e::l => senderAfter k c f (act s e) (senderBit k c f s e was) l

def togetherFrom (k c : H) (s : Scene H) : Script H → Prop
  | [] => True
  | e::l => k ∈ (act s e).here ∧ c ∈ (act s e).here ∧ togetherFrom k c (act s e) l

def StillOurs (k c : H) (f : Call H) (s : Scene H) : Script H → Prop
  | [] => False
  | e::l => (AtStep s e k c f ∧ togetherFrom k c (act s e) l) ∨ StillOurs k c f (act s e) l

variable {s : Scene H} {e f : Call H} {k c : H} {l : Script H} {r : Book H}

theorem with_memory (a : Accurate c s r) (b : Sound s)
    (old : Bool) (k : H) (f : Call H) (l : Script H) :
    (senderAfter k c f s old l = true ∧ receiverBit k c (bookAfter c s l r) = true) ↔
      StillOurs k c f s l ∨
      (old = true ∧ receiverBit k c r = true ∧ togetherFrom k c s l) := by
  induction l generalizing s r old with
  | nil => simp [senderAfter,bookAfter,events,readAt,StillOurs,togetherFrom]
  | cons e l ih =>
    rw [senderAfter,book_cons,ih (a.step b e) (live_act b e),StillOurs,togetherFrom]
    have y := a.two_updates b k f e old
    tauto

theorem present_occurrence (a : AtStep s e k c f) :
    k ∈ (act s e).here ∧ c ∈ (act s e).here :=
  ⟨((sends_iff _).mp a.1).1,(gets_iff.mp a.2).1⟩

theorem both_present :
    (k ∈ s.here ∧ c ∈ s.here ∧ togetherFrom k c s l) ↔
      Unbroken k s l ∧ Unbroken c s l := by
  induction l generalizing s with
  | nil => simp [togetherFrom,Unbroken]
  | cons e l ih =>
    rw [togetherFrom,ih,Unbroken,Unbroken]
    tauto

theorem which_occurrence :
    StillOurs k c f s l ↔
      ∃ before e after, l = before ++ e::after ∧
        AtStep (sceneAfter s before) e k c f ∧
        Unbroken k (act (sceneAfter s before) e) after ∧
        Unbroken c (act (sceneAfter s before) e) after := by
  induction l generalizing s with
  | nil => simp [StillOurs]
  | cons e l ih =>
    rw [StillOurs,ih]
    constructor
    · rintro (⟨m,t⟩|⟨u,v,w,rfl,h,g⟩)
      · have p := present_occurrence m
        exact ⟨[],e,l,rfl,m,both_present.mp ⟨p.1,p.2,t⟩⟩
      · exact ⟨e::u,v,w,rfl,h,g⟩
    · rintro ⟨_|⟨p,u⟩,v,w,b,h,g⟩
      · simp only [List.nil_append,List.cons.injEq] at b
        obtain ⟨rfl,rfl⟩ := b
        exact .inl ⟨h,(both_present.mpr g).2.2⟩
      · simp only [List.cons_append,List.cons.injEq] at b
        obtain ⟨rfl,rfl⟩ := b
        exact .inr ⟨u,v,w,rfl,h,g⟩

theorem two_private_records (m : State H) (past interval : Script H) (k c : H) (f : Call H) :
    let start := sceneAfter (Ties.start m) past
    (senderAfter k c f start false interval = true ∧
       receiverBit k c (readAt c [] (events m (past ++ interval))) = true) ↔
      StillOurs k c f start interval := by
  let start := sceneAfter (Ties.start m) past
  have t : run m past = start.here := (same_matter (Ties.start m) past).symm
  have a := with_memory (own_book c m past) (live_path (empty_links _) past) false k f interval
  rw [events_append,read_append,t]
  simpa only [Bool.false_eq_true,false_and,or_false,bookAfter] using a

theorem was_allowed (a : Made s) (u : StillOurs k c f s l) :
    ∃ before e after, l = before ++ e::after ∧
      f ∈ departing false (sceneAfter s before) e ∧
      enabled (act (sceneAfter s before) e).here f.1 f.2 ∧
      Unbroken k (act (sceneAfter s before) e) after ∧
      Unbroken c (act (sceneAfter s before) e) after := by
  obtain ⟨p,e,t,rfl,z,u⟩ := which_occurrence.mp u
  have y : f ∈ departing false (sceneAfter s p) e := by
    rw [← (a.path p).no_named_loss,delivery_iff]
    exact ⟨k,(no_wrong_addressee z.1 (present_occurrence z).2).2.1,c,z⟩
  exact ⟨_,_,_,rfl,y,((only_at_the_break false ..).mp y).2.2.1,u⟩

end Composite.Ties.Return.Interval
