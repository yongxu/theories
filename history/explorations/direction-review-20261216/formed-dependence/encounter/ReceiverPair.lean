import WhoseOpportunity

/-! A recipient can forget everything except its own origin.
Only births and withdrawals of c update the register. -/
namespace Composite.Ties.Return.Interval
open Finset Composite.Invitation
variable {H : Type*} [Group H] [DecidableEq H]

def own (c : H) (p : Option (Call H)) (g : Call H) (b : Bool) :=
  if child g = c then if b then some g else none else p

def origin (c : H) (p : Option (Call H)) : Book H → Option (Call H)
  | [] => p
  | (g,b)::l => origin c (own c p g b) l

def byWhom (k : H) (p : Option (Call H)) :=
  p.any (fun g => decide (touches k g))

variable {s : Scene H} {k c : H} {f : Call H} {l : Script H}
  {r : Book H} {p : Option (Call H)}

theorem one_pair (a : byWhom k p = true ↔ SeenBirth k c r) (l : Book H) :
    byWhom k (origin c p l) = true ↔ SeenBirth k c (readAt c r l) := by
  induction l generalizing p r with
  | nil => exact a
  | cons item l ih =>
    obtain ⟨⟨x,y⟩,b⟩ := item
    rw [origin,readAt]
    apply ih
    by_cases h : c = x*y
    · subst c
      cases b <;> simp [own,child,byWhom,Invitation.enter,SeenBirth]
    · rw [own,if_neg (show child (x,y) ≠ c from Ne.symm h),Invitation.enter,if_neg h]
      split
      · rw [not_about_me (show c ≠ child (x,y) from h)];exact a
      · exact a

theorem origin_test (k c : H) (l : Book H) :
    byWhom k (origin c none l) = true ↔ receiverBit k c (readAt c [] l) = true := by
  rw [reads_birth];exact one_pair (by simp [byWhom,SeenBirth]) l

theorem one_pair_and_a_bit (m : State H) (past interval : Script H) (k c : H) (f : Call H) :
    let start := sceneAfter (Ties.start m) past
    (senderAfter k c f start false interval = true ∧
       byWhom k (origin c none (events m (past ++ interval))) = true) ↔
      StillOurs k c f start interval := by
  rw [origin_test]
  exact two_private_records ..

theorem StillOurs.happened (h : StillOurs k c f s l) :
    Occurred k c f s l := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih =>
    rw [StillOurs] at h
    exact Or.imp And.left ih h

theorem StillOurs.available (a : Made s) (h : StillOurs k c f s l) :
    enabled (sceneAfter s l).here f.1 f.2 := by
  obtain ⟨p,e,t,rfl,z,u,v⟩ := which_occurrence.mp h
  have y : f ∈ departing false (sceneAfter s p) e := by
    rw [← (a.path p).no_named_loss,delivery_iff]
    exact ⟨k,(no_wrong_addressee z.1 (present_occurrence z).2).2.1,c,z⟩
  have m := ((only_at_the_break false ..).mp y).2.2.1
  obtain ⟨_,_,_,g,_,_,_,d⟩ := (sends_iff _).mp z.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  rw [after_append,sceneAfter]
  refine ⟨?_,?_,m.2.2⟩ <;> unfold place <;> split <;> first | exact u.last | exact v.last

end Composite.Ties.Return.Interval
