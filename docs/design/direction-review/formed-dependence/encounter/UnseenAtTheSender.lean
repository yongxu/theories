import ReceiverPair
import AtTheThirdContact

/-! No amount of memory at the sender can replace the contribution
of the current receiver, even given the entire initial and final scenes,
the number of intervening events, views after each and all own roles. -/
namespace Composite.Ties.Return.Gap
open Finset Equiv Composite.Possibility.Four Interval Composite.Invitation

def opening : Script G := [(U,L),(X,T),(X,U),(J,L)]

theorem first_offer : AtStep s₄ other X J (X,J) := by
  rw [AtStep,legal.1.2.2]; exact ⟨by decide,by decide⟩

theorem held_in_one :
    StillOurs X J (X,J) s₄ through ∧ ¬StillOurs X J (X,J) s₄ interrupted := by
  obtain ⟨u,v,w,_⟩ := legal
  refine ⟨.inl ⟨first_offer,?_⟩,fun h => saw_at_some_time.2.1 h.happened⟩
  simp only [togetherFrom,u.2.2,v.2.2,w.2.2]
  repeat' first | apply And.intro | decide

def roles (k : G) (l : Script G) := l.map (fun g => participated g k)

def logAt (k : G) (s : Scene G) (l : Script G) :=
  (views k s l,roles k l,readAt k [] (events s.here l))

theorem sender_same : logAt X s₄ through = logAt X s₄ interrupted := by
  unfold logAt
  rw [local_history]
  exact congrArg (Prod.mk _) (show
    (roles X through,readAt X [] (events s₄.here through)) =
    (roles X interrupted,readAt X [] (events s₄.here interrupted)) from
      Prod.ext (by decide) (by decide))

theorem sender_cannot
    (judge : Scene G → Scene G → (List (Scene G) × List Bool × Book G) → Prop) :
    let check := fun l => judge s₄ (sceneAfter s₄ l) (logAt X s₄ l)
    ¬ ((check through ↔ StillOurs X J (X,J) s₄ through) ∧
      (check interrupted ↔ StillOurs X J (X,J) s₄ interrupted)) := by
  dsimp only
  rw [endpoints.1,endpoints.2,sender_same]
  rintro ⟨a,b⟩
  exact held_in_one.2 (b.mp (a.mpr held_in_one.1))

theorem sender_same_bit (old : Bool) :
    senderAfter X J (X,J) s₄ old through = senderAfter X J (X,J) s₄ old interrupted := by
  obtain ⟨u,v,w,a,b,c⟩ := legal
  have t := local_history
  simp only [views,through,interrupted,u.2.2,v.2.2,w.2.2,a.2.2,b.2.2,c.2.2,
    List.cons.injEq] at t
  have n : participated other X = participated e X := by decide
  simp only [through,interrupted,senderAfter,senderBit,u.2.2,v.2.2,w.2.2,a.2.2,b.2.2,
    c.2.2,t.2.1,t.2.2.1,n]

theorem one_surviving_difference :
    senderAfter X J (X,J) s₄ false through = true ∧
    senderAfter X J (X,J) s₄ false interrupted = true ∧
    byWhom X (origin J none (events init (opening ++ through))) = true ∧
    byWhom X (origin J none (events init (opening ++ interrupted))) = false := by
  have a := one_pair_and_a_bit init opening through X J (X,J)
  have b := one_pair_and_a_bit init opening interrupted X J (X,J)
  dsimp only at a b
  rw [show sceneAfter (Ties.start init) opening = s₄ from setup.2] at a b
  obtain ⟨t,h⟩ := a.mpr held_in_one.1
  have v := (sender_same_bit false).symm.trans t
  refine ⟨t,v,h,?_⟩
  exact Bool.eq_false_iff.mpr (fun m => held_in_one.2 (b.mp ⟨v,m⟩))

end Composite.Ties.Return.Gap
