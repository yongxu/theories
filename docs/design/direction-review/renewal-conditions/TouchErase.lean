import TouchPrice

/-!
# The immediate strike at delay one collapses the whole world

The earlier visits were different, but they never changed any
reactivation or the identity of a carrier in either machine.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch

open ReturnPass (Piece)

private theorem equalDevice {x y : Device} {a b : Bool} (same : x = y)
    (spent : used x a = used y b) (w : Bool) :
    advance (supply x a) w (Relay.route true x) x =
    advance (supply y b) w (Relay.route true y) y := by
  subst y
  unfold used at spent
  unfold advance
  rw [spent]

theorem sameBodies (u z : Piece) (hold : Bool) (n : Nat) :
    (machines u z hold false n).a = (machines u z hold true n).a ∧
    (machines u z hold false n).b = (machines u z hold true n).b := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have first := actualDraw u z hold false n
    have next := actualDraw u z hold true n
    rw [bothPaid] at first next
    have cost := first.trans next.symm
    exact ⟨equalDevice ih.1 (congrArg Prod.fst cost) _,equalDevice ih.2 (congrArg Prod.snd cost) _⟩

theorem erased (u z : Piece) (a : Action) (hit : a.strike = true) :
    actual (arrive u z false false 16 10) a = actual (arrive u z false true 16 10) a := by
  have eq (here : Bool) : actual (arrive u z false here 16 10) a =
      attach u z here 17 (go (openAt here 1) a) := all u z here 1 [a]
  rw [eq,eq,lost _ hit]
  dsimp only [attach]
  rw [(sameBodies u z false 17).1,(sameBodies u z false 17).2]

#print axioms sameBodies
#print axioms erased

end ReturnFuel.Rebuild.Fault.Front.Touch
