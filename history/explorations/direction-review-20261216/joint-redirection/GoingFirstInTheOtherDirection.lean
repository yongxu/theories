import WhyThreeNeedsAPriority

/-! Two slots never suffice. A preference between simultaneous offers can make three slots work even for nonuniform memory. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

namespace Necessity

theorem otherFirst (p q reset₁ reset₂ : Bool) :
    check (finalView ⟨p,q,reset₁,reset₂⟩ start (three false)) p := by
  cases p <;> cases q <;> cases reset₁ <;> cases reset₂ <;> decide

def mark (A : Effects) (r z : Bool) : Effects := {A with atFirst := r,atOther := z}

theorem onlyTwo (r z : Bool) (m i j k : Move)
    (same : act (mark toggleU r z) start m = act (mark hold r z) start m → i = j)
    (rest : (act (mark toggleU r z) (act (mark toggleU r z) start m) i).far.isSome)
    (also : (act (mark toggleD r z) (act (mark toggleD r z) start m) k).near.isSome) :
    act (mark toggleU r z) (act (mark toggleU r z) start m) i = act (mark hold r z) (act (mark hold r z) start m) j ∨
    act (mark toggleU r z) (act (mark toggleU r z) start m) i = act (mark toggleD r z) (act (mark toggleD r z) start m) k := by
  revert r z
  cases m <;> cases i <;> cases j <;> cases k <;> decide

theorem tooSoon (r z : Bool) (p : List (Bool × Slot)) (short : p.length < 3)
    (rest : (finalView (mark toggleU r z) start p).far.isSome)
    (also : (finalView (mark toggleD r z) start p).near.isSome) :
    finalView (mark toggleU r z) start p = finalView (mark hold r z) start p ∨
    finalView (mark toggleU r z) start p = finalView (mark toggleD r z) start p := by
  match p with
  | [] => exact .inl rfl
  | [(b,s)] => exact onlyTwo r z (pick b s start) .idle .idle .idle (fun _ => rfl) rest also
  | [(b,s),(d,t)] =>
    let m := pick b s start
    exact onlyTwo r z m (pick d t (act (mark toggleU r z) start m)) (pick d t (act (mark hold r z) start m))
      (pick d t (act (mark toggleD r z) start m)) (congrArg (pick d t)) rest also
  | _::_::_::_ => simp at short;omega

end Necessity

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
