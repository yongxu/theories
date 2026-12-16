import WhoRemovedIt
import OneUnreportedContact

/-! Same unordered pair, same number of extra events and same full radius-two view. In one order X is removed. In the other C returns. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def direction (b : Bool) : Call G := if b then (L,T) else (T,L)
def fromEither (s : Site) (b : Bool) := Ties.act s (direction b)
def lookTwice (s : Site) := (localUK s,Ties.view s (one s (U,K)))

theorem anExtra (b : Bool) :
    let s := selected false
    let f := direction b
    let r := fromEither s b
    enabled s.here f.1 f.2 ∧ Visible s f ∧ f ∉ s.calls ∧
    ((L,T) = f ∨ (T,L) = f) ∧ Ready r (U,K) ∧
    respond s s.calls f = s.calls ∧
    lookTwice r = lookTwice s ∧
    revise onHand s f r = onHand ∧
    (X ∈ r.here ↔ b = false) ∧ (C ∈ r.here ↔ b = false) := by
  cases b <;> simp only [lookTwice,Prod.mk.injEq,scene_eq] <;> decide

theorem mustDiffer (b r : Bool) :
    X ∈ (nextUK (fromEither (selected false) b) r).here ↔ r = b := by
  cases b <;> cases r <;> decide

theorem twiceIsTooLittle {I : Type*} (m : I) (rev : I → Site × Site → I) (choose : I → Bool) :
    ¬ ∀ b, let t := fromEither (selected false) b
           X ∈ (nextUK t (choose (rev m (lookTwice t)))).here := by
  intro good
  have x := (mustDiffer true _).mp (good true)
  have y := (mustDiffer false _).mp (good false)
  rw [(anExtra true).2.2.2.2.2.2.1] at x
  rw [(anExtra false).2.2.2.2.2.2.1] at y
  exact Bool.false_ne_true (y.symm.trans x)

theorem oneMoreCall :
    (T,U) ∈ together.calls ∧ (T,U) ∉ (selected false).calls ∧
    T ∈ one together (U,K) ∧ T ∉ one (selected false) (U,K) ∧
    (L,T) ∈ (lookTwice (fromEither together true)).2.cuts ∧
    (L,T) ∉ (lookTwice (fromEither (selected false) true)).2.cuts := by decide

theorem immediateEvidence (b : Bool) :
    let next := fromEither together b
    Ready next (U,K) ∧
    (sawLoss next (U,K) X ↔ b = true) ∧
    X ∈ (nextUK next (decide (sawLoss next (U,K) X))).here := by
  cases b <;> decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
