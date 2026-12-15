import Ball
import Policy

/-! Distinguish a common solution from a linear ladder, reaching
from maintenance, and maintenance from alternating service. -/
set_option autoImplicit false
namespace Separation
open Change Dao.Core.Unfolding Dao.Core.Composition

/-- Two independent irreversible changes. A single step can do
either, both, or neither. -/
abbrev Bits := Bool × Bool
def add (x y : Bits) := (x.1 = true → y.1 = true) ∧ (x.2 = true → y.2 = true)
def start : Bits := (false,false)
def finish : Bits := (true,true)

theorem fromStart (y : Bits) : Within add 1 start y :=
  ⟨[PUnit.unit],.cons (by change add start y; simp [add,start]) (.nil _),Nat.le_refl _⟩

theorem allAtOnce :
    Win (steer add) (fun t => ∀ q : Tests (steer add),
      Win (steer add) q.val 1 start → q.val t) 1 start := by
  apply (ballLeast add).mpr
  exact ⟨finish,fromStart _,fun y _ =>
    .ofStep (a := finish) ⟨⟨fun _ => rfl,fun _ => rfl⟩,rfl⟩⟩

theorem noLosslessOrder :
    ¬ ∃ R : TotalPreorder (Plans (steer add) 1 start), SafeOrder (passes (steer add) 1 start) R.le := by
  intro h
  have left : Invariant (steer add) (fun t => t.1 = true) := by
    rintro _ _ _ ⟨e,rfl⟩
    exact e.1
  have right : Invariant (steer add) (fun t => t.2 = true) := by
    rintro _ _ _ ⟨e,rfl⟩
    exact e.2
  rcases (ballOrder add).mp h (true,false) (false,true) (fromStart _) (fromStart _) with f | g
  · exact Bool.false_ne_true (left.reach f rfl)
  · exact Bool.false_ne_true (right.reach g rfl)

/-- Both self-loops and both switches are possible. -/
def switches (_ _ : Bool) := True

theorem irreversibleTestsAgree : Siblings switches :=
  fun _ _ _ _ _ => .ofStep (a := PUnit.unit) trivial

theorem maintenanceDiffers :
    Live (steer switches) (fun b => b = true) true ∧
    ¬ Live (drift switches) (fun b => b = true) true := by
  constructor
  · exact ⟨fun b => b = true,fun _ h =>
      ⟨h,true,⟨true,trivial,rfl⟩,fun _ e => e.2⟩,rfl⟩
  · intro live
    obtain ⟨_,_,_,all⟩ := (fixed _ _ _).mp live
    exact Bool.false_ne_true (((fixed _ _ _).mp (all false trivial)).1)

def alternate : Nat → Bool
  | 0 => true
  | n+1 => !(alternate n)

theorem alternation :
    (∀ n, (steer switches).step (alternate n) (!(alternate n)) (alternate (n+1))) ∧
    (∀ n b, alternate n = b ∨ alternate (n+1) = b) ∧
    (∀ n, ¬ ∀ b, alternate n = b) := by
  refine ⟨fun _ => ⟨trivial,rfl⟩,?_,?_⟩
  · intro n b
    rw [alternate]
    cases alternate n <;> cases b <;> simp
  · intro n all
    exact Bool.false_ne_true ((all false).symm.trans (all true))

end Separation
