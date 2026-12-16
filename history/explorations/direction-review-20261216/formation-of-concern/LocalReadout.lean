import Detours

/-! Can a bridge between two recording interfaces be implemented locally?
    Require just *one* reference observation, the first exposed book for
    the first action at lifetime d. This is not a simulation of all trips. -/
set_option autoImplicit false
namespace Concern.Reaction.Window.Feedback
open OldUse
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {f s d life n lag w k : Nat}
  (p : Routes edge o x y f s)

def reference (p : Routes edge o x y f s) (n lag w d : Nat) (b : Bool) :=
  (tick n lag o d w ⟨[],[]⟩ (trial p b true)).book

theorem original (gain : 0 < w) (early : f < d) (late : d ≤ s) (n lag : Nat) (b : Bool) :
    reference p n lag w d b = if b then [((),x)] else [] := by
  have hit : (trial p b true).first.stop = o := by cases b <;> rfl
  have miss : (trial p b true).second.stop ≠ o := by cases b <;> exact p.miss
  unfold reference
  rw [first_book gain hit miss]
  cases b <;> simp [trial,returning,early,Nat.not_lt.mpr late]

/-- No access to the hidden assignment, even in the decoding step. -/
def localReadout (p : Routes edge o x y f s) (n lag life w d k : Nat) :=
  ∃ (choose : Policy (Move edge o) S) (readBook : Log (Move edge o) S → Memory S),
    ∀ b, readBook (run n lag o life w (fun _ => route p b) choose k) = reference p n lag w d b

theorem readout_iff (gain : 0 < w) (early : f < d) (late : d ≤ s) :
    localReadout p n lag life w d k ↔ withProbes p n lag life w d k := by
  constructor
  · rintro ⟨choose,decode,real⟩
    refine ⟨choose,fun log => !(decode log).isEmpty,?_⟩
    intro b
    apply (outcome p early late b _).2
    dsimp only
    rw [real,original p gain early late]
    cases b <;> rfl
  · rintro ⟨choose,answer,ok⟩
    refine ⟨choose,fun log => if answer log then [((),x)] else [],?_⟩
    intro b
    have correct := (outcome p early late b _).mp (ok b)
    dsimp only
    rw [correct,original p gain early late]

theorem local_iff (gain : 0 < w) (early : f < d) (late : d ≤ s) (both : s < life)
    (n lag : Nat) :
    (∃ k, localReadout p n lag life w d k) ↔ separates edge o f s life := by
  simp only [readout_iff p gain early late]
  exact detour_iff p gain early late both n lag

end Concern.Reaction.Window.Feedback
