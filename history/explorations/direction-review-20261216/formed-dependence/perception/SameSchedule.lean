import OneTurn

/-! Can the comparison be reached without a branch on the past signal?
This deliberately gives everyone the same list of attempted encounters.
The list and silent failure are still assumptions. -/
namespace Composite.Possibility.Four.Echo
open Finset

/-- XW and TC make the same intermediate. UD makes M. Each pair of
temporary writes around a use is undone. -/
def withdrawal : Script G :=
  [(X,K),(N,X),(X,W),(T,C),(X*W,T),(T,C),(X,W),(U,D),(X,M),(U,D),(U,K)]

theorem mechanisms :
    X*W = T*C ∧ X*W*T = V ∧ U*D = M ∧ X*M = V ∧ N*X = V := by decide

set_option maxRecDepth 4096 in
theorem same_schedule {x y : G} (h : candidate x y) (v : Bool) :
    run (step (initial v) x y) withdrawal =
      if v then insert (x*y) base else base := by
  have e := (possibilities x h.1.1 y h.1.2.1).mp h
  cases v
  · rw [if_neg (by decide : false ≠ true),(equally_informative h).1]
    decide
  · rw [if_pos rfl]
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      decide

theorem same_site {x y : G} (h : candidate x y) (v : Bool) :
    run (step (initial v) x y) withdrawal = retire (step (initial v) x y) := by
  rw [same_schedule h]
  obtain ⟨_,_,f,_,_,t,_⟩ := equally_informative h
  cases v
  · exact f.symm
  · exact t.symm

/-- After U is lost, one fixed schedule first restores it (one of two
attempts succeeds). The restored U then participates in *both* births
needed for the material trace to be replaceable again. -/
def rebuild : Script G := [(J,M),(N,J),(U,K),(T,U)]

theorem back_from_support (z : G) (e : z = M ∨ z = N) :
    let s := insert z base
    ¬Repairs s z ∧
    run (s.erase U) [(J,M),(N,J)] = s ∧
    X ∉ s ∧ V ∉ s ∧ enabled s U K ∧
    enabled (step s U K) T U ∧
    run (s.erase U) rebuild = insert z (house full) ∧
    allBack (run (s.erase U) rebuild) ∧
    run (s.erase U) [(U,K),(T,U)] = s.erase U := by
  obtain ⟨_,m,n,_⟩ := distribution
  dsimp only
  rcases e with rfl|rfl
  · refine ⟨fun h => Bool.false_ne_true (m.2.2.mp h),two_turns.2.2.2.2.1,by decide,
      by decide,by decide,by decide,by decide,?_,by decide⟩
    rw [show run ((insert M base).erase U) rebuild = insert M (house full) by decide]
    exact (restoration true).2.1
  · refine ⟨fun h => Bool.false_ne_true (n.2.2.mp h),two_turns.2.2.2.2.2,by decide,
      by decide,by decide,by decide,by decide,?_,by decide⟩
    rw [show run ((insert N base).erase U) rebuild = insert N (house full) by decide,checked]
    unfold checkAll removable
    decide

/-- The trigger is consequential. The same sequence applied before the
loss produces that very loss. This is independent of the orientation. -/
theorem premature (z : G) (e : z = M ∨ z = N) :
    run (insert z base) rebuild = (insert z base).erase U := by
  rcases e with rfl|rfl <;> decide

/-- With a common exact target, another fixed word cannot solve the
trigger problem either. Allowing a residual difference changes the task. -/
theorem trigger {H : Type*} [Group H] [DecidableEq H] {s : State H} {u : H}
    (m : u ∈ s) (l : Script H) : run s l ≠ run (s.erase u) l := by
  intro h
  have a := congrArg (fun t => run t l.reverse) h
  simp only [rewind] at a
  have b := m
  rw [a] at b
  exact notMem_erase _ _ b

/-- Remove knowledge of the loss. The material state of J determines
which encounter can occur. Both pre-trials fail if U is absent. -/
def input (z : G) (lost : Bool) : Scene :=
  if lost then (insert z base).erase U else insert z base

def prepare := [(U,M),(N,U)]
def receipt := J*X
def resumeTogether : Script G := prepare ++ rebuild ++ [(J,X),(receipt,X),(X,K)]

theorem gate (z : G) (e : z = M ∨ z = N) (lost : Bool) :
    let p := run (input z lost) prepare
    (J ∈ p ↔ lost = true) ∧
    run p rebuild = insert z (house (true,lost)) := by
  rcases e with rfl|rfl <;> cases lost <;> decide

set_option maxRecDepth 4096 in
/-- The extra receipt is carried locally. The common substate is back,
including J. Even the extra item is individually replaceable. -/
theorem no_external_trigger (z : G) (e : z = M ∨ z = N) (lost : Bool) :
    let t := run (input z lost) resumeTogether
    t = place (insert z (house full)) receipt lost ∧
    (receipt ∈ t ↔ lost = true) ∧ allBack t := by
  dsimp only
  rw [resumeTogether,append,append,(gate z e lost).2]
  rcases e with rfl|rfl <;> cases lost
  all_goals
    refine ⟨by decide,by decide,?_⟩
    rw [checked]
    unfold checkAll removable
    decide

end Composite.Possibility.Four.Echo
