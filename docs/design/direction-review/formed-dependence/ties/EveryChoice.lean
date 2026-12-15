import OneLinkAway

/-! A certificate for a whole finite tree of choices. Every maximal
branch is required to reach the same terminal scene, and no arbitrarily
long run is hidden by quantifying just over finite complete branches. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
variable {s t u : Scene H} {e : Call H} {n : Nat} {direct : Bool} {l : Script H}

def Ends (direct : Bool) (s : Scene H) (n : Nat) (t : Scene H) :=
  (∃ r, Complete s r) ∧
  ∀ l, Local s l →
    l.length ≤ n ∧ (direct → VisiblePath s l) ∧
    (Quiet (sceneAfter s l) ↔ l.length = n) ∧
    (Quiet (sceneAfter s l) → sceneAfter s l = t)

theorem finish (h : Quiet t) : Ends direct t 0 t := by
  refine ⟨⟨[],trivial,h⟩,?_⟩
  rintro (_|⟨e,l⟩) a
  · exact ⟨le_rfl,fun _ => trivial,⟨fun _ => rfl,fun _ => h⟩,fun _ => rfl⟩
  · have m := ready_iff.mp a.1
    rw [show options t = ∅ from h] at m
    exact (notMem_empty _ m).elim

theorem branch (nonempty : (options s).Nonempty)
    (all : ∀ e ∈ options s, (direct → Visible s e) ∧ Ends direct (act s e) n t) :
    Ends direct s (n+1) t := by
  refine ⟨?_,?_⟩
  · obtain ⟨f,a⟩ := nonempty
    obtain ⟨r,b,c⟩ := (all f a).2.1
    exact ⟨f::r,⟨ready_iff.mpr a,b⟩,c⟩
  rintro (_|⟨f,l⟩) a
  · have q : ¬Quiet s := nonempty.ne_empty
    exact ⟨Nat.zero_le _,fun _ => trivial,iff_of_false q (Nat.succ_ne_zero n).symm,
      fun h => (q h).elim⟩
  obtain ⟨v,b⟩ := all f (ready_iff.mp a.1)
  obtain ⟨k,p,g,r⟩ := b.2 _ a.2
  exact ⟨Nat.succ_le_succ k,fun h => ⟨v h,p h⟩,g.trans ⟨congrArg Nat.succ,Nat.succ.inj⟩,r⟩

theorem only (m : options s = {e}) (a : act s e = u)
    (v : direct → Visible s e) (b : Ends direct u n t) : Ends direct s (n+1) t := by
  apply branch (by rw [m]; exact singleton_nonempty _)
  intro f k
  rw [m,mem_singleton] at k
  subst f
  exact ⟨v,a.symm ▸ b⟩

theorem relax (a : Ends true s n t) : Ends direct s n t := by
  refine ⟨a.1,fun l h => ?_⟩
  obtain ⟨k,p,g⟩ := a.2 l h
  exact ⟨k,fun _ => p rfl,g⟩

theorem Ends.result (a : Ends direct s n t) (p : Complete s l) :
    l.length = n ∧ sceneAfter s l = t := by
  have k := (a.2 l p.1).2.2
  exact ⟨k.1.mp p.2,k.2 p.2⟩

theorem Ends.implemented (a : Ends true s n t) (h : Sound s) (p : Complete s l) :
    throughLinks s l = t :=
  (same_path h ((a.2 l p.1).2.1 rfl)).trans (a.result p).2

end Composite.Ties
