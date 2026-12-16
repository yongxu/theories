import ASecondOpportunity
import WheneverTheSecondActs

/-! Change only the transfer of pending relations on a marked birth. All earlier unmarked acts are unchanged. A stable scene needs no special continuation rule. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

def pass (s : Scene H) (b : Marks H) (e : Call H) : Scene H :=
  if e ∈ b ∧ enabled s.here e.1 e.2 ∧ child e ∉ s.here then
    {born s e with later := s.later.filter (fun t => ¬touches t.1 e ∨ keepFor s b e t)}
  else act s e

theorem remainsBetween (s : Scene H) (b : Marks H) (e : Call H) :
    pass s b e = {act s e with later := (pass s b e).later} ∧
    (act s e).later ⊆ (pass s b e).later ∧
    (pass s b e).later ⊆ (sharing s b e).later := by
  unfold pass sharing
  split
  next g =>
    rw [act,if_pos g.2.1,if_neg g.2.2]
    refine ⟨rfl,?_,?_⟩
    · intro t h
      obtain ⟨k,m⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨k,.inl m⟩
    intro t h
    obtain ⟨k,m⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨k,m.imp_right ?_⟩
    rintro ⟨f,good,a,_⟩
    exact ⟨f,good,a⟩
  exact ⟨rfl,Subset.refl _,Subset.refl _⟩

theorem soundAfter (a : Sound s) (b : Marks H) (e : Call H) : Sound (pass s b e) := by
  obtain ⟨same,_,sub⟩ := remainsBetween s b e
  rw [same]
  obtain ⟨y,k,m,_⟩ := live_act a e
  refine ⟨y,k,m,?_⟩
  intro t h
  have ok := (sharing_live a b e).2.2.2 t (sub h)
  rw [(same_this_time s b e).1] at ok
  exact ok

theorem stableStep (a : Stable s) (h : Ready s e) : pass s s.calls e = act s e := by
  obtain ⟨same,sub,incl⟩ := remainsBetween s s.calls e
  rw [(a.this_step h).1] at incl
  rw [same,Subset.antisymm incl sub]

def execute (s : Scene H) (b : Marks H) : Script H → Scene H × Marks H
  | [] => (s,b)
  | f::l => execute (pass s b f) (respond s b f) l

def running (s : Scene H) (b : Marks H) : Script H → Prop
  | [] => True
  | f::l => Lit s b f ∧ running (pass s b f) (respond s b f) l

theorem executeAppend (s : Scene H) (b : Marks H) (l r : Script H) :
    execute s b (l ++ r) = execute (execute s b l).1 (execute s b l).2 r := by
  induction l generalizing s b with
  | nil => rfl
  | cons f l ih => exact ih _ _

theorem beforeAnyMark (a : Cold s l) : execute s ∅ l = (sceneAfter s l,∅) := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    have b : respond s ∅ f = ∅ := no_earlier (s := s) (l := [f]) ⟨a.1,trivial⟩
    have c : pass s ∅ f = act s f := by simp [pass]
    rw [execute,c,b,sceneAfter,ih a.2]

theorem coincides (a : Stable s) (l : Script H) :
    (running s s.calls l ↔ Local s l) ∧
    (Local s l → execute s s.calls l = (sceneAfter s l,(sceneAfter s l).calls)) := by
  induction l generalizing s with
  | nil => exact ⟨Iff.rfl,fun _ => rfl⟩
  | cons f l ih =>
    rw [running,Local,execute,sceneAfter]
    by_cases h : Ready s f
    · have tail := ih (a.this_step h).2
      rw [stableStep a h,kin_all h,and_iff_right h,and_iff_right (show Lit s s.calls f from ⟨h,h.1⟩)]
      exact tail
    simp [Lit,h]

end Composite.Ties.Returns
