import OnlyTheFirstChoice
import LostParent

/-! An alternative to the exclusive use of a waiting link. At a
marked birth, keep that link for a second already marked call also
touching its anchor. It still breaks when either end disappears.
Only the retention rule changes, including on the supplied prefix. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
  {b : Marks H} {l : Script H}

def restAt (b : Marks H) (e : Call H) (x : H) :=
  ∃ f ∈ b.erase e, touches x f

instance (b : Marks H) (e : Call H) (x : H) : Decidable (restAt b e x) := by
  unfold restAt; infer_instance

def sharing (s : Scene H) (b : Marks H) (e : Call H) : Scene H :=
  if e ∈ b ∧ enabled s.here e.1 e.2 ∧ child e ∉ s.here then
    {born s e with later := s.later.filter (fun t => ¬touches t.1 e ∨ restAt b e t.1)}
  else act s e

theorem same_this_time (s : Scene H) (b : Marks H) (e : Call H) :
    (sharing s b e).here = (act s e).here ∧
    (sharing s b e).parents = (act s e).parents ∧
    (sharing s b e).cuts = (act s e).cuts ∧ (sharing s b e).calls = (act s e).calls := by
  unfold sharing
  split
  next g => rw [act,if_pos g.2.1,if_neg g.2.2]; exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩

theorem sharing_live (a : Sound s) (b : Marks H) (e : Call H) : Sound (sharing s b e) := by
  have u := live_act a e
  obtain ⟨m,k,n,q⟩ := same_this_time s b e
  unfold Sound
  rw [m,k,n,q]
  refine ⟨u.1,u.2.1,u.2.2.1,?_⟩
  unfold sharing
  split
  next g =>
    intro t h
    obtain ⟨c,r⟩ := a.2.2.2 _ (mem_filter.mp h).1
    rw [act,if_pos g.2.1,if_neg g.2.2]
    exact ⟨mem_insert_of_mem c,mem_insert_of_mem r⟩
  · exact u.2.2.2

theorem unchanged_without_waiting (h : s.later = ∅) (b : Marks H) (e : Call H) :
    sharing s b e = act s e := by
  unfold sharing
  split
  next g => rw [act,if_pos g.2.1,if_neg g.2.2]; simp [born,h]
  · rfl

def shareAfter (s : Scene H) (b : Marks H) : Script H → Scene H × Marks H
  | [] => (s,b)
  | e::l => shareAfter (sharing s b e) (respond s b e) l

def SharedRun (s : Scene H) (b : Marks H) : Script H → Prop
  | [] => True
  | e::l => Lit s b e ∧ SharedRun (sharing s b e) (respond s b e) l

theorem same_prefix (a : Cold s l) : shareAfter s ∅ l = (sceneAfter s l,∅) := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    have b : respond s ∅ f = ∅ := no_earlier (s := s) (l := [f]) ⟨a.1,trivial⟩
    have c : sharing s ∅ f = act s f := by simp [sharing]
    rw [shareAfter,c,b,sceneAfter,ih a.2]

theorem Settling.share_runs (a : Settling s) (l : Script H) :
    SharedRun s s.calls l ↔ Local s l := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    rw [SharedRun,Local,unchanged_without_waiting a.1]
    constructor
    · rintro ⟨⟨h,_⟩,k⟩
      rw [kin_all h] at k
      exact ⟨h,(ih (a.remains h)).mp k⟩
    · rintro ⟨h,k⟩
      rw [kin_all h]
      exact ⟨⟨h,h.1⟩,(ih (a.remains h)).mpr k⟩

theorem Settling.share_end (a : Settling s) (h : Local s l) :
    shareAfter s s.calls l = (sceneAfter s l,(sceneAfter s l).calls) := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    rw [shareAfter,sceneAfter,unchanged_without_waiting a.1,kin_all h.1]
    exact ih (a.remains h.1) h.2

end Composite.Ties
