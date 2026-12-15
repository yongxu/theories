import TwoHistoriesCanBeJoined

/-! Exact prediction even if the learner gets every intermediate
observation and an external clock. Silent attempts may include a
failed attempt, used to match the two durations. Physical births
in the positive history do not require any failed attempt. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {f : Call H} {n : Nat} {l : Script H}

def received (f : Call H) (n : Nat) (s : Scene H) : Script H → List (Scene H)
  | [] => [atRange s f n]
  | g::l => atRange s f n :: received f n (act s g) l

def leftAlone (f : Call H) (d : Nat) := List.replicate d (f.1,f.1)

def Reliable (s : Scene H) (f : Call H) (n : Nat) (answer : List (Scene H) → Bool) :=
  ∀ l, Unnoticed f n s l →
    (answer (received f n s l) = true ↔ child f ∈ (act (sceneAfter s l) f).here)

theorem Unnoticed.same_input (u : Unnoticed f n s l) :
    received f n s l = List.replicate (l.length+1) (atRange s f n) := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih =>
    simp only [received,ih u.2,u.1,List.length_cons,List.replicate_succ]

theorem idle_interval (s : Scene H) (f : Call H) (n d : Nat) :
    Unnoticed f n s (leftAlone f d) ∧ sceneAfter s (leftAlone f d) = s := by
  induction d with
  | zero => exact ⟨trivial,rfl⟩
  | succ d ih =>
    have b : act s (f.1,f.1) = s := by simp [act,enabled]
    unfold leftAlone at *
    simp only [List.replicate_succ,Unnoticed,sceneAfter,b,true_and];exact ih

theorem Unnoticed.available (a : Made s) (h : enabled s.here f.1 f.2)
    (u : Unnoticed f n s l) : enabled (sceneAfter s l).here f.1 f.2 :=
  same_actors a (a.path l) h u.finish

theorem exact_after_silence (a : Made s) (h : enabled s.here f.1 f.2)
    (v : child f ∉ s.here) :
    (∃ answer, Reliable s f n answer) ↔ ¬CanForm (reach s f n) (outside s f n) (child f) := by
  have w : child f ∉ reach s f n := fun y => v (inside_reach a h _ y)
  rw [← silent_iff a h w]
  constructor
  · rintro ⟨answer,m⟩ ⟨l,d,z⟩
    obtain ⟨b,k⟩ := idle_interval s f n l.length
    have r := m _ b
    have q := m _ d
    rw [k,switched h,b.same_input,leftAlone,List.length_replicate] at r
    rw [switched (d.available a h),d.same_input] at q
    exact q.mp (r.mpr v) z
  · intro k
    refine ⟨fun _ => true,?_⟩
    intro l u
    rw [switched (u.available a h)]
    exact iff_of_true rfl (fun p => k ⟨_,u,p⟩)

theorem any_length_covers_one (a : Made s) (h : enabled s.here f.1 f.2)
    (v : child f ∉ s.here) (r : ∃ answer, Reliable s f n answer) :
    Covered s f n := by
  intro g u y
  by_contra b
  have k : child g ∉ s.here := y.symm ▸ v
  have z := (unseen_fresh a h u k).mpr b
  apply (exact_after_silence a h v).mp r
  apply (silent_iff a h (fun d => v (inside_reach a h _ d))).mp
  refine ⟨[g],⟨z,trivial⟩,?_⟩
  rw [sceneAfter,sceneAfter,grow_here u k,← y]; exact mem_insert_self ..

end Composite.Ties.Return.Interval
