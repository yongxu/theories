import OnlyTheFirstChoice

/-! The cost of a more selective response. An unmarked birth may
remain a perfectly live call for the entire process. Under Pending,
no competing product can provide the mark it lacks. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e f : Call H} {t : Later H}

def omitCall (s : Scene H) (e : Call H) : Scene H := {s with calls := s.calls.erase e, later := ∅}

theorem Pending.restricted (a : Pending s e t) : Settling (omitCall s e) := by
  have b : (omitCall s e).calls ⊆ (born s e).calls := subset_union_left
  have k := a.2.2.2.2.2
  exact ⟨rfl,fun f m g n => k.2.1 _ (b m) _ (b n),
    fun f m g n => k.2.2 _ (b m) _ (mem_insert_of_mem n)⟩

theorem ready_except (s : Scene H) (e f : Call H) :
    Ready (omitCall s e) f ↔ Lit s (s.calls.erase e) f := by
  simp only [Ready,omitCall,Lit,mem_erase]
  tauto

theorem Pending.shadow (a : Pending s e t) (h : Ready s f) (n : f ≠ e) :
    act (omitCall s e) f = omitCall (act s f) e := by
  have m := (ready_except _ _ _).mpr ⟨h,mem_erase.mpr ⟨n,h.1⟩⟩
  have k := a.restricted.change m
  have b : (act (omitCall s e) f).calls = (omitCall (act s f) e).calls := by
    rw [k.2.2]
    change (if child f ∈ s.here then s.calls.erase e else (s.calls.erase e).erase f) =
      (act s f).calls.erase e
    rw [(a.before h n).1]
    split
    · rfl
    · exact erase_right_comm
  refine (scene_eq _ _).mpr ⟨?_,?_,?_,b,k.1⟩
  all_goals
    rw [act,if_pos m.2,act,if_pos h.2]
    simp only [omitCall]
    split <;> rfl

theorem Pending.unmarked (a : Pending s e t) (h : Ready s f) (n : f ≠ e) :
    forward s (s.calls.erase e) f = (act s f).calls.erase e := by
  have y := (a.before h n).1
  obtain ⟨k,_,_,p,_⟩ := a.2.2.2.2.1 f h.1 n
  have b : selective s (child f) ⊆ s.calls.erase e := by
    intro x z
    obtain ⟨u,v⟩ := pass_exact.mp z
    have z' : x ∈ (remove s (child f)).calls := still_here (empty_subset _) _ u
    exact mem_erase.mpr ⟨fun q => p (v.symm.trans (congrArg child q)),(mem_filter.mp z').1⟩
  rw [forward,dispatch,if_pos h.2,y]
  split
  · simp only [onLoss,(a.after h n).2,filter_empty,image_empty,ite_self,union_empty]
    have g : (s.calls.erase e).filter (fun x => ¬touches (child f) x) = s.calls.erase e := by
      apply filter_true_of_mem
      intro x u
      exact a.2.2.2.2.2.2.1 f (a.after h n).1.1 x (mem_union_left _ u)
    rw [g,union_eq_left.mpr b]
  · simp only [a.2.2.1,filter_singleton,k,if_false,image_empty,ite_self,union_empty]
    exact erase_right_comm

theorem Pending.stays (a : Pending s e t) (l : Script H) :
    Fires s (s.calls.erase e) l ↔ Local (omitCall s e) l := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    rw [Fires,Local,ready_except]
    apply and_congr_right
    intro b
    have n := (mem_erase.mp b.2).1
    rw [a.unmarked b.1 n,a.shadow b.1 n]
    exact ih (a.pass b.1 n)

theorem Pending.silent_end (a : Pending s e t) {l : Script H} (g : Fires s (s.calls.erase e) l) :
    sceneAfter (omitCall s e) l = omitCall (sceneAfter s l) e ∧
    marksAfter s (s.calls.erase e) l = (sceneAfter s l).calls.erase e ∧
    Pending (sceneAfter s l) e t := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl,a⟩
  | cons f l ih =>
    have n := (mem_erase.mp g.1.2).1
    have d := g.2
    rw [a.unmarked g.1.1 n] at d
    rw [sceneAfter,sceneAfter,marksAfter,a.unmarked g.1.1 n,a.shadow g.1.1 n]
    exact ih (a.pass g.1.1 n) d

theorem Pending.over (a : Pending s e t) (l : Script H) :
    Over s (s.calls.erase e) l ↔ Complete (omitCall s e) l := by
  rw [Over,Complete,← a.stays l]
  apply and_congr_right
  intro h
  obtain ⟨u,v,_⟩ := a.silent_end h
  rw [Quiet,u,v]
  have q (r : Scene H) : options r ∩ r.calls.erase e = options (omitCall r e) := by
    ext x
    rw [mem_inter,← ready_iff,← ready_iff,ready_except]
    rfl
  rw [q]

end Composite.Ties
