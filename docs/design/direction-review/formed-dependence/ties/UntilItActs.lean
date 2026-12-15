import BothCanReturn
import TheCallThatWaits

/-! A bundle of surviving links waits on the same call. No
competitor shares any of these anchors. Hence retaining the links
in the presence of competition has no further effect until this
call is used, nor once it has been used. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e f : Call H}
  {t : Later H} {l : Script H}

theorem Pending.just_one (a : Pending s e t) (b : Marks H) (sub : b ⊆ s.calls) (g : f ∈ s.calls) :
    sharing s b f = act s f := by
  unfold sharing
  split
  next q =>
    rw [act,if_pos q.2.1,if_neg q.2.2]
    have m : ∀ u ∈ s.later, touches u.1 f → ¬ restAt b f u.1 := by
      intro u h k
      by_cases n : f = e
      · subst f
        rintro ⟨v,r,j⟩
        exact (a.2.2.2.2.1 v (sub (mem_erase.mp r).2) (mem_erase.mp r).1).1 u h j
      exact ((a.2.2.2.2.1 f g n).1 u h k).elim
    apply (scene_eq _ _).mpr
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    ext u
    simp only [born,mem_filter]
    exact and_congr_right (fun h => ⟨fun r v => r.elim (fun k => k v) (m u h v),Or.inl⟩)
  · rfl

def Stable (s : Scene H) := Settling s ∨ ∃ e t, Pending s e t

theorem Stable.this_step (a : Stable s) (h : Ready s f) :
    sharing s s.calls f = act s f ∧ Stable (act s f) := by
  rcases a with b|⟨e,t,b⟩
  · exact ⟨unchanged_without_waiting b.1 _ _,.inl (b.remains h)⟩
  refine ⟨b.just_one _ (Subset.refl _) h.1,?_⟩
  by_cases k : f = e
  · subst f
    rw [b.early]; exact .inl b.2.2.2.2.2
  · exact .inr ⟨e,t,b.pass h k⟩

theorem Stable.coincide (a : Stable s) (l : Script H) :
    (SharedRun s s.calls l ↔ Local s l) ∧
    (Local s l → shareAfter s s.calls l = (sceneAfter s l,(sceneAfter s l).calls)) := by
  induction l generalizing s with
  | nil => exact ⟨Iff.rfl,fun _ => rfl⟩
  | cons f l ih =>
    rw [SharedRun,Local,shareAfter,sceneAfter]
    by_cases h : Ready s f
    · obtain ⟨u,b⟩ := a.this_step h
      rw [u,kin_all h,and_iff_right h,and_iff_right (show Lit s s.calls f from ⟨h,h.1⟩)]
      exact ih b
    · simp [Lit,h]

/-- Count the intervening contacts before e. A later use of e
has not been inserted into the definition of a legal prefix. -/
theorem Pending.delay (a : Pending s e t) (l : Script H) :
    Local (omitCall s e) l ↔ Local s l ∧ e ∉ l := by
  induction l generalizing s with
  | nil => simp [Local]
  | cons f l ih =>
    rw [Local,Local,ready_except,List.mem_cons,not_or]
    constructor
    · rintro ⟨⟨b,k⟩,c⟩
      have n := (mem_erase.mp k).1
      rw [a.shadow b n] at c
      obtain ⟨v,r⟩ := (ih (a.pass b n)).mp c
      exact ⟨⟨b,v⟩,Ne.symm n,r⟩
    · rintro ⟨⟨b,c⟩,n,r⟩
      rw [a.shadow b (Ne.symm n)]
      exact ⟨⟨b,mem_erase.mpr ⟨Ne.symm n,b.1⟩⟩,(ih (a.pass b (Ne.symm n))).mpr ⟨c,r⟩⟩

theorem Pending.max_delay (a : Pending s e t) {n : Nat}
    (w : n + (harvest (omitCall s e)).card = weight (omitCall s e)) :
    (∀ l, Local s l → e ∉ l → l.length ≤ n ∧ Ready (sceneAfter s l) e) ∧
    ∃ l, Local s l ∧ e ∉ l ∧ l.length = n := by
  have stop := a.restricted.finishes w
  constructor
  · intro l h b
    have k := (a.delay l).mpr ⟨h,b⟩
    exact ⟨(stop.bound k).1,(a.silent_end ((a.stays l).mpr k)).2.2.1⟩
  · obtain ⟨l,c⟩ := a.restricted.stop
    obtain ⟨q,v⟩ := (a.delay l).mp c.1
    exact ⟨l,q,v,(stop.maximal c).1⟩

end Composite.Ties
