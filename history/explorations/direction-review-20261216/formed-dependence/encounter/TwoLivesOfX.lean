import BeforeItWasOurs

/-! Generation on either side of one real loss. The contact lists
are permutations. Nothing is removed from the history by hand. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

def hidden (s : Scene H) (f : Call H) : Scene H := {s with parents := s.parents.erase f}

theorem Planted.no_new_record {s t : Scene H} {f : Call H} {l : Script H}
    (a : Planted s l t) (n : f ∉ l) :
    Planted (hidden s f) l (hidden t f) := by
  induction l generalizing s with
  | nil => rw [show s = t from a.2]; exact ⟨trivial,rfl⟩
  | cons e l ih =>
    have b : f ≠ e := fun t => n (List.mem_cons.mpr (.inl t))
    have d : f ∉ l := fun t => n (List.mem_cons.mpr (.inr t))
    obtain ⟨⟨k,m,u⟩,z⟩ := a
    have q := ih ⟨u,z⟩ d
    have w : act (hidden s f) e = hidden (act s e) f := by
      have y : (hidden s f).here = s.here := rfl
      rw [act,y,if_pos k,if_neg m,act,if_pos k,if_neg m]
      simp only [hidden,born,erase_insert_of_ne (Ne.symm b)]
    exact ⟨⟨k,m,by rw [w];exact q.1⟩,by rw [sceneAfter,w];exact q.2⟩

namespace Trial
variable (w : Trial H)
def whenBorn (y : H) (recent : Bool) : Script H :=
  if recent then [w.source,w.source,w.source,(w.x,y)]
  else [w.source,(w.x,y),w.source,w.source]

def liveOrigin (y : H) :=
  bare (insert (w.x*y) (insert w.x w.initial)) {(w.x,y),w.source}

def keepIf (y : H) (recent : Bool) (s : Scene H) :=
  if recent then s else hidden s (w.x,y)

omit [Group H] [DecidableEq H] in
theorem same_contacts (y : H) :
    (w.whenBorn y false).Perm (w.whenBorn y true) := by
  apply List.Perm.cons
  exact List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))

variable {w} (h : Valid w) {y : H} (k : y ∈ w.qs) (i : Bool)
include h k

theorem Valid.old_meeting :
    Planted (w.awake w.initial) [(w.x,y)] (w.liveOrigin y) := by
  have a : enabled (insert w.x w.initial) w.x y :=
    ⟨mem_insert_self ..,by simp [initial,k],h.vary y k⟩
  have t : w.x*y ∉ insert w.x w.initial :=
    fun m => h.newParent y k (mem_insert_of_mem (mem_insert_of_mem m))
  exact add_one (p := {w.source}) (e := (w.x,y)) a rfl t

theorem Valid.across_loss (recent : Bool) :
    External i (Ties.start w.initial) (w.whenBorn y recent)
      (w.keepIf y recent (w.liveOrigin y)) := by
  have g := h.source_born.external rfl rfl i
  have p := h.old_meeting k |>.external rfl rfl i
  cases recent
  · have a : w.initial ⊆ insert (w.x*y) w.initial := subset_insert _ _
    have z : w.x ∉ insert (w.x*y) w.initial := by simp [Ne.symm (h.off k).2.2.1,h.freshX]
    have u := h.first_loss k i a z {(w.x,y)} (Subset.refl _)
    have v : bare (insert w.x (insert (w.x*y) w.initial)) {w.source,(w.x,y)} =
        w.liveOrigin y := by rw [liveOrigin,insert_comm,Finset.pair_comm w.source]
    rw [v] at u
    have n : (w.x,y) ≠ w.source := fun e => h.separate.1 (congrArg Prod.fst e)
    have m : w.keepIf y false (w.liveOrigin y) = w.awake (insert (w.x*y) w.initial) := by
      simp [keepIf,hidden,liveOrigin,awake,bare,n,insert_comm w.x]
    rw [m]
    exact ((g.append p).append u).append (h.again i a z)
  · have a : w.initial ⊆ w.initial := Subset.refl _
    have u := h.first_loss k i a h.freshX ∅ (empty_subset _)
    exact ((g.append u).append (h.again i a h.freshX)).append p

theorem Valid.first_with_y :
    Planted (w.liveOrigin y) [w.first] (w.seedlings {y}) := by
  have a : enabled (w.liveOrigin y).here w.first.1 w.first.2 :=
    orient w.d (by simp [liveOrigin,bare]) (by simp [liveOrigin,bare,initial]) h.curve
  have u : w.z ∉ (w.liveOrigin y).here :=
    fun b => (mem_insert.mp b).elim (Ne.symm (h.off k).2.2.2.1) h.freshZ
  have v := add_one (p := (w.liveOrigin y).parents) (e := w.first) a h.enter u
  have j : w.seedlings {y} =
      bare (insert w.z (w.liveOrigin y).here) (insert w.first (w.liveOrigin y).parents) := by
    simp [seedlings,now,children,made,shoots,pool,liveOrigin,bare,source,insert_comm w.z,
      insert_comm w.x (w.x*y),Finset.pair_comm (w.a,w.b)]
  rw [j]; exact v

end Trial
end Composite.Ties.Return
