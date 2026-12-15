import WhatTheHandoffMustTell

/-! Two attempts force the interruption onto the history which
already had z. One more allows the loss of a shared item to change sides.
This construction need not be necessary by the later deadline. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t : State G} {x y z : G}
    {p q : Plan G}

theorem cannotBeOne (out : z ∉ s) (l : z ∈ finish s 1 p)
    (r : z ∈ finish (insert z s) 1 p) : False := by
  have t := rightTime out (n := 1) ⟨p,singleton_subset_iff.mpr l,singleton_subset_iff.mpr r⟩
  have impossible := byWhatTime out t
  omega

theorem exchanges (out : z ∉ s) (on : enabled s x y) (prod : x*y = z) :
    step s x y = insert z s ∧ step (insert z s) x y = s := by
  have eq : step s x y = insert z s := by
    rw [inserted on (fun m => out (prod ▸ m)),prod]
  exact ⟨eq,by rw [← eq,Composite.undo]⟩

theorem firstIsAProbe (out : z ∉ s) (l : z ∈ finish s 2 (.ask x y p q))
    (r : z ∈ finish (insert z s) 2 (.ask x y p q)) :
    ¬enabled s x y ∧ enabled (insert z s) x y := by
  rw [finish,path,run] at l r
  by_cases hit : enabled s x y
  · rw [if_pos hit] at l
    rw [if_pos (enabledMore (subset_insert ..) hit)] at r
    by_cases eq : x*y = z
    · have h := exchanges out hit eq
      rw [h.1] at l;rw [h.2] at r
      exact (cannotBeOne out (p := p) r l).elim
    obtain ⟨e,fresh⟩ := outOfWay out hit eq
    rw [e] at r
    exact (cannotBeOne fresh (p := p) l r).elim
  refine ⟨hit,?_⟩
  by_contra off
  rw [if_neg hit,show step s x y = s from if_neg hit] at l
  rw [if_neg off,show step (insert z s) x y = insert z s from if_neg off] at r
  exact cannotBeOne out (p := q) l r

theorem nothingLostHere (out : z ∉ s) (l : z ∈ finish s 2 p)
    (r : z ∈ finish (insert z s) 2 p) : keptDuring s s (path s 2 p) := by
  cases p with
  | stop => exact Subset.rfl
  | ask x y p q =>
    have off := (firstIsAProbe out l r).1
    have unchanged : step s x y = s := if_neg off
    rw [finish,path,if_neg off,run,unchanged] at l
    rw [path,if_neg off,keptDuring,unchanged]
    refine ⟨Subset.rfl,?_⟩
    cases q with
    | stop => exact Subset.rfl
    | ask a b u v =>
      have eq : a*b = z := Classical.byContradiction fun no =>
        out ((notChanged (x := a) (y := b) s (Ne.symm no)).mp l)
      exact ⟨Subset.rfl,fun i m =>
        (notChanged _ (show i ≠ a*b from fun h => out ((h.trans eq) ▸ m))).mpr m⟩

theorem alreadyHadIt (out : z ∉ s) (cost : ¬possibleWhile s s z 2)
    (l : z ∈ finish s 2 p) (r : z ∈ finish (insert z s) 2 p) :
    ∃ x ∈ actsWith s z, disappears (insert z s) 2 p x := by
  obtain ⟨a,m,g|g⟩ := oneActuallyStops out cost l r
  · exact (outsideProtection (nothingLostHere out l r) g (mem_filter.mp m).1).elim
  exact ⟨a,m,g⟩

theorem throughDeadline {P : State G} {m : ℕ}
    (holds : ∀ k ≤ m, P ⊆ finish s k p) : keptDuring P s (path s m p) := by
  induction m generalizing s p with
  | zero => exact holds 0 le_rfl
  | succ m ih =>
    cases p with
    | stop => exact holds 0 (Nat.zero_le _)
    | ask a b l r =>
      rw [path,keptDuring]
      refine ⟨holds 0 (Nat.zero_le _),ih ?_⟩
      intro k t
      have step' := holds (k+1) (Nat.succ_le_succ t)
      rw [finish,path,run] at step'
      exact step'

theorem yieldsOnly.keeps {P : State G} {m : ℕ} (sub : P ⊆ s) (omitX : x ∉ P)
    (yes : yieldsOnly s z x p) :
    keptDuring P s (path s m p) ∧ keptDuring P (insert z s) (path (insert z s) m p) := by
  have inc := sub.trans (subset_insert z s)
  constructor <;> apply throughDeadline <;> intro k _
  · match k with
    | 0 => exact sub
    | 1 => rw [yes.1]; exact sub
    | k+2 => rw [(yes.2.2 _ (by omega : 2 ≤ k+2)).1];exact inc
  match k with
  | 0 => exact inc
  | 1 =>
    rw [yes.2.1]
    exact fun i m => mem_erase.mpr ⟨fun e => omitX (e ▸ m),inc m⟩
  | k+2 => rw [(yes.2.2 _ (by omega : 2 ≤ k+2)).2];exact inc

/-- The original items of the larger state are kept. The target z
itself is not protected and does disappear on that history. -/
theorem oppositeSide (out : z ∉ s) (ok : common s z {z} 2)
    (cost : ¬possibleWhile s s z 2) (m : x ∈ actsWith s z) :
    ∃ q : Plan G, finish s 3 q = insert z s ∧ finish (insert z s) 3 q = insert z s ∧
      disappears s 3 q x ∧ keptDuring (s.erase x) s (path s 3 q) ∧
      keptDuring s (insert z s) (path (insert z s) 3 q) ∧ disappears (insert z s) 3 q z := by
  obtain ⟨p,h,_⟩ := criticalChoice out ok cost m
  obtain ⟨left,right⟩ := h.2.2 2 le_rfl
  obtain ⟨a,ha,b,hb,act,prod⟩ := immediateOnly (Subset.refl s) out ok cost
  have pair := exchanges out (show enabled s a b from ⟨ha,hb,act⟩) prod
  refine ⟨.ask a b p p,?_,?_,⟨1,by decide,?_,?_⟩,?_,?_⟩
  · rw [finish,path,ite_self,run,pair.1];exact right
  · rw [finish,path,ite_self,run,pair.2];exact left
  · rw [finish,path,ite_self,run,pair.1,path,run]
    exact mem_insert_of_mem (mem_filter.mp m).1
  · rw [finish,path,ite_self,run,pair.1]
    change x ∉ finish (insert z s) 1 p
    simp [h.2.1]
  · rw [path,ite_self,keptDuring,pair.1]
    exact ⟨erase_subset _ _,(h.keeps (m := 2) (erase_subset _ _) (by simp)).2⟩
  refine ⟨?_,0,by decide,mem_insert_self ..,?_⟩
  · rw [path,ite_self,keptDuring,pair.2]
    exact ⟨subset_insert ..,nothingLostHere out
      (by rw [left];exact mem_insert_self ..) (by rw [right];exact mem_insert_self ..)⟩
  rw [finish,path,ite_self,run,pair.2,path,run];exact out

end JointDecision.Attempts.Futures
