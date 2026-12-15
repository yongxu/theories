import JustBeforeTheLastBirth

/-! A shortest real preparation which needed at least one creation
opens a question that can now be asked without sacrificing even
the newly formed opportunities. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

theorem protectMore (sub : P ⊆ t) (ok : possibleWhile t t z n) :
    possibleWhile P t z n := by
  obtain ⟨p,l,r⟩ := ok
  exact ⟨p,⟨l.1,throughDeadline fun _ time => sub.trans (keptAt l.2 time)⟩,
    r.1,throughDeadline fun _ time => sub.trans (keptAt r.2 time)⟩

theorem theLastAddition (sub : P ⊆ s) (first : firstEnough P s z n)
    (help : 2 < n) (ready : readyAt P s z n K) :
    ¬blockedBy (run s K) (run s K) z := by
  induction K using List.reverseRecOn with
  | nil =>
    have h := ready.2.1
    rw [List.length_nil] at h
    omega
  | append_singleton L c _ =>
    obtain ⟨x,y⟩ := c
    obtain ⟨grow,time,no,can,ask⟩ := ready
    obtain ⟨prior,on,new,_⟩ := grow.parts
    have old := sub.trans (sizeOf prior).2
    simp only [Composite.append,run,inserted on new] at no can ask ⊢
    intro closed
    have before : ¬blockedBy P (run s L) z :=
      fun h => ask (outsideThen old h new closed)
    have bound := first _ (afterGrowth sub prior le_rfl
      (fun h => no (mem_insert_of_mem h)) (canStillMake closed can) before).weak
    simp only [List.length_append,List.length_cons,List.length_nil] at time
    omega

theorem alongTheWay (sub : P ⊆ s) (first : firstEnough P s z n)
    (help : 2 < n) (ready : readyAt P s z n (L ++ K)) :
    let t := run s L
    z ∉ t ∧ ∀ m, (possibleWhile P t z m ↔ n ≤ L.length+m) ∧
      (possibleWhile t t z m ↔ n ≤ L.length+m) := by
  have fresh := theLastAddition sub first help ready
  obtain ⟨grow,time,out,can,_⟩ := ready
  obtain ⟨before,next⟩ := grow.parts
  have old := sub.trans (sizeOf before).2
  rw [Composite.append] at out can fresh
  rw [List.length_append] at time
  have missing : z ∉ run s L := fun h => out ((sizeOf next).2 h)
  refine ⟨missing,fun m => ?_⟩
  have lower (ok : possibleWhile P (run s L) z m) : n ≤ L.length+m := by
    apply first
    apply restores.weak
    refine makeBefore sub before missing (by omega : L.length ≤ L.length+m) ?_
    rw [Nat.add_sub_cancel_left]
    exact (mayRestore old missing).mpr ok
  have upper (k : n ≤ L.length+m) : possibleWhile (run s L) (run s L) z m := by
    have openNow : ¬blockedBy (run s L) (run (run s L) K) z := by
      intro h
      have inc := (sizeOf next).2
      exact fresh fun a ha diff => ⟨inc (h a ha diff).1,inc (h a ha diff).2⟩
    exact (afterGrowth (Subset.refl _) next (by omega : K.length+2 ≤ m) out can openNow).weak
  exact ⟨⟨lower,fun k => protectMore old (upper k)⟩,⟨fun h => lower (protectMore old h),upper⟩⟩

theorem readyForAnother (sub : P ⊆ s) (out : z ∉ s) (first : firstEnough P s z n)
    (help : 2 < n) (l : fulfills P s z n p) (r : fulfills P (insert z s) z n p) :
    let t := (finish s n p).erase z
    s ⊆ t ∧ t.card + 2 = s.card + n ∧ cleanArrival t t z 2 := by
  obtain ⟨A,B,_,_,_,_,_,_,ready,eq⟩ := actualPreparation sub out first l r
  rw [eq,erase_insert ready.2.2.1]
  have progress := alongTheWay (L := A++B) (K := []) sub first help (by simpa using ready)
  refine ⟨(sizeOf ready.1).2,?_,(clearIff (Subset.refl _) progress.1).mpr ?_⟩
  · rw [(sizeOf ready.1).1,add_assoc,ready.2.1]
  exact (progress.2 2).2.mpr (le_of_eq ready.2.1.symm)

end JointDecision.Attempts.Futures
