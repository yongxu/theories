import BeforeTheFirstDifference

/-! A safe distinguishing contact can be tried and undone.
An old use may briefly cease in one history without either
the test or a subsequent repair being an end in itself. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P : State G}
    {x y z : G} {p q : Plan G} {n : ℕ} {L : Script G}

theorem tryFirst (safe : P ⊆ s)
    (rest : fulfills P (step s x y) z n (if enabled s x y then p else q)) :
    fulfills P s z (n+1) (.ask x y p q) := by
  unfold fulfills finish
  rw [path,run,keptDuring]
  exact ⟨rest.1,safe,rest.2⟩

theorem usefulPair (out : z ∉ s) (ok : ¬blockedBy P s z) :
    ∃ x y, ¬enabled s x y ∧ enabled (insert z s) x y ∧ x*y ∉ P := by
  unfold blockedBy at ok
  push Not at ok
  obtain ⟨a,h,act,notBoth⟩ := ok
  by_cases left : a*z ∈ P
  · exact ⟨z,a,fun e => out e.1,⟨mem_insert_self ..,mem_insert_of_mem h,act.symm⟩,
      notBoth left⟩
  exact ⟨a,z,fun e => out e.2.1,⟨mem_insert_of_mem h,mem_insert_self ..,act⟩,left⟩

/-- On a hit undo the probe, on a miss make z immediately.
The same two-call tree works at every larger deadline. -/
theorem askFirst (sub : P ⊆ s) (out : z ∉ s)
    (safe : ¬blockedBy P s z) (make : canMake s z) (time : 2 ≤ n) : restores P s z n := by
  obtain ⟨x,y,off,on,other⟩ := usefulPair out safe
  obtain ⟨a,ha,b,hb,act,prod⟩ := make
  have last : step s a b = insert z s := by
    rw [inserted (show enabled s a b from ⟨ha,hb,act⟩) (fun m => out (prod ▸ m)),prod]
  have miss : step s x y = s := if_neg off
  have old := sub.trans (subset_insert z s)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' time
  let probe := Plan.ask x y (fixed [(x,y)]) (fixed [(a,b)])
  have left : path s (n+2) probe = [(x,y),(a,b)] := by
    unfold probe;rw [path,if_neg off,fixedPath _ _ _ (by simp)]
  have right : path (insert z s) (n+2) probe = [(x,y),(x,y)] := by
    unfold probe;rw [path,if_pos on,fixedPath _ _ _ (by simp)]
  have l : finish s (n+2) probe = insert z s := by
    rw [finish,left,run,miss,run,run,last]
  have r : finish (insert z s) (n+2) probe = insert z s := by
    rw [finish,right,run,run,run,Composite.undo]
  refine ⟨probe,⟨by rw [l];exact mem_insert_self ..,?_⟩,⟨by rw [r];exact mem_insert_self ..,?_⟩,
    by rw [l];exact subset_insert ..,by rw [r];exact subset_insert ..⟩
  · rw [left,keptDuring,miss,keptDuring,last];exact ⟨sub,sub,old⟩
  rw [right,keptDuring,keptDuring,Composite.undo]
  exact ⟨old,fun v hv => (notChanged _ (show v ≠ x*y from fun e => other (e ▸ hv))).mpr
    (old hv),old⟩

theorem makeFirst (sub : P ⊆ s) (out : z ∉ s) (on : enabled s x y)
    (fresh : x*y ∉ s) (ne : x*y ≠ z) (h : restores P (insert (x*y) s) z n) :
    restores P s z (n+1) := by
  obtain ⟨p,a,b,c,d⟩ := h
  have l := inserted on fresh
  have r := (outOfWay out on ne).1.trans (congrArg (insert z) l)
  have also := enabledMore (subset_insert z s) on
  refine ⟨.ask x y p .stop,?_,?_,?_,?_⟩
  · apply tryFirst sub
    rw [if_pos on,l];exact a
  · apply tryFirst (sub.trans (subset_insert ..))
    rw [if_pos also,r];exact b
  · rw [finish,path,if_pos on,run,l]
    exact (subset_insert ..).trans c
  rw [finish,path,if_pos also,run,r]
  exact (subset_insert ..).trans d

theorem makeBefore (sub : P ⊆ s) (h : adding s L)
    (out : z ∉ run s L) (budget : L.length ≤ n)
    (later : restores P (run s L) z (n - L.length)) : restores P s z n := by
  induction L generalizing s n with
  | nil => exact later
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,fresh,more⟩ := h
    rw [run,inserted on fresh] at out later
    have no : z ∉ insert (x*y) s := fun h => out ((sizeOf more).2 h)
    have ne : x*y ≠ z := fun e => no (mem_insert.mpr (.inl e.symm))
    rw [List.length_cons] at budget
    cases n with
    | zero => omega
    | succ n =>
      rw [List.length_cons,Nat.add_sub_add_right] at later
      exact makeFirst sub (fun h => no (mem_insert_of_mem h)) on fresh ne
        (ih (sub.trans (subset_insert ..)) more out (by omega) later)

end JointDecision.Attempts.Futures
