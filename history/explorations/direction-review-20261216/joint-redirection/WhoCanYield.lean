import OnlyTheActualPartners

/-! A forced interruption does not single out its bearer.
One can exchange the choice while keeping both final states
exactly the same. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s P : State G}
    {z x : G} {n : ℕ} {p : Plan G}

/-- Only in the history with z: x is absent for one interval.
The two branches finish in identical material after two calls. -/
def yieldsOnly (s : State G) (z x : G) (p : Plan G) :=
  finish s 1 p = s ∧ finish (insert z s) 1 p = (insert z s).erase x ∧
  ∀ n, 2 ≤ n → finish s n p = insert z s ∧ finish (insert z s) n p = insert z s

theorem chosenLoss (out : z ∉ s) (made : canMake s z) (closed : blockedBy s s z)
    (active : x ∈ actsWith s z) : ∃ p, yieldsOnly s z x p := by
  rw [← atRisk (Subset.refl s) closed] at active
  obtain ⟨y,m,rfl⟩ := mem_image.mp active
  obtain ⟨here,diff⟩ := mem_filter.mp m
  obtain ⟨a,ha,b,hb,on,ab⟩ := made
  have yes : enabled (insert z s) y z := ⟨mem_insert_of_mem here,mem_insert_self ..,diff⟩
  have no : ¬enabled s y z := fun e => out e.2.1
  have miss : step s y z = s := if_neg no
  have old : y*z ∈ insert z s := mem_insert_of_mem (closed y here diff).1
  have prod := inserted (show enabled s a b from ⟨ha,hb,on⟩) (fun m => out (ab ▸ m))
  rw [ab] at prod
  refine ⟨.ask y z (fixed [(y,z)]) (fixed [(a,b)]),miss,?_,?_⟩
  · change step (insert z s) y z = _
    rw [step,if_pos yes,Composite.flip,if_pos old]
  intro n k
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' k
  constructor
  · rw [finish,path,if_neg no,fixedPath _ _ _ (by simp),run,miss,run,run,prod]
  rw [finish,path,if_pos yes,fixedPath _ _ _ (by simp),run,run,run,Composite.undo]

theorem criticalChoice (out : z ∉ s) (ok : common s z {z} n)
    (conflict : ¬possibleWhile s s z n) (active : x ∈ actsWith s z) :
    ∃ p, yieldsOnly s z x p ∧ finish s n p = finish (insert z s) n p := by
  have made := immediateOnly (Subset.refl s) out ok conflict
  obtain ⟨closed,_⟩ := (lossExactly (Subset.refl s) out ok).mp conflict
  obtain ⟨p,hit⟩ := chosenLoss out made closed active
  obtain ⟨l,r⟩ := hit.2.2 _ (byWhatTime out (rightTime out ok))
  exact ⟨p,hit,l.trans r.symm⟩

/-- Any exact reunion requires a choice between two actual
lists. Reversible open-loop evolution cannot do this. -/
theorem differentCalls (out : z ∉ s) (same : finish s n p = finish (insert z s) n p) :
    path s n p ≠ path (insert z s) n p := by
  intro eq
  rw [finish,finish,eq] at same
  have back := congrArg (fun u => run u (path (insert z s) n p).reverse) same
  simp only [rewind] at back
  exact out (back.symm ▸ mem_insert_self z s)

end JointDecision.Attempts.Futures
