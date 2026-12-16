import SeedOpportunity

/-!
A material obligation of repeated inquiry. At depth n of an (n+1)-round
tree there is an actual prefix with at least n actions and two different
possible later answers. No cap, finiteness, or decidable equality is used.
-/
namespace Seed

variable {A O B : Type} {f : List A → O} {s x y : List A} {n : Nat}

def Varies (f : List A → O) (s : List A) :=
  ∃ u v, 1 ≤ u.length ∧ 1 ≤ v.length ∧ f (s ++ u) ≠ f (s ++ v)

theorem Varies.move (h : Varies f y) (e : Same f x y) : Varies f x := by
  obtain ⟨u,v,bu,bv,ne⟩ := h
  exact ⟨u,v,bu,bv,fun eq => ne ((e u).symm.trans (eq.trans (e v)))⟩

theorem Trial.nonempty {u : List A} (q : Trial f s x y u) : 1 ≤ u.length := by
  cases u with
  | nil =>
    have ne := q.apart
    rw [appNil,appNil] at ne
    exact False.elim (ne q.hidden)
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem Trial.varies {u : List A} (q : Trial f s x y u) : Varies f s := by
  obtain ⟨p,left⟩ := q.left
  obtain ⟨r,right⟩ := q.right
  have bound (w : List A) : 1 ≤ (w ++ u).length := by
    rw [len]
    exact Nat.le_trans q.nonempty (Nat.le_add_left _ _)
  refine ⟨p ++ u,r ++ u,bound p,bound r,?_⟩
  rw [← assoc,← assoc]
  exact fun eq => q.apart ((left u).symm.trans (eq.trans (right u)))

theorem Can.long (h : Can f s (n+1)) :
    ∃ p, n ≤ p.length ∧ Varies f (s ++ p) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨_,_,_,q,_⟩ := h
    refine ⟨[],Nat.zero_le _,?_⟩
    rw [appNil]
    exact q.varies
  | succ n ih =>
    obtain ⟨x,y,u,q,left,_⟩ := h
    obtain ⟨p,e⟩ := q.left
    obtain ⟨v,b,diff⟩ := ih left
    have pos := q.nonempty
    refine ⟨(p ++ u) ++ v,?_,?_⟩
    · rw [len,len,Nat.add_comm n 1]
      exact Nat.add_le_add (Nat.le_trans pos (Nat.le_add_left _ _)) b
    · rw [← assoc,← assoc]
      exact diff.move ((e.after u).after v)

/-- Even a weak translation that only pays for the number of moves, with
no matching requirement for labels or results, fails at this finite cutoff. -/
theorem exceeds (h : Can f [] (n+2)) {real : List B → Prop}
    (limit : ∀ p, real p → p.length ≤ n) :
    ∃ p, Varies f p ∧ ∀ w, real w → w.length < p.length := by
  obtain ⟨p,b,m⟩ := h.long
  exact ⟨p,m,fun w e => Nat.lt_of_le_of_lt (limit w e) b⟩

/-- Even the *entire* state as an output cannot keep an exhausted machine
informative if all infeasible continuations report failure. -/
theorem closedAfter (run : List A → Option O) (view : Option O → B)
    (limit : ∀ p z, run p = some z → p.length ≤ n) : ¬ Can (fun w => view (run w)) [] (n+1) := by
  intro tree
  obtain ⟨p,b,u,v,bu,bv,ne⟩ := tree.long
  have empty (w : List A) (large : 1 ≤ w.length) : run (p ++ w) = none := by
    cases e : run (p ++ w) with
    | none => rfl
    | some z =>
      have small := limit _ _ e
      rw [len] at small
      exact False.elim (Nat.not_succ_le_self n (Nat.le_trans (Nat.add_le_add b large) small))
  exact ne (congrArg view ((empty u bu).trans (empty v bv).symm))

end Seed
