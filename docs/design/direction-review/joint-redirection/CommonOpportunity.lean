import WhatWasPresent

/-! A plan is allowed to branch on each observed hit or miss, but
the initial presence of z is not reported. The goal asks only for
the presence of a finite set of materials. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t goal : State G} {x y z : G}
  {n : ℕ} {L : Script G}

def common (s : State G) (z : G) (goal : State G) (n : ℕ) :=
  ∃ tree : Plan G, goal ⊆ finish s n tree ∧ goal ⊆ finish (insert z s) n tree

def avoids (s : State G) (z : G) (goal : State G) (n : ℕ) :=
  ∃ L : Script G, L.length ≤ n ∧ goal ⊆ run s L ∧ z ∉ seen s L

def sooner (s goal : State G) (n : ℕ) :=
  ∃ L : Script G, L.length < n ∧ goal ⊆ run s L

theorem outOfWay (out : z ∉ s) (on : enabled s x y) (h : x*y ≠ z) :
    step (insert z s) x y = insert z (step s x y) ∧ z ∉ step s x y := by
  have no := mt (notChanged (x := x) (y := y) s h.symm).mp out
  have l : x ≠ z := fun e => out (e ▸ on.1)
  have r : y ≠ z := fun e => out (e ▸ on.2.1)
  have eq := disjoint_flip s l r
  rw [Composite.flip,if_neg out,Composite.flip,if_neg no] at eq
  exact ⟨eq,no⟩

theorem unchanged (h : adding s L) (out : z ∉ run s L) :
    run (insert z s) L = insert z (run s L) := by
  induction L generalizing s with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,new,tail⟩ := h
    rw [run,inserted on new] at out
    have missing : z ∉ insert (x*y) s := fun h => out ((sizeOf tail).2 h)
    obtain ⟨ne,no⟩ := not_or.mp (mt mem_insert.mpr missing)
    rw [run,run,(outOfWay no on (Ne.symm ne)).1,inserted on new,ih tail out]

/-- Follow the smaller stock. A miss saves the call. On the
first production of z the larger stock returns to exactly the
smaller stock *before* this call, also giving a shortcut. -/
theorem forcedChoice (out : z ∉ s) (h : common s z goal n) :
    avoids s z goal n ∨ sooner s goal n := by
  obtain ⟨tree,a,b⟩ := h
  induction n generalizing s tree with
  | zero => exact .inl ⟨[],le_rfl,a,out⟩
  | succ n ih =>
    cases tree with
    | stop => exact .inl ⟨[],Nat.zero_le _,a,out⟩
    | ask x y yes no =>
      rw [finish,path,run] at a b
      by_cases on : enabled s x y
      · rw [if_pos on] at a
        rw [if_pos (enabledMore (subset_insert ..) on)] at b
        by_cases mark : x*y = z
        · have back : step (insert z s) x y = s := by
            rw [step,if_pos (enabledMore (subset_insert ..) on),mark,Composite.flip,
              if_pos (mem_insert_self ..),erase_insert out]
          rw [back] at b
          exact .inr ⟨_,Nat.lt_succ_of_le (size ..),b⟩
        obtain ⟨eq,absent⟩ := outOfWay out on mark
        rw [eq] at b
        rcases ih absent yes a b with ⟨M,len,gone,omitZ⟩|⟨M,len,gone⟩
        · exact .inl ⟨(x,y)::M,Nat.succ_le_succ len,gone,
            fun hz => (mem_union.mp hz).elim out omitZ⟩
        exact .inr ⟨(x,y)::M,Nat.succ_lt_succ len,gone⟩
      rw [if_neg on,step,if_neg on] at a
      exact .inr ⟨_,Nat.lt_succ_of_le (size ..),a⟩

/-- If z could arise, at least one present item can test z.
Otherwise all products would still commute with z. -/
theorem canTest (out : z ∉ s) (present : z ∈ seen s L) :
    ∃ x, x ∈ s ∧ x*z ≠ z*x := by
  by_contra! commute
  induction L generalizing s with
  | nil => exact out present
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    have later := (mem_union.mp present).resolve_left out
    by_cases on : enabled s x y
    · have cx := commute x on.1
      have cy := commute y on.2.1
      have diff : x*y ≠ z := by
        rintro rfl
        exact (new_partners on.2.2).1 cx
      have next : z ∉ step s x y := (outOfWay out on diff).2
      apply ih next later
      intro v hv
      by_cases e : v = x*y
      · rw [e,mul_assoc,cy,← mul_assoc,cx,mul_assoc]
      exact commute _ ((notChanged _ e).mp hv)
    rw [step,if_neg on] at later
    exact ih out later commute

end JointDecision.Attempts.Futures
