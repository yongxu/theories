import SameSquare

/-! Bridge from computed products to real autonomous execution. The
record of births and withdrawals has to establish these hypotheses.
The two requests are genuine participants in the original dynamics. -/
namespace Composite.Invitation.Rejoin
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : World H} {x k q z u w : H} {d : Bool}

/-- The first requester can act. No one else has a request except k,
whose partner u is absent. The intermediate w is not already x. -/
structure Stage (s : World H) (z k u w x : H) : Prop where
  separated : Free s
  two : s.pending = {z,k}
  willing : s.partner z ∈ s.here
  result : s.out z = w
  caller : s.partner k = u
  again : s.out k = x
  away : u ∉ s.here
  absent : x ∉ s.here
  distinct : x ≠ w

theorem causal_link (a : Stage s z k u w x) : Due s x ↔ w = u := by
  obtain ⟨_,p,m,r,c,b,y,n,t⟩ := a
  constructor
  · intro h
    by_contra ne
    have cover : Covers s (fun i => i ∈ s.here ∨ i = w) := by
      refine ⟨fun _ o => .inl o,?_⟩
      intro i g
      rw [p,mem_insert,mem_singleton] at g
      rcases g with rfl|rfl
      · exact fun _ => .inr r
      · rw [c]
        exact fun j => (j.elim y (Ne.symm ne)).elim
    exact (h _ cover).elim n t
  · intro e
    have z₀ : z ∈ s.pending := by rw [p]; simp
    have k₀ : k ∈ s.pending := by rw [p]; simp
    have d := propagate z₀ (already m)
    rw [r,e,← c] at d
    rw [← b]
    exact propagate k₀ d

theorem runs_to_rest (a : Stage s z k u w x) {l : List H}
    (f : Follows s l) (stop : Stopped (follow s l)) :
    x ∈ (follow s l).here ↔ w = u :=
  ((endpoint a.separated f stop).1 _).trans (causal_link a)

theorem actual (h : x*x = 1)
    (a : Stage s (signal x k d) k (need x k) (deliver x k q d) x) {l : List H}
    (f : Follows s l) (stop : Stopped (follow s l)) :
    x ∈ (follow s l).here ↔ q = k :=
  (runs_to_rest a f stop).trans (right_recipient h k q d)

theorem test_exact (h : x*x = 1)
    (a : Stage s (signal x k d) k (need x k) (deliver x k q d) x)
    (unique : square q = square k → q = k) {l : List H}
    (f : Follows s l) (stop : Stopped (follow s l)) :
    let p := propose x k q d
    x*p.1*p.2*q = 1 ↔ x ∈ (follow s l).here :=
  (word h k q d).trans ((show square q = square k ↔ q = k from
    ⟨unique,congrArg square⟩).trans (actual h a f stop).symm)

/-- Even perfect reconstruction of the sender's incident operands up to
departure cannot choose one winner in both scenes. -/
def sender (a b x k : H) (parents : List H) (d : Bool) : Script H :=
  [(a,b),put d x (withdrawn x k)] ++ parents.map (fun i => (x,i)) ++ [put d x (signal x k d)]

omit [DecidableEq H] in
theorem tied {v : H} (a b x : H) (parents : List H) (d : Bool) (e : square k = square v) :
    sender a b x k parents d = sender a b x v parents d := by
  simp only [sender,withdrawn,(same_signal x k v d).mpr e,e]

/-- A choice may be any function of the complete private script. Even
one using absolute operation names has this obstruction. -/
theorem one_must_fail {v : H} (a b : H) (ks : List H) (choose : Script H → H)
    (h : x*x = 1) (ne : k ≠ v) (e : square k = square v)
    {s t : World H} {l r : List H}
    (u₁ : Stage s (signal x k d) k (need x k)
      (deliver x k (choose (sender a b x k ks d)) d) x)
    (u₂ : Stage t (signal x v d) v (need x v)
      (deliver x v (choose (sender a b x v ks d)) d) x)
    (f : Follows s l) (g : Follows t r)
    (m : Stopped (follow s l)) (n : Stopped (follow t r)) :
    ¬(x ∈ (follow s l).here ∧ x ∈ (follow t r).here) := by
  rw [actual h u₁ f m,actual h u₂ g n,tied a b x ks d e]
  exact fun p => ne (p.1.symm.trans p.2)

end Composite.Invitation.Rejoin
