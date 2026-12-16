import OtherFutures

/- Can the *same* fixed valuation make this plan uniquely optimal
   regardless of the supplies on unchosen branches? A set of previously
   taken items and their dates is enough to construct one. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates

variable {X : Type} {d : Nat → Nat} {p q : Plan X} {ls : Sheet X}

def sumAt (v w : Option X → Nat) (a : Option X) := v a + w a

theorem distribute (d : Nat → Nat) (v w : Option X → Nat) (p : Plan X) :
    total d (sumAt v w) p = total d v p + total d w p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [total,total,total,ih,sumAt,Nat.mul_add]; omega

/-- Total at the constant value one, for a given horizon. -/
def dates (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d (n+1) + dates d n

variable [DecidableEq X]
def keep (p : Plan X) (b : Nat) : Option X → Nat
  | none => b
  | some x => if some x ∈ p then b else 0

theorem covers {b : Nat} (d : Nat → Nat) (inc : drawsFrom q p) :
    total d (keep p b) q = dates d q.length * b := by
  induction q with
  | nil => simp [dates,total]
  | cons a q ih =>
    have got : keep p b a = b := by
      cases a with
      | none => rfl
      | some x => exact if_pos (inc x (List.mem_cons_self ..))
    have more := ih (fun y hy => inc y (List.mem_cons_of_mem _ hy))
    rw [total,List.length_cons,dates,more,got,Nat.add_mul]

theorem missed {b : Nat} (early : earlierBetter d) (miss : ¬drawsFrom q p) :
    total d (keep p b) q + b ≤ dates d q.length * b := by
  induction q with
  | nil => exact False.elim (miss fun _ h => False.elim (by contradiction))
  | cons a q ih =>
    rw [total,List.length_cons,dates,Nat.add_mul]
    by_cases lost : ¬ drawsFrom q p
    · have h := ih lost
      have bound : keep p b a ≤ b := by
        cases a with
        | none => exact Nat.le_refl _
        | some x => rw [keep]; split <;> omega
      have := Nat.mul_le_mul_left (d (q.length+1)) bound
      omega
    · have all := Classical.byContradiction lost
      have head : keep p b a = 0 := by
        cases a with
        | none =>
          exact False.elim (miss fun y hy =>
            all y ((List.mem_cons.mp hy).resolve_left (by simp)))
        | some x =>
          rw [keep,if_neg]
          intro mem
          apply miss
          intro y hy
          rcases List.mem_cons.mp hy with he | e
          · exact he.symm ▸ mem
          exact all _ e
      rw [head,covers d all,Nat.mul_zero]
      have pos : 1 ≤ d (q.length + 1) := by have := early q.length; omega
      have hi := Nat.mul_le_mul_right b pos
      rw [Nat.one_mul] at hi
      omega

/-- A change of action can unlock arbitrary future options, including
    things that are never offered on the recorded path. Give a common
    bonus to waiting and to every recorded prize. It exceeds the maximum
    total score, before the bonus, of any plan of this length. -/
theorem restrictToTaken (early : earlierBetter d) {u : Option X → Nat} {m : Nat}
    (bound : ∀ a, u a ≤ m) (p : Plan X)
    (can : Plan X → Prop)
    (win : ∀ q, q.length = p.length → can q → q ≠ p → drawsFrom q p →
      total d u q < total d u p) :
    ∃ w, ∀ q, q.length = p.length → can q → q ≠ p → total d w q < total d w p := by
  let b := p.length * (d p.length * m) + 1
  refine ⟨sumAt u (keep p b),?_⟩
  intro q len pos ne
  have self : drawsFrom p p := fun _ h => h
  rw [distribute,distribute,covers d self]
  by_cases ok : drawsFrom q p
  · rw [covers d ok,len]
    have := win q len pos ne ok
    omega
  have fee := missed (b := b) early ok
  have small : total d u q < b := by
    have le := total_bound early u q bound
    rw [len] at le
    exact Nat.lt_succ_of_le le
  rw [len] at fee
  omega

theorem extend (early : earlierBetter d) {u : Option X → Nat} {m : Nat}
    (bound : ∀ a, u a ≤ m) (win : winsInside d u ls p) :
    ∃ w, robust d w ls p := by
  obtain ⟨w,top⟩ := restrictToTaken early bound p (possible ls p) (fun q _ => win q)
  exact ⟨w,fun q h => top q h.2.1 h⟩

omit [DecidableEq X] in
theorem all_iff (early : earlierBetter d) (ok : feasible ls p) :
    (∃ u, robust d u ls p) ↔ ¬ delayed ls p := by
  constructor
  · rintro ⟨_,best⟩ h
    exact delayRulesOut early ok h (protects ok best)
  · intro h
    classical
    obtain ⟨_,_,bound,win⟩ := priorityPlan early ok h
    exact extend early bound win

omit [DecidableEq X] in
theorem scheduled_iff (early : earlierBetter d) (ok : feasible ls p) :
    (∃ u, unique d u ls p) ↔ ¬ delayed ls p := by
  constructor
  · rintro ⟨_,best⟩ h; exact delayRulesOut early ok h best
  · intro h
    obtain ⟨u,win⟩ := (all_iff early ok).mpr h
    exact ⟨u,protects ok win⟩

#print axioms all_iff
#print axioms scheduled_iff
end OrbitAudit.Stock.Dates
