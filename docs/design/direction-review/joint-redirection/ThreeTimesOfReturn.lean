import KeepingADeadline

/-! The same three comparisons at every deadline, including whether an actual interruption occurs along a complete execution. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

def times (s : Scene H) (w : State H) (m k j : ℕ) :=
  ∀ n, (maySee s w n ↔ m ≤ n) ∧
    (maySecure s w n ↔ k ≤ n) ∧ (alwaysBy s w n ↔ j ≤ n)

theorem readTimes {m k j : ℕ} (a : Settling s)
    (facts : w ⊆ harvest s ∧ aimed s w ≠ ∅ ∧ missing s w = m ∧
      untilSecure s w = k ∧ untilLast s = j) : times s w m k j := by
  obtain ⟨sub,fire,t,u,v⟩ := facts
  intro n
  simp [whenTogether a,whenSafe a,everyOrder a,sub,fire,t,u,v]

def interrupted (s : Scene H) (x : H) (l : Script H) :=
  ∃ b e r, l = b ++ e::r ∧ x ∈ (sceneAfter s b).here ∧
    x ∉ (act (sceneAfter s b) e).here

theorem atHead {f : Call H} :
    interrupted s x (f::l) ↔
      (x ∈ s.here ∧ x ∉ (act s f).here) ∨ interrupted (act s f) x l := by
  constructor
  · rintro ⟨b,e,r,eq,now,out⟩
    cases b with
    | nil => exact .inl ⟨now,(List.cons.inj eq).1.symm ▸ out⟩
    | cons g b =>
      obtain ⟨rfl,same⟩ := List.cons.inj eq
      exact .inr ⟨b,e,r,same,now,out⟩
  rintro (⟨now,out⟩|⟨b,e,r,eq,now,out⟩)
  · exact ⟨[],f,l,rfl,now,out⟩
  exact ⟨f::b,e,r,by rw [eq];rfl,now,out⟩

theorem interruptedIff (h : Local s l) (x : H) :
    interrupted s x l ↔ (if x ∈ s.here then 0 else 1) < (l.map child).count x := by
  induction l generalizing s with
  | nil => simp [interrupted]
  | cons e l ih =>
    rw [atHead,ih h.2,List.map_cons]
    by_cases same : child e = x
    · subst x
      have flipHere : child e ∈ (act s e).here ↔ child e ∉ s.here := by
        rw [matter,step,if_pos h.1.2]
        change child e ∈ flip (child e) s.here ↔ _
        by_cases y : child e ∈ s.here <;> simp [flip,y]
      rw [List.count_cons_self]
      by_cases y : child e ∈ s.here <;> simp [flipHere,y]
    have eq : x ∈ (act s e).here ↔ x ∈ s.here := by
      rw [matter,step,if_pos h.1.2]
      exact other _ (Ne.symm same)
    simp [List.count_cons_of_ne same,eq]

theorem atRest (a : Settling s) (done : Complete s l) (x : H) :
    interrupted s x l ↔ (if x ∈ s.here then 0 else 1) < visits s x := by
  rw [interruptedIff done.1,completeCount a done]

end Composite.Ties.Returns
