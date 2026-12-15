import Records

/-! Eliminate the fixed point in favour of one closed-loop rule and
the existing ViabilityKernel. No total action is required at a dead
end outside the realised run. -/
set_option autoImplicit false
namespace Change
open Dao.Core.Unfolding Dao.Core.Persistence Dao.Core.Handoff

universe u v
variable {S A D O : Type u} {I : Type v} (P : Process S A)

def run (rule : S → Option A) : Process S A :=
  ⟨fun x a y => rule x = some a ∧ P.step x a y⟩

def works (rule : S → Option A) (p : S → Prop) (s : S) :=
  ViabilityKernel (run P rule) (fun t => p t ∧ ∃ a, rule t = some a ∧ Enabled P t a) s

theorem ruleIff (p : S → Prop) (s : S) :
    Live P p s ↔ ∃ rule, works P rule p s := by
  constructor
  · intro start
    have choose (x : S) : ∃ r : Option A, Live P p x →
        ∃ a, r = some a ∧ Plays P x a (Live P p) := by
      by_cases h : Live P p x
      · obtain ⟨a,w⟩ := sustains P p x h
        exact ⟨some a,fun _ => ⟨a,rfl,w⟩⟩
      · exact ⟨none,fun l => (h l).elim⟩
    obtain ⟨rule,choose⟩ := Classical.axiomOfChoice choose
    have closed : Invariant (run P rule) (Live P p) := by
      rintro x a y ⟨asked,e⟩ h
      obtain ⟨b,act,_,all⟩ := choose x h
      have eq := Option.some.inj (act.symm.trans asked)
      exact all y (eq.symm ▸ e)
    refine ⟨rule,?_⟩
    intro t tr
    have live := closed.reach tr start
    obtain ⟨a,act,on,_⟩ := choose t live
    exact ⟨((fixed P _ _).mp live).1,a,act,on⟩
  · rintro ⟨rule,good⟩
    refine ⟨Reach (run P rule) s,?_,.refl _ _⟩
    intro t path
    obtain ⟨present,a,act,on⟩ := good t path
    exact ⟨present,a,on,fun u e => path.trans (.ofStep (a := a) ⟨act,e⟩)⟩

/-- One actual policy per requirement is possible on information
states, but none works for all. Reports cannot be replaced by the
hidden physical state in selecting a command. -/
theorem conflictIff (L : Channel S D A O) (d : D) (g : I → S → Prop) (X : Range S) :
    conflict L d g X ↔
      (∀ i, ∃ rule, works ((observed L).move d) rule (known (g i)) X) ∧
      ¬ ∃ rule, works ((observed L).move d) rule (known (Together g)) X := by
  unfold conflict Crisis Each
  rw [allKnown g]
  simp only [ruleIff]

end Change
