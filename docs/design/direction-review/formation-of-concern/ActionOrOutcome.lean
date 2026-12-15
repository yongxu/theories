import TwoObservedChoices
import SameSuccessfulPast

/-! The SAME observed record can reject a fixed ranking of actions
while admitting a fixed ranking of material consequences, or conversely.
The two tests below do not assume anyone actually had the corresponding
information, let alone inferred the ranking. -/
set_option autoImplicit false
namespace Concern.Pending
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff
open Four Four.Local Comparisons
set_option maxRecDepth 4096

/-- First coordinate: did the old attempt run already? Second: call now?
No success label or ordering appears on the right. -/
def outcome (x : Bool × Bool) : State M :=
  let s := if x.2 then finish now 2 (talk false (key 4)) else now
  if x.1 then s else step s b g

theorem material (spent act : Bool) :
    outcome (spent,act) = if act = spent then added else now := by
  have a : finish now 2 (talk false (key 4)) = added := askNow.1.2
  cases spent <;> cases act <;> simp [outcome,a,facts.2.2.2,
    show step added b g = now by rw [← facts.2.2.2,undo]]

theorem commonMenu (i j a : Bool) : ∃ b, outcome (j,b) = outcome (i,a) := by
  refine ⟨if a = i then j else !j, ?_⟩
  rw [material,material]
  split <;> simp_all

/-- If rejection is evidenced, the two selected commands coincide
exactly when a fixed comparison on commands remains possible. -/
theorem byCommand (p : Bool → Bool) (r : Bool → Prop) (certain : ∃ i, r i) :
    Fits Prod.snd (Comparisons.log p r) ↔ p false = p true := by
  rw [consistent_iff _ _ _ (fun _ _ a => ⟨a,rfl⟩)]
  obtain ⟨i,hi⟩ := certain
  constructor
  · intro ok
    have a := ok i hi false
    have b := ok i hi true
    cases hf : p false <;> cases ht : p true <;> cases i <;> simp_all
  · intro e i _ j
    cases i <;> cases j <;> simp [e]

/-- Reversing the choice makes the same final stock win twice.
Here the description is the entire resulting stock, not an action name. -/
theorem byConsequence (p : Bool → Bool) (r : Bool → Prop) (certain : ∃ i, r i) :
    Fits outcome (Comparisons.log p r) ↔ p false ≠ p true := by
  rw [consistent_iff _ _ _ commonMenu]
  have ne : added ≠ now := by
    intro e
    exact facts.2.2.1 (e ▸ (show u ∈ added from mem_insert_self _ _))
  obtain ⟨i,hi⟩ := certain
  constructor
  · intro ok e
    have h := ok i hi (!i)
    cases i <;> cases hf : p false <;> cases ht : p true <;> simp_all [material]
  · intro e i _ j
    cases i <;> cases j <;> cases hf : p false <;> cases ht : p true <;>
      simp_all [material,Ne.symm ne]

/-- With no exclusion evidence both explanations fit every pattern. -/
theorem noExclusion (p : Bool → Bool) :
    Fits Prod.snd (Comparisons.log p (fun _ => False)) ∧
    Fits outcome (Comparisons.log p (fun _ => False)) := by
  constructor <;> apply picks_alone <;>
    rintro _ ⟨i,rfl⟩ _ ⟨bad,_⟩ <;> exact bad

end Concern.Pending
