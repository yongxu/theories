import OneRecipient
import ControlledRefinement

/-! Use the archived controller, including its restriction to the
actual observation channel. The prior command cannot choose which
external removal occurs. The next command decides whether to meet.
Holding on to U is the comparison objective in this experiment. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Generative Generative.Learning Generative.Learning.Refinement

abbrev Delivery := Site × Finset (Later G)
def origin : Delivery := (shared,∅)
def delivered (s : Site) (p : G) : Delivery := (remove s p,routes s p)
def external : Process Delivery Bool where
  step a _ b := ∃ p ∈ a.1.here, b = delivered a.1 p

def reading (b : Delivery) : Reading :=
  (view b.1 {J,M},b.2.image (fun t => (t.1,t.2.1)),b.2.card)
def observe (_ : Delivery) (_ : Bool) (b : Delivery) := reading b
def port (_ : Delivery) (_ : Bool) (b : Delivery) := b.2

theorem no_reconstruction (decoder : Reading → Bool → Reading → Finset (Later G)) :
    ¬ ObservationCompatible external reading port decoder := by
  intro h
  have a : external.step origin false (delivered shared U) := ⟨U,at_rest.2.2.2.1,rfl⟩
  have b : external.step origin false (delivered shared B) := ⟨B,at_rest.2.2.2.2.1,rfl⟩
  have e := compatible_observations_agree_on_fibres h a b rfl indistinguishable.1
  change routes shared U = routes shared B at e
  obtain ⟨u,v,n,_⟩ := incoming
  rw [u,v,Finset.singleton_inj] at e
  exact n (congrArg (fun t : Later G => t.2.2) e)

variable {Memory : Type*} (policy : Controller Memory Bool Reading) (m : Memory)
def nextMemory (p : G) := policy.revise m (pooled shared p)

theorem receipt {p : G} (h : p ∈ shared.here) :
    Trace (closedLoop policy external observe) (origin,m) [(policy.choose m,pooled shared p)]
      (delivered shared p,nextMemory policy m p) :=
  .cons ⟨⟨p,h,rfl⟩,rfl,rfl,rfl⟩ (.nil _)

/-- Memory may encode the entire prehistory. The split is after that
prehistory. No additional readings precede this action. -/
theorem same_memory : nextMemory policy m U = nextMemory policy m B := by
  have a := receipt policy m at_rest.2.2.2.1
  have b := receipt policy m at_rest.2.2.2.2.1
  exact same_feedback_same_memory policy external external observe observe a b rfl
    (by simp only [List.map_cons,List.map_nil,indistinguishable.1])

theorem one_will_lose :
    ¬ (U ∈ (afterChoice U (policy.choose (nextMemory policy m U))).here ∧
       U ∈ (afterChoice B (policy.choose (nextMemory policy m B))).here) := by
  rw [same_memory]
  rintro ⟨u,b⟩
  exact (by decide : true ≠ false) (((opposite _).1.mp u).symm.trans ((opposite _).2.mp b))

/-- A policy given just the contact and its arriving ports. The two
messages are distinguished by use, not simply by being readable. -/
def decideHere (b : Delivery) : Bool := decide ((J,M) ∈ listen (view b.1 {J,M}) b.2)

theorem using_the_port :
    U ∈ (afterChoice U (decideHere (delivered shared U))).here ∧
    U ∈ (afterChoice B (decideHere (delivered shared B))).here := by
  rw [(opposite _).1,(opposite _).2]
  obtain ⟨a,b,_⟩ := preserved
  simp only [decideHere,delivered,decide_eq_true_eq,decide_eq_false_iff_not]
  have h (p : G) : (J,M) ∈ listen (view (remove shared p) {J,M}) (routes shared p) ↔
      (J,M) ∈ selective shared p := by
    simp [listen,view,selective]
  rw [h,h,a,b]
  simp

end Composite.Possibility.Four.Echo.Linked.Crossing
