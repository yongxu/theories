import Continuous
import Alternatives
import Separation

set_option autoImplicit false
namespace Organizing.Ports
open Dao.Core.Continuation

/-- Reach the two concrete implementations from the blank trace. -/
def h₁ : H := [single true]
def h₂ : H := [quiet, single true]
def twice : H := [single true, single true]

example : h₁ = [single true].foldl add [] ∧
    h₂ = [single true,quiet].foldl add [] ∧ Same add ask h₁ h₂ ∧
    port h₁ = some false ∧ port h₂ = some true := by
  exact ⟨rfl, rfl, (old ..).mpr rfl, rfl, rfl⟩

/-- Different ports, different word lengths, interchangeable at the boundary.
Counting events *during* the response still distinguishes them. -/
example :
    let R := compensated 1 1
    (reply R h₁ ()).length = 2 ∧ (reply R h₂ ()).length = 1 ∧
    Preserves add ask (reply R) ∧
    role (cycle R h₁ 1) = none ∧ role (cycle R h₂ 1) = none :=
  ⟨rfl,rfl,(compensated_law 1 1).preserves,rfl,rfl⟩

/-- Keep the outgoing swap, freeze the return route in the straight position. -/
example :
    let R := fun (_ : Bool) => compensated 1 1 false
    role (cycle R h₁ 1) = some true ∧ role (cycle R h₂ 1) = none ∧
    ¬ Preserves add ask (reply R) := by
  refine ⟨rfl,rfl,?_⟩
  exact fun h => absurd ((fixed_return _).mp h) (by decide)

/-- The entire autonomous response can hide a distinction exposed by a
single extra pairing made at the starting point. -/
example :
    (∀ n, role (cycle (compensated 3 3) h₁ n) = role (cycle (compensated 3 3) twice n)) ∧
    role (add h₁ (single false)) = none ∧ role (add twice (single false)) = some true := by
  refine ⟨?_,rfl,rfl⟩
  apply (distinction (compensated_law 3 3) (by decide) (by decide)
    (h:=h₁) (k:=twice) (by decide)).mpr
  change ∀ z : Int, 1 ≤ z → z ≤ 2 → ¬ (3 : Int) ∣ z
  omega

/-- Distinguishing all initial nets need not make the activity terminate. -/
example : ReadsAll (compensated 2 2) ∧ ¬ ∃ n, port (cycle (compensated 2 2) h₁ n) = none := by
  have e := compensated_law 2 2
  rw [readsAll_iff e (by decide) (by decide), falls_silent e (by decide) (by decide)]
  decide

example :
    let R := compensated 1 1
    role (run add (reply (cut R)) h₁ ()) = some true ∧
    role (run add (fun x => reply (cut R) (straight x)) h₁ ()) = none :=
  cut_separates (compensated_law 1 1) (by decide) (h:=h₁) rfl rfl

#print axioms Organizing.substitution
#print axioms reuse
#print axioms rival
#print axioms cut_separates
#print axioms local_test
#print axioms formed
#print axioms falls_silent
#print axioms distinction
#print axioms readsAll_iff

/-- Crossing swaps the polarity only. Unequal strengths expose even
the distinction between two initially silent traces. -/
example :
    ¬ Full (passive (fixed 2 3)) [] [quiet] := by
  rw [extra_bit (by decide : net (fixed 2 3 true) ≠ -net (fixed 2 3 false))]
  decide

/-- Even at gcd = 1 the physical record alone can hide opposite roles. -/
example : role h₂ ≠ role [single false] ∧
    ∀ n, port (cycle (passive (fixed 1 1)) h₂ n) =
      port (cycle (passive (fixed 1 1)) [single false] n) :=
  ⟨by decide, physical_agreement _ ⟨rfl,rfl⟩⟩

#print axioms passive_test
#print axioms extra_bit
#print axioms physical_agreement
#print axioms switch_after_return
#print axioms fixed_iff

/-- Even adapting the returns to the ports cannot resolve this pair.
A single external event in a known internal channel can. -/
example :
    (∀ choose n, probe choose [] h₂ n = probe choose [] [single false] n) ∧
    port (add h₂ (single false)) = none ∧
    port (add [single false] (single false)) = some false :=
  ⟨fun f n => adaptive f [] ⟨rfl,rfl⟩ n, rfl, rfl⟩

#print axioms adaptive
#print axioms outside_exact
#print axioms controls

open Future

/-- With two returns both can be settled. The intermediate record
separates the initial conditions, even as the final reading agrees. -/
example :
    record oppose [] h₂ 2 = [some true, none, none] ∧
    record oppose [] twice 2 = [some true, some false, none] ∧
    (∀ n, record reinforce [] h₂ n = record reinforce [] twice n) ∧
    canSettle h₂ 2 ∧ ¬ canSettle (inject h₂ (reinforce [port h₂])) 1 := by
  refine ⟨rfl, rfl, reinforcement [] rfl, ?_, ?_⟩ <;> rw [settle_iff] <;> decide

/-- Same current histogram, different one-round laws. -/
example :
    (∀ π, (logs π 0 [h₂, h₂, twice]).Perm (logs π 0 [twice, twice, h₂])) ∧
    ¬ (∀ π, (logs π 1 [h₂, h₂, twice]).Perm (logs π 1 [twice, twice, h₂])) := by
  rw [predictive_law, predictive_law]
  exact ⟨List.Perm.refl _, fun e => absurd (List.perm_iff_count.mp e 1) (by decide)⟩

#print axioms Future.replay_eq
#print axioms Future.recover
#print axioms Future.predictive_law
#print axioms Future.reinforcement
#print axioms Future.settle_iff
#print axioms Future.deadline

/-- The next reader gets identical physical opportunities. The retained
mark allows a different answer when the deadline is tightened to one. -/
example :
    let x := finish oppose [] h₂ 2
    let y := finish oppose [] twice 2
    Same (extendStep inject react) (extendAsk observe observe) x y ∧
    mark 2 (record oppose [] h₂ 2) ≠ mark 2 (record oppose [] twice 2) ∧
    canSettle h₂ 1 ∧ ¬ canSettle twice 1 := by
  refine ⟨(outside_exact ..).mpr ?_, ?_, (settle_iff ..).mpr (by decide),
    fun e => absurd ((settle_iff ..).mp e) (by decide)⟩
  · have a := distance [] h₂ 2
    have b := distance [] twice 2
    rw [show outside h₂ = 1 by rfl] at a
    rw [show outside twice = 2 by rfl] at b
    omega
  · simp only [mark, recover]
    decide

#print axioms Future.final_read
#print axioms Future.distance
#print axioms Future.early_question
#print axioms Future.enough
#print axioms Future.needed
#print axioms Future.consults

end Organizing.Ports

namespace Organizing.Ports.Drafts
set_option autoImplicit false

/-- Same two workloads twice each, and the same last two inputs.
Changing only the order changes whether the mechanisms are distinguishable. -/
example (u v : H) (hu : size u = 3) (hv : size v = 1) :
    (¬ sameReports 0 blank blank [u,v,v,u]) ∧
    sameReports 0 blank blank [v,u,v,u] ∧
    (¬ sameReports 1 blank blank [u,v,v,u]) ∧
    sameReports 2 blank blank [u,v,v,u] := by
  simp only [fourth,hu,hv]
  decide

/-- A one-beat return to the old surface repairs a particular handoff
even though it cannot handle all words in the same range. -/
example (u v : H) (hu : size u = 2) (hv : size v = 1) :
    (∀ d, sameReports d blank blank [u,v,v,twice]) ∧
    (∀ z, size z = 3 → (sameReports 1 blank blank [u,v,v,z] ∧
      ¬ sameReports 0 blank blank [u,v,v,z])) := by
  have two : size twice = 2 := by decide
  simp only [fourth,hu,hv,two]
  constructor
  · intro; omega
  · intros; omega

#print axioms progress
#print axioms first_silence
#print axioms handoff
#print axioms exposes
#print axioms legible
#print axioms two_pages
#print axioms timely
#print axioms reachable
#print axioms three
#print axioms fourth
#print axioms menu_iff
#print axioms range_iff
#print axioms delayed
#print axioms accumulation
#print axioms catch_up
#print axioms lose_new
#print axioms downstream
#print axioms silent_receiver
#print axioms fourth_contact
/-- All four workloads have histories in the original event alphabet. -/
example : ∃ u v z, outside u = 2 ∧ outside v = 1 ∧ outside z = 4 ∧
    ¬ Future.canSettle (arrival u v z 0 0 1) 3 ∧
    Future.canSettle (arrival u v z 0 1 0) 0 := by
  refine ⟨twice,h₂,twice ++ twice,rfl,rfl,rfl,?_,?_⟩
  all_goals rw [receiver_cost (by rfl) (by rfl) (by rfl)]; decide

#print axioms same_hearing
#print axioms before_last
#print axioms arrival_eq
#print axioms replaced_eq
#print axioms receiver_cost
#print axioms first_difference
end Organizing.Ports.Drafts
