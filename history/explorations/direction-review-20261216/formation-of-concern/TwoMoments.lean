import AvoidableLoss
import Choice

/- A menu of menus. The set at the second decision includes the other
   party's actual response to each move. Allow that response to differ
   between modes. A menu can depend on anything known before the choice. -/
set_option autoImplicit false
namespace Concern.Account

variable {I X : Type} (cash : X → Int) (loss : X → Nat)
  (can : I → X → Prop) (reply : I → X)

def allowed := ∀ i, can i (reply i)

/-- I contains only the available initial modes. X can include a tag
    for the mode, not just the amount retained. -/
def dated (i : I) :=
  allowed can reply ∧ (∀ j, later cash loss (can j) (reply j)) ∧
  ∀ j, cash (reply j) ≤ cash (reply i)

def unchanged (i : I) :=
  allowed can reply ∧ (∀ j, best (standing cash loss (can j)) (can j) (reply j)) ∧
  ∀ j, standing cash loss (can j) (reply j) ≤ standing cash loss (can i) (reply i)

/-- Every response, not just the one on the selected branch, can
    be kept. Ties left open at either stage are the same on both sides. -/
theorem bothDecisions (i : I) :
    dated cash loss can reply i ↔ unchanged cash loss can reply i := by
  constructor
  · rintro ⟨feasible,warm,cold⟩
    refine ⟨feasible,fun j => (later_iff cash loss (feasible j)).mp (warm j),?_⟩
    intro j
    rw [noCharge cash loss (warm j),noCharge cash loss (warm i)]
    exact cold j
  · rintro ⟨feasible,nested,initial⟩
    have warm := fun j => (later_iff cash loss (feasible j)).mpr (nested j)
    refine ⟨feasible,warm,?_⟩
    intro j
    rw [← noCharge cash loss (warm j),← noCharge cash loss (warm i)]
    exact initial j

/-- A single choice from all pairs of first and second moves.
    The fixed rule compares *opportunities* as well as endpoints. -/
theorem whole {i : I} (ok : dated cash loss can reply i) {j : I} {x : X}
    (feasible : can j x) :
    standing cash loss (can j) x ≤ standing cash loss (can i) (reply i) := by
  have ⟨_,inner,outer⟩ := (bothDecisions cash loss can reply i).mp ok
  exact Int.le_trans (inner j _ feasible) (outer j)

/-- The comparison a fixed ranking must make even on the branch
    it declined. It need not permit a move which directly orders a
    future self to follow a specified plan. -/
def consistent (r : X → X → Prop) (x : X) :=
  (∃ i, can i x ∧ ∀ y, can i y → r x y) ∧
  ∀ j, ∃ w, can j w ∧ r x w ∧ ∀ y, can j y → r w y

variable {r : X → X → Prop} {x y z : X}

theorem compares (law : OrderLaw r) (ok : consistent can r x)
    {j : I} (feasible : can j y) : r x y := by
  obtain ⟨w,_,step,laterBest⟩ := ok.2 j
  exact law.chain step (laterBest _ feasible)

theorem consistent_iff (law : OrderLaw r) (possible : ∃ i, can i x) :
    consistent can r x ↔
      (∀ j, ∃ w, can j w ∧ ∀ y, can j y → r w y) ∧
      (∀ j y, can j y → r x y) := by
  constructor
  · intro ok
    refine ⟨?_,fun _ _ => compares can law ok⟩
    intro j
    obtain ⟨w,hw,_,h⟩ := ok.2 j
    exact ⟨w,hw,h⟩
  · rintro ⟨continuation,top⟩
    obtain ⟨i,hi⟩ := possible
    refine ⟨⟨i,hi,top i⟩,?_⟩
    intro j
    obtain ⟨w,hw,bestAt⟩ := continuation j
    exact ⟨w,hw,top j w hw,bestAt⟩

/-- A fixed comparison on reported endpoints fails if a second
    situation actually selects the option passed over in the first
    and could have achieved a strict improvement on the first result. -/
theorem crossed {J : Type} (other : J → X → Prop) (law : OrderLaw r)
    (left : consistent can r x) (right : consistent other r y)
    {i : I} {j : J} (reachable : can i y) (improvement : other j z) :
    r x z :=
  law.chain (compares can law left reachable) (compares other law right improvement)

#print axioms bothDecisions
#print axioms whole
#print axioms consistent_iff
#print axioms crossed
end Concern.Account
