import FaultCases

/-!
# Isolating the only unfavourable order of landing widths

Before the sixth tick, there is just one order of *effective* width
readings that can leave a weak two-site switch without future service.
Unused readings of the width streams remain free.
-/
namespace ReturnFuel.Rebuild.Fault

set_option maxHeartbeats 1500000 in
theorem weakTest {j : Int} (h : extra j) (away : j ≠ -9) :
    (∀ b : Bool, test (gate j false) 5 (entry true b) = true) ∧
    (∀ a : Bool, test (gate j false) 4
      ((entry false true).go (gate j false) a true) = true) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide +kernel

#print axioms weakTest

end ReturnFuel.Rebuild.Fault
