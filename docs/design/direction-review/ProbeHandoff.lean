import Dao.Core.ProbeCycle
import ReturnSupport

/-! The two descriptions agree on the whole line. The final theorem uses the
actual observation and the success criterion of the parallel development. -/
namespace ReturnSupport
open Dao.Core Dao.Core.LocalRegeneration
theorem seedEq (b : Bool) : Same (seed b) (ProbeCycle.chain b) := by
  cases b <;> intro i <;> rfl

private theorem writeEq (s : State) (d : Bool) :
    Same (light s (if d then [-4] else [-5,-2])) (ProbeCycle.write d s) := by
  intro i
  cases d <;> unfold light ProbeCycle.write <;> dsimp only <;> cases s i <;>
    match i with
    | .ofNat _ | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3 | .negSucc 4
    | .negSucc (_+5) => rfl

theorem firstEq (b : Bool) : Same (first b)
    (ProbeCycle.finish b 0 (ProbeCycle.trace b 1 (-3))) := by
  have e : Same (light (seed b) [-5]) (ProbeCycle.trace b 0) := by
    intro i
    change (seed b i || ([-5] : List Int).contains i) = ((i == -5) || ProbeCycle.chain b i)
    rw [seedEq b i]
    cases ProbeCycle.chain b i <;> match i with
      | .ofNat _ | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3 | .negSucc 4
      | .negSucc (_+5) => rfl
  have t : Same (step (light (seed b) [-5])) (ProbeCycle.trace b 1) := e.step
  unfold first
  dsimp only
  rw [t (-3)]
  refine Same.trans ?_ (writeEq (ProbeCycle.trace b 1) (ProbeCycle.trace b 1 (-3)))
  intro i
  unfold light at t ⊢
  rw [t i]

theorem firstIsTarget (b : Bool) : Same (first b) (ProbeCycle.target b) :=
  (firstEq b).trans ((ProbeCycle.successIff b 0 _).mpr (ProbeCycle.readOdd b 0))

#print axioms seedEq
#print axioms firstEq
#print axioms firstIsTarget
end ReturnSupport
