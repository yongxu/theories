-- Steps, readings, and what is closed under them
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
-- One operator, starting from one unit
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.JointKernel
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
-- What stays the same from here on, and for whom
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Expression
import Dao.Core.Kernel.CommonReading
import Dao.Core.Kernel.Handoff
import Dao.Core.Kernel.BeliefFilter
import Dao.Core.Kernel.Guarantee
-- What no reading, no value-free dynamics and no vocabulary can settle
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Openness
-- Deciding finite cases
import Dao.Core.Kernel.FiniteReading
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.ResponseDiagnosis
import Dao.Core.Kernel.ChoiceExamples

/-!
# The kernel: one operator, starting from one unit

A **unit** (`Unit.Triple`) is a process, a window through which it is read, and a guard it must
keep. The **operator** (`Fixpoint.BestSound`) takes the largest part of a guard that is closed
under a relation. Which relation decides what is asked:

* one step: where does the guard last, whatever is done? (`Fixpoint.ViabilityKernel`)
* same reading, inside that first region: where can a reader tell that it lasts?
  (`JointKernel.KnowsAlways`)
* both: where does it last through any mix of steps and swaps between states that look the same?
  (`JointKernel.JointKernel`)
* both, among the states that can still step: the **body** of the unit (`Unit.Triple.body`).

Let someone who sees only the reading choose the action. `OneOperator.CanKeep` is the largest
region where the reading is always enough to choose safely. The body is the case in which there is
nothing to choose. `OneOperator.oneOperator` and `OneOperator.bodyIffNoChoice` state this in full.

Read `Unfolding`, `Observation`, `Fixpoint`, `JointKernel`, `Unit`, `OneOperator` in that order.
The other modules ask what follows: which differences still matter later (`Continuation`,
`Expression`), what another reader or a successor can use (`CommonReading`, `Handoff`,
`BeliefFilter`, `Guarantee`), and where a finite record, dynamics without values, or a fixed
vocabulary stops being enough (`Boundaries`, `FiniteLog`, `Openness`). The last group decides finite cases and returns the evidence.

How units compose is a separate question with its own premises. It starts at
`Dao.Core.Structure.CoupledWeb` and is not an instance of this operator.
-/
