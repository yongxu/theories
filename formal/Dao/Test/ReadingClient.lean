import Dao.Core.Kernel.FiniteReading
import Dao.Alignment.Theory.TimelyObservation

/-!
A standalone consumer of the pre-existing API. Keep this file usable with
just the isolated package, without a barrel or the repository test driver.
-/
namespace Dao.Test.ReadingClient

open Dao.Core.Kernel.FiniteReading (Row solve)
open Dao.Alignment.Theory.TimelyObservation (selectFromMenu)

universe u v
/-- Knowing the reader is right on its table is insufficient. A caller can
also use its guarantee on an arbitrary reading that has never occurred. -/
theorem abstains {S : Type u} {O : Type v} [DecidableEq O]
    (xs : List S) (see : S → O) (answer : S → Bool)
    (consistent : ∀ a b : Row xs, see a = see b → answer a = answer b)
    (z : O) (fresh : ∀ s : Row xs, see s ≠ z) :
    ∃ read : O → Option Bool, read z = none ∧ ∀ s : Row xs, read (see s) = some (answer s) := by
  cases solve xs see answer with
  | split a b e yes no => exact (no ((consistent a b e).symm.trans yes)).elim
  | rule read ok outside => exact ⟨read, outside z fresh, ok⟩

-- The old total selector returns the first matching entry even when the
-- report is absent. Only an exhausted menu returns the caller's default.
private def choose (xs menu : List Bool) (fallback report : Bool) :=
  selectFromMenu (fun _ => false) (· == ·) (· == ·) xs menu fallback report

#guard choose [false] [false, true] true false == false
#guard choose [false, true] [false, true] true false == true
#guard choose [false, true] [false, true] true true == false
#guard choose [false, true] [] true true == true

end Dao.Test.ReadingClient
