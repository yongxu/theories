import WhichResultCounts

/-! One-time relief can undo a later decision if its evidence is still acted on. Even matching final materials need not erase distinct experiences. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

/-- The recorded pair is still offered after the first retry.
Blindly honoring the same offer again undoes the original request. -/
theorem stillOffered :
    let t := now true
    let once := before true ++ [(b,g)]
    answerAt true g = some (b,g) ∧
    run source once = complete ∧
    misses source (fun _ => none) once g = some b ∧
    enabled complete b g ∧ step complete b g = t ∧ u ∉ t := by
  decide

/-- Let an ordinary withdrawal follow the requested repair. The
information still propagates, even though it is already out of date. -/
theorem outdated :
    let L := before true ++ withNotice true
    let afterUndo := L ++ [(b,g)]
    run source L = complete ∧
    noticed source b L ∧ noticed source g L ∧ noticed source (key 4) L ∧
    run source afterUndo = now true ∧ u ∉ now true ∧
    live (bare source afterUndo (key 4)) ∧ noticed source (key 4) afterUndo ∧
    finish (now true) 2 (talk false (key 4)) = complete ∧ u ∈ complete := by
  have actual : withNotice true = [tell,tell,(key 4,u),(b,g)] := by decide
  simp only [actual]
  decide

def declined (j : Bool) : Script M :=
  [tell,tell] ++
    ((if requested false j (key 4) then path (now j) 2 (talk false (key 4)) else [])
    ++ remaining j)

/-- The reverse policy secures final absence in both histories.
Only one actually produces u and lets it lapse. -/
theorem differentExperience :
    declined false = [tell,tell,(key 4,u),(b,g),(b,g)] ∧
    declined true = [tell,tell] ∧
    u ∈ run (now false) ((declined false).take 4) ∧
    run (now false) (declined false) = now false ∧
    run (now true) (declined true) = now false ∧
    (written (now false) (marks false) (declined false) b).sent ∧
    (written (now true) (marks true) (declined true) b).sent = false := by
  decide

theorem stillPossible (j : Bool) (events : List Event) :
    handlesAll (run (now j) (declined j)) (written (now j) (marks j) (declined j)) events := by
  have eq : written (now j) (marks j) [tell,tell] = marks j := (whatItCosts j).2.2.2.2.2.2
  cases j
  · have old := ((readyHere false).answer (available false) false).2.2.change false
    have pathUsed := ((used false).2 _ (available false)).2.1
    rw [finish,pathUsed] at old
    rw [show declined false = [tell,tell] ++ [(key 4,u),(b,g),(b,g)] from differentExperience.1,
      sequence,Composite.append,eq,(whatItCosts false).2.2.2.2.2.1]
    exact beyond old _
  rw [differentExperience.2.1,eq,(whatItCosts true).2.2.2.2.2.1]
  exact beyond (readyHere true) _

/-- A single additional chance *after* the return can accommodate a
genuine extra product. -/
theorem moreRoom (j : Bool) :
    let p := (f,key 4)
    let result := run complete (p :: (remaining j ++ [p,tell]))
    g*key 4 ∉ complete ∧ result = insert (g*key 4) complete := by
  cases j <;> decide

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
