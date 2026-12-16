import HiddenTotal
import LaterActions
import SplitValues

/-!
Unknown conservative allocations at one division tree. Exact agreement
on every future contact comes from projection onto the sites still able
to participate, not from observing the final aggregate from outside.
-/
set_option autoImplicit false
namespace JointDecision.Field
open Division Dao.Core.Continuation

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    {s : Stock I K} {P L : Plan I} {live : I → Prop}

def leftOver (s : Stock I K) (P L : Plan I) := Raw.stock (Raw.stock s P) L

def futureMask (s : Stock I K) (P L : Plan I) (a : I) (x : ℤ) :=
  ∃ v w, Distributed s v ∧ Distributed s w ∧
    Same step transfers (leftOver s P L,remains s P L a v x)
      (leftOver s P L,remains s P L a w 0)

theorem futureIff (g : Formed s) (pre : Active s live P) (post : Active (Raw.stock s P) live L)
    (a : I) (x : ℤ) : futureMask s P L a x ↔
    ∃ d, (∀ i, active (leftOver s P L) i → d i = 0) ∧
      weigh (finalWeights s P L) d = weights s total P a * x := by
  rw [← unavailable pre post]
  simp only [futureMask,later,origin,g,true_and,masks]

/-- There is a no-input explanation for each original allocation.
One common weight calculation suffices; the witnesses themselves may
depend on that allocation. -/
theorem reproduce (g : Formed s) (pre : Active s live P) (post : Active (Raw.stock s P) live L)
    {a : I} {x : ℤ} (bad : futureMask s P L a x) {v : Values I} (ok : Distributed s v) :
    ∃ w, Distributed s w ∧ Same step transfers (leftOver s P L,remains s P L a v x)
      (leftOver s P L,remains s P L a w 0) := by
  obtain ⟨d,off,size⟩ := (futureIff g pre post a x).mp bad
  obtain ⟨w,balance,eq⟩ := (reachable pre post a 0 (remains s P L a v x - d)).mpr (by
    rw [minus,balanceAfter pre post,(initial ..).mp (necessary ok).2,size];ring)
  refine ⟨w,distribute g balance,(later ..).mpr ?_⟩
  intro i on
  rw [eq,Pi.sub_apply,off i on,sub_zero]

end JointDecision.Field
