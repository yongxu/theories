import AtEveryAttempt
import WhichLinksToAsk

/-! Check the same records along a route with additional dormant contacts. The list used for induction is not read by the people involved. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {c : Finset (Call H)} {z : Net H}

theorem alongTheMarks (g : z.consistent) (p : availableLater z.openSite c)
    (h : z.running l) : within z.site c l := by
  induction l generalizing z c with
  | nil => trivial
  | cons f l ih =>
    have a := (Net.hereReady g).mpr h.1
    obtain ⟨good,m⟩ := Net.onward g h.1
    have later := nextList p a
    rw [← m] at later
    rw [within,← (Net.material g h.1).1]
    exact ⟨h.1.1,stillOnList p a,ih good later h.2⟩

theorem actsAsRead (g : z.consistent) (p : availableLater z.openSite c)
    (h : z.running l) (sound : Sound z.site) {b : Notes H} {m : State H}
    (v : supported z.site b c) (w : mayLose z.site c m) (q : separated c m) :
    readThrough z.site b l ∧
    useRecords z.site b l = ((z.after l).site,traceNotes b z.site l) := by
  have r := alwaysRight (alongTheMarks g p h) sound v w q
  exact ⟨r,(realizes (Net.afterEach g h).2.2.1 r).trans (by
    rw [(Net.afterEach g h).2.2.2])⟩

end Composite.Ties.Returns
