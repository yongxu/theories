import OnlyTheSignal

/-! Ask through all physically incident links, or restrict the search to active ones. The silent mark model by itself implements neither query for free. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Net

variable {z : Net H} {n : ℕ}

/-- At each point ask about names in the chosen projection of the
*current* network. Even the first action passes this test. -/
def reads (pick : Net H → Scene H) (z : Net H) (n : ℕ) : Script H → Prop
  | [] => True
  | f::r => seesAt (pick z) n f ∧ reads pick (z.advance f) n r

theorem across (pick : Net H → Scene H)
    (matchStep : ∀ (u : Net H) (f : Call H), u.consistent → Lit u.site u.lit f →
      pick (u.advance f) = act (pick u) f) (g : z.consistent) (run : z.running l) :
    reads pick z n l ↔ usesAt (pick z) n l := by
  induction l generalizing z with
  | nil => rfl
  | cons f l ih =>
    rw [reads,usesAt,ih (onward g run.1).1 run.2,matchStep z f g run.1]

theorem existing (g : z.consistent) (run : z.running l) :
    reads site z n l ↔ usesAt z.site n l :=
  across _ (fun _ _ a h => (material a h).1) g run

theorem started (g : z.consistent) (run : z.running l) :
    reads openSite z n l ↔ usesAt z.openSite n l :=
  across _ (fun _ _ a h => (onward a h).2) g run

theorem outside (g : z.consistent) (done : z.finished l) (f : Call H) :
    ¬ Ready (sceneAfter z.openSite l) f ∧
    (act (sceneAfter z.openSite l) f).here = (act (z.after l).site f).here := by
  obtain ⟨h,eq,_⟩ := afterEach g done.1
  rw [← eq,matter,matter]
  exact ⟨fun v => done.2 f ((hereReady h).mp v),rfl⟩

end Net

end Composite.Ties.Returns
