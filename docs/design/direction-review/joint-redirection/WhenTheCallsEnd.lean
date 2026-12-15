import WhilePending

/-! Activations govern what is done. The underlying contacts, including silent ones, remain the basis of the membership tests. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Net
variable {z : Net H}

theorem onward (g : z.consistent) (h : Lit z.site z.lit e) :
    (z.advance e).consistent ∧ (z.advance e).openSite = act z.openSite e := by
  rcases g with ⟨a,b⟩|⟨f,t,a,b⟩
  · exact noWaiting a b h
  exact ⟨preserved a b h,trimStep (.inr ⟨_,_,a,b⟩) b h⟩

theorem hereReady (g : z.consistent) : Ready z.openSite e ↔ Lit z.site z.lit e :=
  liveMarks (s := z.sending) (allowed g)

theorem hereQuiet (g : z.consistent) : z.quiet ↔ Quiet z.openSite := by
  simp only [quiet,← hereReady g,ready_iff,Quiet,eq_empty_iff_forall_notMem]

theorem sameRuns (g : z.consistent) (l : Script H) :
    z.running l ↔ Local z.openSite l := by
  induction l generalizing z with
  | nil => rfl
  | cons f l ih =>
    rw [running,Local,hereReady g]
    apply and_congr_right
    intro h
    obtain ⟨a,b⟩ := onward g h
    rw [ih a,b]

theorem afterEach (g : z.consistent) (run : z.running l) :
    (z.after l).consistent ∧ (z.after l).openSite = sceneAfter z.openSite l ∧
    Local z.site l ∧ (z.after l).site = sceneAfter z.site l := by
  induction l generalizing z with
  | nil => exact ⟨g,rfl,trivial,rfl⟩
  | cons f l ih =>
    obtain ⟨a,b⟩ := onward g run.1
    obtain ⟨c,k,m,p⟩ := ih a run.2
    rw [b] at k
    rw [(material g run.1).1] at m p
    exact ⟨c,k,⟨run.1.1,m⟩,p⟩

theorem sameEnds (g : z.consistent) (l : Script H) :
    z.finished l ↔ Complete z.openSite l := by
  rw [finished,Complete,← sameRuns g]
  apply and_congr_right
  intro run
  obtain ⟨h,k,_⟩ := afterEach g run
  rw [hereQuiet h,k]

theorem sameHere (g : z.consistent) (run : z.running l) :
    (sceneAfter z.site l).here = (sceneAfter z.openSite l).here := by
  obtain ⟨_,h,_,k⟩ := afterEach g run
  rw [← h,← k]
  rfl

theorem sameLoss (g : z.consistent) (run : z.running l) (x : H) :
    interrupted z.site x l ↔ interrupted z.openSite x l := by
  rw [interruptedIff (afterEach g run).2.2.1,interruptedIff ((sameRuns g _).mp run)]
  rfl


theorem afterAppend (z : Net H) (l r : Script H) : z.after (l ++ r) = (z.after l).after r := by
  induction l generalizing z with
  | nil => rfl
  | cons f l ih => exact ih (z.advance f)

def blank (s : Scene H) : Net H := ⟨s,∅,∅⟩

theorem beforeSignal (s : Scene H) (e : Call H) :
    (blank s).advance e = ⟨act s e,respond s ∅ e,∅⟩ := by
  have eq : (blank s).sending = s := by simp [sending,blank]
  have h : (blank s).send e = respond s ∅ e := by rw [send,eq];simp [blank]
  simp only [advance,h]
  simp [blank,sharing,withhold]

theorem beforeAction (a : Cold s l) : (blank s).after l = blank (sceneAfter s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    have b : respond s ∅ f = ∅ := no_earlier (s := s) (l := [f]) ⟨a.1,trivial⟩
    rw [after,beforeSignal,b,sceneAfter]
    exact ih a.2

end Net

end Composite.Ties.Returns
