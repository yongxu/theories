import AContactLeft
import WhenTheOtherCanAct

/-! The resolution is made on the same two marked calls that were in competition. Subsequent contacts are drawn only from the current marks. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def openNet : Net G := ⟨twoOpen,twoOpen.calls,∅⟩
def keptNet (u : Bool) : Net G := openNet.advance (firstAction u)

theorem fromRoot :
    (Net.blank root).after (past ++ supplement ++ [(T,X)]) = openNet := by
  rw [Net.afterAppend,Net.beforeAction actual_competition.1.2,actual_competition.2]
  have k : respond expanded ∅ (T,X) = twoOpen.calls := two_replies.2.2.2.2.2.2.1
  rw [Net.after,Net.beforeSignal,k,two_replies.2.1]
  rfl

theorem atFirst (u : Bool) :
    (keptNet u).site = retained u ∧
    (keptNet u).lit = (retained u).calls ∧
    (keptNet u).silent = {spared u} := by
  obtain ⟨site,marks,_⟩ := retained_only u
  have sending : openNet.sending = twoOpen := by simp [Net.sending,openNet]
  have send : openNet.send (firstAction u) = (retained u).calls := by
    rw [Net.send,sending]; simp [openNet,marks]
  simp only [keptNet,Net.advance,send]
  change sharing twoOpen twoOpen.calls (firstAction u) = retained u ∧ _
  simp only [openNet,site]
  cases u <;> decide

theorem openPart (u : Bool) :
    (keptNet u).consistent ∧ (keptNet u).openSite = selectiveAt u := by
  obtain ⟨site,marks,still⟩ := atFirst u
  have all := marks.trans (congrArg Scene.calls site.symm)
  refine ⟨.inr ⟨_,_,site.symm ▸ (kept u).1,all⟩,?_⟩
  rw [Net.openWithAll all,Net.sending,site,still]
  simp [selectiveAt]
  ext j; simp [and_comm]

theorem alsoHere (u : Bool) (l : Script G) :
    (openNet.running (firstAction u :: l) ↔ Ties.Local (selectiveAt u) l) ∧
    ((keptNet u).finished l ↔ Complete (selectiveAt u) l) := by
  obtain ⟨g,a⟩ := openPart u
  have lit : Lit openNet.site openNet.lit (firstAction u) :=
    ⟨(actual_first u).1,(actual_first u).1.1⟩
  rw [Net.running,and_iff_right lit,← a]
  exact ⟨Net.sameRuns g l,Net.sameEnds g l⟩

theorem actualEffects (u : Bool) {l : Script G} (stop : (keptNet u).finished l) :
    l.length = 9 ∧ Ties.Local (retained u) l ∧
    ((keptNet u).after l).site = sceneAfter (retained u) l ∧
    ((keptNet u).after l).site.here = finalSet true ∪ finalSet false ∧
    ¬ Returns.interrupted (retained u) V l := by
  have h := (alsoHere u l).2.mp stop
  obtain ⟨n,endHere⟩ := (withSelection u).maximal h
  obtain ⟨g,a⟩ := openPart u
  obtain ⟨_,eq,go,k⟩ := Net.afterEach g stop.1
  have same := Net.sameLoss g stop.1 V
  rw [a] at eq same
  rw [(atFirst u).1] at go k same
  refine ⟨n,go,k,?_,fun bad => selectedV u h (same.mp bad)⟩
  rw [← eq] at endHere
  exact endHere


theorem stillPossible (u : Bool) {l : Script G} (stop : (keptNet u).finished l) :
    let z := (keptNet u).after l
    z.quiet ∧ Ready z.site (unused u) ∧ unused u ∉ z.lit ∧
    V ∈ z.site.here ∧ V ∉ (Ties.act z.site (unused u)).here := by
  have h := (alsoHere u l).2.mp stop
  obtain ⟨a,b⟩ := waiting u
  have never : unused u ∉ l := neverUsed a h (by cases u <;> decide)
    (by rw [b];cases u <;> decide)
  obtain ⟨c,d⟩ := kept u
  obtain ⟨_,go,m,v,_⟩ := actualEffects u stop
  have live : Ready ((keptNet u).after l).site (unused u) := by
    rw [m]
    exact stillWhenLate c go (usedBeforeEnd a h) (by rw [d];cases u <;> decide) never
  have here : V ∈ ((keptNet u).after l).site.here := by rw [v];decide
  refine ⟨stop.2,live,fun q => stop.2 _ ⟨live,q⟩,here,?_⟩
  dsimp only
  rw [matter,step,if_pos live.2,show (unused u).1 * (unused u).2 = V from (atM u).2.2.2.1,target]
  exact not_not.mpr here

theorem endsThere (u : Bool) : Complete (selected u) (afterSelection u) :=
  (completeAtIff.mp (show completeAt (selected u) 3 (afterSelection u) = true by
    cases u <;> decide)).1

theorem enoughWithTheLink (u : Bool) : usesAt together 2 (afterSelection u) :=
  (checkedIff.mp (show Returns.checked together 2 (afterSelection u) = true
    by cases u <;> decide)).2

private theorem doBoth {H : Type*} [Group H] [DecidableEq H] {s t : Ties.Scene H}
    {f : Call H} {x : Later H} {l : Script H} (wait : Pending s f x)
    (eq : born s f = t) (done : Complete t l) : Complete s (f::l) := by
  rw [← eq,← wait.early] at done
  exact ⟨⟨wait.1,done.1⟩,done.2⟩

private theorem bothRead {H : Type*} [Group H] [DecidableEq H] {s t : Ties.Scene H}
    {f : Call H} {x : Later H} {l : Script H} (wait : Pending s f x)
    (eq : born s f = t) (read : usesAt t 2 l) : usesAt s 2 (f::l) := by
  rw [← eq,← wait.early] at read
  exact ⟨fun p => (wait.2.1 p).elim,read⟩

theorem betterSight (u : Bool) :
    let l := secondAction u :: afterSelection u
    (keptNet u).finished l ∧ usesAt (retained u) 2 l := by
  have h : Complete (selectiveAt u) (secondAction u :: afterSelection u) := by
    obtain ⟨w,e⟩ := waiting u
    exact doBoth w e (endsThere u)
  refine ⟨(alsoHere _ _).2.mpr h,?_⟩
  obtain ⟨v,k⟩ := kept u
  exact bothRead v k (enoughWithTheLink u)

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
