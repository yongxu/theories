import ReadingAtEachStep

/-! The handoff, the steps leading to it and every subsequent marked action all use the same branch test. The shared state maintained by the world is checked at each prefix. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

abbrev incoming := past ++ supplement ++ [(T,X)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem oldChecks :
    Net.noInterference root ∅ past ∧ Net.noInterference prepared ∅ supplement ∧
    past.length = 51 ∧ supplement.length = 18 := by decide

theorem upToFirst : (Net.blank root).agrees ∅ incoming onHand := by
  have clean : Net.noInterference root ∅ (past ++ supplement) := by
    rw [Net.cleanAppend,beforePreparation,from_sensing.2,oldChecks.1,oldChecks.2.1]
    rfl
  have a := Net.initialRead (s := root) (empty_links _) actual_competition.1.1 actual_competition.1.2 clean
  rw [notesAppend,beforePreparation,from_sensing.2,beforeLoss] at a
  apply Net.combine a
  rw [Net.beforeAction actual_competition.1.2,actual_competition.2,Net.agrees,
    Net.beforeSignal,two_replies.2.1]
  refine ⟨?_,?_⟩
  · change Net.accurate expanded oldNotes (T,X)
    unfold Net.accurate;decide
  rw [Net.agrees]
  change Net.track expanded oldNotes (T,X) twoOpen = onHand
  rw [Net.track,if_pos (by decide)]
  exact lastBreak.2.2.2.2

theorem sameReader (u : Bool) (l : Script G) (go : (keptNet u).running l) :
    (Net.blank root).agrees ∅ (incoming ++ firstAction u :: l)
      (traceNotes onHand (retained u) l) := by
  apply Net.combine upToFirst
  have init : (Net.blank root).after incoming = openNet := fromRoot
  rw [init,Net.agrees]
  have a : Sound twoOpen := by
    rw [← two_replies.2.1,← actual_competition.2]
    exact live_act (live_path (empty_links _) _) _
  obtain ⟨_,k,_,no,absent⟩ := stillHere u
  refine ⟨fun _ => iff_of_false ?_ absent,?_⟩
  · exact fun m => m.elim (fun c => absent (inside a _ c)) no
  have ready := (actual_first u).1.2
  have b : Net.track openNet.site onHand (firstAction u) (keptNet u).site = onHand := by
    rw [(atFirst u).1]
    change Net.track twoOpen onHand (firstAction u) (retained u) = onHand
    rw [Net.track,if_pos ready,k]
  change (keptNet u).agrees (Net.track openNet.site onHand (firstAction u) (keptNet u).site) l _
  rw [b,← (atFirst u).1]
  refine Net.laterRead (openPart u).1 go ?_ ?_
  · rw [(atFirst u).1]
    cases u <;> simp only [Sound,Has] <;> decide
  rw [(atFirst u).1]
  exact (allTheWay u l).2.2 go

theorem completeRun (u : Bool) (l : Script G) (stop : (keptNet u).finished l) :
    let done := (Net.blank root).execute ∅ (incoming ++ firstAction u :: l)
    done.1.quiet ∧ done.1.site.here = finalSet true ∪ finalSet false ∧
    done.2 = traceNotes onHand (retained u) l := by
  dsimp only
  have init : (Net.blank root).after incoming = openNet := fromRoot
  rw [Net.executeAsRead (sameReader u l stop.1),Net.afterAppend,init,Net.after]
  exact ⟨stop.2,(actualEffects u stop).2.2.2.1,rfl⟩

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
