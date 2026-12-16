import ReadingWhileWaiting
import FromAnEmptyRecord

/-! The same physical history gives usable records to the two partners. The earlier silent case, the selective case and the original need no external lookup on any active path. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def prospects (s : Site) (u : Bool) := waitingFor s (secondAction u)

def adequate (s : Site) (c : Finset (Call G)) :=
  supported s onHand c ∧ mayLose s c {X,W} ∧ separated c {X,W}

instance (s : Site) (c : Finset (Call G)) : Decidable (adequate s c) := by
  unfold adequate
  have dec : Decidable (supported s onHand c) :=
    decidable_of_iff (held s onHand ∧ Returns.correct s onHand c ∧ single c)
      ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.valid,h.readings,h.same⟩⟩
  infer_instance

theorem comparison (u : Bool) :
    adequate (leftAfter u) (prospects (leftAfter u) u) ∧
    adequate (selectiveAt u) (prospects (selectiveAt u) u) ∧
    adequate (retained u) (prospects (selectiveAt u) u) ∧
    ¬ single (prospects (retained u) u) := by
  cases u <;> decide

theorem alongEither {u : Bool} {s : Site} {l : Script G}
    (w : Pending s (secondAction u) (delayed u)) (sound : Sound s)
    (ok : adequate s (prospects s u)) (h : Ties.Local s l) :
    readThrough s onHand l ∧ useRecords s onHand l = (sceneAfter s l,traceNotes onHand s l) := by
  have p : availableLater s (prospects s u) := .inr ⟨_,_,w,rfl⟩
  have r := alwaysRight (followsList p h) sound ok.1 ok.2.1 ok.2.2
  exact ⟨r,realizes h r⟩

theorem allTheWay (u : Bool) (l : Script G) :
    (Ties.Local (leftAfter u) l → readThrough (leftAfter u) onHand l) ∧
    (Ties.Local (selectiveAt u) l → readThrough (selectiveAt u) onHand l) ∧
    ((keptNet u).running l → readThrough (retained u) onHand l) := by
  have s : Sound (leftAfter u) ∧ Sound (selectiveAt u) ∧ Sound (retained u) := by
    cases u <;> simp only [Sound,Has] <;> decide
  obtain ⟨a,b,c,_⟩ := comparison u
  refine ⟨fun h => (alongEither (can_be_delayed u).1 s.1 a h).1,
    fun h => (alongEither (waiting u).1 s.2.1 b h).1,?_⟩
  intro h
  obtain ⟨g,v⟩ := openPart u
  have p : availableLater (keptNet u).openSite (prospects (selectiveAt u) u) := by
    rw [v]
    exact .inr ⟨_,_,(waiting u).1,rfl⟩
  have go := alongTheMarks g p h
  rw [(atFirst u).1] at go
  exact alwaysRight go s.2.2 c.1 c.2.1 c.2.2

theorem fromBlank (u : Bool) (l : Script G) (run : openNet.running (firstAction u :: l)) :
    let b := traceNotes ∅ root (past ++ supplement ++ [(T,X)])
    let t := (keptNet u).site
    let r := revise b twoOpen (firstAction u) t
    (readPair b (firstAction u) ↔ child (firstAction u) ∈ twoOpen.here) ∧
    readThrough t r l ∧ useRecords t r l = (((keptNet u).after l).site,traceNotes r t l) := by
  obtain ⟨_,first,_,no,absent⟩ := stillHere u
  have rest : (keptNet u).running l := run.2
  have good := (allTheWay u l).2.2 rest
  obtain ⟨_,_,go,k⟩ := Net.afterEach (openPart u).1 rest
  rw [(atFirst u).1] at go k
  dsimp only
  rw [earlierNotices,(atFirst u).1,first,k]
  exact ⟨iff_of_false no absent,good,realizes go good⟩

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
