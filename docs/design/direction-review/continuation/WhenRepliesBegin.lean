import TwoTestsForAllRounds

/-!
Use two of the original 1,008 schedules. Both serve their old purpose.
The passive reports agree even after adding the new memory. But deploying
the rule throughout the history changes one of the reports it will rely on.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open Composite Finset
open JointDecision.Attempts.Futures.Handoff
open Four Four.Local
set_option maxRecDepth 4096

def earlier := making ++ Shared.arrange 3 1 1 1
def recorded := earlier.foldl write origin
def used := earlier.foldl act origin

theorem original (es : List Shared.Event) :
    Shared.handlesAll (run source Shared.prior) (Shared.bare source Shared.prior) es ∧
    Shared.handlesAll (run source earlier) (Shared.bare source earlier) es :=
  ⟨Shared.fromTheBeginning 3 1 (le_rfl : (0 : Fin 6) ≤ 0) es,
   Shared.fromTheBeginning 3 1 (le_rfl : (1 : Fin 6) ≤ 1) es⟩

set_option maxHeartbeats 4000000 in
theorem sameReports :
    earlier = making ++ [(h,g),(a,h),(e,d),(key 3,g),(key 3,g),(h,key 3),(h,key 3)] ∧
    Live source earlier ∧ run source earlier = run source Shared.prior ∧
    recorded.scene.stock = initial.scene.stock ∧
    (∀ i ∈ initial.scene.stock, Shared.bare source earlier i = Shared.bare source Shared.prior i ∧
      read recorded i = read initial i) := by
  refine ⟨by decide,?_,by decide,by decide,by decide +kernel⟩
  rw [earlier,live_append]
  refine ⟨encountered.1,?_⟩
  have suffix : Shared.arrange 3 1 1 1 =
      [(h,g),(a,h),(e,d),(key 3,g),(key 3,g),(h,key 3),(h,key 3)] := by decide
  rw [suffix,encountered.2.1]
  simp only [Live]
  decide

set_option maxHeartbeats 2500000 in
theorem afterRecording (rounds : List Round) : works recorded rounds := by
  apply continueFrom
  constructor
  · constructor <;> decide
  · decide

def firstEleven := earlier.take 11
def started := firstEleven.foldl act origin
def atF (s : Net) := (copies 0).foldl act s

set_option maxHeartbeats 4000000 in
theorem earlyReply :
    v ∉ (act (atF used) (c,f)).scene.stock ∧
    quiet origin firstEleven = true ∧ earlier[11]? = some (a,h) ∧
    enabled started.scene.stock a h ∧ answer started (a,h) = true ∧
    quiet (act started (a,h)) (earlier.drop 12) = true ∧
    used.scene.stock = initial.scene.stock.erase v ∧
    quiet used (copies 0) = true ∧ (atF used).scene.stock = used.scene.stock ∧
    enabled (atF used).scene.stock c f ∧
    read (atF used) f = read (atF initial) f ∧
    (read (atF used) c).out = (read (atF initial) c).out ∧
    answer (atF used) (c,f) = true ∧
    v ∈ (write (atF used) (c,f)).scene.stock := by
  decide +kernel

theorem recovered {s : Net} (ok : works s [([],0)]) :
    v ∈ (act (atF s) (c,f)).scene.stock := by
  rw [works] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,result,_⟩ := ok
  change v ∈ ((script ([],0)).foldl act s).scene.stock
  rw [result]
  exact mem_insert_self ..

theorem deployment :
    (∀ r, works (Shared.prior.foldl act origin) r) ∧
    (∀ r, works recorded r) ∧ ¬ works used [([],0)] := by
  refine ⟨unbroken,afterRecording,?_⟩
  exact fun ok => earlyReply.1 (recovered ok)

/-- To use a pre-existing history without changing it by any early
response, check for those responses along that actual history as well as
the two tests at its endpoint. Neither test alone screens for early acts. -/
theorem fromStartOrLater (s : Net) (L : Script M) :
    (quiet s L = true ∧ ∀ r, works (L.foldl act s) r) ↔
    quiet s L = true ∧ works (L.foldl write s) [([.first],0)] ∧
      works (L.foldl write s) [([.second],0)] := by
  by_cases q : quiet s L = true
  · rw [withoutReply q,twoTests]
  simp [q]

end ContinuationChoice.Encounter.Field.Renew
