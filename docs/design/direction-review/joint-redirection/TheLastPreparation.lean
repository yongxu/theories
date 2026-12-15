import MoreThanOneTrace

/-! Do not ask a reader for a joint decision. First make two
preparatory contacts. The response to the first one decides which
single local requirement matters on this run. The other bit is not
read during preparation. No promise is made on impossible inputs. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

def alternative := insert meeting stock

theorem fillLeft (sign : Bool) : fills stock (larger sign) alternative := by
  intro z h new
  rcases mem_insert.mp h with rfl|c
  · cases sign
    · exact ⟨sr 4,meeting,by decide,by decide,by decide⟩
    exact ⟨meeting,sr 4,by decide,by decide,by decide⟩
  have e := (mem_insert.mp c).resolve_right new
  subst z
  exact ⟨meeting,r 2,by cases sign <;> decide,by decide,by decide⟩

theorem fillRight (sign : Bool) : fills stock alternative (larger sign) := by
  intro z h new
  have e := (mem_insert.mp h).resolve_right new
  subst z
  exact ⟨r 2,bridge,by decide,by cases sign <;> decide,by decide⟩

theorem recover (sign : Bool) {g : State M} {n : ℕ} (old : within stock g n) :
    serves (larger sign) alternative g n := by
  obtain ⟨p,_,l,r⟩ := manyTraces (by cases sign <;> decide) (fillLeft sign) (fillRight sign) old
  exact ⟨p,l,r⟩

/-- The present direction can be guaranteed earlier than before. -/
theorem notMerelyPreserved (sign : Bool) :
    serves (larger sign) alternative {direction sign} 1 ∧
    ¬within stock {direction sign} 1 := by
  constructor
  · cases sign
    · exact ⟨fixed [(sr 4,meeting)],by decide,by decide⟩
    exact ⟨fixed [(meeting,sr 4)],by decide,by decide⟩
  rintro ⟨L,b,h⟩
  exact noFirst (by cases sign <;> decide) (by cases sign <;> decide)
    b (h (mem_singleton_self _))

def lastHit (sign : Bool) : Call M :=
  if sign then (sr 4,bridge) else (bridge,sr 4)

def lastMiss (fast : Bool) : Call M :=
  if fast then (sr (-1),r 6) else (sr (-1),r 4)

def localSend (sign fast : Bool) : Plan M :=
  .ask (sr 4) (r 2) (fixed [(sr (-1),r 6),lastHit sign])
    (fixed [(r 2,sr 6),lastMiss fast])

theorem asItHappens (sign fast : Bool) :
    path (startWith true) 3 (localSend sign fast) =
      [(sr 4,r 2),(sr (-1),r 6),lastHit sign] ∧
    path (startWith false) 3 (localSend sign fast) =
      [(sr 4,r 2),(r 2,sr 6),lastMiss fast] := by
  cases sign <;> cases fast <;> decide

theorem firstFeedback :
    enabled (startWith true) (sr 4) (r 2) ∧ ¬enabled (startWith false) (sr 4) (r 2) := by decide

def onMiss (fast : Bool) := if fast then enlarged else alternative

theorem delivered (sign fast : Bool) :
    finish (startWith true) 3 (localSend sign fast) = larger sign ∧
    finish (startWith false) 3 (localSend sign fast) = onMiss fast := by
  cases sign <;> cases fast <;> decide

/-- Both later choice procedures are allowed to depend on the
delivery convention. Here the first two attempts depend on the sign,
and an optional final one depends on the time request. -/
def localTake (sign fast old : Bool) : Plan M :=
  let z := direction sign
  let touch := if sign == old then (bridge,z) else (z,bridge)
  let clean := if old then
    if sign then (sr 4,bridge) else (bridge,sr 4)
    else if sign then (bridge,sr 6) else (sr 6,bridge)
  let miss := if old then (r 2,sr 6) else (sr 4,r 2)
  .ask touch.1 touch.2
    (fixed (clean :: if fast then [] else [(sr (-1),r 6)]))
    (fixed (miss :: if fast then [] else [(sr (-1),r 4)]))

theorem laterAction (sign fast : Bool) :
    action (larger sign) (onMiss fast) (localTake sign fast) (if fast then 2 else 3) := by
  cases fast
  · apply outcomes (l := startWith true) (r := startWith false)
    · unfold JointDecision.Attempts.Futures.drops;decide
    · unfold JointDecision.Attempts.Futures.drops;decide
    all_goals cases sign <;> decide
  apply outcomes (l := kept true) (r := kept false)
  · unfold JointDecision.Attempts.Futures.drops;decide
  · unfold JointDecision.Attempts.Futures.drops;decide
  all_goals cases sign <;> decide

def splitPlan (sign fast : Bool) : Decision := ⟨localSend sign fast,localTake sign fast⟩

open Classical in
noncomputable def usePositive (r : Terms) := decide (¬r (some true))

theorem availableSign {r : Terms} (valid : termsPossible r) (fast : deadline r = true) :
    ¬r (some (usePositive r)) := by
  have rush : r none := by simpa [deadline] using fast
  have no := (allThree r).mpr
  intro demanded
  apply no _ valid
  intro i
  cases i with
  | none => exact rush
  | some x =>
    by_cases yes : r (some true)
    · cases x
      · simpa [usePositive,yes] using demanded
      exact yes
    simp [usePositive,yes] at demanded

theorem chooseAsNeeded (r : Terms) :
    accepted r (splitPlan (usePositive r) (deadline r)) := by
  intro valid
  let sign := usePositive r
  let fast := deadline r
  have end1 : firstStock (splitPlan sign fast) = larger sign := (delivered sign fast).1
  have end2 : secondStock (splitPlan sign fast) = onMiss fast := (delivered sign fast).2
  unfold delivers
  rw [end1,end2]
  refine ⟨laterAction sign fast,?_⟩
  intro i asks g member
  by_cases speed : fast = true
  · have absent : ¬r (some sign) := availableSign valid speed
    have neq : i ≠ sign := fun eq => absent (eq ▸ asks)
    have opposite : (!i) = sign := by
      revert neq
      generalize sign = b
      cases i <;> cases b <;> decide
    rw [speed]
    exact (allUses sign g.property).mpr (fun h => member (opposite.symm ▸ h.1))
  rw [Bool.eq_false_iff.mpr speed]
  exact recover sign g.property

end InTime.Arrivals.Remainder
