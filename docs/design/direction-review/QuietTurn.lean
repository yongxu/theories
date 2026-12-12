import LookCost

/-!
Two lines advance together. The next contact must go to A or to a willing B.
A's forecast is due before hitting A. Diverting to B must keep B's right
light on at inspection. This contract and the routing are assumptions.
-/
namespace QuietTurn
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open LearnContact CarryContact ContactChecks PaidLook LookCost

-- Tick 1: A waits (startAt false), B takes a contact and may write once.
-- Tick 2: A's event is hidden; B waits. s always denotes B *after tick 1*.
def hand (p write : Bool) :=
  let t := hit (fresh p)
  if write then renew t else t

private theorem kept (p w : Bool) : Same (hand p w) (base (!w) (!p)) := by
  have h : Same (hit (fresh p)) (used false (!p)) := (strikes p).1
  cases w
  · exact h
  · exact ((oneWrite h).2.2 _).mpr rfl

-- Tick 3: if routed to B, inspect immediately, or allow one restoring
-- write when dark before inspecting. No extra tick or write on A.
def finish (patch : Bool) (s : State) :=
  let t := hit (step s)
  if patch && !right t then renew t else t

def takes (patch willing : Bool) (s : State) :=
  willing && right (finish patch s)

private theorem rested (p w : Bool) : Same (step (hand p w)) (base (!w) p) := by
  apply (kept p w).step.trans
  have h := cycles (!p)
  rw [Bool.not_not] at h
  cases w
  · exact h.2.1
  · exact h.1

private theorem afterHit (p w : Bool) :
    Same (hit (step (hand p w))) (used (!w) (!p)) := by
  apply ((rested p w).remove [1,2]).step.trans
  cases w
  · exact (strikes p).2.1
  · exact (strikes p).1

theorem capacity (p w patch willing : Bool) :
    takes patch willing (hand p w) = (willing && (patch || w)) := by
  have h := afterHit p w
  have lit : right (hit (step (hand p w))) = w := by
    unfold right
    rw [h 1,h 2]
    cases w <;> cases p <;> rfl
  have restored : right (renew (hit (step (hand p w)))) = true := by
    have j := ((oneWrite h).2.2 _).mpr rfl
    unfold renew right
    rw [j 1,j 2]
    cases w <;> cases p <;> rfl
  unfold takes
  apply congrArg (fun b => willing && b)
  unfold finish
  dsimp only
  rw [lit]
  split
  · rw [restored]
    revert ‹_ = true›
    cases patch <;> cases w <;> decide
  · rw [lit]
    revert ‹¬ _ = true›
    cases patch <;> cases w <;> decide

-- The input to B consists of its own two photographs. The intervening
-- event channel is constant. It carries no information about A.
def input (s : State) := view false s false

theorem photos (p w : Bool) :
    input (hand p w) = (true,w && p,false,true,w && !p,false) := by
  have h := kept p w
  have j := rested p w
  change (right (hand p w),hand p w 3,false,right (step (hand p w)),
    step (hand p w) 3,false) = _
  unfold right
  rw [h 1,h 2,h 3,j 1,j 2,j 3]
  cases p <;> cases w <;> rfl

def now (a p w : Bool) :=
  (see (startAt false) (a,0), photo (step (hand p w)))

theorem indistinguishable (a w : Bool) :
    now a true w = ((true,true,false),true,false) ∧
    takes false true (hand true w) = w ∧
    truth (startAt false) (a,0) = !a := by
  have b := congrArg (fun v : Panel => (v.2.2.2.1,v.2.2.2.2.1)) (photos true w)
  have same : photo (step (hand true w)) = (true,false) := by
    apply Eq.trans b
    cases w <;> rfl
  have first : see (startAt false) (false,0) = (true,true,false) :=
    congrArg (fun rows : Log => (rows.headD ((false,false,false),false)).1) ledger.1
  refine ⟨?_,capacity true w false true,?_⟩
  · unfold now
    rw [same]
    cases a
    · rw [first]
    · rw [← twins.1,first]
  · cases a
    · exact twins.2.1
    · exact twins.2.2

-- Unprotected calibration on independent replays. B observes its own
-- post-contact light, including a real failure. No legal refusal is
-- labelled as a failed contact.
def sample (patch p w : Bool) : Receipt :=
  (input (hand p w),right (finish patch (hand p w)))

theorem feedbackAt (patch p w : Bool) :
    sample patch p w = ((true,w && p,false,true,w && !p,false),patch || w) := by
  have k : right (finish patch (hand p w)) = (patch || w) :=
    capacity p w patch true
  unfold sample
  rw [photos,k]

def trials (patch : Bool) :=
  [sample patch false false,sample patch true true,sample patch false true]

theorem fit :
    learn (trials false) = some [[(.oldSide,true)],[(.nowSide,true)]] ∧
    learn (trials true) = some [[],[],[]] := by
  unfold trials
  rw [feedbackAt,feedbackAt,feedbackAt,feedbackAt,feedbackAt,feedbackAt]
  exact ⟨rfl,rfl⟩

-- Even one changed receipt contradicts the old unlabelled regime.
theorem conflict : learn (trials false ++ [sample true false false]) = none := by
  unfold trials
  rw [feedbackAt,feedbackAt,feedbackAt,feedbackAt]
  rfl

def localFit (rows : List Receipt) (s : State) :=
  predict ((learn rows).getD []) (input s)

theorem transfer (s : State) :
    localFit (trials false) s = boot false s false ∧
    localFit (trials false) s = (s 3 || step s 3) := by
  unfold localFit boot
  rw [fit.1,formula]
  change predict [[(.oldSide,true)],[(.nowSide,true)]] (input s) =
    ((s 3 && true) || step s 3) ∧ _
  unfold input view panel
  change predict _ (right s,s 3,false,right (step s),step s 3,false) = _ ∧
    predict _ (right s,s 3,false,right (step s),step s 3,false) = _
  cases s 3 <;> cases step s 3 <;> exact ⟨rfl,rfl⟩

theorem correct (patch p w willing : Bool) :
    (willing && localFit (trials patch) (hand p w)) = takes patch willing (hand p w) := by
  rw [capacity]
  unfold localFit
  rw [photos]
  cases patch
  · rw [fit.1]
    cases p <;> cases w <;> rfl
  · rw [fit.2]
    rfl

-- The routing decision reads B's fitted rule, consent and the request.
-- Only the *execution* of a diversion consults the repair regime. A's
-- reply to a refused request is none. The due contact still goes to A.
def runTurn (rows : List Receipt) (patch willing ask : Bool) (s t : State) :
    Option Bool × State × State :=
  if ask && (willing && localFit rows s) then
    (some (boot false t false),step t,finish patch s)
  else (none,hit t,step (step s))

theorem served (patch p w willing a : Bool) :
    let s := hand p w
    let x := startAt false
    let g := (a,0)
    let t := travel x.1 g
    let z := runTurn (trials patch) patch willing true s t
    z.1 = answer ⟨takes patch willing s,1,4,2⟩ x g .check ∧
    (takes patch willing s = true →
      z.1 = some (truth x g) ∧ z.2.1 = step t ∧ right z.2.2 = true) ∧
    (takes patch willing s = false →
      z.1 = none ∧ z.2 = (hit t, step (step s))) := by
  dsimp only
  unfold runTurn answer
  rw [correct]
  cases h : takes patch willing (hand p w) with
  | false => exact ⟨rfl,(fun bad => nomatch bad),fun _ => ⟨rfl,rfl⟩⟩
  | true =>
    have lit : right (finish patch (hand p w)) = true := by
      cases willing
      · exact Bool.noConfusion h
      · exact h
    exact ⟨rfl,fun _ => ⟨congrArg some (resync (valid false).1 false (a,0)).1,rfl,lit⟩,
      fun bad => nomatch bad⟩

-- Even a complete log of outcomes of the old choices misses this change.
theorem unchanged (p w willing ask : Bool) (t : State) :
    let old := trials false
    let s := hand p w
    runTurn old true willing ask s t = runTurn old false willing ask s t := by
  dsimp only
  unfold runTurn
  rw [correct,capacity]
  have light : right (hit (step (hand p w))) = w := capacity p w false true
  unfold finish
  dsimp only
  rw [light]
  cases w <;> cases ask <;> cases willing <;> rfl

theorem missed (p : Bool) (t : State) :
    let s := hand p false
    (runTurn (trials false) true true true s t).1 = none ∧
    (runTurn (trials true) true true true s t).1 = some (boot false t false) ∧
    right (finish true s) = true := by
  dsimp only
  unfold runTurn
  rw [correct,correct,capacity,capacity]
  exact ⟨rfl,rfl,capacity p false true true⟩

-- The client can ask on every ambiguous view. At the original prices
-- even a client who knew the answer to the request in advance would
-- get the very same reply and pay the same bill, for each history.
theorem sameBill (room : Bool) (x : Past) (g : GapStep) :
    let t : Terms := ⟨room,1,4,2⟩
    let v := see x g
    let ask := fixed exampleTerms v
    let informed := fromData t v
    answer t x g ask = answer t x g informed ∧
    bill t x g ask = bill t x g informed := by
  dsimp only
  rw [tie]
  unfold fixed
  cases room <;> cases risk (see x g) <;> exact ⟨rfl,rfl⟩

-- Reverse the wrong/decline prices. No single deterministic action
-- minimizes both conditional worst losses on the common ambiguous view.
theorem pricesMatter :
    let v : View := (true,true,false)
    ¬ ∃ a, (∀ b, worst ⟨true,1,2,4⟩ v a ≤ worst ⟨true,1,2,4⟩ v b) ∧
           (∀ b, worst ⟨false,1,2,4⟩ v a ≤ worst ⟨false,1,2,4⟩ v b) := by
  dsimp only
  rintro ⟨a,yes,no⟩
  cases a
  · exact (by decide : ¬ 2 ≤ 1) (yes .check)
  · exact (by decide : ¬ 4 ≤ 2) (no .retain)
  · exact (by decide : ¬ 4 ≤ 1) (yes .check)

#print axioms capacity
#print axioms photos
#print axioms indistinguishable
#print axioms feedbackAt
#print axioms fit
#print axioms conflict
#print axioms transfer
#print axioms correct
#print axioms served
#print axioms unchanged
#print axioms missed
#print axioms sameBill
#print axioms pricesMatter
end QuietTurn
