import OtherWrite
import SignalDeadline

/-!
# Where a difference can still inform a write

A prewired controller at each candidate site receives the phase from tick 1.
At tick 2 both possible senders for the left writer sample, before knowing
which one is needed. The two enabled writers use local readings at tick 3.
No message about placement is sent to the right writer. There is no final
arbiter transmitting a list. The list records simultaneous paid actions.

At tick 5 a new reader can request another fixed pair of samples. At tick 6
the reader can draw one actual light from the new group. The test asks
whether the undrawn orbit is recovered at tick 7, at every integer.
-/

namespace DistributedReturn

open Dao.Core.LocalRegeneration ReturnSupport PlacementTable OtherWrite SignalDeadline

def v (b : Bool) : Int := if b then -8 else -9
def outlet (b : Bool) : Int := if b then -9 else -8
def phase (one : State) : Bool := !(one (-5))

theorem phaseCorrect (b : Bool) : phase (first b) = b := by cases b <;> rfl

/-- All distances are for one-way, preset, noiseless links. The two candidate
senders need no phase information. A fresh reader receives phase independently
of the placement, loss, receipts or decisions. -/
theorem inTime (b : Bool) :
    Reaches 2 (-5) (u b) ∧ Reaches 2 (-5) (v b) ∧
    Reaches 1 (v b - 2) (v b) ∧ Reaches 5 (-5) (outlet b) ∧
    Reaches 1 (outlet b - 2) (outlet b) := by
  cases b <;> decide

def writes (one two three : State) : List Int :=
  let b := phase one
  (if three (v b) || two (v b - 2) then [] else [v b]) ++
  (if three (u b) then [] else [u b])

def localWrites (b right : Bool) (p : Fin 3) : List Int :=
  writes (first b) (atTwo b right (center p)) (tick3 b right p)

theorem realized (b right : Bool) (p : Fin 3) :
    localWrites b right p = efficient b p := by
  unfold localWrites writes
  rw [phaseCorrect]
  dsimp only
  rw [thirdEq b right p, thirdEq b right p]
  revert p
  apply placements <;> cases b <;> cases right <;> rfl

def five (b right : Bool) (p : Fin 3) := fifth b right p (localWrites b right p)

def six (b right : Bool) (p : Fin 3) (side : Bool) :=
  step (cut (five b right p) (point b side))

theorem optimal (b right : Bool) (p : Fin 3) (side : Bool) :
    withstands b right p (localWrites b right p) side ∧
    Same (six b right p side) (goal b p) ∧
    ∀ xs, (∀ s, withstands b right p xs s) → (localWrites b right p).length ≤ xs.length := by
  unfold six five
  rw [realized, efficientLength]
  have e := efficientExact b right p side
  exact ⟨e.1, e.2, fun xs ok => (budgetIff b right p _).mp ⟨xs, Nat.le_refl _, ok⟩⟩

/-- The illuminated outlet itself does not reveal whether it can be used. -/
def CanDraw (s : State) (x : Int) : Prop :=
  s x = true ∧ Same (step (cut s x)) (step s)

def report (b right : Bool) (p : Fin 3) : Bool := five b right p (outlet b - 2)

private theorem fiveEq (b right : Bool) (p : Fin 3) : Same (five b right p) (goal (!b) p) := by
  unfold five
  rw [realized]
  exact efficientFifth b right p

theorem reportIff (b right : Bool) (p : Fin 3) : report b right p = true ↔ p = B := by
  unfold report
  rw [fiveEq b right p]
  unfold goal light
  rw [secondEq]
  revert p
  apply placements <;> cases b <;> decide

private theorem compareCut {s t : State} (h : Same s t) (k : Int) :
    Same (step (cut s k)) (step (cut t k)) := by
  apply Same.step
  intro i
  unfold cut
  rw [h]

/-- The same local group appears in all three placements. Its outer neighbour
in B is what replaces the missing vote. -/
theorem drawIff (b right : Bool) (p : Fin 3) (side : Bool) :
    six b right p side (outlet b) = true ∧
    (CanDraw (six b right p side) (outlet b) ↔ p = B) := by
  let t := light (second b p) (if b then [-9,-6] else [-8,-7])
  have h : Same (six b right p side) t := by
    apply (optimal b right p side).2.1.trans
    intro i
    unfold t goal light
    rw [secondEq]
  have live : six b right p side (outlet b) = true := by
    apply (h _).trans
    unfold t
    clear h t
    revert p
    apply placements <;> cases b <;> rfl
  refine ⟨live, ?_, fun eq => ⟨live, ?_⟩⟩
  · intro ok
    have e := ((compareCut h (outlet b)).symm.trans (ok.2.trans h.step)) (v b)
    unfold t at e
    revert e
    clear h live ok t
    revert p
    apply placements <;> cases b <;> intro e
    all_goals first | rfl | exact Bool.noConfusion e
  · apply (compareCut h _).trans
    apply Same.trans _ h.step.symm
    apply checkFour
    unfold t
    rw [eq]
    cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem handoff (b right : Bool) (p : Fin 3) (side : Bool) :
    report b right p = true ↔ CanDraw (six b right p side) (outlet b) :=
  (reportIff b right p).trans (drawIff b right p side).2.symm

/-! External credits, with no borrowing. One prepays the initial readings,
two are reserved at each writer. The left writer may spend its unused two on
the tick-5 service. No transfer from the right writer is assumed. -/

def order (consent b right : Bool) (p : Fin 3) : Bool :=
  consent && !(localWrites b right p).contains (v b)

def packet (consent b right : Bool) (p : Fin 3) : Option Bool :=
  if order consent b right p then some (report b right p) else none

def remaining (consent b right : Bool) (p : Fin 3) : Nat :=
  5 - (1 + 2 * (localWrites b right p).length + 2 * (order consent b right p).toNat)

theorem paid (consent b right : Bool) (p : Fin 3) :
    Reaches 2 (v b) (-10) ∧ Reaches 2 (v b) (-11) ∧
    1 + 2 * (localWrites b right p).length + 2 * (order consent b right p).toNat +
      remaining consent b right p = 5 := by
  unfold remaining order
  rw [realized]
  revert p
  apply placements <;> cases b <;> cases consent <;> exact ⟨by decide, by decide, rfl⟩

/-- False, missing and true are separate operational results. The opportunity
to buy the report is a saving. The ability to replace a drawn site is physical. -/
theorem receipts (b right : Bool) :
    packet true b right A = some false ∧ packet true b right B = some true ∧
    packet true b right C = none ∧
    remaining true b right A = 2 ∧ remaining true b right B = 0 ∧
    remaining true b right C = 0 ∧
    packet false b right B = none ∧ remaining false b right B = 2 := by
  have ha : report b right A = false := by
    cases h : report b right A with
    | false => rfl
    | true => exact False.elim (Nat.noConfusion (congrArg Fin.val ((reportIff _ _ _).mp h)))
  have hb := (reportIff b right B).mpr rfl
  unfold packet remaining order
  rw [realized, realized, realized, ha, hb]
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Remove just the supporting group at tick 6 after the positive message has
left. The outlet is still lit. The counterfactual compares against that same
modified world without the draw, so it cannot charge the draw for the removal. -/
def detach (b : Bool) (s : State) : State :=
  remove (if b then [-13,-10] else [-12,-11]) s

theorem stale (b right side : Bool) :
    let s := detach b (six b right B side)
    packet true b right B = some true ∧ s (outlet b) = true ∧ ¬ CanDraw s (outlet b) := by
  intro s
  have h : Same s (goal b A) := by
    let t := light (second b B) (if b then [-9,-6] else [-8,-7])
    have original : Same (six b right B side) t := by
      apply (optimal b right B side).2.1.trans
      intro i
      unfold t goal light
      rw [secondEq]
    apply (original.remove _).trans
    have target : Same (goal b A) (light (second b A) (if b then [-9,-6] else [-8,-7])) := by
      intro i
      unfold goal light
      rw [secondEq]
    apply Same.trans _ target.symm
    unfold t
    intro i
    cases b <;> match i with
      | .ofNat 0 | .ofNat 1 | .ofNat 2 | .ofNat 3 | .ofNat 4 | .ofNat 5
      | .ofNat 6 | .ofNat 7 | .ofNat 8 | .ofNat 9 | .ofNat (_+10)
      | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3
      | .negSucc 4 | .negSucc 5 | .negSucc 6 | .negSucc 7 | .negSucc 8
      | .negSucc 9 | .negSucc 10 | .negSucc 11 | .negSucc 12 | .negSucc (_+13) => rfl
  have e := h.trans (optimal b right A side).2.1.symm
  have live := (drawIff b right A side).1
  refine ⟨(receipts b right).2.1, (e _).trans live, fun good => ?_⟩
  have bad := (drawIff b right A side).2.mp
    ⟨live, (compareCut e.symm _).trans (good.2.trans e.step)⟩
  exact Nat.noConfusion (congrArg Fin.val bad)

/-- A schedule may decline or take a light at each tick. The observable
requirement includes every intermediate state and every actual draw. -/
def Tracks (p : Fin 3) (s : State) (b : Bool) : List Bool → Prop
  | [] => Same s (goal b p)
  | take :: rest =>
    Same s (goal b p) ∧ (take = true → s (outlet b) = true) ∧
    Tracks p (step (if take then cut s (outlet b) else s)) (!b) rest

private theorem keeps (plan : List Bool) (b : Bool) (s : State) (h : Same s (goal b B)) :
    Tracks B s b plan := by
  induction plan generalizing b s with
  | nil => exact h
  | cons take rest ih =>
    have eq := h.trans (optimal b false B false).2.1.symm
    have good := (drawIff b false B false).2.mpr rfl
    refine ⟨h, fun _ => (eq _).trans good.1, ih (!b) _ ?_⟩
    cases take with
    | false => exact h.step.trans (goalCycle b B)
    | true =>
      exact (compareCut eq (outlet b)).trans
        (good.2.trans ((optimal b false B false).2.1.step.trans (goalCycle b B)))

/-- Sharp for this outlet and the unperturbed continuation. One timely
positive packet enables any finite pattern, including a draw every tick.
A single immediate draw already separates B from the other two sites. -/
theorem repeatIff (b right : Bool) (p : Fin 3) (side : Bool) :
    (∀ plan, Tracks p (six b right p side) b plan) ↔ p = B := by
  have actual := (optimal b right p side).2.1
  constructor
  · intro all
    have now := all [true]
    exact (drawIff b right p side).2.mp
      ⟨now.2.1 rfl, Same.trans now.2.2 (actual.step.trans (goalCycle b p)).symm⟩
  · rintro rfl plan
    exact keeps plan _ _ actual

theorem paidHandoff (b right : Bool) (p : Fin 3) (side : Bool) :
    packet true b right p = some true ↔ ∀ plan, Tracks p (six b right p side) b plan := by
  apply Iff.trans _ (repeatIff b right p side).symm
  constructor
  · intro yes
    unfold packet at yes
    split at yes
    · exact (reportIff b right p).mp (Option.some.inj yes)
    · cases yes
  · rintro rfl
    exact (receipts b right).2.1

/-- A one-tick shift invalidates the guarantee. With the inner seed at B,
delete the left light at tick 4 instead of waiting for tick 5. At tick 5
site −5 is lost, and two steps return to the damaged state. -/
theorem earlyLoss (right : Bool) :
    let s := step (light (tick3 false right B) (localWrites false right B))
    let t := cut s (-4)
    s (-4) = true ∧ step s (-5) = true ∧ step t (-5) = false ∧ Same (step (step t)) t := by
  rw [realized]
  let s := step (light (tick3 false right B) (efficient false B))
  let r := sites [-12,-11,-8,-4,-3,0,1,6,9]
  let q := sites [-13,-10,-9,-2,-1,2,7,8]
  have h : Same s r := by
    have lit : Same (light (tick3 false right B) (efficient false B))
        (light (third false B) (efficient false B)) := by
      intro i
      unfold light
      rw [thirdEq false right B]
    apply lit.step.trans
    refine checked rfl ?_
    intro n
    match n with | 0 | 1 | 2 | 3 | _+4 => rfl
  have cutH : Same (cut s (-4)) (cut r (-4)) := by
    intro i
    unfold cut
    rw [h]
  have next : Same (step (cut r (-4))) q := by
    refine checked rfl ?_
    intro n
    match n with | 0 | 1 | 2 | 3 | _+4 => rfl
  have back : Same (step q) (cut r (-4)) := by
    refine checked rfl ?_
    intro n
    match n with | 0 | 1 | 2 | 3 | _+4 => rfl
  exact ⟨(h _).trans rfl, (h.step _).trans rfl, (cutH.step _).trans rfl,
    (cutH.step.trans next).step.trans (back.trans cutH.symm)⟩

/-- The original tick-3 sample, too late for the original writer, is taken
at precisely the next reader's tick-5 port. It can be stored locally for two
ticks, then sent to the outlet in one. Its validity depends on the intervening
protocol. A cached record does not survive the counterfactual in stale. -/
theorem reuse (b right : Bool) (p : Fin 3) (side : Bool) :
    target (tick3 b right p) - 4 = outlet b - 2 ∧
    Reaches 1 (outlet b - 2) (outlet b) ∧
    readLeft b right p = report b right p ∧
    (readLeft b right p = true ↔ ∀ plan, Tracks p (six b right p side) b plan) := by
  refine ⟨?_, (inTime b).2.2.2.2, ?_, (readLeftIff b right p).trans (repeatIff b right p side).symm⟩
  · unfold target
    rw [thirdEq b right p]
    revert p
    apply placements <;> cases b <;> rfl
  · have e := (readLeftIff b right p).trans (reportIff b right p).symm
    cases h : readLeft b right p <;> cases k : report b right p
    · rfl
    · exact Bool.noConfusion (h.symm.trans (e.mpr k))
    · exact Bool.noConfusion (k.symm.trans (e.mp h))
    · rfl

#print axioms reuse
#print axioms earlyLoss
#print axioms repeatIff
#print axioms paidHandoff
#print axioms inTime
#print axioms realized
#print axioms optimal
#print axioms handoff
#print axioms paid
#print axioms receipts
#print axioms stale

end DistributedReturn
