import PlacementTable

/-!
# Changing the third write and holding the sites of the next loss fixed

At tick 3 the actor may light a list of sites. Each entry counts as a write,
even at a site already lit. The tests at tick 5 are alternative single cuts.
They use the pair's original phase, even if the writes change the reading at −3.
The chosen site must be lit and its deletion must leave the whole next state
unchanged relative to the same writes without that deletion.
-/

namespace OtherWrite

open Dao.Core.LocalRegeneration ReturnSupport PlacementTable

def point (b side : Bool) : Int :=
  if b then (if side then -3 else -4) else (if side then -2 else -5)

def alternate (b : Bool) : Int := if b then -6 else -3

def fifth (b right : Bool) (p : Fin 3) (xs : List Int) : State :=
  step (step (light (tick3 b right p) xs))

def withstands (b right : Bool) (p : Fin 3) (xs : List Int) (side : Bool) : Prop :=
  let s := fifth b right p xs
  let k := point b side
  s k = true ∧ Same (step (cut s k)) (step s)

private def sample (b : Bool) (p : Fin 3) (xs : List Int) : State :=
  step (step (light (third b p) xs))

private theorem sampleEq (b right : Bool) (p : Fin 3) (xs : List Int) :
    Same (fifth b right p xs) (sample b p xs) := by
  apply Same.step
  apply Same.step
  intro i
  unfold light
  rw [thirdEq b right p]

private theorem cutEq {s t : State} (h : Same s t) (k : Int) :
    Same (step (cut s k)) (step (cut t k)) := by
  apply Same.step
  intro i
  unfold cut
  rw [h]

private theorem verify {b right : Bool} {p : Fin 3} {xs : List Int} {side : Bool}
    (ok : let s := sample b p xs
          let k := point b side
          let r := step (cut s k)
          let t := step s
          s k = true ∧ r (k+2) = t (k+2) ∧ r (k+1) = t (k+1) ∧
          r (k-1) = t (k-1) ∧ r (k-2) = t (k-2)) :
    withstands b right p xs side := by
  have e := sampleEq b right p xs
  exact ⟨(e _).trans ok.1,
    (cutEq e _).trans ((checkFour _ _ ok.2).trans e.step.symm)⟩

private theorem miss {b right : Bool} {p : Fin 3} {xs : List Int} {side : Bool}
    (j : Int) (different : let s := sample b p xs
                           step (cut s (point b side)) j = false ∧ step s j = true) :
    ¬ Same (step (cut (fifth b right p xs) (point b side))) (step (fifth b right p xs)) := by
  have e := sampleEq b right p xs
  intro h
  have eq := (cutEq e _).symm.trans (h.trans e.step)
  exact Bool.noConfusion (different.1.symm.trans ((eq j).trans different.2))

/-- A single phase-dependent write handles the right cut for every placement. -/
theorem alternateRight (b right : Bool) (p : Fin 3) :
    withstands b right p [alternate b] true := by
  apply verify
  revert p
  apply placements <;> cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- At B and C the left site is lit too. Cutting it loses −6 or −3 at tick 6. -/
theorem alternateLeft (b right : Bool) (p : Fin 3) (far : p = B ∨ p = C) :
    let s := fifth b right p [alternate b]
    let k := point b false
    s k = true ∧ ¬ Same (step (cut s k)) (step s) := by
  refine ⟨(sampleEq b right p [alternate b] _).trans ?_, ?_⟩
  · rcases far with rfl | rfl <;> cases b <;> rfl
  · apply miss (alternate (!b))
    rcases far with rfl | rfl <;> cases b <;> exact ⟨rfl, rfl⟩

/-- The original phase-dependent target at B handles either cut. -/
theorem originalB (b right side : Bool) :
    withstands b right B [target (tick3 b right B)] side := by
  unfold target
  rw [thirdEq b right B]
  apply verify
  cases b <;> cases side <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- One fixed pair, requiring neither a placement record nor a phase reading. -/
theorem twoWrites (b right : Bool) (p : Fin 3) (side : Bool) :
    withstands b right p [-9,-6] side := by
  apply verify
  revert p
  apply placements <;> cases b <;> cases side <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Both instructions repeat existing lights in inner A. Elsewhere both add lights. -/
theorem beforeWrites (b right : Bool) (p : Fin 3) :
    let lit := decide (b = false ∧ p = A)
    tick3 b right p (-9) = lit ∧ tick3 b right p (-6) = lit := by
  dsimp only
  rw [thirdEq b right p, thirdEq b right p]
  revert p
  apply placements <;> cases b <;> exact ⟨rfl, rfl⟩

/-- Passing both tests leaves room for collateral changes. In the outer phase
the two writes light 0 at tick 6, including after either of the tested cuts. -/
theorem changesCenter (right : Bool) (p : Fin 3) (side : Bool) :
    step (fifth true right p []) 0 = false ∧
    step (cut (fifth true right p [-9,-6]) (point true side)) 0 = true := by
  rw [(twoWrites true right p side).2 0,
      (sampleEq true right p []).step 0, (sampleEq true right p [-9,-6]).step 0]
  revert p
  apply placements <;> exact ⟨rfl, rfl⟩

/-! A sharp lower bound even for an actor who knows the whole history. -/

/-- The left site at tick 5 only uses inputs at distance at most four at tick 3.
The two unbounded cases cover x ≥ 1 and x ≤ −10. Within the remaining interval
exactly three single writes light this site, for either initial phase. -/
theorem leftLitC (b right : Bool) (x : Int) :
    fifth b right C [x] (point b false) = true ↔
    x = alternate b ∨ x = point b false ∨ x = (if b then -7 else -6) := by
  have e : sample b C [x] (point b false) =
      decide (x = alternate b ∨ x = point b false ∨ x = (if b then -7 else -6)) := by
    cases b <;> match x with
      | .ofNat 0 | .ofNat (_+1) | .negSucc 0 | .negSucc 1 | .negSucc 2
      | .negSucc 3 | .negSucc 4 | .negSucc 5 | .negSucc 6 | .negSucc 7
      | .negSucc 8 | .negSucc (_+9) => rfl
  rw [sampleEq b right C [x], e]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- At C even the left test on its own cannot be passed with one write. -/
theorem noSingleC (b right : Bool) (x : Int) : ¬ withstands b right C [x] false := by
  rintro ⟨lit, ok⟩
  rcases (leftLitC b right x).mp lit with rfl | rfl | rfl
  · exact (alternateLeft b right C (.inr rfl)).2 ok
  · refine miss (if b then -5 else -4) ?_ ok
    cases b <;> exact ⟨rfl, rfl⟩
  · refine miss (if b then -5 else -4) ?_ ok
    cases b <;> exact ⟨rfl, rfl⟩

private theorem noWait (b right : Bool) (p : Fin 3) (far : p = B ∨ p = C) :
    ¬ withstands b right p [] false := by
  intro h
  have dark : sample b p [] (point b false) = false := by
    rcases far with rfl | rfl <;> cases b <;> rfl
  exact Bool.noConfusion (h.1.symm.trans ((sampleEq b right p [] _).trans dark))

/-- Minimum paid writes for the two alternative single losses: A needs zero,
B needs one, C needs two. The same list must serve both possible losses. -/
theorem budgetIff (b right : Bool) (p : Fin 3) (n : Nat) :
    (∃ xs : List Int, xs.length ≤ n ∧ ∀ side, withstands b right p xs side) ↔ p.val ≤ n := by
  revert p
  apply placements
  · refine ⟨fun _ => Nat.zero_le _, fun _ => ⟨[], Nat.zero_le _, ?_⟩⟩
    intro side
    apply verify
    cases b <;> cases side <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, fun enough => ⟨[target (tick3 b right B)], enough, originalB b right⟩⟩
    rintro ⟨xs, cost, ok⟩
    cases xs with
    | nil => exact False.elim (noWait b right B (.inl rfl) (ok false))
    | cons _ xs => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le xs.length)) cost
  · refine ⟨?_, fun enough => ⟨[-9,-6], enough, twoWrites b right C⟩⟩
    rintro ⟨xs, cost, ok⟩
    match xs with
    | [] => exact False.elim (noWait b right C (.inr rfl) (ok false))
    | [x] => exact False.elim (noSingleC b right x (ok false))
    | _ :: _ :: ys =>
      exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le ys.length))) cost

#print axioms alternateRight
#print axioms alternateLeft
#print axioms originalB
#print axioms twoWrites
#print axioms beforeWrites
#print axioms changesCenter
#print axioms leftLitC
#print axioms noSingleC
#print axioms budgetIff

/-! The phase-matched writes also restore a specific orbit on the whole line. -/

def pair (b : Bool) : List Int := if b then [-8,-7] else [-9,-6]

def efficient (b : Bool) (p : Fin 3) : List Int :=
  if p = A then [] else if p = B then [if b then -7 else -6] else pair b

theorem efficientLength (b : Bool) (p : Fin 3) : (efficient b p).length = p.val := by
  revert p
  apply placements <;> cases b <;> rfl

/-- The uncut tick-2 configuration with the group at −8 filled in.
At A the group was already present. -/
def goal (b : Bool) (p : Fin 3) : State :=
  light (tick2 b p) (if b then [-9,-6] else [-8,-7])

private def full (b : Bool) (p : Fin 3) : State :=
  light (second b p) (if b then [-9,-6] else [-8,-7])

private theorem goalEq (b : Bool) (p : Fin 3) : Same (goal b p) (full b p) := by
  intro i
  unfold goal full light
  rw [secondEq b p]

private theorem fullStep (b : Bool) (p : Fin 3) : Same (step (full b p)) (full (!b) p) := by
  revert p
  apply placements <;> cases b <;> refine checked rfl ?_ <;> intro n <;>
    match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

/-- After tick 6 the two phases alternate without any further writes. -/
theorem goalCycle (b : Bool) (p : Fin 3) : Same (step (goal b p)) (goal (!b) p) :=
  (goalEq b p).step.trans ((fullStep b p).trans (goalEq (!b) p).symm)

private theorem fullCut (b : Bool) (p : Fin 3) (side : Bool) :
    let s := full (!b) p
    let k := point b side
    s k = true ∧ Same (step (cut s k)) (step s) := by
  refine ⟨?_, checkFour _ _ ?_⟩
  · revert p
    apply placements <;> cases b <;> cases side <;> rfl
  · revert p
    apply placements <;> cases b <;> cases side <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem finish {b right : Bool} {p : Fin 3} {xs : List Int} (side : Bool)
    (h : Same (fifth b right p xs) (full (!b) p)) :
    withstands b right p xs side ∧
    Same (step (cut (fifth b right p xs) (point b side))) (goal b p) := by
  have ok := fullCut b p side
  have next := (cutEq h _).trans ok.2
  have back : Same (step (full (!b) p)) (full b p) := by
    cases b <;> exact fullStep _ _
  exact ⟨⟨(h _).trans ok.1, next.trans h.step.symm⟩, next.trans (back.trans (goalEq b p).symm)⟩

/-- With phase information alone two writes achieve both cut tests
and the entire target state, even if the actor has no placement record. -/
theorem pairExact (b right : Bool) (p : Fin 3) (side : Bool) :
    withstands b right p (pair b) side ∧
    Same (step (cut (fifth b right p (pair b)) (point b side))) (goal b p) := by
  have four : Same (step (light (third b p) (pair b))) (full b p) := by
    revert p
    apply placements <;> cases b <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl
  exact finish side ((sampleEq b right p (pair b)).trans (four.step.trans (fullStep b p)))

/-- The single write at B leaves a gap at tick 4. The next step fills it. -/
private def fourthB (b : Bool) : State :=
  if b then sites [-13,-10,-9,-5,-2,-1,2,7,8] else sites [-12,-11,-8,-4,-3,0,1,6,9]

/-- Tick 5 already has the complete group, in the opposite phase to tick 6. -/
theorem efficientFifth (b right : Bool) (p : Fin 3) :
    Same (fifth b right p (efficient b p)) (goal (!b) p) := by
  have four : Same (step (light (third b p) (efficient b p)))
      (if p = B then fourthB b else full b p) := by
    revert p
    apply placements <;> cases b <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl
  have five : Same (step (if p = B then fourthB b else full b p)) (full (!b) p) := by
    by_cases middle : p = B
    · rw [if_pos middle, middle]
      cases b <;> refine checked rfl ?_ <;> intro n <;>
        match n with | 0 | 1 | 2 | _+3 => rfl
    · rw [if_neg middle]
      exact fullStep b p
  exact (sampleEq b right p (efficient b p)).trans
    (four.step.trans (five.trans (goalEq (!b) p).symm))

/-- The same target is attainable at the minimum cost from budgetIff. -/
theorem efficientExact (b right : Bool) (p : Fin 3) (side : Bool) :
    withstands b right p (efficient b p) side ∧
    Same (step (cut (fifth b right p (efficient b p)) (point b side))) (goal b p) :=
  finish side ((efficientFifth b right p).trans (goalEq (!b) p))

#print axioms efficientLength
#print axioms goalCycle
#print axioms pairExact
#print axioms efficientFifth
#print axioms efficientExact

end OtherWrite
