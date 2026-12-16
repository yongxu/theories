import ReturnSupport

/-!
# Which reading predicts recovery, and which predicts the effect of a write?

Placements 0, 1, 2 are A, B, C. The first cut may remove either member of the
pair centred at −4. The second cut removes its right member after two more ticks.
Each comparison uses the whole line one tick after the cut, with that cut alone
omitted on the comparison path.
-/

namespace PlacementTable

open Dao.Core.LocalRegeneration ReturnSupport

-- The three indices are definitionally 0, 1, 2. Giving the bounds directly
-- avoids a dependency on propext from the modular reduction of Fin numerals.
abbrev A : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
abbrev B : Fin 3 := ⟨1, Nat.succ_le_succ (Nat.le_succ 1)⟩
abbrev C : Fin 3 := ⟨2, Nat.le_refl 3⟩

def center (p : Fin 3) : Int := -8 - 4 * Int.ofNat p.val

def tick2 (b : Bool) (p : Fin 3) : State := placeAt b (center p)

private def afterCut (s : State) (right : Bool) := step (cut s (lost s right))

def tick3 (b right : Bool) (p : Fin 3) : State := afterCut (tick2 b p) right

def recovered (b right : Bool) (p : Fin 3) : Prop :=
  Same (tick3 b right p) (step (tick2 b p))

def readU (b right : Bool) (p : Fin 3) : Bool :=
  let s := tick3 b right p
  s (target s)

def readLeft (b right : Bool) (p : Fin 3) : Bool :=
  let s := tick3 b right p
  s (target s - 4)

private def advance (s : State) (act : Bool) : State :=
  step (step (if act then light s [target s] else s))

def tick5 (b right : Bool) (p : Fin 3) (act : Bool) := advance (tick3 b right p) act

def success (b right : Bool) (p : Fin 3) (act : Bool) : Prop :=
  let s := tick5 b right p act
  Same (afterCut s true) (step s)

/-! Reduce the whole-line question to the four votes that can change. -/

private def four (s : State) (right : Bool) : Bool :=
  let k := lost s right
  let r := afterCut s right
  let t := step s
  decide (r (k+2) = t (k+2) ∧ r (k+1) = t (k+1) ∧
          r (k-1) = t (k-1) ∧ r (k-2) = t (k-2))

private theorem cutSame {s t : State} (h : Same s t) (right : Bool) :
    Same (afterCut s right) (afterCut t right) := by
  apply Same.step
  intro i
  unfold cut lost
  rw [h, h]

private theorem resultAt {s t : State} (h : Same s t) (right : Bool)
    {P : Prop} [Decidable P]
    (cert : t (lost t right) = true ∧ four t right = decide P) :
    s (lost s right) = true ∧ (Same (afterCut s right) (step s) ↔ P) := by
  have e : lost s right = lost t right := by unfold lost; rw [h]
  refine ⟨(h _).trans (e.symm ▸ cert.1), ?_⟩
  have eq := cutSame h right
  constructor
  · intro same
    have all := eq.symm.trans (same.trans h.step)
    have ok : four t right = true := decide_eq_true ⟨all _, all _, all _, all _⟩
    exact of_decide_eq_true (cert.2.symm.trans ok)
  · intro good
    have ok : four t right = true := cert.2.trans (decide_eq_true good)
    have all : Same (afterCut t right) (step t) :=
      checkFour t (lost t right) (of_decide_eq_true ok)
    exact eq.trans (all.trans h.step.symm)

theorem placements {Q : Fin 3 → Prop} (a : Q A) (b : Q B) (c : Q C) :
    ∀ p, Q p := by
  rintro ⟨n, h⟩
  match n with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | n+3 =>
    exact False.elim (Nat.not_succ_le_zero n
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))

/-! Check the intermediate states independently on the whole line. -/

private def beforePlacement (b : Bool) : State :=
  if b then sites [-5,-2,-1,2,7,8] else sites [-4,-3,0,1,6,9]

private theorem beforeEq (b : Bool) : Same (step (first b)) (beforePlacement b) := by
  let probe := step (light (seed b) [-5])
  let next := if b then sites [-3,0,1,6,9] else sites [-1,2,7,8]
  have h : Same probe next := by
    cases b <;> exact checked rfl (fun _ => rfl)
  have written : Same (first b) (light next (if next (-3) then [-4] else [-5,-2])) := by
    intro i
    change light probe (if probe (-3) then [-4] else [-5,-2]) i = _
    unfold light
    rw [h i, h (-3)]
  apply written.step.trans
  cases b <;> exact checked rfl (fun _ => rfl)

def second (b : Bool) (p : Fin 3) : State :=
  let s := beforePlacement b
  let c := center p
  light s (if s (-3) then [c,c+1] else [c-1,c+2])

theorem secondEq (b : Bool) (p : Fin 3) : Same (tick2 b p) (second b p) := by
  intro i
  unfold tick2 placeAt second light
  rw [beforeEq b i, beforeEq b (-3)]

private theorem firstResult (b right : Bool) (p : Fin 3) :
    tick2 b p (lost (tick2 b p) right) = true ∧ (recovered b right p ↔ p = A) := by
  apply resultAt (secondEq b p) right (P := p = A)
  revert p
  apply placements <;> cases b <;> cases right <;> exact ⟨rfl, rfl⟩

theorem realFirstCut (b right : Bool) (p : Fin 3) :
    tick2 b p (lost (tick2 b p) right) = true := (firstResult b right p).1

theorem recoveredIff (b right : Bool) (p : Fin 3) :
    recovered b right p ↔ p = A := (firstResult b right p).2

/-- In A both members return. In B and C only the right member is present.
The choice of which member was cut has disappeared by tick 3. -/
def third (b : Bool) (p : Fin 3) : State :=
  let c := center p
  if b then
    sites (if p = A then [c,c+1,-4,-3,0,1,6,9] else [c,c+1,-3,0,1,6,9])
  else
    sites (if p = A then [c-1,c+2,-5,-2,-1,2,7,8] else [c-1,c+2,-2,-1,2,7,8])

theorem thirdEq (b right : Bool) (p : Fin 3) : Same (tick3 b right p) (third b p) := by
  apply (cutSame (secondEq b p) right).trans
  unfold afterCut
  revert p
  apply placements <;> cases b <;> cases right <;> refine checked rfl ?_ <;> intro n <;>
    match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

theorem readUIff (b right : Bool) (p : Fin 3) : readU b right p = true ↔ p = A := by
  unfold readU target
  dsimp only
  rw [thirdEq b right p, thirdEq b right p]
  revert p
  apply placements <;> cases b <;> decide

theorem readLeftIff (b right : Bool) (p : Fin 3) : readLeft b right p = true ↔ p = B := by
  unfold readLeft target
  dsimp only
  rw [thirdEq b right p, thirdEq b right p]
  revert p
  apply placements <;> cases b <;> decide

private theorem advanceSame {s t : State} (h : Same s t) (act : Bool) :
    Same (advance s act) (advance t act) := by
  apply Same.step
  apply Same.step
  cases act with
  | false => exact h
  | true =>
    change Same (light s [target s]) (light t [target t])
    intro i
    unfold light target
    rw [h, h]

private theorem secondResult (b right : Bool) (p : Fin 3) (act : Bool) :
    tick5 b right p act (lost (tick5 b right p act) true) = true ∧
    (success b right p act ↔ p = A ∨ (p = B ∧ act = true)) := by
  apply resultAt (advanceSame (thirdEq b right p) act) true (P := p = A ∨ (p = B ∧ act = true))
  revert p
  apply placements <;> cases b <;> cases act <;> exact ⟨rfl, rfl⟩

theorem realSecondCut (b right : Bool) (p : Fin 3) (act : Bool) :
    tick5 b right p act (lost (tick5 b right p act) true) = true :=
  (secondResult b right p act).1

theorem successIff (b right : Bool) (p : Fin 3) (act : Bool) :
    success b right p act ↔ p = A ∨ (p = B ∧ act = true) :=
  (secondResult b right p act).2

theorem diagnosisIff (b right : Bool) (p : Fin 3) :
    readU b right p = true ↔ recovered b right p :=
  (readUIff b right p).trans (recoveredIff b right p).symm

/-- The other reading detects exactly when acting turns a miss into a recovery. -/
theorem effectiveIff (b right : Bool) (p : Fin 3) :
    readLeft b right p = true ↔ success b right p true ∧ ¬ success b right p false := by
  apply (readLeftIff b right p).trans
  constructor
  · intro e
    refine ⟨(successIff b right p true).mpr (.inr ⟨e, rfl⟩), ?_⟩
    intro h
    cases (successIff b right p false).mp h with
    | inl a => exact Nat.noConfusion (congrArg Fin.val (e.symm.trans a))
    | inr w => exact Bool.noConfusion w.2
  · rintro ⟨h, miss⟩
    cases (successIff b right p true).mp h with
    | inl a => exact False.elim (miss ((successIff b right p false).mpr (.inl a)))
    | inr w => exact w.1

#print axioms realFirstCut
#print axioms recoveredIff
#print axioms thirdEq
#print axioms readUIff
#print axioms readLeftIff
#print axioms realSecondCut
#print axioms successIff
#print axioms diagnosisIff
#print axioms effectiveIff

end PlacementTable
