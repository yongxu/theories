import ReturnSupport

/-!
# How soon can the write site distinguish placements B and C?

Time zero for a message is tick 2, just after placement and the first loss.
There is no earlier copy of the choice. We allow the receiver to know the
phase and which point was lost. The upper bound uses a preset one-way link
from a fixed site at speed two, with no request, noise or processing delay.
Later evidence identifies a placement. It does not validate a later write.
-/

namespace SignalDeadline

open Dao.Core.LocalRegeneration ReturnSupport

def atTwo (b right : Bool) (c : Int) : State :=
  let s := placeAt b c
  cut s (lost s right)

def u (b : Bool) : Int := if b then -7 else -6

theorem sameLoss (b right : Bool) :
    lost (placeAt b (-12)) right = lost (placeAt b (-16)) right ∧
    placeAt b (-12) (lost (placeAt b (-12)) right) = true ∧
    placeAt b (-16) (lost (placeAt b (-16)) right) = true := by
  cases b <;> cases right <;> exact ⟨rfl, rfl, rfl⟩

theorem actualTarget (b right : Bool) :
    target (step (atTwo b right (-12))) = u b ∧
    target (step (atTwo b right (-16))) = u b := by
  cases b <;> cases right <;> exact ⟨rfl, rfl⟩

abbrev Reaches (d : Nat) (x dest : Int) : Prop := (x - dest).natAbs ≤ d + d

def Agree (b : Bool) (d : Nat) (s t : State) : Prop :=
  ∀ x, Reaches d x (u b) → s x = t x

/-- Arbitrary processing of the entire accessible window. Any extra inputs
must be held fixed across the two histories, including any random tape. -/
def Causal {α : Type _} (b : Bool) (d : Nat) (act : State → α) : Prop :=
  ∀ s t, Agree b d s t → act s = act t

/-- Number of ticks since placement. The absolute deadlines are 4 and 5. -/
def delay (b : Bool) : Nat := if b then 2 else 3

private theorem outside (s : State) (x y : Int) {i dest : Int} {d : Nat}
    (hi : Reaches d i dest) (hx : d + d < (x - dest).natAbs)
    (hy : d + d < (y - dest).natAbs) : light s [x,y] i = s i := by
  have off (z : Int) (hz : d + d < (z - dest).natAbs) : (i == z) = false := by
    cases h : i == z with
    | false => rfl
    | true =>
      have e : i = z := eq_of_beq h
      exact False.elim (Nat.not_le_of_gt hz (e ▸ hi : Reaches d z dest))
  unfold light
  rw [List.contains_cons, List.contains_cons, off x hx, off y hy]
  cases s i <;> rfl

/-- Even the whole tick-2 window is identical before the indicated delay.
The nearest difference is five sites away for the inner seed, three for
the outer seed. -/
theorem sameWindow (b right : Bool) {d : Nat} (early : d < delay b) :
    Agree b d (atTwo b right (-12)) (atTwo b right (-16)) := by
  intro i hi
  have same : placeAt b (-12) i = placeAt b (-16) i := by
    cases b with
    | false =>
      have h : d ≤ 2 := Nat.le_of_lt_succ early
      have near : Reaches 2 i (-6) := Nat.le_trans hi (Nat.add_le_add h h)
      exact (outside (step (first false)) (-12) (-11) near (by decide) (by decide)).trans
        (outside (step (first false)) (-16) (-15) near (by decide) (by decide)).symm
    | true =>
      have h : d ≤ 1 := Nat.le_of_lt_succ early
      have near : Reaches 1 i (-7) := Nat.le_trans hi (Nat.add_le_add h h)
      exact (outside (step (first true)) (-13) (-10) near (by decide) (by decide)).trans
        (outside (step (first true)) (-17) (-14) near (by decide) (by decide)).symm
  change cut (placeAt b (-12)) (lost (placeAt b (-12)) right) i =
    cut (placeAt b (-16)) (lost (placeAt b (-16)) right) i
  unfold cut
  rw [(sameLoss b right).1, same]

theorem sameAction {α : Type _} (b right : Bool) (act : State → α)
    (localAct : Causal b 1 act) :
    act (atTwo b right (-12)) = act (atTwo b right (-16)) :=
  localAct _ _ (sameWindow b right (by cases b <;> decide))

/-- A sensor at −10 transmits at ticks 2 and 3 without knowing the phase.
The receiver uses the first sample for the outer seed and the second for
the inner seed. Each sample needs exactly two ticks to reach the receiver. -/
def fixedSample (b : Bool) (s : State) : Bool :=
  if b then s (-10) else step s (-10)

theorem fixedTiming (b : Bool) :
    ¬ Reaches 1 (-10) (u b) ∧ Reaches 2 (-10) (u b) ∧
    (if b then 0 else 1) + 2 = delay b := by
  cases b <;> decide

theorem fixedAnswer (b right : Bool) :
    fixedSample b (atTwo b right (-8)) = false ∧
    fixedSample b (atTwo b right (-12)) = true ∧
    fixedSample b (atTwo b right (-16)) = false := by
  cases b <;> cases right <;> exact ⟨rfl, rfl, rfl⟩

theorem fixedCausal (b : Bool) {d : Nat} (enough : delay b ≤ d) :
    Causal b d (fixedSample b) := by
  intro s t h
  have seen (x : Int) (hx : Reaches (delay b) x (u b)) : s x = t x :=
    h x (Nat.le_trans hx (Nat.add_le_add enough enough))
  cases b with
  | true => exact seen (-10) (by decide)
  | false =>
    change fire (s (-12)) (s (-11)) (s (-9)) (s (-8)) =
      fire (t (-12)) (t (-11)) (t (-9)) (t (-8))
    rw [seen (-12) (by decide), seen (-11) (by decide),
        seen (-9) (by decide), seen (-8) (by decide)]

/-- The lower bound permits every causal decision. The matching upper
bound needs just the fixed sensor, and its answer also excludes A. -/
theorem firstArrival (b right : Bool) (d : Nat) :
    (∃ act : State → Bool, Causal b d act ∧
      act (atTwo b right (-12)) = true ∧ act (atTwo b right (-16)) = false) ↔
    delay b ≤ d := by
  constructor
  · rintro ⟨act, localAct, yes, no⟩
    cases Nat.lt_or_ge d (delay b) with
    | inr enough => exact enough
    | inl early =>
      have e := localAct _ _ (sameWindow b right early)
      exact Bool.noConfusion (yes.symm.trans (e.trans no))
  · intro enough
    exact ⟨fixedSample b, fixedCausal b enough, (fixedAnswer b right).2⟩

/-- The natural tick-3 bit at u−4 also singles out B, but even with a
prearranged sender its earliest arrival at the fixed destination is tick 5. -/
theorem usefulButLate (b right : Bool) :
    step (atTwo b right (-8)) (u b - 4) = false ∧
    step (atTwo b right (-12)) (u b - 4) = true ∧
    step (atTwo b right (-16)) (u b - 4) = false ∧
    ¬ Reaches 1 (u b - 4) (u b) ∧ Reaches 2 (u b - 4) (u b) := by
  cases b <;> cases right <;> exact ⟨rfl, rfl, rfl, by decide, by decide⟩

#print axioms sameAction
#print axioms firstArrival
#print axioms usefulButLate

end SignalDeadline
