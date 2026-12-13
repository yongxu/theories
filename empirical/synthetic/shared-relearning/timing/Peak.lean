import Settlement
import Prefix

/-!
Retrospective analysis of the paired timing experiment. Work in the
integer units of the two fixed tapes. Both local fees precede the transfer
at each batch. No transfer is allowed before the common history ends.
-/
namespace PaidConcepts.Peak
open Settlement

abbrev Row := Bill × Bill

structure State where
  left : Int
  right : Int
  debt : Int

/-- Positive m moves money from the stable learner to the changing learner. -/
def post (fee : Nat) (p : State) (b : Row) (m : Int) : State :=
  ⟨p.left - b.1.toll fee - m, p.right - b.2.toll fee + m, p.debt + m⟩

def step (cap : Nat) (p : State) (b : Row) : State :=
  ⟨min cap (max 0 (p.left + b.1.flow)), min cap (max 0 (p.right + b.2.flow)), p.debt⟩

/-- Each schedule names an integer transfer at every operation (zero is allowed).
The final net transfer is reversed, with both storage and cash checked. -/
def clears (cap fee : Nat) (limit : Int) : List Row → State → List Int → Bool
  | [], p, [] =>
      decide (0 ≤ p.left + p.debt ∧ p.left + p.debt ≤ cap ∧
              0 ≤ p.right - p.debt ∧ p.right - p.debt ≤ cap)
  | b :: tail, p, m :: ms =>
      let q := post fee p b m
      decide (b.1.toll fee ≤ p.left ∧ b.2.toll fee ≤ p.right ∧
              b.1.floor ≤ q.left ∧ q.left ≤ cap ∧ b.2.floor ≤ q.right ∧ q.right ≤ cap ∧
              -limit ≤ q.debt ∧ q.debt ≤ limit) &&
        clears cap fee limit tail (step cap q b) ms
  | _, _, _ => false

/-- Keep the right side's own flows without the upper storage clip. This is an
upper bound after subtracting net transfers, not an executable account. -/
def need (fee : Nat) : List Row → Int → Int
  | [], _ => 0
  | b :: tail, r =>
      max (b.2.floor + b.2.toll fee - r) (need fee tail (r - b.2.toll fee + b.2.flow))

def sound (xs : List Row) : Bool :=
  xs.all (fun b => decide (0 ≤ b.2.floor + b.2.flow))

theorem lower (cap fee : Nat) (limit : Int) (nonneg : 0 ≤ limit)
    (xs : List Row) (p : State) (ms : List Int) (r : Int)
    (g : sound xs = true) (h : p.right ≤ r + p.debt)
    (ok : clears cap fee limit xs p ms = true) : need fee xs r ≤ limit := by
  induction xs generalizing p ms r with
  | nil => exact nonneg
  | cons b tail ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      simp only [sound,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at g
      simp only [clears,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨_,_,_,_,funds,_,_,bound⟩,paid⟩ := ok
      have hd := g.1
      simp only [post] at funds bound
      rw [need]
      exact Int.max_le.mpr ⟨by omega, ih _ _ _ g.2 (by simp only [step,post]; omega) paid⟩

theorem raise (cap fee : Nat) (small large : Int) (h : small ≤ large)
    (xs : List Row) (p : State) (ms : List Int)
    (ok : clears cap fee small xs p ms = true) : clears cap fee large xs p ms = true := by
  induction xs generalizing p ms with
  | nil => cases ms <;> exact ok
  | cons b tail ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      simp only [clears,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
      exact ⟨by have := ok.1; omega, ih _ _ ok.2⟩

/-- Witnesses can be any schedules, including the actual online decisions.
The lower bound admits all schedules, even ones designed with future bills. -/
theorem sharp (cap fee : Nat) (xs : List Row) (r : Int) (ms : List Int)
    (peak : Int) (g : sound xs = true) (floor : need fee xs r = peak)
    (ok : clears cap fee peak xs ⟨r,r,0⟩ ms = true) (limit : Nat) :
    (∃ moves, clears cap fee limit xs ⟨r,r,0⟩ moves = true) ↔ peak ≤ limit := by
  constructor
  · rintro ⟨moves,h⟩
    rw [← floor]
    exact lower _ _ _ (by omega) _ _ _ _ g (by simp) h
  · exact fun le => ⟨ms,raise _ _ _ _ le _ _ _ ok⟩

#print axioms lower
#print axioms raise
#print axioms sharp

/- Use the same fee and flow data for the independent two-account bound. -/
def batch (fee : Nat) (b : Row) : SharedReserve.Batch :=
  ⟨⟨b.1.toll fee,b.2.toll fee⟩, ⟨b.1.floor,b.2.floor⟩, ⟨b.1.flow,b.2.flow⟩⟩

open SharedReserve in
def checkUpper (cap : Int) (before : Bool) : Int → List Batch → Bool
  | _, [] => true
  | u, b :: bs =>
      decide (total b.need ≤ available u b ∧
        b.need.s ≤ (if before then cap-b.fee.s else cap) ∧
        b.need.t ≤ (if before then cap-b.fee.t else cap)) &&
      checkUpper cap before (bound cap u b) bs

open SharedReserve in
theorem passed (cap : Int) (before : Bool) (u : Int) (bs : List Batch)
    (h : Screen before cap u bs) : checkUpper cap before u bs = true := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    rw [checkUpper, Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h.1,ih _ h.2⟩

open SharedReserve in
def guarded (bs : List Batch) : Bool :=
  bs.all (fun b => decide (0 ≤ b.need.s+b.flow.s ∧ 0 ≤ b.need.t+b.flow.t))

open SharedReserve in
theorem blocked (cap : Int) (before : Bool) (p : Cash) (bs : List Batch)
    (g : guarded bs = true) (h : checkUpper cap before (total p) bs = false) :
    ¬ Paid before cap p bs := by
  intro allowed
  have safe : ∀ b ∈ bs, Guard b := by
    intro b hb
    unfold Guard
    exact of_decide_eq_true (List.all_eq_true.mp g b hb)
  have result := passed _ _ _ _ (necessary safe (Int.le_refl _) allowed)
  rw [result] at h
  contradiction

#print axioms blocked
end PaidConcepts.Peak
