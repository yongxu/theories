import SuppliedPatch
import ReaderLimit

/-!
The old statistical question on the actual shared field, with and
without the second draw at the first encounter. Only the final reading
rule may change. The distribution of fourth admissions does not.
-/
namespace SuppliedLimit

open LateRead (Fixed project prob)
open ReturnSensor (Switch chance)
open SuppliedPatch (draw correct allowed)
open scoped Classical
noncomputable section

variable {Y : Type} [Fintype Y]

def send (e : Nat) (other m : Bool) : ContactEcho.Phase :=
  ContactEntry.emit (((draw e other m).map fun z => EncounterTrace.register z.2.1).getD false)

theorem sameSource (e : Nat) (other m : Bool) :
    send e other m = ReturnSensor.write (e+6) m := by
  rw [send,SuppliedPatch.sent,ReturnSensor.used]
  cases m <;> rfl

def pick (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) (other m : Bool) :=
  ∑ i, prob k (M.E i) (send e other m) * d.inner i

theorem sameSwitch (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) (other m : Bool) :
    pick M d k e other m = ReturnSensor.pick M d k (e+6) m := by
  simp only [pick,sameSource,ReturnSensor.pick]

def score (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) (other interpret : Bool) :=
  (chance (pick M d k e other false) (correct e other interpret false) +
   chance (pick M d k e other true) (correct e other interpret true)) / 2

def promise (M : Fixed Y) (d : Switch Y) (k q : ℝ) (e : Nat) (other interpret : Bool) :=
  ∀ m, q ≤ chance (pick M d k e other m) (allowed e other interpret m)

theorem budget (M : Fixed Y) (d : Switch Y) (k q : ℝ) (e : Nat) (other interpret : Bool) :
    promise M d k q e other interpret ↔ AccuracyFloor.promise .memory M d k q e := by
  simp only [promise,AccuracyFloor.promise,chance,sameSwitch,SuppliedPatch.samePrice]

theorem holds (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) (other interpret : Bool)
    (ok : other = false ∨ interpret = true) :
    score M d k e other interpret = AccuracyFloor.score .memory M d k e := by
  obtain ⟨a,b⟩ := AccuracyFloor.observed .memory M d k e
  rw [score,AccuracyFloor.score,a,b,sameSwitch,sameSwitch]
  rcases ok with rfl|rfl <;> simp [chance,SuppliedPatch.two]

theorem depleted (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) :
    score M d k e true false = (1 - ReturnSensor.pick M d k (e+6) false)/2 := by
  simp [score,chance,sameSwitch,SuppliedPatch.two]

def best (k q : ℝ) (other interpret : Bool) :=
  if other && !interpret then (1-q)/2 else AccuracyFloor.best k q

theorem upper (M : Fixed Y) (d : Switch Y) {k q : ℝ} (hk : 0 ≤ k) (top : k ≤ 1)
    (hq : q ≤ 1) {e : Nat} (few : e < 5) (other interpret : Bool)
    (ok : promise M d k q e other interpret) :
    score M d k e other interpret ≤ best k q other interpret := by
  have can := (budget M d k q e other interpret).mp ok
  unfold best
  split
  · next hit =>
      obtain ⟨rfl,rfl⟩ : other = true ∧ interpret = false := by simpa using hit
      rw [depleted]
      linarith [(AccuracyFloor.floorIff .memory M d k q few hq).mp can]
  · next no =>
      have safe : other = false ∨ interpret = true := by
        cases other <;> cases interpret <;> simp_all
      rw [holds _ _ _ _ _ _ safe]
      exact AccuracyFloor.upper _ M d hk top hq few can

theorem attained {k q : ℝ} (hk : 0 ≤ k) (lo : 0 ≤ q) (hi : q ≤ 1) {e : Nat}
    (few : e < 5) (other interpret : Bool) :
    ∃ d : Switch Bool, promise (project ContactEntry.plus) d k q e other interpret ∧
      score (project ContactEntry.plus) d k e other interpret = best k q other interpret := by
  unfold best
  split
  · next hit =>
      obtain ⟨rfl,rfl⟩ : other = true ∧ interpret = false := by simpa using hit
      let d := ReturnSensor.rule q q ⟨lo,hi⟩ ⟨lo,hi⟩
      have rate : ReturnSensor.pick (project ContactEntry.plus) d k (e+6) false = q := by
        unfold d
        rw [ReturnSensor.realized]
        simp only [ReturnSensor.relay,Bool.false_eq_true,↓reduceIte]
        ring
      refine ⟨d,(budget ..).mpr ?_,by rw [depleted,rate]⟩
      exact (AccuracyFloor.floorIff _ _ _ k q few hi).mpr rate.ge
  · next no =>
      have safe : other = false ∨ interpret = true := by
        cases other <;> cases interpret <;> simp_all
      obtain ⟨d,usable,eq⟩ := AccuracyFloor.attained .memory (by simp) hk hi few
      exact ⟨d,(budget ..).mpr usable,(holds _ _ _ _ _ _ safe).trans eq⟩

theorem exampleAtHalf :
    best (1/2) (1/2) false false = 2/3 ∧
    best (1/2) (1/2) true false = 1/4 ∧
    best (1/2) (1/2) true true = 2/3 := by
  norm_num [best, AccuracyFloor.best, AccuracyFloor.separation, min_def]

end
#print axioms sameSource
#print axioms sameSwitch
#print axioms budget
#print axioms holds
#print axioms depleted
#print axioms upper
#print axioms attained
#print axioms exampleAtHalf

end SuppliedLimit
