import AccuracyFloor
import AnotherReader

/-!
Readability versus restoration of the original service. When the next
reader can change the interpretation, even a switch with no information
can attain the best two-read score at a given admission guarantee. Add
the original service requirement and the finite-POVM bound returns.
-/

namespace ReaderLimit

open EncounterRenewal (Service used)
open LateRead (Fixed)
open PatchChoice (applyLight)
open PatchControls (Mode)
open ReturnSensor
open scoped Classical
noncomputable section

/-- Allow even a selector told which event occurred. Its probability
of writing inside can depend arbitrarily on that event. -/
def score (e : Nat) (p : Bool → ℝ) :=
    (chance (p false) (AnotherReader.bothRight true true e false) +
     chance (p true) (AnotherReader.bothRight true true e true)) / 2

def promise (e : Nat) (p : Bool → ℝ) (q : ℝ) :=
  ∀ m, q ≤ chance (p m) (AnotherReader.allowed true true e m)

theorem trade (p : Bool → ℝ) {e : Nat} (few : e < 5) {q : ℝ} (maxQ : q ≤ 1) :
    score e p = 1 - p false / 2 ∧ (promise e p q ↔ q ≤ p false) := by
  constructor
  · simp [score, chance, AnotherReader.reads]
    ring
  · unfold promise
    rw [Bool.forall_bool]
    simp [chance, AnotherReader.cost, Nat.not_le.mpr few, maxQ]

/-- A coin independent of the line and the qubit is enough. -/
theorem withoutSignal {e : Nat} (few : e < 5) {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1) :
    (∀ p : Bool → ℝ, promise e p q → score e p ≤ 1 - q/2) ∧
    (∀ m : Bool, 0 ≤ (fun _ : Bool => q) m ∧ (fun _ : Bool => q) m ≤ 1) ∧
    promise e (fun _ => q) q ∧ score e (fun _ => q) = 1 - q/2 := by
  have attain := trade (fun _ => q) few hi
  refine ⟨?_, fun _ => ⟨lo,hi⟩, attain.2.mpr le_rfl, attain.1⟩
  intro p ok
  obtain ⟨eq, enough⟩ := trade p few hi
  linarith [enough.mp ok]

/-- A stronger demand on exactly the same runs, tested at the instant
of the uncertain write. No requirement to match invisible sites. -/
def keeps (e : Nat) (m d : Bool) :=
  AnotherReader.bothRight true true e m d ∧ Service m false (applyLight (used m false) d)

theorem coincide (e : Nat) (m d : Bool) :
    (keeps e m d ↔ PatchControls.bothReads .memory e 0 m d) ∧
    (AnotherReader.allowed true true e m d ↔ PatchControls.delivered .memory e 0 m d) := by
  rw [keeps, AnotherReader.reads, PatchChoice.service, PatchControls.faithfulIff,
      AnotherReader.cost, PatchControls.allowed]
  cases m <;> cases d <;> simp [PatchControls.ready]

variable {Y : Type} [Fintype Y]

def keptScore (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) :=
  (chance (pick M d k (e+6) false) (keeps e false) +
   chance (pick M d k (e+6) true) (keeps e true)) / 2

theorem same (M : Fixed Y) (d : Switch Y) (k q : ℝ) (e : Nat) :
    keptScore M d k e = AccuracyFloor.score .memory M d k e ∧
    (promise e (pick M d k (e+6)) q ↔ AccuracyFloor.promise .memory M d k q e) := by
  simp only [keptScore, AccuracyFloor.score, AccuracyFloor.twoRight, promise,
    AccuracyFloor.promise, chance, (coincide _ _ _).1, (coincide _ _ _).2, and_self]

theorem restored {k q : ℝ} (hk : 0 ≤ k) (top : k ≤ 1) (hq : q ≤ 1) {e : Nat}
    (few : e < 5) :
    (∀ (M : Fixed Y) (d : Switch Y), promise e (pick M d k (e+6)) q →
      keptScore M d k e ≤ AccuracyFloor.best k q) ∧
    ∃ d : Switch Bool, promise e (pick (LateRead.project ContactEntry.plus) d k (e+6)) q ∧
      keptScore (LateRead.project ContactEntry.plus) d k e = AccuracyFloor.best k q := by
  constructor
  · intro M d can
    have eq := same M d k q e
    rw [eq.1]
    exact AccuracyFloor.upper _ M d hk top hq few (eq.2.mp can)
  · obtain ⟨d, good, eq⟩ := AccuracyFloor.attained .memory (by simp) hk hq few
    have h := same (LateRead.project ContactEntry.plus) d k q e
    exact ⟨d, h.2.mpr good, h.1.trans eq⟩

theorem split :
    score 0 (fun _ => (1:ℝ)/2) = 3/4 ∧ AccuracyFloor.best (1/2) (1/2) = 2/3 := by
  rw [(trade (fun _ => (1:ℝ)/2) (e := 0) (by decide) (q := 1/2) (by norm_num)).1]
  exact ⟨by norm_num, AccuracyFloor.landmarks.2.2.2.2⟩

end
#print axioms trade
#print axioms withoutSignal
#print axioms coincide
#print axioms restored
#print axioms split
end ReaderLimit
