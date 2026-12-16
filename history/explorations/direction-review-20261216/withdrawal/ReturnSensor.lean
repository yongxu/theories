import PatchChoice
import ContactEntry
import LateRead

/-!
Only the qubit from the second contact goes to the switch. It does not
receive the two local readings, the first visitor's report, a purification
or an extra copy. A finite measurement may be followed by arbitrary
randomization between the two patch locations.

The outgoing phases here are antipodal. In this case every finite POVM
and switch has an equivalent randomization after just the binary detector.
The positions themselves feed the installation and the fourth admission.
-/

namespace ReturnSensor

open ContactEntry (emit plus detector)
open ContactEcho (Phase)
open LateRead (Fixed prob probForm project)
open PatchChoice (front correct room)
open EncounterTrace (register)
open scoped Classical
noncomputable section

variable {Y : Type} [Fintype Y]

structure Switch (Y : Type) where
  inner : Y → ℝ
  range : ∀ i, 0 ≤ inner i ∧ inner i ≤ 1

/-- The first source is B alone or both, never given to the switch.
Same phase and previous controller in both cases (PatchChoice.emitted).
An unreachable default keeps the preparation function total. -/
def write (r : Nat) (m : Bool) : Phase :=
  emit (((front .zeroTwo r 4 false false m).map fun z => register z.2).getD false)

theorem used (r : Nat) (m : Bool) : write r m = emit m := by
  have e := PatchChoice.emitted .zeroTwo r 4 false false m
  have f := congrArg (Option.map fun z => z.2.2) e
  simp only [Option.map_map, Option.map_some, Function.comp_def] at f
  unfold write
  rw [f]
  rfl

/-- Probability of the inner write given the actual line at the sender. -/
def pick (M : Fixed Y) (d : Switch Y) (k : ℝ) (r : Nat) (m : Bool) :=
  ∑ i, prob k (M.E i) (write r m) * d.inner i

def rate (M : Fixed Y) (d : Switch Y) (m : Bool) : ℝ :=
  ∑ i, prob 1 (M.E i) (emit m) * d.inner i

theorem valid (M : Fixed Y) (d : Switch Y) (m : Bool) :
    0 ≤ rate M d m ∧ rate M d m ≤ 1 := by
  have h i : 0 ≤ prob 1 (M.E i) (emit m) :=
    LateRead.nonneg _ (M.psd i) _ (by norm_num) le_rfl
  unfold rate
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (d.range i).1
  · calc
      _ ≤ ∑ i, prob 1 (M.E i) (emit m) :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (h i) (d.range i).2
      _ = 1 := LateRead.totalProb M 1 (emit m)

def relay (k a b : ℝ) (m : Bool) :=
  let p := if m then (1+k)/2 else (1-k)/2
  (1-p)*a + p*b

theorem reduction (M : Fixed Y) (d : Switch Y) (k : ℝ) (r : Nat) (m : Bool) :
    pick M d k r m = relay k (rate M d false) (rate M d true) m := by
  simp only [pick, used, relay, rate, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases m <;> simp [probForm, LateRead.dot, emit, plus, ContactEcho.opp] <;> ring

/-- Both rates can actually be realized by one physical binary readout. -/
def rule (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : Switch Bool where
  inner i := if i then b else a
  range i := by cases i; exact ha; exact hb

theorem realized {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (k : ℝ) (r : Nat) (m : Bool) :
    pick (project plus) (rule a b ha hb) k r m = relay k a b m := by
  have one : prob k ((project plus).E true) (emit m) =
      if m then (1+k)/2 else (1-k)/2 := by
    cases m
    · exact (detector k).2
    · exact (detector k).1
  have total := LateRead.totalProb (project plus) k (emit m)
  rw [Fintype.sum_bool, one] at total
  simp only [pick, used, Fintype.sum_bool, one, rule, Bool.false_eq_true, if_true, if_false,
    relay, show prob k ((project plus).E false) (emit m) =
      1 - (if m then (1+k)/2 else (1-k)/2) by linarith]
  ring

def chance (p : ℝ) (goal : Bool → Prop) :=
  (if goal true then p else 0) + (if goal false then 1-p else 0)

def fidelity (M : Fixed Y) (d : Switch Y) (k : ℝ) (r : Nat) (m : Bool) :=
  chance (pick M d k r m) (correct .zeroTwo r 4 false false m)

def admission (M : Fixed Y) (d : Switch Y) (k : ℝ) (r : Nat) (m : Bool) :=
  chance (pick M d k r m) (room .zeroTwo r 4 false false m)

def joint (M : Fixed Y) (d : Switch Y) (k : ℝ) (r : Nat) (m : Bool) :=
  chance (pick M d k r m) fun b =>
    correct .zeroTwo r 4 false false m b ∧ room .zeroTwo r 4 false false m b

theorem trueRecord (M : Fixed Y) (d : Switch Y) (k : ℝ) (r : Nat) (m : Bool) :
    fidelity M d k r m = if m then pick M d k r m else 1 - pick M d k r m := by
  cases m <;> simp [fidelity, chance, PatchChoice.accuracy]

theorem tight (M : Fixed Y) (d : Switch Y) (k : ℝ) {r : Nat} (lo : 6 ≤ r) (hi : r < 11) :
    admission M d k r false = pick M d k r false ∧
    admission M d k r true = 1 ∧ joint M d k r false = 0 := by
  have yes : 28 + LaterNotice.trialBill false + 1 ≤ r + 29 := by
    change 28 + 6 + 1 ≤ r + 29
    omega
  have no : ¬ 28 + LaterNotice.trialBill false + 6 ≤ r + 29 := by
    change ¬ 28 + 6 + 6 ≤ r + 29
    omega
  simp [admission, joint, chance, PatchChoice.budget, PatchChoice.accuracy, yes, no]

theorem spare (M : Fixed Y) (d : Switch Y) (k : ℝ) {r : Nat} (lo : 11 ≤ r) (m : Bool) :
    admission M d k r m = 1 ∧ joint M d k r m = fidelity M d k r m := by
  have ok (b : Bool) : room .zeroTwo r 4 false false m b := by
    rw [PatchChoice.budget, show LaterNotice.trialBill false = 6 from rfl]
    split <;> omega
  simp [admission, joint, fidelity, chance, ok]

def direct := rule 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

theorem reversal (k : ℝ) {r : Nat} (lo : 6 ≤ r) (hi : r < 11) :
    (∀ m, fidelity (project plus) direct k r m = (1+k)/2) ∧
    admission (project plus) direct k r false = (1-k)/2 ∧
    joint (project plus) direct k r false = 0 := by
  have h := tight (project plus) direct k lo hi
  refine ⟨?_, ?_, h.2.2⟩
  · intro m
    rw [trueRecord]
    cases m <;> simp [direct, realized, relay]
    ring
  · rw [h.1]
    simp [direct, realized, relay]

end
#print axioms used
#print axioms valid
#print axioms reduction
#print axioms realized
#print axioms trueRecord
#print axioms tight
#print axioms spare
#print axioms reversal
end ReturnSensor
