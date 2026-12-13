import Endpoint
import Closing
import Balance

/-!
One contract chosen from what the participants actually know.
The panel and the cutoff were selected retrospectively. Local tests
of the existing cash balance have no extra fee in this comparison.
-/
namespace Agreement
open SharedLearning SharedLearning.Terms Observed

def cash (s : Segment) := s.opening - 720000 - till s

def floor (s : Segment) := match s.bills with
  | [] => (0 : Int)
  | b :: _ => b.floor

/-- The inputs are local, after the two existing tolls but before any
new charge. The original two replies are 10. Full credit buys a start. -/
def seen (a b : Segment) (x y : Nat) :=
  cash a = cash b ∧ cash b + 720000 ≤ 3300000 ∧ floor a ≤ cash a ∧ cash b < floor b ∧
  (x : Int) + 720000 ≤ cash a ∧ (y : Int) ≤ cash b ∧
  floor a ≤ cash a - x - 720000 ∧ floor b ≤ cash b - y + 720000 ∧
  cash b - y + 720000 ≤ 3300000

theorem localFacts (x y : Nat) (cost : x+y ≤ 38483) :
    seen a1262324 b1262324 x y ∧ seen a2076308 b2076308 x y ∧
    seen a2076320 b2076320 x y := by
  have start (a b : Segment) (h : seen a b 38483 38483) : seen a b x y := by
    unfold seen at *
    omega
  exact ⟨start _ _ (by unfold seen; decide),start _ _ (by unfold seen; decide),
    start _ _ (by unfold seen; decide)⟩

def done324 (x y d k : Nat) :=
  settles 3300000 720000 (shift a1262324 (-(x:Int))) (shift b1262324 (-(y:Int)))
    S1262324.bills T1262324.bills d k

theorem conflict (x y d k : Nat) : ¬(done324 x y d k ∧ done320 x y d k) := by
  rw [done324,taxed,terms320]
  omega

/-- A shared plan maps the one bit to the principal and the amount
repaid at the second gate. Each party can compute the bit locally. -/
def choose (t : Nat) (plan : Bool → Nat × Nat) (s : Segment) :=
  plan (Balance.probe (cash s) t)

def covers (x y t : Nat) (plan : Bool → Nat × Nat) :=
  let old := choose t plan a1262324
  let first := choose t plan a2076308
  let second := choose t plan a2076320
  done324 x y old.1 old.2 ∧ done308 x y first.1 first.2 ∧ done320 x y second.1 second.2

def contract (y : Nat) (high : Bool) : Nat × Nat :=
  (720000, if high then 380926-y else 446820-y)

theorem achieves (x y t : Nat) (money : x+y ≤ 38483)
    (lo : 2005787 < t) (hi : t ≤ 2034723) : covers x y t (contract y) := by
  have a : ¬(t : Int) ≤ cash a1262324 := by change ¬(t : Int) ≤ 2005787; omega
  have b : ¬(t : Int) ≤ cash a2076308 := by change ¬(t : Int) ≤ 1984188; omega
  have c : (t : Int) ≤ cash a2076320 := by change (t : Int) ≤ 2034723; omega
  simp only [covers,choose,Balance.probe,a,b,c,decide_true,decide_false,contract,
    Bool.false_eq_true,if_false,if_true,done324,taxed,terms308,terms320]
  omega

theorem frontier (x y t : Nat) :
    (∃ plan, covers x y t plan) ↔ x+y ≤ 38483 ∧ 2005787 < t ∧ t ≤ 2034723 := by
  constructor
  · rintro ⟨plan,h⟩
    dsimp only [covers] at h
    have money := (priceOfQuestion x y).mp ⟨_,_,h.1⟩
    have diff : Balance.probe (cash a1262324) t ≠ Balance.probe (cash a2076320) t := by
      intro e
      obtain ⟨old,_,new⟩ := h
      unfold choose at old new
      rw [e] at old
      exact conflict x y _ _ ⟨old,new⟩
    change decide ((t : Int) ≤ 2005787) ≠ decide ((t : Int) ≤ 2034723) at diff
    refine ⟨money,?_,?_⟩
    · by_cases first : (t : Int) ≤ 2005787
      · have second : (t : Int) ≤ 2034723 := by omega
        simp [first,second] at diff
      · omega
    · by_cases second : (t : Int) ≤ 2034723
      · omega
      · have first : ¬(t : Int) ≤ 2005787 := by omega
        simp [first,second] at diff
  · rintro ⟨h,lo,hi⟩
    exact ⟨contract y,achieves x y t h lo hi⟩

theorem concrete :
    covers 18000 18000 2020000 (contract 18000) ∧
    contract 18000 false = (720000,428820) ∧ contract 18000 true = (720000,362926) :=
  ⟨achieves _ _ _ (by decide) (by decide) (by decide),rfl,rfl⟩

#print axioms localFacts
#print axioms conflict
#print axioms achieves
#print axioms frontier
#print axioms concrete

end Agreement
