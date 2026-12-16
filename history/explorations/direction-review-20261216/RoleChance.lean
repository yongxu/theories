import RoleChannel

/-!
# How likely is a convention to form from a tie?

Count the first time the records disagree versus the first double
inward draw. A continuing tie may change its value from both dark to
both lit or back. Independence is used in the two nested expectations.
A supplied asymmetric history starts outside this race.
-/

namespace RoleChance

open RoleCycle RoleOptions RoleGame RoleHorizon RoleReading RoleRisk
open RoleDetermination RoleChannel OneSidedReport Dao.Analysis.Probability Filter
open scoped Topology
noncomputable section

variable {d a c t i : ℝ} {r : Stage → Mix} {v : Stage → ℝ}

/-- win=true counts formation, false counts depletion. Time is counted
in whole rounds. Opposite flags already settle the question at time 0. -/
def byRound (r : Stage → Mix) (win : Bool) : Nat → Stage → ℝ
  | 0, .spent _ _ => if win then 0 else 1
  | 0, .ready l k => if l == k then 0 else if win then 1 else 0
  | _+1, .spent _ _ => if win then 0 else 1
  | n+1, .ready l k =>
    if l == k then avg (r (.ready l k)) (fun x =>
      avg (r (.ready k l)) (fun y => byRound r win n (next (.ready l k) x y)))
    else if win then 1 else 0

def split (t : ℝ) := 2*t*(1-t)
def again (t i : ℝ) := 1-split t-i*i
def branch (win : Bool) (t i : ℝ) := if win then split t else i*i

private theorem stopped (r : Stage → Mix) (win : Bool) (n : Nat) :
    byRound r win n (.ready true false) = (if win then 1 else 0) ∧
    byRound r win n (.ready false true) = (if win then 1 else 0) ∧
    byRound r win n (.spent true true) = (if win then 0 else 1) := by
  cases n <;> exact ⟨rfl,rfl,rfl⟩

theorem tail (z : Lottery d a c t i) :
    0 ≤ again t i ∧ again t i < 1 := by
  have g := mul_nonneg (sub_nonneg.mpr z.sum)
    (add_nonneg (z.grab.le.trans z.sum) z.grab.le)
  have e := mul_nonneg z.paid (z.grab.le.trans z.sum)
  unfold again split
  constructor <;> linarith [sq_nonneg t,mul_pos z.grab z.grab]

theorem count (h : Region d a) (ok : Checks d a r v) (z : Lottery d a c t i)
    (win : Bool) (n : Nat) (b : Bool) :
    byRound r win n (.ready b b) =
      (1 - (again t i)^n) * (branch win t i / (1-again t i)) := by
  induction n generalizing b with
  | zero => cases b <;> simp [byRound]
  | succ n ih =>
    obtain ⟨w,l,k⟩ := stopped r win n
    have eq := (determined h ok z b).2
    have total : 1-again t i ≠ 0 := (sub_pos.mpr (tail z).2).ne'
    rw [byRound,if_pos (by simp),eq]
    simp only [avg,openMix,zero_mul,zero_add,add_zero,next,cut,pledge,WorkReserve.inside,
      Bool.false_and,Bool.true_and,if_true,Bool.false_eq_true,if_false,w,l,k,ih]
    have one : branch win t i = (1-again t i)*(branch win t i/(1-again t i)) :=
      (mul_div_cancel₀ _ total).symm
    have power : (1-again t i^(n+1)) * (branch win t i/(1-again t i)) =
        branch win t i + again t i * ((1-again t i^n)*(branch win t i/(1-again t i))) := by
      rw [pow_succ]
      linarith only [one]
    rw [power]
    cases win <;> simp only [branch,again,split,Bool.false_eq_true,if_false,if_true] <;> ring

theorem chance (h : Region d a) (ok : Checks d a r v) (z : Lottery d a c t i)
    (win b : Bool) :
    Tendsto (fun n => byRound r win n (.ready b b)) atTop
      (𝓝 (branch win t i / (split t + i*i))) := by
  simp_rw [count h ok z]
  have e : split t + i*i = 1-again t i := by unfold again; ring
  rw [e]
  have dec := tendsto_pow_atTop_nhds_zero_of_lt_one (tail z).1 (tail z).2
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub dec).mul_const
    (branch win t i/(1-again t i))

/-- In units of 1/21 the two lights are worth 21 and 4. -/
theorem exampleRegion : Region (3/4) (4/21) := by
  constructor
  · constructor <;> norm_num
  · norm_num
  · norm_num [Interior,strip,keep,second,first]

theorem exampleLottery : Lottery (3/4) (4/21) (32/21) (1/3) (2/3) := by
  constructor <;> norm_num [againstSave,againstInner,againstOuter,strip,second,first]

theorem half (ok : Checks (3/4) (4/21) r v) (b win : Bool) :
    Tendsto (fun n => byRound r win n (.ready b b)) atTop (𝓝 (1/2)) := by
  have e := chance exampleRegion ok exampleLottery win b
  cases win <;> norm_num [branch,split] at e ⊢ <;> exact e

theorem ports {Y : Type} [Fintype Y] (P Q : Bool → FinDist Y) :
    Through (3/4) (4/21) P Q ↔
    forced (P false) (Q false) ≤ 1/3 ∧ forced (P true) (Q true) ≤ 2/3 :=
  RoleChannel.criterion exampleRegion exampleLottery _ _

#print axioms count
#print axioms chance
#print axioms exampleRegion
#print axioms exampleLottery
#print axioms half
#print axioms ports

end
end RoleChance
