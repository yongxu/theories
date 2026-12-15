import WhyTheTemporaryThingsCanGo

/-! A single strategy for every repetition law that agrees with both histories and ignores background and simultaneous renaming. It both answers the next question and returns every material safely. Five is sharp. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

variable {R : Rule M}

def oneMore := insert w bothPresent
def twoMore := insert (key 4*w) oneMore

def askK : Plan M :=
  tryTwo b d (key 4) w (.ask h d (returnIfNeeded g b) .stop)

def verdict (answers : List Bool) := decide (answers = [true,true,true,true,true])

def effective (p : Plan M) (n : ℕ) (judge : List Bool → Bool) :=
  ∀ R, plausible R →
    restored R bothPresent p n ∧
    (judge (reads R bothPresent n p) = true ↔ v ∈ applyRule R bothPresent (a,h))

theorem firstPair (R : Rule M) :
    enabled bothPresent b d ∧ applyRule R bothPresent (b,d) = oneMore ∧
    enabled oneMore b d ∧ applyRule R oneMore (b,d) =
      if R oneMore (b,d) then oneMore else bothPresent := by
  have start : enabled bothPresent b d := by decide
  have again : enabled oneMore b d := by decide
  refine ⟨start,?_,again,?_⟩
  · rw [(production _).fresh _ _ start (by decide)]
    decide
  have yes : b*d ∈ oneMore := by decide
  simp [applyRule,again,yes,show step oneMore b d = bothPresent by decide]

theorem nextThree (ok : plausible R) :
    enabled oneMore (key 4) w ∧ applyRule R oneMore (key 4,w) = twoMore ∧
    enabled twoMore h d ∧ applyRule R twoMore (h,d) = oneMore ∧
    enabled oneMore g b ∧ applyRule R oneMore (g,b) = bothPresent := by
  have second : enabled oneMore (key 4) w := by decide
  refine ⟨second,(production _).fresh _ _ second (by decide),by decide,?_,by decide,?_⟩
  · rw [applyRule,if_neg (fun h => Bool.noConfusion
      (h.2.2.symm.trans (clearBoth ok twoMore).2.1))]
    decide
  rw [applyRule,if_neg (fun h => Bool.noConfusion
    (h.2.2.symm.trans (clearBoth ok oneMore).1))]
  decide

theorem fiveSuffice : effective askK 5 verdict := by
  intro R ok
  obtain ⟨start,one,again,two⟩ := firstPair R
  obtain ⟨new,three,cut,four,last,five⟩ := nextThree ok
  have no : ¬enabled bothPresent (key 4) w := by decide
  have off : applyRule R bothPresent (key 4,w) = bothPresent := by simp [applyRule,step,no]
  rw [theNextChoice,← sameQuestion R ok.1 oneMore]
  have s1 : bothPresent ⊆ oneMore := subset_insert ..
  have s2 : bothPresent ⊆ twoMore := Subset.trans s1 (subset_insert ..)
  cases choice : R oneMore (b,d)
  · rw [choice,if_neg (by decide)] at two
    simp only [restored,safe,reads,leaves,askK,tryTwo,route,one,two,off,if_pos start,
      if_pos again,if_neg no,Concern.Arrangements.follow,safeguards,hits,Subset.refl,s1,
      decide_eq_true start,decide_eq_true again,decide_eq_false no]
    decide
  rw [choice,if_pos rfl] at two
  simp only [restored,safe,reads,leaves,askK,tryTwo,returnIfNeeded,route,
    if_pos start,if_pos again,if_pos new,if_pos cut,one,two,three,four,five,
    Concern.Arrangements.follow,safeguards,hits,Subset.refl,s1,s2,decide_eq_true start,
    decide_eq_true again,decide_eq_true new,decide_eq_true cut,decide_eq_true last]
  decide

theorem fiveNecessary {p : Plan M} {n : ℕ} {judge : List Bool → Bool}
    (ok : effective p n judge) : 5 ≤ n := by
  obtain ⟨keepOld,oldOut⟩ := ok old oldOK
  obtain ⟨keepN,newOut⟩ := ok narrow narrowOK
  rw [theNextChoice] at oldOut newOut
  apply needFive narrowNeedsFive (s := bothPresent) (p := p)
  refine ⟨keepOld,keepN,fun same => ?_⟩
  rw [same] at oldOut
  exact Bool.noConfusion ((oldOut.mp (newOut.mpr misled.2.2.1)).symm.trans misled.2.2.2)

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
