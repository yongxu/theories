import FocusPrice

/-!
# Exact image of the noiselessly identifying two-test trees

We compute the possible score pairs for the physical switch. The
formula being instantiated in FocusPrice holds for arbitrary indirect
four-origin binary experiments. Changing the available questions
changes the conclusion.
-/

namespace ThreeRecords

open WornPaths Restart ProbeReport GapProbe AdaptiveTrials NoisyTrials
open TwoQuestions TrialInformation BranchChoices FocusPrice

noncomputable section

def half : Plan := ⟨late.first,fun b => if b then responsive.second true else late.second false⟩
def reach (u : Device) (p : Plan) :=
  ∃ (x : Probe) (y : Bool → Probe), 0 < x.1 ∧ (∀ z, 0 < (y z).1) ∧ prepare u x y = p

variable {u : Device} {q : ℝ}

theorem constrained (h : Ready u false) {p} (z : reach u p) : indirect p := by
  obtain ⟨x,y,p,r,rfl⟩ := z
  exact ⟨notDirect (SingleGap.neverThird h p _),
    fun i => notDirect (SingleGap.neverThird h (r i) _)⟩

theorem realization (h : Ready u false) :
    reach u late ∧ reach u half ∧ reach u responsive := by
  obtain ⟨a,b,_⟩ := fromWork h
  refine ⟨⟨(2,5),fun _ => (5,9),by decide,fun _ => (show 0 < 5 from by decide),b⟩,
    ⟨(2,5),fun v => if v then (4,5) else (5,9),by decide,fun v => ?_,?_⟩,
    ⟨(2,5),fun v => if v then (4,5) else (3,5),by decide,fun v => ?_,a⟩⟩
  · cases v <;> decide
  · unfold prepare half
    rw [Plan.mk.injEq]
    refine ⟨(probes h).1,?_⟩
    funext v
    cases v
    · exact (probes h).2.2.2
    · exact (probes h).2.2.1
  · cases v <;> decide

theorem counts :
    (full late ∧ specialized late = 0) ∧ (full half ∧ specialized half = 1) ∧
    full responsive ∧ specialized responsive = 2 := by
  refine ⟨⟨?_,rfl⟩,⟨?_,rfl⟩,?_,rfl⟩
  all_goals
    intro x y
    cases x <;> cases y <;> decide

theorem positive (lo : 0 < q) (hi : q < 1/2) : 0 < price q := by
  have r : Rate q := ⟨lo.le,hi.le⟩
  have k : indirect responsive := by
    refine ⟨by unfold BranchChoices.direct responsive; decide,fun x => ?_⟩
    cases x <;> unfold BranchChoices.direct responsive <;> decide
  have e := informationExact r counts.2.2.1 k
  rw [counts.2.2.2] at e
  norm_num at e
  linarith only [e,(opposite lo hi r).1]

def point (h : Rate q) (p : Plan) := (best q p .agree,information h p)
def level (h : Rate q) (n : Nat) :=
  (parity q + n*swing q/4, information h late - n*price q)

/-- Every such *deterministic plan* has a decoder achieving the global
identification bound. The pair is optimal class accuracy and information
about the full origin. All three points are attained from physical gaps. -/
theorem spectrum (start : Ready u false) (r : Rate q) (v : ℝ × ℝ) :
    (∃ p, reach u p ∧ full p ∧ point r p = v) ↔
      v = level r 0 ∨ v = level r 1 ∨ v = level r 2 := by
  have eq (p : Plan) (x : reach u p) (f : full p) : point r p = level r (specialized p) := by
    have c := constrained start x
    unfold point level
    exact Prod.ext (accuracyExact r f c) (by linarith only [informationExact r f c])
  obtain ⟨a,b,c⟩ := realization start
  obtain ⟨⟨i,k⟩,⟨j,l⟩,d,m⟩ := counts
  constructor
  · rintro ⟨p,x,f,rfl⟩
    rw [eq p x f]
    rcases rangeThree p with w|w|w <;> rw [w] <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨late,a,i,k ▸ eq late a i⟩
    · exact ⟨half,b,j,l ▸ eq half b j⟩
    · exact ⟨responsive,c,d,m ▸ eq responsive c d⟩

/-- An additional port directly reporting the desired class is outside
the contact restriction. Using it makes a fixed plan beat the previous
class ceiling while preserving the full identification score. -/
def added : Plan := ⟨late.first, fun _ => (true,false,false,true)⟩

theorem changed (lo : 0 < q) (hi : q < 1/2) :
    (∃ d, accuracy q added d = (1-q)^2) ∧ middle q < best q added .agree := by
  have f : full added := by intro i j; cases i <;> cases j <;> decide
  refine ⟨names f q,?_⟩
  have v := (optimum q added .agree).1 Prod.snd
  apply lt_of_lt_of_le _ v
  simp [Dao.Analysis.ActionValue.score,weight,yesPartner,noPartner,Fintype.sum_prod_type,
    mass,bit,added,late,AdaptiveTrials.get,middle,TwoQuestions.direct,parity]
  linarith only [mul_pos lo (show 0 < 1-2*q by linarith)]

#print axioms constrained
#print axioms realization
#print axioms counts
#print axioms positive
#print axioms spectrum
#print axioms changed

end
end ThreeRecords
