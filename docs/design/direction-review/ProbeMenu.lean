import ProbePairs

/-!
# The least set of questions preserving the entire comparison

A menu supplies raw binary columns. It need not come from the lattice.
The only restriction on the menu is the order P ≤ H ≤ R. The item U
can speed up a branch but does not improve any of the optimal values
when there is no deadline. This counts types of question, not trials.
-/

namespace ProbeMenu

open LampOrder ProbeReport AdaptiveTrials NoisyTrials TwoQuestions
open AgreementLimit StrategyFrontier GapProbe WornPaths Restart
open ProbePairs CornerStrategies StoredMeasurement
noncomputable section

abbrev Menu := Four → Prop
def allowed (m : Menu) := ∀ a, m a → ordered a
def keeps (m : Menu) := m A ∧ m B ∧ m Z ∧ m V
def minimal (a : Four) := a=A ∨ a=B ∨ a=Z ∨ a=V

def permits (m : Menu) (p : Plan) := m p.first ∧ ∀ i, m (p.second i)
def thin : Plan := ⟨A,fun i => if i then Z else V⟩

def pre (m : Menu) (q w : ℝ) : Set ℝ :=
  {v | ∃ a b d, m a ∧ m b ∧ scoreAt q w (fixed a b) d = v}

def adaptive (m : Menu) (q w : ℝ) : Set ℝ :=
  {v | ∃ p d, permits m p ∧ scoreAt q w p d = v}

def stored (m : Menu) (q w : ℝ) : Set ℝ :=
  {v | ∃ a b, m a ∧ m b ∧ ∃ (Y : Type) (_ : Fintype Y)
      (M : POVM Y) (g : Y → Method) (N : POVM Bool),
      w * names q a b M g + (1-w) * answers q a b N = v}

def preserves (m : Menu) (q : ℝ) :=
  ∀ w ∈ Set.Icc (0:ℝ) 1,
    IsGreatest (pre m q w) (fixedMax q w) ∧
    IsGreatest (adaptive m q w) (joint q w) ∧
    IsGreatest (stored m q w) (StoredFrontier.bestFixed q w)

variable {m : Menu} {q w : ℝ}

theorem thinScores (h : Rate q) (w : ℝ) : scoreAt q w thin usingFixed = joint q w := by
  have f : BranchChoices.full thin := by
    intro i j
    cases i <;> cases j <;> decide
  have k : BranchChoices.indirect thin := by
    refine ⟨by unfold BranchChoices.direct thin; decide,fun i => ?_⟩
    cases i <;> unfold BranchChoices.direct thin <;> decide
  have t : BranchChoices.specialized thin = 2 := rfl
  have a : accuracy q thin usingFixed = (1-q)^2 := by
    simp [accuracy,Fintype.sum_prod_type,mass,bit,thin,usingFixed,AdaptiveTrials.get,A,Z,V]
    ring
  unfold scoreAt joint
  rw [a,FocusPrice.accuracyExact h f k,t]
  unfold middle TwoQuestions.direct parity FocusPrice.swing
  push_cast
  ring

theorem thinAtNine {u : Device} (h : Ready u false) :
    prepare u (2,5) (fun b => if b then (6,9) else (3,5)) = thin := by
  unfold prepare thin
  rw [Plan.mk.injEq]
  refine ⟨(probes h).1,?_⟩
  funext i
  cases i
  · exact (probes h).2.1
  · exact col h (by decide : 0 < 6) (by decide : 9 ≤ 9)

private theorem preset (e : allowed m) (k : keeps m) (h : Rate q)
    (l : w ∈ Set.Icc (0:ℝ) 1) : IsGreatest (pre m q w) (fixedMax q w) := by
  constructor
  · rw [← (endpoints h w).1]
    rcases le_total (scoreAt q w late usingFixed) (scoreAt q w dedicated pick) with p|p
    · rw [max_eq_right p]; exact ⟨Z,V,pick,k.2.2.1,k.2.2.2,rfl⟩
    · rw [max_eq_left p]; exact ⟨A,B,usingFixed,k.1,k.2.1,rfl⟩
  · rintro _ ⟨a,b,d,x,y,rfl⟩
    exact fixedBound (close (e _ x)) (close (e _ y)) h l d

private theorem feedback (e : allowed m) (k : keeps m) (h : Rate q)
    (l : w ∈ Set.Icc (0:ℝ) 1) : IsGreatest (adaptive m q w) (joint q w) := by
  constructor
  · refine ⟨thin,usingFixed,⟨k.1,fun i => ?_⟩,thinScores h w⟩
    cases i
    · exact k.2.2.2
    · exact k.2.2.1
  · rintro _ ⟨p,d,⟨a,b⟩,rfl⟩
    have ok : valid p := ⟨close (e _ a),fun i => close (e _ (b i))⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (NoisyTrials.ceiling h p d) l.1)
      (mul_le_mul_of_nonneg_left (AgreementLimit.ceiling h ok) (sub_nonneg.mpr l.2))

private theorem jointReadout (e : allowed m) (k : keeps m) (h : Rate q)
    (l : w ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (stored m q w) (StoredFrontier.bestFixed q w) := by
  unfold StoredFrontier.bestFixed
  constructor
  · rcases le_total (StoredFrontier.full q w) (StoredFrontier.partialValue q w) with p|p
    · rw [max_eq_right p]
      obtain ⟨M,N,x,y⟩ := dedicatedOptima h
      exact ⟨Z,V,k.2.2.1,k.2.2.2,Option Bool,inferInstance,M,CornerStrategies.choose,N,
        congrArg₂ (fun r s => w*r+(1-w)*s) x y⟩
    · rw [max_eq_left p]
      obtain ⟨x,y⟩ := StoredFrontier.squareOptima h
      exact ⟨A,B,k.1,k.2.1,Word,inferInstance,StoredFrontier.basis,usingFixed,
        StoredFrontier.equalPins,congrArg₂ (fun r s => w*r+(1-w)*s) x y⟩
  · rintro _ ⟨a,b,i,j,Y,f,M,g,N,rfl⟩
    have x := close (e _ i)
    have y := close (e _ j)
    by_cases sep : Separate a b
    · obtain ⟨r,s⟩ := StoredFrontier.squareBounds h x y sep M g N
      exact (add_le_add (mul_le_mul_of_nonneg_left r l.1)
        (mul_le_mul_of_nonneg_left s (sub_nonneg.mpr l.2))).trans (le_max_left _ _)
    · have r := nameLimit sep h M g
      have s := answerLimit x y sep h N
      exact (add_le_add (mul_le_mul_of_nonneg_left r l.1)
        (mul_le_mul_of_nonneg_left s (sub_nonneg.mpr l.2))).trans (le_max_right _ _)

theorem sufficient (e : allowed m) (k : keeps m) (h : Rate q) : preserves m q :=
  fun _ l => ⟨preset e k h l,feedback e k h l,jointReadout e k h l⟩

private theorem both {a b c d : Four} (x : m a) (y : m b) (v : unordered a b c d) :
    m c ∧ m d := by
  rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨x,y⟩
  · exact ⟨y,x⟩

/-- Already forced by just the two separate classical fixed optima. -/
theorem necessary (e : allowed m) (l : 0 < q) (r : q < 1/2)
    (all : fixedMax q 1 ∈ pre m q 1) (one : fixedMax q 0 ∈ pre m q 0) : keeps m := by
  obtain ⟨a,b,d,x,y,f⟩ := all
  obtain ⟨i,j,c,s,t,g⟩ := one
  simp only [scoreAt,fixedMax,sub_self,zero_mul,add_zero,one_mul] at f
  simp only [scoreAt,fixedMax,sub_zero,zero_mul,zero_add,one_mul] at g
  have n := requiredNames (e _ x) (e _ y) ⟨l.le,r.le⟩ r
    (le_trans (le_max_left _ _) f.ge)
  have h := requiredAnswer (e _ s) (e _ t) l r
    (le_trans (le_max_right _ _) g.ge)
  obtain ⟨A',B'⟩ := both x y n
  exact ⟨A',B',both s t h⟩

theorem exact (e : allowed m) (l : 0 < q) (r : q < 1/2) :
    preserves m q ↔ keeps m :=
  ⟨fun h => necessary e l r (h 1 ⟨zero_le_one,le_rfl⟩).1.1
    (h 0 ⟨le_rfl,zero_le_one⟩).1.1,fun k => sufficient e k ⟨l.le,r.le⟩⟩

theorem least (l : 0 < q) (r : q < 1/2) :
    preserves minimal q ∧ ∀ m, allowed m → preserves m q → ∀ a, minimal a → m a := by
  constructor
  · apply sufficient _ _ ⟨l.le,r.le⟩
    · intro a k
      rcases k with rfl|rfl|rfl|rfl <;> decide
    · simp [keeps,minimal]
  · intro m e h a k
    obtain ⟨a1,a2,a3,a4⟩ := (exact e l r).mp h
    rcases k with rfl|rfl|rfl|rfl <;> assumption

theorem time {u : Device} (h : Ready u false) (l : 0 < q) (r : q < 1/2)
    (T : Nat) : preserves (possible u T) q ↔ 9 ≤ T := by
  have all : allowed (possible u T) := by
    rintro _ ⟨g,t,p,_,rfl⟩
    exact chain h p t
  rw [exact all l r]
  constructor
  · rintro ⟨_,⟨g,t,p,v,e⟩,_⟩
    by_contra! k
    have y := early h p (show t ≤ 8 by omega)
    rw [e] at y
    exact (by decide : ¬ Early B) y
  · intro k
    have keep (a : Four) (v : ordered a) : possible u T a := by
      obtain ⟨g,t,p,w,f⟩ := (throughNine h a).mpr v
      exact ⟨g,t,p,w.trans k,f⟩
    exact ⟨keep _ (by decide),keep _ (by decide),keep _ (by decide),keep _ (by decide)⟩

#print axioms thinScores
#print axioms thinAtNine
#print axioms sufficient
#print axioms necessary
#print axioms exact
#print axioms least
#print axioms time

end
end ProbeMenu
