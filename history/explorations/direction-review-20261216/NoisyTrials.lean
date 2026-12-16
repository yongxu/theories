import SingleGap
import Dao.Analysis.ActionValue

/-!
# Two noisy reports about the same unknown mechanism

The first *received* bit selects the second preparation. The source
mechanism is held fixed and the state is reset. Both bits pass through
independent binary symmetric channels with crossover q. The prior is
uniform on the four mechanisms. Times are measured within each trial.
-/

namespace NoisyTrials

open WornPaths Restart GapProbe ProbeReport AdaptiveTrials Dao.Analysis.Probability
noncomputable section

abbrev Word := Bool × Bool
structure Plan where
  first : Four
  second : Bool → Four

def prepare (u : Device) (x : Probe) (y : Bool → Probe) : Plan :=
  ⟨column u x.1 x.2,fun b => column u (y b).1 (y b).2⟩

def responsive : Plan :=
  ⟨(true,true,false,false), fun b =>
    if b then (false,true,false,false) else (true,true,true,false)⟩
def late : Plan :=
  ⟨(true,true,false,false),fun _ => (true,false,true,false)⟩
def early : Plan :=
  ⟨(true,true,false,false),fun _ => (true,true,true,false)⟩

theorem fromWork {u : Device} (h : Ready u false) :
    prepare u (2,5) (fun b => if b then (4,5) else (3,5)) = responsive ∧
    prepare u (2,5) (fun _ => (5,9)) = late ∧ prepare u (2,5) (fun _ => (3,5)) = early := by
  obtain ⟨a,b,c,d⟩ := probes h
  have f : (fun z : Bool => column u (if z then (4,5) else (3,5)).1
                  (if z then (4,5) else (3,5)).2) = responsive.second := by
    funext z
    cases z
    · exact b
    · exact c
  unfold prepare
  dsimp only
  rw [a,f,b,d]
  exact ⟨rfl,rfl,rfl⟩

def Rate (q : ℝ) := 0 ≤ q ∧ q ≤ 1/2
def bit (q : ℝ) (x y : Bool) := if x = y then 1-q else q
def mass (q : ℝ) (p : Plan) (m : Method) (w : Word) :=
  bit q (get p.first m) w.1 * bit q (get (p.second w.1) m) w.2

variable {q : ℝ}

private theorem lawful (h : Rate q) (x y : Bool) :
    0 ≤ bit q x y ∧ bit q x y ≤ 1-q := by
  unfold bit
  split <;> constructor <;> linarith [h.1,h.2]

def report (h : Rate q) (p : Plan) (m : Method) : FinDist Word where
  w := mass q p m
  nonneg w := mul_nonneg (lawful h _ _).1 (lawful h _ _).1
  sumEqOne := by
    have total (x : Bool) : ∑ b, bit q x b = 1 := by
      cases x <;> simp [bit]
    unfold mass
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,total,mul_one]

/-- Sum joint masses on each transcript and the hypothesis
selected there, including the factor from the uniform prior. -/
def accuracy (q : ℝ) (p : Plan) (read : Word → Method) :=
  (∑ w, mass q p (read w) w) / 4

theorem ceiling (h : Rate q) (p : Plan) (read : Word → Method) :
    accuracy q p read ≤ (1-q)^2 := by
  have each (w : Word) : mass q p (read w) w ≤ (1-q)^2 := by
    rw [sq]
    exact mul_le_mul (lawful h _ _).2 (lawful h _ _).2 (lawful h _ _).1
      (by linarith [h.2])
  have v := Finset.sum_le_sum (s := Finset.univ) (fun w _ => each w)
  simp [Word] at v
  unfold accuracy
  linarith

def usingFeedback (w : Word) : Method :=
  if w.1 then (if w.2 then .delay else .reverse) else (if w.2 then .hold else .pass)
def usingFixed (w : Word) : Method :=
  if w.1 then (if w.2 then .reverse else .delay) else (if w.2 then .hold else .pass)
def usingEarly (w : Word) : Method :=
  if w.1 then .reverse else (if w.2 then .hold else .pass)

theorem attains (q : ℝ) :
    accuracy q responsive usingFeedback = (1-q)^2 ∧
    accuracy q late usingFixed = (1-q)^2 ∧
    accuracy q early usingEarly = (3*(1-q)^2 + q*(1-q))/4 := by
  simp [accuracy,Fintype.sum_prod_type,mass,bit,
    responsive,late,early,usingFeedback,usingFixed,usingEarly,AdaptiveTrials.get]
  constructor <;> ring

def fixed (a b : Four) : Plan := ⟨a,fun _ => b⟩

/-- Four possible two-bit words. If every word is used, the four
origins have distinct labels. -/
theorem missing {a b : Four} (failure : ¬ Separate a b) :
    ∃ w : Word, ∀ m, (get a m,get b m) ≠ w := by
  by_contra! full
  let tag (m : Method) : Word := (get a m,get b m)
  let label (w : Word) := tag (usingFixed w)
  have onto : Function.Surjective label := by
    intro w
    obtain ⟨m,rfl⟩ := full w
    cases m
    · exact ⟨(true,true),rfl⟩
    · exact ⟨(true,false),rfl⟩
    · exact ⟨(false,true),rfl⟩
    · exact ⟨(false,false),rfl⟩
  have inj : Function.Injective label := Finite.injective_iff_surjective.mpr onto
  have different (x y : Word) (e : x ≠ y) : label x ≠ label y := fun h => e (inj h)
  exact failure ⟨different (true,true) (true,false) (by decide),
      different (true,true) (false,true) (by decide),different (true,true) (false,false) (by decide),
      different (true,false) (false,true) (by decide),different (true,false) (false,false) (by decide),
      different (false,true) (false,false) (by decide)⟩

theorem missingBound {a b : Four} (failure : ¬ Separate a b)
    (h : Rate q) (read : Word → Method) :
    accuracy q (fixed a b) read ≤ (3*(1-q)^2 + q*(1-q))/4 := by
  let p := fixed a b
  obtain ⟨z,no⟩ := missing failure
  have less : mass q p (read z) z ≤ q*(1-q) := by
    have e : (get p.first (read z), get (p.second z.1) (read z)) ≠ z := no _
    unfold mass bit
    split <;> split
    · exact False.elim (e (Prod.ext ‹_› ‹_›))
    · exact le_of_eq (mul_comm _ _)
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (by linarith [h.2]) h.1
  have all (w : Word) : mass q p (read w) w ≤
      if w = z then q*(1-q) else (1-q)^2 := by
    split
    · subst w; exact less
    · rw [sq]
      exact mul_le_mul (lawful h _ _).2 (lawful h _ _).2 (lawful h _ _).1
        (by linarith [h.2])
  have v := Finset.sum_le_sum (s := Finset.univ) (fun w _ => all w)
  change (∑ w, mass q p (read w) w) / 4 ≤ _
  suffices eq : (∑ w : Word, if w = z then q*(1-q) else (1-q)^2) =
        3*(1-q)^2 + q*(1-q) by rw [eq] at v; linarith
  rcases z with ⟨r,s⟩
  cases r <;> cases s <;> simp [Fintype.sum_prod_type] <;> ring

theorem earlyBound {u : Device} (start : Ready u false) (h : Rate q)
    {x y : Probe} (a : Allowed 8 x) (b : Allowed 8 y) (read : Word → Method) :
    accuracy q (prepare u x (fun _ => y)) read ≤ (3*(1-q)^2 + q*(1-q))/4 := by
  exact missingBound (overlap (ProbeReport.early start a.1 a.2)
    (ProbeReport.early start b.1 b.2)) h read

#print axioms missing
#print axioms missingBound
#print axioms fromWork
#print axioms report
#print axioms ceiling
#print axioms attains
#print axioms earlyBound

end
end NoisyTrials
