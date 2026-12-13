import EchoPrediction

/-! A worked example using the three preparations of ContactRepair.
    A fair coin selects the first axis. The axis and its outcome
    are available to the speaker. The later question may change. -/
namespace ThreeWords
open ContactEcho LateRead Dao.Analysis.Probability Dao.Analysis.ActionValue
open InformationGap LearnedWords EchoPrediction
noncomputable section

abbrev Seen := Bool × Bool

private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide
private theorem zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
private theorem one_ne_two : (1 : Fin 3) ≠ 2 := by decide
attribute [local simp] two_ne_zero two_ne_one zero_ne_two one_ne_two

def prior : FinDist (Fin 3) where
  w i := if i = 0 then 3/8 else 5/16
  nonneg i := by fin_cases i <;> norm_num
  sumEqOne := by norm_num [Fin.sum_univ_three]

def prepared (i : Fin 3) := if i = 0 then port 0 else if i = 1 then port 2 else port 3

variable (s : Retention)

def observe : FinKernel (Fin 3) Seen := fun i =>
  { w := fun r => (readout prepared s (project (axis r.1)) i).w r.2 / 2
    nonneg := fun _ => div_nonneg (FinDist.nonneg _ _) (by norm_num)
    sumEqOne := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [← Finset.sum_div,FinDist.sumEqOne]
      norm_num }

def records := pushKernel (observe s) prior
def forecast := tests prior prepared (observe s) s

theorem fair (r : Seen) : (records s).w r = 1/4 := by
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;>
    norm_num [records,pushKernel,Fin.sum_univ_three,prior,observe,prepared,readout,axisProb,
      axis,horizontal,vertical,opp,port,ContactRepair.mark,AfterLoss.alone] <;> ring

/-- The two occurrences of k refer to independent contact histories. -/
theorem forecastTable (q b o : Bool) :
    (forecast s q (b,o)).w true =
      1/2 + (if q = b then (if o then 1 else -1) * (if q then 2 else 3) * s.k^2/10 else 0) := by
  have hw : (pushKernel (observe s) prior).w (b,o) = 1/4 := fair s _
  unfold forecast
  rw [answer]
  simp only [mean,Fin.sum_univ_three,sources,hw]
  cases q <;> cases b <;> cases o <;>
    norm_num [prior,observe,prepared,readout,axisProb,axis,horizontal,vertical,opp,
      port,ContactRepair.mark,AfterLoss.alone] <;> first | ring1 | (right; ring1)

theorem falseWeight (q : Bool) (r : Seen) :
    (forecast s q r).w false = 1 - (forecast s q r).w true := by
  have h := (forecast s q r).sumEqOne
  rw [Fintype.sum_bool] at h
  linarith

theorem lawEq (q : Bool) (a b : Seen) :
    forecast s q a = forecast s q b ↔
      (forecast s q a).w true = (forecast s q b).w true := by
  constructor
  · intro h; rw [h]
  · intro h
    apply FinDist.ext
    intro z
    cases z
    · rw [falseWeight,falseWeight,h]
    · exact h

def group (r : Seen) : Fin 3 := if r.1 then 2 else if r.2 then 1 else 0
def three : Vocabulary Seen := ⟨Fin 3,inferInstance,group⟩

theorem firstClasses (live : 0 < s.k) (a b : Seen) :
    forecast s false a = forecast s false b ↔ group a = group b := by
  have pos := sq_pos_of_pos live
  rw [lawEq]
  rcases a with ⟨u,v⟩
  rcases b with ⟨x,y⟩
  cases u <;> cases v <;> cases x <;> cases y <;>
    norm_num [forecastTable,group] <;> linarith

private theorem onlyPair : ∀ a b, group a = group b → a = b ∨
    (a = (true,false) ∧ b = (true,true)) ∨ (a = (true,true) ∧ b = (true,false)) := by
  decide

theorem allClasses (live : 0 < s.k) (a b : Seen) :
    (∀ q, forecast s q a = forecast s q b) ↔ a = b := by
  constructor
  · intro same
    have h := (lawEq s true a b).mp (same true)
    rcases onlyPair a b ((firstClasses s live a b).mp (same false)) with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    all_goals norm_num [forecastTable] at h
    all_goals linarith [sq_pos_of_pos live]
  · rintro rfl q; rfl

theorem erasedClasses (gone : s.k = 0) (a b : Seen) (q : Bool) :
    forecast s q a = forecast s q b := by
  rw [lawEq]
  rcases a with ⟨u,v⟩
  rcases b with ⟨x,y⟩
  simp [forecastTable,gone]

theorem firstPass (live : 0 < s.k) :
    gap (records s) (forecast s false) (speak three) = 0 :=
  (zeroIff _ (fun _ : Unit => forecast s false) three).mpr
    (fun a b _ _ e _ => (firstClasses s live a b).mpr e) ()

theorem conflict (live : 0 < s.k) :
    Clash (records s) (forecast s) three (true,false) (true,true) true true := by
  refine ⟨by rw [fair]; norm_num,by rw [fair]; norm_num,rfl,?_⟩
  norm_num [forecastTable]
  linarith [sq_pos_of_pos live]

def four := revise (forecast s) three (true,false) (true,true) true true

theorem oneLesson (live : 0 < s.k) :
    Lessons (records s) (forecast s) three 1 (four s) ∧
    ∀ (Y : Type) [Fintype Y] (M : Fixed Y),
      gap (records s) (predict prior prepared (observe s) s M) (speak (four s)) = 0 := by
  refine ⟨.next .begin (conflict s live), (allQuestions prior prepared (observe s) s _).mp ?_⟩
  intro a b _ _ same
  apply (allClasses s live a b).mpr
  obtain ⟨forget,apart⟩ := split (conflict s live)
  have old : group a = group b := forget a b same
  change (four s).say (true,false) ≠ (four s).say (true,true) at apart
  rcases onlyPair a b old with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  · exact False.elim (apart same)
  · exact False.elim (apart same.symm)

/-- Optimal probability of guessing the outcome on the second axis. -/
def stake (z : Bool) (r : Seen) := (records s).w r * (forecast s true r).w z

theorem exactPrice :
    value (stake s false) (stake s true) -
      value (through (speak three) (stake s false)) (through (speak three) (stake s true)) =
      s.k^2 / 10 := by
  let code : FinKernel Seen (Fin 3) := fun r => diracDist (group r)
  have coded : value (through code (stake s false)) (through code (stake s true)) = 1/2 := by
    have eq : through code (stake s false) = through code (stake s true) := by
      funext i
      fin_cases i <;>
        norm_num [through,Fintype.sum_prod_type,Fintype.sum_bool,stake,fair,falseWeight,
          forecastTable,code,group,diracDist]
      ring
    rw [eq]
    simp only [value,max_self,through]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,FinDist.sumEqOne,mul_one]
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,stake,fair,forecastTable]
    ring
  change value (stake s false) (stake s true) -
    value (through code (stake s false)) (through code (stake s true)) = _
  rw [coded]
  norm_num [value,Fintype.sum_prod_type,Fintype.sum_bool,stake,fair,falseWeight,forecastTable]
  simp only [max_def]
  split_ifs <;> linarith [sq_nonneg s.k]

#print axioms fair
#print axioms forecastTable
#print axioms falseWeight
#print axioms lawEq
#print axioms firstClasses
#print axioms allClasses
#print axioms erasedClasses
#print axioms firstPass
#print axioms conflict
#print axioms oneLesson
#print axioms exactPrice
end
end ThreeWords
