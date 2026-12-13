import PairEcho
import ProbabilityCore.FiniteProbKrylov

/-!
# The expected value of a single optional sign read

Condition on the full past, including the available queries. Under each model
h, a question returns one sign of mean a h. After seeing it, use the posterior
mean of b to predict a separate consequence. Given h, the risk of that
consequence at a fixed forecast must be unchanged by the question and its
outcome. The loss differences required below hold both for a deterministic
target b h and for a fresh random outcome with conditional mean b h.

This measures an ideal one-step information value inside the declared model
family. The prior, the available questions, the targets and their prices are
inputs. Limited action menus, misspecification, model fitting and affordability
can change the realized return.
-/

namespace Worth
open FiniteProb
noncomputable section
variable {H : Type} [Fintype H]

/-- Unnormalized first moment. Raw weights also describe the two branches. -/
def moment (v b : H → ℝ) := ∑ h, v h * b h

def bill (v : H → ℝ) (risk : H → ℝ → ℝ) (f : ℝ) :=
  ∑ h, v h * risk h f

/-- On a branch of mass zero Lean returns zero. Such a branch contributes
zero to all bills. No conditional distribution is asserted there. -/
def answer (v b : H → ℝ) := moment v b / (∑ h, v h)

private theorem absent (v b : H → ℝ) (nonneg : ∀ h, 0 ≤ v h) (null : ∑ h, v h = 0) :
    moment v b = 0 := by
  have all := (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => nonneg h)).mp null
  exact Finset.sum_eq_zero fun h hh => by rw [all h hh, zero_mul]

/-- The new forecast minimizes the bill. Its exact improvement over f
is the squared centered moment divided by the mass of this branch. -/
theorem branch (v b : H → ℝ) (nonneg : ∀ h, 0 ≤ v h)
    (risk : H → ℝ → ℝ)
    (law : ∀ h f g, risk h f - risk h g = (b h - f)^2 - (b h - g)^2)
    (f : ℝ) :
    bill v risk f - bill v risk (answer v b) =
      (moment v b - (∑ h, v h) * f)^2 / (∑ h, v h) := by
  have compare (g : ℝ) :
      bill v risk f - bill v risk g =
        2 * (g-f) * moment v b + (f^2 - g^2) * (∑ h, v h) := by
    unfold bill moment
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    rw [← mul_sub, law]
    ring
  rw [compare, answer]
  by_cases null : ∑ h, v h = 0
  · simp [absent v b nonneg null, null]
  · field_simp
    ring

variable (w : FinDist H) (a b : H → ℝ)

/-- Prior weight times conditional query-outcome probability. -/
def weight (y : Bool) (h : H) :=
  w.w h * ((1 + (if y then 1 else -1) * a h) / 2)

def covariance := moment w.w (fun h => a h * b h) - moment w.w a * moment w.w b

/-- The centered dot product used to score a menu column. -/
theorem cross :
    covariance w a b =
      ∑ h, w.w h * (a h - moment w.w a) * (b h - moment w.w b) := by
  calc
    _ = moment w.w (fun h => a h * b h) - moment w.w a * moment w.w b -
        moment w.w a * moment w.w b + (∑ h, w.w h) * (moment w.w a * moment w.w b) := by
      rw [w.sum_eq_one, one_mul, covariance]
      ring
    _ = _ := by
      let x := moment w.w a
      let y := moment w.w b
      change (∑ h, w.w h * (a h * b h)) - (∑ h, w.w h * a h) * y -
        x * (∑ h, w.w h * b h) + (∑ h, w.w h) * (x * y) =
          ∑ h, w.w h * (a h - x) * (b h - y)
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      ring

private theorem positive (bounded : ∀ h, |a h| ≤ 1) (y : Bool) (h : H) :
    0 ≤ weight w a y h := by
  refine mul_nonneg (w.nonneg h) (div_nonneg ?_ (by norm_num))
  obtain ⟨lo,hi⟩ := abs_le.mp (bounded h)
  cases y <;> simp <;> linarith

/-- Bayes reweighting on an outcome of positive probability. -/
def posterior (bounded : ∀ h, |a h| ≤ 1) (y : Bool)
    (live : 0 < ∑ h, weight w a y h) : FinDist H where
  w h := weight w a y h / (∑ k, weight w a y k)
  nonneg h := div_nonneg (positive w a bounded y h) live.le
  sum_eq_one := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ live.ne'

/-- The common factor 1/2 can be cancelled before normalization. -/
theorem update (bounded : ∀ h, |a h| ≤ 1) (y : Bool)
    (live : 0 < ∑ h, weight w a y h) (h : H) :
    let raw := fun k => w.w k * (1 + (if y then 1 else -1) * a k)
    (posterior w a bounded y live).w h = raw h / (∑ k, raw k) := by
  have twice (k) : w.w k * (1 + (if y then 1 else -1) * a k) =
      2 * weight w a y k := by unfold weight; ring
  simp only [posterior, twice, ← Finset.mul_sum]
  exact (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm

theorem conditional (bounded : ∀ h, |a h| ≤ 1) (y : Bool)
    (live : 0 < ∑ h, weight w a y h) :
    answer (weight w a y) b = moment (posterior w a bounded y live).w b := by
  simp only [answer, moment, posterior, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem mass (y : Bool) :
    (∑ h, weight w a y h) = (1 + (if y then 1 else -1) * moment w.w a) / 2 := by
  calc
    _ = ∑ h, (w.w h + (if y then 1 else -1) * (w.w h * a h)) * (2:ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro h _
      unfold weight
      ring
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, w.sum_eq_one, ← Finset.mul_sum,
        moment, div_eq_mul_inv]

theorem centered (y : Bool) :
    moment (weight w a y) b - (∑ h, weight w a y h) * moment w.w b =
      (if y then 1 else -1) * covariance w a b / 2 := by
  have raw : moment (weight w a y) b = (moment w.w b +
      (if y then 1 else -1) * moment w.w (fun h => a h * b h)) / 2 := by
    simp only [moment, div_eq_mul_inv, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    unfold weight
    ring
  rw [raw, mass, covariance]
  ring

theorem variance :
    1 - (moment w.w a)^2 =
      4 * (∑ h, weight w a true h) * (∑ h, weight w a false h) := by
  rw [mass, mass]
  norm_num
  ring

private theorem uninformative (bounded : ∀ h, |a h| ≤ 1) (y : Bool)
    (null : ∑ h, weight w a y h = 0) : covariance w a b = 0 := by
  have eq := centered w a b y
  rw [absent _ _ (positive w a bounded y) null, null] at eq
  cases y <;> norm_num at eq <;> linarith

theorem deterministic (bounded : ∀ h, |a h| ≤ 1)
    (zero : 1 - (moment w.w a)^2 = 0) : covariance w a b = 0 := by
  rw [variance] at zero
  rcases mul_eq_zero.mp zero with left | right
  · exact uninformative w a b bounded true
      ((mul_eq_zero.mp left).resolve_left (by norm_num))
  · exact uninformative w a b bounded false right

/-- Under a common prior, a candidate query is valuable through its
covariance with a future target. The denominator is the variance of the
observed sign, which may include substantial measurement noise. -/
def value := (covariance w a b)^2 / (1 - (moment w.w a)^2)

/-- Variation in the observations alone cannot justify a paid question.
For a fixed target the exact strict-improvement test is covariance. -/
theorem useful (bounded : ∀ h, |a h| ≤ 1) :
    0 < value w a b ↔ covariance w a b ≠ 0 := by
  constructor
  · intro pos zero
    simp [value, zero] at pos
  · intro informative
    have ne : 1 - (moment w.w a)^2 ≠ 0 := fun eq =>
      informative (deterministic w a b bounded eq)
    have massNonneg (y : Bool) : 0 ≤ ∑ h, weight w a y h :=
      Finset.sum_nonneg fun h _ => positive w a bounded y h
    refine div_pos (sq_pos_of_ne_zero informative) (lt_of_le_of_ne ?_ ne.symm)
    rw [variance]
    exact mul_nonneg (mul_nonneg (by norm_num) (massNonneg true)) (massNonneg false)

def before (risk : H → ℝ → ℝ) :=
  bill w.w risk (moment w.w b)

def after (risk : H → ℝ → ℝ) :=
  bill (weight w a true) risk (answer (weight w a true) b) +
  bill (weight w a false) risk (answer (weight w a false) b)

private theorem split (risk : H → ℝ → ℝ) (f : ℝ) :
    bill w.w risk f =
      bill (weight w a true) risk f + bill (weight w a false) risk f := by
  unfold bill
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp only [weight, if_true, Bool.false_eq_true, if_false]
  ring

private theorem combine (p q c : ℝ) (total : p + q = 1)
    (hp : p = 0 → c = 0) (hq : q = 0 → c = 0) :
    (c/2)^2 / p + (-c/2)^2 / q = c^2 / (4*p*q) := by
  by_cases h : p = 0
  · simp [hp h]
  by_cases k : q = 0
  · simp [hq k]
  calc
    _ = c^2 * (p+q) / (4*p*q) := by
      field_simp
      ring
    _ = _ := by rw [total, mul_one]

/-- Equality includes a deterministic answer. There, covariance is
zero by deterministic, and the gain vanishes. -/
theorem reduction (bounded : ∀ h, |a h| ≤ 1)
    (risk : H → ℝ → ℝ)
    (law : ∀ h f g, risk h f - risk h g = (b h - f)^2 - (b h - g)^2) :
    before w b risk - after w a b risk = value w a b := by
  rw [before, after, split w a risk, add_sub_add_comm,
      branch _ b (positive w a bounded true) risk law,
      branch _ b (positive w a bounded false) risk law, centered, centered,
      value, variance]
  simp only [if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
  refine combine _ _ _ ?_ (uninformative w a b bounded true)
    (uninformative w a b bounded false)
  rw [mass, mass]
  norm_num
  ring

/-- The excess bill for a forecast constrained by an actual menu.
This remains zero on an impossible branch. -/
def regret (v b : H → ℝ) (f : ℝ) :=
  (∑ h, v h) * (f - answer v b)^2

private theorem penalty (v b : H → ℝ) (nonneg : ∀ h, 0 ≤ v h)
    (risk : H → ℝ → ℝ)
    (law : ∀ h f g, risk h f - risk h g = (b h - f)^2 - (b h - g)^2)
    (f : ℝ) :
    bill v risk f - bill v risk (answer v b) = regret v b f := by
  rw [branch _ b nonneg risk law, regret, answer]
  by_cases null : ∑ h, v h = 0
  · simp [null]
  · field_simp
    ring

/-- Replace the posterior means by actual feasible forecasts, including
rounding or refusal. Each terminal restriction costs precisely its squared
distance to the relevant posterior mean times that branch's probability.
The old forecast might itself be restricted. -/
theorem limited (bounded : ∀ h, |a h| ≤ 1)
    (risk : H → ℝ → ℝ)
    (law : ∀ h f g, risk h f - risk h g = (b h - f)^2 - (b h - g)^2)
    (old : ℝ) (next : Bool → ℝ) :
    bill w.w risk old -
      (bill (weight w a true) risk (next true) + bill (weight w a false) risk (next false)) =
      value w a b + (old - moment w.w b)^2 -
        (regret (weight w a true) b (next true) + regret (weight w a false) b (next false)) := by
  have prior := penalty w.w b w.nonneg risk law old
  simp only [regret, answer, w.sum_eq_one, div_one, one_mul] at prior
  have ideal := reduction w a b bounded risk law
  unfold before after at ideal
  linarith only [prior, ideal,
    penalty _ b (positive w a bounded true) risk law (next true),
    penalty _ b (positive w a bounded false) risk law (next false)]

theorem optimal (bounded : ∀ h, |a h| ≤ 1)
    (risk : H → ℝ → ℝ)
    (law : ∀ h f g, risk h f - risk h g = (b h - f)^2 - (b h - g)^2)
    (guess : Bool → ℝ) :
    after w a b risk ≤
      bill (weight w a true) risk (guess true) + bill (weight w a false) risk (guess false) := by
  have best (y : Bool) : bill (weight w a y) risk (answer (weight w a y) b) ≤
      bill (weight w a y) risk (guess y) := by
    rw [← sub_nonneg, branch _ b (positive w a bounded y) risk law]
    exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun h _ => positive w a bounded y h)
  exact add_le_add (best true) (best false)

/-- Squared error on the target itself. No assumption on its range. -/
theorem squared (bounded : ∀ h, |a h| ≤ 1) :
    before w b (fun h f => (b h-f)^2) - after w a b (fun h f => (b h-f)^2) =
      (covariance w a b)^2 / (1 - (moment w.w a)^2) :=
  reduction w a b bounded _ (fun _ _ _ => rfl)

/-- Pay once to ask a question, then use its answer on a whole batch.
The total is the sum of separate risk improvements even when the targets
within a model are dependent. A fee quoted per row should be multiplied
by the batch size. -/
theorem price {I : Type} [Fintype I] (targets : I → H → ℝ)
    (bounded : ∀ h, |a h| ≤ 1) (risk : I → H → ℝ → ℝ)
    (law : ∀ i h f g, risk i h f - risk i h g =
      (targets i h - f)^2 - (targets i h - g)^2)
    (fee : ℝ) :
    (∑ i, after w a (targets i) (risk i)) + fee < (∑ i, before w (targets i) (risk i)) ↔
      fee < ∑ i, value w a (targets i) := by
  rw [add_comm, ← lt_sub_iff_add_lt, ← Finset.sum_sub_distrib]
  simp_rw [fun i => reduction w a (targets i) bounded (risk i) (law i)]

/-- The implementation asks about one row and averages over a nonempty
reference menu. At scale T it prices that menu as T later uses of a
uniformly selected row. The actual future distribution may differ. -/
theorem quote {n : ℕ} (targets : Fin (n+1) → H → ℝ)
    (bounded : ∀ h, |a h| ≤ 1) (risk : Fin (n+1) → H → ℝ → ℝ)
    (law : ∀ i h f g, risk i h f - risk i h g =
      (targets i h - f)^2 - (targets i h - g)^2)
    (T : ℕ) (fee : ℝ) :
    (T:ℝ) * ((∑ i, after w a (targets i) (risk i)) / ((n:ℝ)+1)) + fee <
      (T:ℝ) * ((∑ i, before w (targets i) (risk i)) / ((n:ℝ)+1)) ↔
    fee < (T:ℝ) * ((∑ i, (covariance w a (targets i))^2) / ((n:ℝ)+1)) /
      (1 - (moment w.w a)^2) := by
  rw [add_comm, ← lt_sub_iff_add_lt, ← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [fun i => reduction w a (targets i) bounded (risk i) (law i), value, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring_nf

/-! A strict separation for a two-program menu. Both model weights
move, yet choosing the most likely program always yields the original
prediction. The ideal posterior-mean value is strictly positive. -/

def prior : FinDist Bool where
  w h := if h then 3/4 else 1/4
  nonneg h := by cases h <;> norm_num
  sum_eq_one := by norm_num [Fintype.sum_bool]

theorem fixedWinner :
    let q := fun h : Bool => if h then (1:ℝ)/4 else -1/4
    let t := fun h : Bool => if h then (1:ℝ)/2 else -1/2
    let r := fun h f => (t h - f)^2
    value prior q t = 1/112 ∧ prior.w false < prior.w true ∧
    (∀ y, weight prior q y false < weight prior q y true) ∧
    bill prior.w r (t true) -
      (bill (weight prior q true) r (t true) + bill (weight prior q false) r (t true)) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [value, covariance, prior, moment, Fintype.sum_bool]
  · norm_num [prior]
  · intro y
    cases y <;> norm_num [weight, prior]
  · norm_num [bill, weight, prior, Fintype.sum_bool]

/-- The same formula for a fresh, conditionally independent read of
two contact experiments. Each model specifies the sites and the axes.
The outcome has the actual conditional square loss of PairEcho. -/
theorem echo (bounded : ∀ h, |a h| ≤ 1)
    (left right : H → PairEcho.Site) (u v : H → ContactEcho.Phase) :
    let target := fun h => PairEcho.signal (left h) (u h) * PairEcho.signal (right h) (v h)
    let risk := fun h => PairEcho.risk (left h) (right h) (u h) (v h)
    before w target risk - after w a target risk = value w a target :=
  reduction w a _ bounded _ (fun h => PairEcho.gain (left h) (right h) (u h) (v h))

/-- A possible question can itself be a fresh paired read. Its law
supplies the bounded query mean required by echo and the branch weights. -/
theorem contactQuery (left right : H → PairEcho.Site) (u v : H → ContactEcho.Phase) :
    let query := fun h => PairEcho.signal (left h) (u h) * PairEcho.signal (right h) (v h)
    (∀ h, |query h| ≤ 1) ∧
    (∀ h, weight w query true h =
      w.w h * PairEcho.same (left h) (right h) (u h) (v h)) ∧
    (∀ h, weight w query false h =
      w.w h * PairEcho.opposite (left h) (right h) (u h) (v h)) := by
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨pos,neg,total⟩ := PairEcho.normalized (left h) (right h) (u h) (v h)
    rw [← PairEcho.signedMean]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [weight, PairEcho.probabilitySame]
  · have total := (PairEcho.normalized (left h) (right h) (u h) (v h)).2.2
    rw [PairEcho.probabilitySame] at total
    apply congrArg (w.w h * ·)
    norm_num
    linarith

end
#print axioms branch
#print axioms cross
#print axioms update
#print axioms conditional
#print axioms mass
#print axioms centered
#print axioms variance
#print axioms deterministic
#print axioms useful
#print axioms reduction
#print axioms limited
#print axioms optimal
#print axioms squared
#print axioms price
#print axioms quote
#print axioms fixedWinner
#print axioms echo
#print axioms contactQuery
end Worth
