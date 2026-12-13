import Worth

/-!
# A paid second question that a one-question rule will never reach

Three *distinct* instructions have prior weights 1/3. At any setting with
letter score u, model h predicts a fresh sign of mean (4/5) h u. The two
questions and the future outcome are independent conditional on h and the
chosen settings. At a target with score v, deliver one of the original
instructions −v, 0, v. Payoffs are reductions in signed square loss relative
to delivering 0. The idealized menu excludes later refitting, rescaling
and rounding. A fee is in the same units as the payoff.
-/
namespace PaidQuestions
noncomputable section

abbrev Choice := Fin 3
abbrev Setting := Set.Icc (-1 : ℝ) 1
def code : Choice → ℝ := ![-1, 0, 1]
def side (y : Bool) : ℝ := if y then 1 else -1
def mean (u : ℝ) (h : Choice) := (4/5) * code h * u
def prior : FiniteProb.FinDist Choice where
  w _ := 1/3
  nonneg _ := by norm_num
  sum_eq_one := by norm_num [Fin.sum_univ_succ]

theorem bounded (u : Setting) (h : Choice) : |mean u.val h| ≤ 1 := by
  obtain ⟨lo,hi⟩ := u.property
  rw [abs_le]
  fin_cases h <;> norm_num [mean, code] <;> constructor <;> linarith

/-- Prior times likelihood, before dividing by the probability of y. -/
def first (u : ℝ) (y : Bool) := Worth.weight prior (mean u) y

/-- The second query may depend on the first sign. Multiply by its
likelihood under the *same* hypothesis. -/
def joint (u w : ℝ) (y z : Bool) (h : Choice) :=
  first u y h * ((1 + side z * mean w h) / 2)

def win (v m : ℝ) (c : Choice) := 2 * (code c * v) * m - (code c * v)^2

theorem improvement (v m : ℝ) (c : Choice) :
    win v m c = (m - 0)^2 - (m - code c * v)^2 := by unfold win; ring

theorem noRead (v : ℝ) (c : Choice) :
    win v (Worth.moment prior.w (mean v)) c ≤ 0 := by
  have h : Worth.moment prior.w (mean v) = 0 := by
    norm_num [Worth.moment, prior, mean, code, Fin.sum_univ_succ]
  rw [h, win]
  nlinarith [sq_nonneg (code c * v)]

theorem marginal (u : ℝ) (y : Bool) : (∑ h, first u y h) = 1/2 := by
  unfold first
  rw [Worth.mass]
  norm_num [Worth.moment, mean, prior, code, Fin.sum_univ_succ]

theorem posteriorMean (u v : ℝ) (y : Bool) :
    Worth.answer (first u y) (mean v) = (32/75) * side y * u * v := by
  rw [Worth.answer, marginal]
  cases y <;>
    norm_num [Worth.moment, first, Worth.weight, mean, prior, code, side, Fin.sum_univ_succ] <;> ring

/-- Continuous posterior-mean forecasting assigns a positive value when
u and v are nonzero. Compare this with the restricted actions below. -/
theorem ideal (u v : ℝ) :
    Worth.value prior (mean u) (mean v) = ((32/75) * u * v)^2 := by
  have h : Worth.moment prior.w (mean u) = 0 := by
    norm_num [Worth.moment, prior, mean, code, Fin.sum_univ_succ]
  rw [Worth.value, Worth.covariance, h]
  norm_num [Worth.moment, prior, mean, code, Fin.sum_univ_succ]
  ring

private theorem signed (u : Setting) (y : Bool) :
    -1 ≤ side y * u.val ∧ side y * u.val ≤ 1 := by
  obtain ⟨lo, hi⟩ := u.property
  cases y <;> norm_num [side] <;> constructor <;> linarith

/-- Even after observing y, each nonzero delivery loses at least
11/75 of its squared magnitude in conditional expected score. -/
theorem oneBound (u : Setting) (v : ℝ) (y : Bool) (c : Choice) :
    win v (Worth.answer (first u.val y) (mean v)) c ≤ -(11/75) * (code c * v)^2 := by
  rw [posteriorMean, win]
  obtain ⟨lo, hi⟩ := signed u y
  have lower := mul_le_mul_of_nonneg_right lo (sq_nonneg v)
  have upper := mul_le_mul_of_nonneg_right hi (sq_nonneg v)
  fin_cases c <;> norm_num [code] <;> linarith only [lower, upper]

def one (u : Setting) (v : ℝ) (f : Bool → Choice) :=
  ∑ y, (∑ h, first u.val y h) * win v (Worth.answer (first u.val y) (mean v)) (f y)

theorem oneValue (u : Setting) (v : ℝ) :
    one u v (fun _ => 1) = 0 ∧ ∀ f, one u v f ≤ 0 := by
  constructor
  · simp [one, win, code]
  · intro f
    apply Finset.sum_nonpos
    intro y _
    rw [marginal]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      ((oneBound u v y (f y)).trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))

/-- The most likely program can disagree strictly with the best
available prediction. At u = 1 the first sign picks a unique winner. -/
theorem leading (y : Bool) (h : Choice) (different : h ≠ if y then 2 else 0) :
    first 1 y h < first 1 y (if y then 2 else 0) := by
  have opts : h = 0 ∨ h = 1 ∨ h = 2 := by
    fin_cases h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have neg : code 0 = -1 := rfl
  have zero : code 1 = 0 := rfl
  have pos : code 2 = 1 := rfl
  revert different
  rcases opts with rfl | rfl | rfl <;> cases y <;>
    norm_num [first, Worth.weight, prior, mean, neg, zero, pos]

/-- Probability of this pair of signs times conditional improvement. -/
def paidRow (u w v : ℝ) (y z : Bool) (c : Choice) :=
  ∑ h, joint u w y z h * win v (mean v h) c

theorem rowLaw (u w v : ℝ) (y z : Bool) (c : Choice) :
    paidRow u w v y z c =
      (64 * code c * (side y*u + side z*w) -
        (code c)^2 * (75 + 32 * (side y*u) * (side z*w))) * v^2 / 300 := by
  cases y <;> cases z <;>
    norm_num [paidRow, joint, first, Worth.weight, prior, win, mean, side, Fin.sum_univ_succ,
      show code 0 = -1 from rfl, show code 1 = 0 from rfl, show code 2 = 1 from rfl] <;> ring

/-- A bilinear envelope. Its two values for z sum to the same bound for
every allowed second setting, including one chosen after seeing y. -/
private theorem envelope (x t : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (c : Choice) :
    (64 * code c * (x+t) - (code c)^2 * (75 + 32*x*t)) / 300 ≤
      (7/200) * (1+x*t) := by
  have l := sub_nonneg.mpr hx.2
  have r := sub_nonneg.mpr ht.2
  have a : 0 ≤ 1+x := by linarith [hx.1]
  have b : 0 ≤ 1+t := by linarith [ht.1]
  fin_cases c <;> norm_num [code]
  · linarith only [a, b, mul_nonneg a b]
  · linarith only [mul_nonneg a b, mul_nonneg l r]
  · linarith only [l, r, mul_nonneg l r]

theorem twoBound (u w : Setting) (v : ℝ) (y : Bool) (f : Bool → Choice) :
    (∑ z, paidRow u.val w.val v y z (f z)) ≤ (7/100)*v^2 := by
  have limit (z : Bool) :
      paidRow u.val w.val v y z (f z) ≤ (7/200) * (1+side y*u.val*(side z*w.val)) * v^2 := by
    rw [rowLaw]
    have hi := mul_le_mul_of_nonneg_right (envelope _ _ (signed u y) (signed w z) (f z))
      (sq_nonneg v)
    convert hi using 1
    ring
  rw [Fintype.sum_bool]
  have h := add_le_add (limit true) (limit false)
  apply h.trans
  norm_num [side]
  linarith

/-- Either stop with one of the three deliveries, or choose a second
setting and a delivery rule for its two possible outcomes. -/
inductive Next
  | stop (c : Choice)
  | read (w : Setting) (f : Bool → Choice)

def follow (u : Setting) (v fee : ℝ) (y : Bool) : Next → ℝ
  | .stop c => (1/2) * win v (Worth.answer (first u.val y) (mean v)) c
  | .read w f => (∑ z, paidRow u.val w.val v y z (f z)) - fee / 2

def total (u : Setting) (v ticket₁ ticket₂ : ℝ) (plan : Bool → Next) :=
  (∑ y, follow u v ticket₂ y (plan y)) - ticket₁

/-- The second ticket is charged only when taken. Each branch has
probability 1/2, as proved by marginal. -/
theorem adaptiveBound (u : Setting) (v ticket₁ ticket₂ : ℝ) (plan : Bool → Next) :
    total u v ticket₁ ticket₂ plan ≤ max (-ticket₁) ((7/50)*v^2 - ticket₁ - ticket₂) := by
  have bound (y : Bool) :
      follow u v ticket₂ y (plan y) ≤ max 0 ((7/100)*v^2 - ticket₂/2) := by
    cases plan y with
    | stop c =>
        apply le_trans _ (le_max_left ..)
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          ((oneBound u v y c).trans
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
    | read w f =>
        exact le_trans (sub_le_sub_right (twoBound u w v y f) _) (le_max_right ..)
  rw [total, Fintype.sum_bool]
  have h := add_le_add (bound true) (bound false)
  rcases le_total 0 ((7/100)*v^2 - ticket₂/2) with yes | no
  · rw [max_eq_right yes] at h
    apply le_trans _ (le_max_right ..)
    linarith
  · rw [max_eq_left no] at h
    apply le_trans _ (le_max_left ..)
    linarith

def full : Setting := ⟨1, by norm_num⟩
def agree (w : Setting) (y : Bool) : Next :=
  .read w (fun z => if y = z then if y then 2 else 0 else 1)

/-- For arbitrary fixed scores this concrete policy can also lose. -/
theorem agreement (u w : Setting) (v ticket₁ ticket₂ : ℝ) :
    total u v ticket₁ ticket₂ (agree w) =
      (64*(u.val + w.val) - 75 - 32*u.val*w.val)*v^2/150 - ticket₁ - ticket₂ := by
  norm_num [total, follow, agree, Fintype.sum_bool, rowLaw, side,
    show code 0 = -1 from rfl, show code 1 = 0 from rfl, show code 2 = 1 from rfl]
  ring

/-- Ask twice at u = 1, abstain on disagreement, deliver the matching
sign times v on agreement. The gross gain is 7/50 times v². -/
theorem twoValue (v ticket₁ ticket₂ : ℝ) :
    total full v ticket₁ ticket₂ (agree full) = (7/50)*v^2 - ticket₁ - ticket₂ := by
  rw [agreement]
  norm_num [full]
  ring

/-- If score 1 is available, this exact price cutoff applies even if the
second setting and the decision to continue can depend on the first read. -/
theorem buyIff (v ticket₁ ticket₂ : ℝ) (nonneg : 0 ≤ ticket₁) :
    (∃ u plan, 0 < total u v ticket₁ ticket₂ plan) ↔
      ticket₁ + ticket₂ < (7/50)*v^2 := by
  constructor
  · rintro ⟨u, plan, gain⟩
    rcases lt_max_iff.mp (gain.trans_le (adaptiveBound u v ticket₁ ticket₂ plan)) with h | h
    · linarith
    · linarith
  · intro h
    refine ⟨full, agree full, ?_⟩
    rw [twoValue]
    linarith

end
#print axioms bounded
#print axioms improvement
#print axioms noRead
#print axioms marginal
#print axioms posteriorMean
#print axioms ideal
#print axioms oneBound
#print axioms oneValue
#print axioms leading
#print axioms rowLaw
#print axioms twoBound
#print axioms adaptiveBound
#print axioms agreement
#print axioms twoValue
#print axioms buyIff
end PaidQuestions
