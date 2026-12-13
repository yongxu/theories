import Dao.Core.Observation
import LateRead
import Residual

/-!
# Testing a new prediction on two contact readouts

Condition on a fixed input. Run two independently prepared experiments,
including their retention coins, then retain only whether the signs match.
Each axis is chosen before reading its system. Different axes below refer to
alternative experiments, never to joint sharp X,Y readings of a single copy.

A forecast may come from arbitrary previous data. It must be chosen before
the new outcome. All risks here are conditional population values.
-/

namespace PairEcho
open ContactEcho LateRead Dao.Core.Observation
noncomputable section

/-- The scalar can be a learned or hidden real projection of a context. -/
def prepare (t : ℝ) : Phase :=
  ⟨Real.tanh t, Real.sqrt (1 - Real.tanh t ^ 2), by
    rw [← sq, ← sq, Real.sq_sqrt (sub_nonneg.mpr (Real.tanh_sq_lt_one t).le)]
    ring⟩

structure Site where
  state : Phase
  keep : ℝ
  low : 0 ≤ keep
  high : keep ≤ 1

def read (u : Site) (a : Phase) (o : Bool) :=
  prob u.keep ((project a).E o) u.state

def signal (u : Site) (a : Phase) :=
  u.keep * (a.x * u.state.x + a.y * u.state.y)

/-- Conditional independence is exactly the product in these two terms.
A shared classical cause not conditioned on could invalidate this step. -/
def same (u v : Site) (a b : Phase) :=
  read u a true * read v b true + read u a false * read v b false

def opposite (u v : Site) (a b : Phase) :=
  read u a true * read v b false + read u a false * read v b true

variable (u v : Site) (a b : Phase)

theorem normalized :
    0 ≤ same u v a b ∧ 0 ≤ opposite u v a b ∧
      same u v a b + opposite u v a b = 1 := by
  have pos (w : Site) (d : Phase) (o : Bool) : 0 ≤ read w d o :=
    LateRead.nonneg _ ((project d).psd o) _ w.low w.high
  have total (w : Site) (d : Phase) : read w d true + read w d false = 1 := by
    simpa only [Fintype.sum_bool, read] using totalProb (project d) w.keep w.state
  refine ⟨add_nonneg (mul_nonneg (pos ..) (pos ..)) (mul_nonneg (pos ..) (pos ..)),
    add_nonneg (mul_nonneg (pos ..) (pos ..)) (mul_nonneg (pos ..) (pos ..)), ?_⟩
  calc
    _ = (read u a true + read u a false) * (read v b true + read v b false) := by
      unfold same opposite
      ring
    _ = 1 := by rw [total, total, one_mul]

/-- Born probabilities for LateRead.project come from the very density
states after the two contacts. -/
theorem probabilitySame :
    same u v a b = (1 + signal u a * signal v b) / 2 := by
  simp only [same, read, axisProb, signal, if_true, Bool.false_eq_true, if_false, opp]
  ring

theorem signedMean :
    same u v a b - opposite u v a b = signal u a * signal v b := by
  linarith only [(normalized u v a b).2.2, probabilitySame u v a b]

/-- Conditioning cannot be silently dropped. Even when both local runs
are independent within each preparation, averaging over two unreported
preparation pairs leaves this correction to the product of the averages. -/
theorem hiddenChange (u' v' : Site) (p : Set.Icc (0:ℝ) 1) :
    p.val * (same u v a b - opposite u v a b) +
      (1-p.val) * (same u' v' a b - opposite u' v' a b) -
      (p.val * signal u a + (1-p.val) * signal u' a) *
        (p.val * signal v b + (1-p.val) * signal v' b) =
    p.val * (1-p.val) * (signal u a - signal u' a) * (signal v b - signal v' b) := by
  rw [signedMean, signedMean]
  ring

theorem horizontalMean :
    same u v horizontal horizontal - opposite u v horizontal horizontal =
      u.keep * u.state.x * (v.keep * v.state.x) := by
  simp [signedMean, signal, horizontal]

theorem verticalMean :
    same u v horizontal vertical - opposite u v horizontal vertical =
      u.keep * u.state.x * (v.keep * v.state.y) := by
  simp [signedMean, signal, horizontal, vertical]

/-- The alternative right-hand projectors really do not commute. -/
theorem differentAxes :
    (project horizontal).E true * (project vertical).E true ≠
      (project vertical).E true * (project horizontal).E true := by
  intro eq
  have h := congrArg (fun A : Effect => (A 0 0).im) eq
  change (((source horizontal).mat * (source vertical).mat) 0 0).im =
    (((source vertical).mat * (source horizontal).mat) 0 0).im at h
  norm_num [sourceMat, horizontal, vertical, Matrix.mul_apply,
    Fin.sum_univ_two, z, div_eq_mul_inv] at h

/-- Signed outcome is +1 on a match and -1 on a mismatch. -/
def risk (f : ℝ) :=
  same u v a b * (1 - f)^2 + opposite u v a b * (-1 - f)^2

theorem riskFormula (f : ℝ) :
    risk u v a b f = 1 + f^2 - 2 * f * (signal u a * signal v b) := by
  unfold risk
  rw [show opposite u v a b = 1 - same u v a b by linarith only [(normalized u v a b).2.2],
    probabilitySame]
  ring

/-- Substituting the physical mean in place of the next noisy sign is
exact for comparing the expected scores of two fixed predictions. -/
theorem gain (f g : ℝ) :
    risk u v a b f - risk u v a b g =
      (signal u a * signal v b - f)^2 - (signal u a * signal v b - g)^2 := by
  rw [riskFormula, riskFormula]
  ring

theorem flipWorth (f fee : ℝ) :
    risk u v a b (-f) + fee < risk u v a b f ↔
      fee < -4 * f * (signal u a * signal v b) := by
  rw [riskFormula, riskFormula]
  constructor <;> intro h <;> linarith

/-- A binary event probability (rather than a signed forecast) uses
one quarter of this loss when scoring the one event 'same'. -/
theorem probabilityRisk (f : ℝ) :
    same u v a b * (1 - (1+f)/2)^2 + opposite u v a b * ((1+f)/2)^2 =
      risk u v a b f / 4 := by
  unfold risk
  ring

/-- Paired test. Whenever the reader returns one scalar for two rows,
their total saving over zero is bounded even if it knows the two means.
The rows may have different preparations as well as different axes. -/
theorem commonCeiling (u' v' : Site) (a' b' : Phase) (f : ℝ) :
    let mid := (signal u a * signal v b + signal u' a' * signal v' b') / 2
    let saved := risk u v a b 0 - risk u v a b f +
      (risk u' v' a' b' 0 - risk u' v' a' b' f)
    saved ≤ 2 * mid^2 ∧ (saved = 2 * mid^2 ↔ f = mid) :=
  Residual.pair_ceiling _ _ _ _ (gain u v a b) (gain u' v' a' b') f

/-- Compile the same comparison for a finite batch of fresh inputs with
possibly different axes. The two forecast functions are fixed before
any of these fresh outcomes are observed. Linearity of expectation suffices across its rows. -/
theorem batchPrice {I X : Type} [Fintype I] (x : I → X)
    (left right : I → Site) (a₁ a₂ : I → Phase) (old new : X → ℝ) (fee : ℝ) :
    let mean := fun i => signal (left i) (a₁ i) * signal (right i) (a₂ i)
    let bill := fun i => risk (left i) (right i) (a₁ i) (a₂ i)
    let change := Residual.seen x (new - old)
    (∑ i, bill i (new (x i))) + fee < (∑ i, bill i (old (x i))) ↔
      fee + change ⬝ᵥ change < 2 * ((mean - Residual.seen x old) ⬝ᵥ change) :=
  Residual.risk_iff x _ _ (fun i => gain (left i) (right i) (a₁ i) (a₂ i)) old new fee

/-! A later context selects either the original or the reversed right
projector. Fix all other inputs, so the old forecasts are held fixed.
Nothing here hands the selector to a learner. -/

def target := signal u horizontal * signal v horizontal

def axis (g : Bool) : Phase := if g then horizontal else opp horizontal
def sign (g : Bool) (f : ℝ) : ℝ := if g then f else -f
def cost (g : Bool) (f : ℝ) := risk u v horizontal (axis g) f

theorem costFormula (g : Bool) (f : ℝ) :
    cost u v g f = 1 + f ^ 2 - 2 * f * sign g (target u v) := by
  cases g <;> simp [cost, riskFormula, axis, target, sign, opp, signal]
  ring

/-- An arbitrary inherited scalar prediction, with a choice of sending it
on or reversing it. Strict preference requires a nonzero aligned signal. -/
def correct (f : ℝ) (g choice : Bool) :=
  cost u v g (sign choice f) ≤ cost u v g (sign (!choice) f)

theorem exactChoice {f : ℝ} (aligned : 0 < f * target u v) (g choice : Bool) :
    correct u v f g choice ↔ choice = g := by
  cases g <;> cases choice <;> simp [correct, costFormula, sign] <;> linarith

variable {Z W : Type} (gate : Z → Bool) (word : Z → W)

theorem needsGate {f : ℝ} (aligned : 0 < f * target u v) :
    Response.Shared (fun _ => True) word (fun z => correct u v f (gate z)) ↔
      ∃ decode : W → Bool, ∀ z, decode (word z) = gate z := by
  simp only [Response.Shared, exactChoice u v aligned, true_implies]

theorem split {f : ℝ} (aligned : 0 < f * target u v) {z z' : Z}
    (merged : word z = word z') (change : gate z ≠ gate z') :
    ¬ Response.Shared (fun _ => True) word (fun x => correct u v f (gate x)) := by
  refine Response.conflict (s := z) (t := z') trivial trivial merged ?_
  intro choice left right
  exact change (((exactChoice u v aligned _ _).mp left).symm.trans
    ((exactChoice u v aligned _ _).mp right))

/-- No strict benefit from retaining the gate if the signal vanishes. -/
theorem erased (zero : target u v = 0) (f : ℝ) :
    Response.Shared (fun _ => True) word (fun z => correct u v f (gate z)) := by
  refine ⟨fun _ => true, fun z _ => ?_⟩
  cases gate z <;> simp [correct, costFormula, zero, sign]

/- Conditional probability of the non-reversed case given one old word.
The idealized price comparison takes this value as given. -/
variable (p : Set.Icc (0:ℝ) 1)

def blind (f : ℝ) := p.val * cost u v true f + (1 - p.val) * cost u v false f
def informed := p.val * cost u v true (target u v) +
    (1 - p.val) * cost u v false (-target u v)

theorem exactRegret (f : ℝ) :
    blind u v p f - informed u v p =
      (f - (2*p.val - 1) * target u v)^2 +
        4*p.val*(1-p.val) * (target u v)^2 := by
  simp only [blind, informed, costFormula, sign, Bool.false_eq_true, if_true, if_false]
  ring

/-- A perfect, timely report beats every old scalar forecast exactly
below this fee in units of expected signed squared loss. This comparison
allows every constant real-valued answer for the old word. -/
theorem perfectPrice (fee : ℝ) :
    (∀ f : ℝ, informed u v p + fee < blind u v p f) ↔
      fee < 4*p.val*(1-p.val) * (target u v)^2 := by
  constructor
  · intro h
    let best := (2*p.val - 1) * target u v
    have eq := exactRegret u v p best
    change blind u v p best - informed u v p =
      (best - best)^2 + 4*p.val*(1-p.val)*(target u v)^2 at eq
    rw [sub_self, zero_pow (by decide), zero_add] at eq
    linarith only [eq, h best]
  · intro h f
    linarith only [h, exactRegret u v p f, sq_nonneg (f - (2*p.val - 1) * target u v)]

/-- ep and em are the conditional gate error rates. For a given gate, the
guess is made before the fresh independent outcome. Its original signed forecast f is
fixed for this input, so the only change made by the word is a sign. -/
def reported (f : ℝ) (ep em : Set.Icc (0:ℝ) 1) :=
  p.val * ((1-ep.val) * cost u v true f + ep.val * cost u v true (-f)) +
    (1-p.val) * ((1-em.val) * cost u v false (-f) + em.val * cost u v false f)

/-- Exact price of an imperfect word relative to every constant forecast
on the old record. Forecast error and gate error both enter the bill. -/
theorem wordPrice (f fee : ℝ) (ep em : Set.Icc (0:ℝ) 1) :
    (∀ d : ℝ, reported u v p f ep em + fee < blind u v p d) ↔
      fee + (f - target u v)^2 +
        4*(p.val*ep.val + (1-p.val)*em.val)*f*target u v <
      4*p.val*(1-p.val)*(target u v)^2 := by
  have eq : reported u v p f ep em + fee =
      informed u v p + (fee + (f - target u v)^2 +
        4*(p.val*ep.val + (1-p.val)*em.val)*f*target u v) := by
    simp only [reported, informed, costFormula, sign, Bool.false_eq_true, if_true, if_false]
    ring
  simp_rw [eq]
  exact perfectPrice u v p _

/-! Even if a teacher reveals the exact gate on each queried input, a
finite transcript cannot certify all continuations for a real interval of
possible thresholds. This statement assumes the axis is the only channel
through which the threshold affects the reader. It does not assert that
two distinct thresholds always remain on a prescribed finite grid. -/

def threshold (t z : ℝ) := decide (z ≤ t)

theorem nextSplit (rows : List ℝ) {t top : ℝ} (ht : t < top) :
    ∃ q : ℝ, t < q ∧ q < top ∧ rows.map (threshold t) = rows.map (threshold q) ∧
      threshold t q ≠ threshold q q := by
  let above := (top :: rows).toFinset.filter (fun r => t < r)
  have mem : top ∈ above := by simp [above, ht]
  have ne : above.Nonempty := ⟨top, mem⟩
  have low := (Finset.mem_filter.mp (above.min'_mem ne)).2
  obtain ⟨q, gt, below⟩ := exists_between low
  refine ⟨q, gt, below.trans_le (above.min'_le top mem), ?_,
    by simp [threshold, gt.not_ge]⟩
  apply List.map_congr_left
  intro r hr
  rcases le_or_gt r t with le | lt
  · simp [threshold, le, le.trans gt.le]
  · have h : r ∈ above := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hr), lt⟩
    simp [threshold, lt.not_ge, (below.trans_le (above.min'_le r h)).not_ge]

/-- Allow any deterministic processing of the exact transcript. Even a
rule selected after receiving the new input q must give the same answer
in two possible worlds that need opposite revisions. -/
theorem finiteLimit {f : ℝ} (aligned : 0 < f * target u v)
    (rows : List ℝ) (report : List Bool → W) {t top : ℝ} (ht : t < top) :
    ∃ q : ℝ, t < q ∧ q < top ∧
      ¬ Response.Shared (fun r => t ≤ r ∧ r < top)
        (fun r => report (rows.map (threshold r)))
        (fun r => correct u v f (threshold r q)) := by
  obtain ⟨q, gt, below, same, opposed⟩ := nextSplit rows ht
  refine ⟨q, gt, below, Response.conflict (s := t) (t := q)
    ⟨le_rfl, ht⟩ ⟨gt.le, below⟩ (congrArg report same) ?_⟩
  intro choice left right
  exact opposed (((exactChoice u v aligned _ _).mp left).symm.trans
    ((exactChoice u v aligned _ _).mp right))

end
#print axioms normalized
#print axioms probabilitySame
#print axioms signedMean
#print axioms hiddenChange
#print axioms horizontalMean
#print axioms verticalMean
#print axioms differentAxes
#print axioms riskFormula
#print axioms gain
#print axioms flipWorth
#print axioms probabilityRisk
#print axioms commonCeiling
#print axioms batchPrice
#print axioms costFormula
#print axioms exactChoice
#print axioms needsGate
#print axioms split
#print axioms erased
#print axioms exactRegret
#print axioms perfectPrice
#print axioms wordPrice
#print axioms nextSplit
#print axioms finiteLimit
end PairEcho
