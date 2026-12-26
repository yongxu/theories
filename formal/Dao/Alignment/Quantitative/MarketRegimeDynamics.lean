import Mathlib.Tactic

/-!
# Parameterized market regime dynamics

**Main theorem.** `projected_recovery_and_actual_failure`: Whenever the margin is nonnegative and initial stock meets the floor, some admissible state recovers in the projected model yet fails under the floor constraint.

Rank 3 `extension` module (standard Mathlib axioms only, no `sorry`).
Parameterizes much of the archived rational market dynamics
(`archive/v1-final:experiments/market-generativity/formal/{MarketGenerativity,
RegimeBoundary,RegimeAttraction,RegimeTransition,PartialRegimeTransition,
FiniteSupportObstruction,MarketInstances}.lean`), restoring the original parameter
constraints and repairing the critical-noise quantifier.

**Not carried over:** the archived `same_stock_can_support_high_seed` (the same stock can support a
high seed for all time). This module has no high-share survival theorem, and `0 < r` alone would not
give one: with `δ = r = 1/10`, `L = 5` and a constant full share `x = 1`, the stock tends to `1`.


- **Admissibility (`AdmissibleMarketParams`):** restores all original constraints
  `0 < α, lam, θ, η, f, μ, δ, r, d, L`, `0 ≤ β`, `θ < 1`, `δ < 1`, `α + β ≤ 1`,
  `lam ≤ 1`, `μ ≤ 1`, `η * f * θ ≤ 1`.
  (Dropping `α + β ≤ 1` fails: `α = 1/2, β = 3/2, lam = 1, θ = 1/4` gives
  `margin = 0` while `1 - α - β = -1 < 0`, breaking `LowBox` invariance.)
- **Archived evolution law (`shareStep`):** `x' = clip_[0,1](x + η x(1-x) f(q-θ))`
  with derived growth bound `gMax := 1 + η f (1 - θ) > 1`.
- **Family A (`RegimeBoundary`):** `exactFloorBoundary`, `exactRobustFloorBoundary`,
  `exactLowCertificateBoundary`, `LowBox` invariance, and `dualRegimeCoexistence`.
- **Family B (`PartialRegimeTransition`):** the operating state lands in finite time for
  `0 ≤ margin` (incl. `margin = 0`), ignoring the support stock, which may already be below its
  floor by then; and sharp fragility with repaired quantifier
  `∀ ε > 0, ∃ e, 0 < e ∧ e < ε ∧ e ≤ p.ePhysMax ∧ ...`.
- **Family C (`coverExactIff`):** exact necessary-and-sufficient support cover strictly
  scoped to worst-case zero renewal share `x ≡ 0` (conservative bound for `x ≥ 0`).
- **Family D (`FiniteSupportObstruction`):** derived-`gMax` obstruction for arbitrary
  time-varying schedules (no external stock injection or direct entry at `x = 0`),
  `projected_recovery_and_actual_failure` (`∃ k ≤ N`), and `noUniformPulseDuration`.

Infinite-horizon real-valued limit convergence (`Filter.Tendsto`) stays delegated to
Rank 1 `Dao.Analysis.Dynamics.*`. No empirical applicability claim is encoded here.
-/

namespace Dao.Alignment.Quantitative.MarketRegimeDynamics

/-! ## 1. Parameters, Core Map, and Derived Growth Rate -/

/-- Complete admissible parameter bundle restoring every original `RegimeBoundary` constraint. -/
structure AdmissibleMarketParams where
  (α β lam θ η f μ δ r d L : ℚ)
  hα : 0 < α
  hβ : 0 ≤ β
  hlam : 0 < lam
  hθ : 0 < θ
  hη : 0 < η
  hf : 0 < f
  hμ : 0 < μ
  hδ : 0 < δ
  hr : 0 < r
  hd : 0 < d
  hL : 0 < L
  hθ1 : θ < 1
  hδ1 : δ < 1
  hαβ : α + β ≤ 1
  hlam1 : lam ≤ 1
  hμ1 : μ ≤ 1
  hstep : η * f * θ ≤ 1

/-- Clamp a rational number into `[0, 1]`. -/
def clip01 (z : ℚ) : ℚ := min 1 (max 0 z)

/-- Archived nonlinear share step: `clip_[0,1](x + η x(1 - x) f(q - θ))`. -/
def shareStep (x η f q θ : ℚ) : ℚ := clip01 (x + η * x * (1 - x) * (f * (q - θ)))

/-- Quality evolution under active correction (`u = 1`), influence `w`, and error `e`. -/
def qualityStep (q α β w e : ℚ) : ℚ := clip01 ((1 - α - β * w) * q + α - e)

/-- Influence relaxation toward `lam * (1 - x)` at rate `μ`. -/
def influenceStep (w μ lam x : ℚ) : ℚ := (1 - μ) * w + μ * lam * (1 - x)

/-- Support-stock evolution with depreciation `δ`, renewal `r`, damage `d`, and shock. -/
def supportStep (stock δ r d x shock : ℚ) : ℚ := max 0 ((1 - δ) * stock + (r + d) * x - d - shock)

/-- Derived one-step share growth multiplier `g_max := 1 + η f (1 - θ)`. -/
def AdmissibleMarketParams.gMax (p : AdmissibleMarketParams) : ℚ := 1 + p.η * p.f * (1 - p.θ)

/-- Stability margin `M := α(1 - θ) - β λ θ`. -/
def AdmissibleMarketParams.margin (p : AdmissibleMarketParams) : ℚ :=
  p.α * (1 - p.θ) - p.β * p.lam * p.θ

/-- Critical extraction threshold `β* := α(1 - θ) / (λ θ)`. -/
def AdmissibleMarketParams.betaCritical (p : AdmissibleMarketParams) : ℚ :=
  p.α * (1 - p.θ) / (p.lam * p.θ)

/-- Physical upper bound for critical noise fixed points (`5/64` on the archived section). -/
def AdmissibleMarketParams.ePhysMax (p : AdmissibleMarketParams) : ℚ := p.α * (1 - p.θ) / 2

/-- Three-coordinate operating state `(x, q, w)` and physical domain `[0, 1]³`. -/
abbrev OperatingState := ℚ × ℚ × ℚ
def physical (s : OperatingState) : Prop :=
  0 ≤ s.1 ∧ s.1 ≤ 1 ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 ≤ s.2.2 ∧ s.2.2 ≤ 1

/-- Coupled operating step and discrete-time orbit under error `e`. -/
def step (p : AdmissibleMarketParams) (e : ℚ) (s : OperatingState) : OperatingState :=
  (shareStep s.1 p.η p.f s.2.1 p.θ, qualityStep s.2.1 p.α p.β s.2.2 e,
   influenceStep s.2.2 p.μ p.lam s.1)

def orbit (p : AdmissibleMarketParams) (e : ℚ) (s : OperatingState) : ℕ → OperatingState
  | 0 => s
  | n + 1 => step p e (orbit p e s n)

theorem clip01Bounds (z : ℚ) : 0 ≤ clip01 z ∧ clip01 z ≤ 1 := by
  constructor <;> (unfold clip01; simp only [min_def, max_def]; split_ifs <;> linarith)

theorem clip01GeIff {z c : ℚ} (hc0 : 0 < c) (hc1 : c ≤ 1) : c ≤ clip01 z ↔ c ≤ z := by
  unfold clip01; simp only [min_def, max_def]
  constructor <;> intro h <;> split_ifs at h ⊢ <;> linarith

theorem clip01Ge {z c : ℚ} (hc1 : c ≤ 1) (hz : c ≤ z) : c ≤ clip01 z := by
  unfold clip01; simp only [min_def, max_def]; split_ifs <;> linarith

theorem clip01Le {z u : ℚ} (hu : 0 ≤ u) (hzu : z ≤ u) : clip01 z ≤ u := by
  unfold clip01; simp only [min_def, max_def]; split_ifs <;> linarith

theorem clip01EqSelf {z : ℚ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : clip01 z = z := by
  unfold clip01; simp only [min_def, max_def]; split_ifs <;> linarith

theorem gMax_gt_one (p : AdmissibleMarketParams) : 1 < p.gMax := by
  unfold AdmissibleMarketParams.gMax
  have := mul_pos (mul_pos p.hη p.hf) (sub_pos.mpr p.hθ1); linarith

theorem gMax_pos (p : AdmissibleMarketParams) : 0 < p.gMax := lt_trans zero_lt_one (gMax_gt_one p)

theorem shareStep_upper_gMax (p : AdmissibleMarketParams) {x q : ℚ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq1 : q ≤ 1) :
    shareStep x p.η p.f q p.θ ≤ p.gMax * x := by
  apply clip01Le (mul_nonneg (gMax_pos p).le hx0)
  have h1 : p.f * (q - p.θ) ≤ p.f * (1 - p.θ) := mul_le_mul_of_nonneg_left (by linarith) p.hf.le
  have hft : 0 ≤ p.f * (1 - p.θ) := mul_nonneg p.hf.le (by linarith [p.hθ1])
  have h2 : (1 - x) * (p.f * (q - p.θ)) ≤ p.f * (1 - p.θ) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg p.hη.le hx0)
  unfold AdmissibleMarketParams.gMax; linarith

theorem shareStep_pos (p : AdmissibleMarketParams) {x q : ℚ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hq0 : 0 ≤ q) : 0 < shareStep x p.η p.f q p.θ := by
  have hraw : 0 < x + p.η * x * (1 - x) * (p.f * (q - p.θ)) := by
    by_cases hxeq : x = 1
    · subst hxeq; norm_num
    · have hxlt : x < 1 := lt_of_le_of_ne hx1 hxeq
      have h1 : -p.f * p.θ ≤ p.f * (q - p.θ) := by nlinarith [p.hf]
      have h2 : 0 ≤ p.η * x * (1 - x) := mul_nonneg (mul_nonneg p.hη.le hx0.le) (by linarith)
      have h3 : -(p.η * p.f * p.θ) * (1 - x) * x ≤
          p.η * x * (1 - x) * (p.f * (q - p.θ)) := by nlinarith
      have h4 : p.η * p.f * p.θ * (1 - x) < 1 := by
        nlinarith [p.hstep, mul_pos (mul_pos p.hη p.hf) p.hθ]
      nlinarith
  unfold shareStep clip01; simp only [min_def, max_def]; split_ifs <;> linarith

theorem influenceStep_bounds (p : AdmissibleMarketParams) {w x : ℚ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ p.lam) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ influenceStep w p.μ p.lam x ∧ influenceStep w p.μ p.lam x ≤ p.lam := by
  unfold influenceStep
  have hμc : 0 ≤ 1 - p.μ := by linarith [p.hμ1]
  have hμl : 0 ≤ p.μ * p.lam := mul_nonneg p.hμ.le p.hlam.le
  constructor
  · linarith [mul_nonneg hμc hw0, mul_nonneg hμl (by linarith : 0 ≤ 1 - x)]
  · linarith [mul_le_mul_of_nonneg_left hw1 hμc,
      mul_le_mul_of_nonneg_left (by linarith : 1 - x ≤ 1) hμl]

theorem stepPhysical (p : AdmissibleMarketParams) (e : ℚ) {s : OperatingState}
    (hs : physical s) : physical (step p e s) := by
  rcases hs with ⟨hx0, hx1, _, _, hw0, hw1⟩
  have hsh := clip01Bounds (s.1 + p.η * s.1 * (1 - s.1) * (p.f * (s.2.1 - p.θ)))
  have hqu := clip01Bounds ((1 - p.α - p.β * s.2.2) * s.2.1 + p.α - e)
  have hμc : 0 ≤ 1 - p.μ := by linarith [p.hμ1]
  have hμl : 0 ≤ p.μ * p.lam := mul_nonneg p.hμ.le p.hlam.le
  refine ⟨hsh.1, hsh.2, hqu.1, hqu.2, ?_, ?_⟩
  · change 0 ≤ (1 - p.μ) * s.2.2 + p.μ * p.lam * (1 - s.1)
    linarith [mul_nonneg hμc hw0, mul_nonneg hμl (by linarith : 0 ≤ 1 - s.1)]
  · change (1 - p.μ) * s.2.2 + p.μ * p.lam * (1 - s.1) ≤ 1
    linarith [mul_le_mul_of_nonneg_left hw1 hμc,
      mul_le_mul_of_nonneg_left (by linarith : 1 - s.1 ≤ 1) hμl,
      mul_le_mul_of_nonneg_left p.hlam1 p.hμ.le]

theorem orbitPhysical (p : AdmissibleMarketParams) (e : ℚ) {s : OperatingState}
    (hs : physical s) : ∀ n, physical (orbit p e s n)
  | 0 => hs
  | n + 1 => stepPhysical p e (orbitPhysical p e hs n)

theorem quality_preserves_floor (p : AdmissibleMarketParams) {q w qb wb e ε : ℚ}
    (hq : qb ≤ q) (hqb0 : 0 ≤ qb) (hqb1 : qb ≤ 1)
    (hw : w ≤ wb) (hw1 : w ≤ 1) (he : e ≤ ε) (hb : p.β * wb * qb + ε ≤ p.α * (1 - qb)) :
    qb ≤ qualityStep q p.α p.β w e ∧ qualityStep q p.α p.β w e ≤ 1 := by
  have hcoef : 0 ≤ 1 - p.α - p.β * w := by nlinarith [p.hαβ, p.hβ]
  have hqmul := mul_le_mul_of_nonneg_left hq hcoef
  have hwmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw p.hβ) hqb0
  exact ⟨clip01Ge hqb1 (by linarith), (clip01Bounds _).2⟩

/-! ## 2. Family A: Exact Regime Boundaries & Dual-Regime Coexistence -/

theorem margin_eq_zero_iff (p : AdmissibleMarketParams) :
    p.margin = 0 ↔ p.β = p.betaCritical := by
  have hlt : 0 < p.lam * p.θ := mul_pos p.hlam p.hθ
  unfold AdmissibleMarketParams.margin AdmissibleMarketParams.betaCritical
  constructor
  · intro h; rw [eq_div_iff hlt.ne']; linarith
  · intro h; rw [h]; field_simp [p.hlam.ne', p.hθ.ne']; ring

def FloorProtected (p : AdmissibleMarketParams) : Prop :=
  ∀ q w : ℚ, p.θ ≤ q → q ≤ 1 → 0 ≤ w → w ≤ p.lam → p.θ ≤ qualityStep q p.α p.β w 0

/-- Exact floor boundary: `FloorProtected p ↔ 0 ≤ p.margin`. -/
theorem exactFloorBoundary (p : AdmissibleMarketParams) :
    FloorProtected p ↔ 0 ≤ p.margin := by
  constructor
  · intro h
    have hz := (clip01GeIff p.hθ p.hθ1.le).mp (h p.θ p.lam le_rfl p.hθ1.le p.hlam.le le_rfl)
    unfold AdmissibleMarketParams.margin; linarith
  · intro hm q w hq _ _ hw
    exact (quality_preserves_floor p hq p.hθ.le p.hθ1.le hw (le_trans hw p.hlam1) (le_refl 0)
      (by unfold AdmissibleMarketParams.margin at hm; linarith)).1

def RobustFloorProtected (p : AdmissibleMarketParams) (ε : ℚ) : Prop :=
  ∀ q w e : ℚ, p.θ ≤ q → q ≤ 1 → 0 ≤ w → w ≤ p.lam → 0 ≤ e → e ≤ ε →
    p.θ ≤ qualityStep q p.α p.β w e

/-- Exact robust floor boundary: `RobustFloorProtected p ε ↔ ε ≤ p.margin`. -/
theorem exactRobustFloorBoundary (p : AdmissibleMarketParams) (ε : ℚ) (hε : 0 ≤ ε) :
    RobustFloorProtected p ε ↔ ε ≤ p.margin := by
  constructor
  · intro h
    have hz := (clip01GeIff p.hθ p.hθ1.le).mp
      (h p.θ p.lam ε le_rfl p.hθ1.le p.hlam.le le_rfl hε le_rfl)
    unfold AdmissibleMarketParams.margin; linarith
  · intro hm q w e hq _ _ hw _ heps
    exact (quality_preserves_floor p hq p.hθ.le p.hθ1.le hw (le_trans hw p.hlam1) heps
      (by unfold AdmissibleMarketParams.margin at hm; linarith)).1

/-- Positive-width low-selection certificate ensuring an invariant trapped box below `θ`. -/
def LowCertificate (p : AdmissibleMarketParams) (x q w : ℚ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 ≤ q ∧ q < p.θ ∧ 0 ≤ w ∧ w ≤ 1 ∧
  w ≤ p.lam * (1 - x) ∧ p.α * (1 - q) ≤ p.β * w * q

private theorem margin_neg_ratio (p : AdmissibleMarketParams) (hm : p.margin < 0) :
    0 < p.β ∧ 0 < p.α * (1 - p.θ) / (p.β * p.θ) ∧
    p.α * (1 - p.θ) / (p.β * p.θ) < p.lam := by
  unfold AdmissibleMarketParams.margin at hm
  have hneed : 0 < p.α * (1 - p.θ) := mul_pos p.hα (sub_pos.mpr p.hθ1)
  have hβpos : 0 < p.β := by
    by_contra hnb
    have hb0 : p.β = 0 := le_antisymm (not_lt.mp hnb) p.hβ
    rw [hb0] at hm; linarith
  have hbt : 0 < p.β * p.θ := mul_pos hβpos p.hθ
  exact ⟨hβpos, div_pos hneed hbt, (div_lt_iff₀ hbt).mpr (by linarith)⟩

/-- Exact low-certificate boundary: `(∃ x q w, LowCertificate p x q w) ↔ p.margin < 0`. -/
theorem exactLowCertificateBoundary (p : AdmissibleMarketParams) :
    (∃ x q w, LowCertificate p x q w) ↔ p.margin < 0 := by
  constructor
  · rintro ⟨x, q, w, hx0, _, hq0, hqt, _, _, hwlx, hbal⟩
    have hwl : w ≤ p.lam := by nlinarith [p.hlam]
    have h1 : p.β * w * q ≤ p.β * p.lam * p.θ := by
      have hbw := mul_le_mul_of_nonneg_left hwl p.hβ
      have hbl := mul_nonneg p.hβ p.hlam.le
      nlinarith
    have h2 := mul_lt_mul_of_pos_left (show 1 - p.θ < 1 - q by linarith) p.hα
    unfold AdmissibleMarketParams.margin; linarith
  · intro hm
    obtain ⟨hβpos, ht0, htl⟩ := margin_neg_ratio p hm
    have hbt : 0 < p.β * p.θ := mul_pos hβpos p.hθ
    let t := p.α * (1 - p.θ) / (p.β * p.θ)
    let w := (t + p.lam) / 2
    have htw : t < w := by dsimp [w, t]; linarith
    have hwl : w < p.lam := by dsimp [w, t]; linarith
    have hw0 : 0 < w := by dsimp [w, t]; linarith
    have hden : 0 < p.α + p.β * w := by linarith [p.hα, mul_pos hβpos hw0]
    let q := p.α / (p.α + p.β * w)
    have hwt : p.α * (1 - p.θ) < w * (p.β * p.θ) := (div_lt_iff₀ hbt).mp htw
    have hqt : q < p.θ := (div_lt_iff₀ hden).mpr (by linarith)
    have hqeq : q * (p.α + p.β * w) = p.α := div_mul_cancel₀ _ hden.ne'
    let x := (p.lam - w) / p.lam
    have hx0 : 0 < x := div_pos (by linarith) p.hlam
    have hx1 : x < 1 := (div_lt_iff₀ p.hlam).mpr (by linarith)
    have hxeq : x * p.lam = p.lam - w := div_mul_cancel₀ _ p.hlam.ne'
    refine ⟨x, q, w, hx0, hx1, (div_pos p.hα hden).le, hqt, hw0.le,
      le_trans hwl.le p.hlam1, by linarith, by linarith⟩

/-- Low invariant box `[0, xd] × [0, qd] × [wd, lam]`. -/
def LowBox (lam xd qd wd : ℚ) (s : OperatingState) : Prop :=
  0 ≤ s.1 ∧ s.1 ≤ xd ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ qd ∧ wd ≤ s.2.2 ∧ s.2.2 ≤ lam

theorem lowBoxAllTimes (p : AdmissibleMarketParams) {xd qd wd : ℚ}
    (hc : LowCertificate p xd qd wd) {s : OperatingState}
    (hs : LowBox p.lam xd qd wd s) : ∀ n, LowBox p.lam xd qd wd (orbit p 0 s n) := by
  intro n; induction n with
  | zero => exact hs
  | succ n ih =>
    rcases hc with ⟨_, hxd1, hqd0, hqdt, hwd0, _, hwret, hbal⟩
    rcases ih with ⟨hx0, hxd, _, hqd, hwd, hwl⟩
    have hx1 : (orbit p 0 s n).1 ≤ 1 := le_trans hxd hxd1.le
    have hsh_hi : shareStep (orbit p 0 s n).1 p.η p.f (orbit p 0 s n).2.1 p.θ ≤ (orbit p 0 s n).1 := by
      apply clip01Le hx0
      have h1 := mul_nonneg (mul_nonneg p.hη.le hx0) (by linarith : 0 ≤ 1 - (orbit p 0 s n).1)
      have h2 := mul_nonpos_of_nonneg_of_nonpos p.hf.le (by linarith : (orbit p 0 s n).2.1 - p.θ ≤ 0)
      linarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
    have hq_hi : qualityStep (orbit p 0 s n).2.1 p.α p.β (orbit p 0 s n).2.2 0 ≤ qd := by
      apply clip01Le hqd0
      have hcoef : 0 ≤ 1 - p.α - p.β * (orbit p 0 s n).2.2 := by
        nlinarith [p.hαβ, p.hβ, le_trans hwl p.hlam1]
      have hqm := mul_le_mul_of_nonneg_left hqd hcoef
      have hwm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwd p.hβ) hqd0
      linarith
    have hinf_lo : wd ≤ influenceStep (orbit p 0 s n).2.2 p.μ p.lam (orbit p 0 s n).1 := by
      unfold influenceStep
      have htarget := le_trans hwret
        (mul_le_mul_of_nonneg_left (by linarith [hxd] : 1 - xd ≤ 1 - (orbit p 0 s n).1) p.hlam.le)
      linarith [mul_le_mul_of_nonneg_left hwd (by linarith [p.hμ1] : 0 ≤ 1 - p.μ),
        mul_le_mul_of_nonneg_left htarget p.hμ.le]
    exact ⟨(clip01Bounds _).1, le_trans hsh_hi hxd, (clip01Bounds _).1, hq_hi, hinf_lo,
      (influenceStep_bounds p (le_trans hwd0 hwd) hwl hx0 hx1).2⟩

/-- High protected invariant box `[xHi, 1] × [θ, 1] × [0, wHi]`. -/
def HighBox (p : AdmissibleMarketParams) (xHi wHi : ℚ) (s : OperatingState) : Prop :=
  physical s ∧ xHi ≤ s.1 ∧ p.θ ≤ s.2.1 ∧ s.2.2 ≤ wHi

/-- **Dual-regime coexistence:** whenever `margin < 0`, a positive-width invariant `LowBox`
(`q < θ`) and a disjoint positive-width invariant `HighBox` (`θ ≤ q`) coexist under `p`. -/
theorem dualRegimeCoexistence (p : AdmissibleMarketParams) (hm : p.margin < 0) :
    ∃ xd qd wd xHi wHi, LowCertificate p xd qd wd ∧ 0 < xHi ∧ xHi < 1 ∧ 0 < wHi ∧
      (∀ s, LowBox p.lam xd qd wd s → ∀ n,
        LowBox p.lam xd qd wd (orbit p 0 s n) ∧ (orbit p 0 s n).2.1 < p.θ) ∧
      (∀ s, HighBox p xHi wHi s → ∀ n,
        HighBox p xHi wHi (orbit p 0 s n) ∧ p.θ ≤ (orbit p 0 s n).2.1) := by
  obtain ⟨xd, qd, wd, hc⟩ := (exactLowCertificateBoundary p).mpr hm
  obtain ⟨hβpos, ht0, htl⟩ := margin_neg_ratio p hm
  let t := p.α * (1 - p.θ) / (p.β * p.θ)
  let wHi := t / 2
  let xHi := 1 - wHi / p.lam
  have hbt : 0 < p.β * p.θ := mul_pos hβpos p.hθ
  have hwHi0 : 0 < wHi := by dsimp [wHi, t]; linarith
  have hwHi_l : wHi < p.lam := by dsimp [wHi, t]; linarith
  have hxHi0 : 0 < xHi := by
    have := (div_lt_iff₀ p.hlam).mpr (by linarith : wHi < 1 * p.lam); dsimp [xHi]; linarith
  have hxHi1 : xHi < 1 := by dsimp [xHi]; linarith [div_pos hwHi0 p.hlam]
  have hlam_eq : p.lam * (1 - xHi) ≤ wHi := by
    have := mul_div_cancel₀ wHi p.hlam.ne'; dsimp [xHi]; linarith
  have hbal_hi : p.β * wHi * p.θ ≤ p.α * (1 - p.θ) := by
    have hteq := div_mul_cancel₀ (p.α * (1 - p.θ)) hbt.ne'
    have hpos : 0 < p.α * (1 - p.θ) := mul_pos p.hα (sub_pos.mpr p.hθ1)
    have hhalf : wHi * (p.β * p.θ) = p.α * (1 - p.θ) / 2 := by dsimp [wHi, t]; linarith
    linarith
  refine ⟨xd, qd, wd, xHi, wHi, hc, hxHi0, hxHi1, hwHi0, ?_, ?_⟩
  · intro s hs n
    have hb := lowBoxAllTimes p hc hs n
    exact ⟨hb, lt_of_le_of_lt hb.2.2.2.1 hc.2.2.2.1⟩
  · intro s hs n
    have hall : HighBox p xHi wHi (orbit p 0 s n) := by
      induction n with
      | zero => exact hs
      | succ n ih =>
        rcases ih with ⟨hp, hx, hq, hw⟩
        have hpos : 0 ≤ p.η * (orbit p 0 s n).1 * (1 - (orbit p 0 s n).1) *
            (p.f * ((orbit p 0 s n).2.1 - p.θ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg p.hη.le hp.1) (by linarith [hp.2.1]))
            (mul_nonneg p.hf.le (by linarith))
        refine ⟨stepPhysical p 0 hp, clip01Ge hxHi1.le (by linarith),
          (quality_preserves_floor p hq p.hθ.le p.hθ1.le hw
            (le_trans hw (le_trans hwHi_l.le p.hlam1)) (le_refl 0) (by linarith)).1, ?_⟩
        change (1 - p.μ) * (orbit p 0 s n).2.2 + p.μ * p.lam * (1 - (orbit p 0 s n).1) ≤ wHi
        have htarget := le_trans
          (mul_le_mul_of_nonneg_left (by linarith [hx] : 1 - (orbit p 0 s n).1 ≤ 1 - xHi) p.hlam.le)
          hlam_eq
        linarith [mul_le_mul_of_nonneg_left hw (by linarith [p.hμ1] : 0 ≤ 1 - p.μ),
          mul_le_mul_of_nonneg_left htarget p.hμ.le]
    exact ⟨hall, hall.2.2.1⟩

/-! ## 3. Family B: Critical Finite Recovery & Sharp Fragility (Repaired Quantifier) -/

/-- Canonical high-share, high-quality, low-influence landing region. -/
def Landing (p : AdmissibleMarketParams) (s : OperatingState) : Prop :=
  physical s ∧ (3 / 4 : ℚ) ≤ s.1 ∧ p.θ ≤ s.2.1 ∧ s.2.2 ≤ p.lam / 4

private theorem eventual_floor (u : ℕ → ℚ) (target gain : ℚ) (start : ℕ)
    (hg : 0 < gain) (hbound : ∀ n, u n ≤ 1)
    (hrise : ∀ n, start ≤ n → u n < target → target ≤ u (n + 1) ∨ u n + gain ≤ u (n + 1))
    (hkeep : ∀ n, start ≤ n → target ≤ u n → target ≤ u (n + 1)) :
    ∃ N, start ≤ N ∧ ∀ n, N ≤ n → target ≤ u n := by
  by_cases h : ∃ N, start ≤ N ∧ target ≤ u N
  · obtain ⟨N, hN, ht⟩ := h
    have hall : ∀ k, target ≤ u (N + k) := by
      intro k; induction k with
      | zero => simpa using ht
      | succ k ih => exact hkeep (N + k) (by omega) ih
    exact ⟨N, hN, fun n hn => by simpa [Nat.add_sub_of_le hn] using hall (n - N)⟩
  · have hlt : ∀ n, start ≤ n → u n < target := fun n hn => lt_of_not_ge (fun ht => h ⟨n, hn, ht⟩)
    have hlin : ∀ k : ℕ, u start + (k : ℚ) * gain ≤ u (start + k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        cases hrise (start + k) (by omega) (hlt (start + k) (by omega)) with
        | inl hhit => exact False.elim (h ⟨start + k + 1, by omega, hhit⟩)
        | inr hs => rw [← Nat.add_assoc]; push_cast; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 - u start) / gain)
    have hmul := (div_lt_iff₀ hg).mp hk
    linarith [hlin k, hbound (start + k)]

/-- **Finite recovery for `0 ≤ margin` (including critical `margin = 0`):**
every physical state with `w ≤ lam` and `0 < s.1` reaches `Landing p` in finite steps. -/
theorem critical_finite_landing (p : AdmissibleMarketParams) (hm : 0 ≤ p.margin)
    {s : OperatingState} (hs : physical s) (hws : s.2.2 ≤ p.lam) (hx : 0 < s.1) :
    ∃ N, Landing p (orbit p 0 s N) := by
  have hw_lam : ∀ n, (orbit p 0 s n).2.2 ≤ p.lam := by
    intro n; induction n with
    | zero => exact hws
    | succ n ih =>
      have hp := orbitPhysical p 0 hs n
      exact (influenceStep_bounds p hp.2.2.2.2.1 ih hp.1 hp.2.1).2
  -- 1. Quality lower bound via contraction factor `ρq ∈ [0, 1)`.
  let ρq := 1 - p.α - p.β * p.lam
  have hρ0 : 0 ≤ ρq := by dsimp [ρq]; nlinarith [p.hαβ, p.hβ, p.hlam1]
  have hρ1 : ρq < 1 := by dsimp [ρq]; nlinarith [p.hα, p.hβ, p.hlam]
  have hq_lb : ∀ n, p.θ * (1 - ρq ^ n) ≤ (orbit p 0 s n).2.1 := by
    intro n; induction n with
    | zero => simp [orbit, hs.2.2.1]
    | succ n ih =>
      have hp := orbitPhysical p 0 hs n
      have hcoef : ρq ≤ 1 - p.α - p.β * (orbit p 0 s n).2.2 := by
        dsimp [ρq]; nlinarith [p.hβ, hw_lam n]
      have h1 : ρq * (p.θ * (1 - ρq ^ n)) ≤
          (1 - p.α - p.β * (orbit p 0 s n).2.2) * (orbit p 0 s n).2.1 :=
        le_trans (mul_le_mul_of_nonneg_left ih hρ0) (mul_le_mul_of_nonneg_right hcoef hp.2.2.1)
      have hm' : p.θ * (1 - ρq) ≤ p.α := by
        unfold AdmissibleMarketParams.margin at hm; dsimp [ρq]; linarith
      apply clip01Ge (by nlinarith [p.hθ, p.hθ1, pow_nonneg hρ0 (n + 1)])
      rw [pow_succ]; linarith
  -- 2. Share stays strictly positive and bounded below by `a := x_K / 2` for all `n ≥ K`.
  have hx_pos : ∀ n, 0 < (orbit p 0 s n).1 := by
    intro n; induction n with
    | zero => exact hx
    | succ n ih => exact shareStep_pos p ih (orbitPhysical p 0 hs n).2.1 (orbitPhysical p 0 hs n).2.2.1
  have h1ρ : 0 < 1 - ρq := sub_pos.mpr hρ1
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (1 - ρq) / 2) hρ1
  let a := (orbit p 0 s K).1 / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [hx_pos K]
  have ha1 : a ≤ 1 / 2 := by dsimp [a]; linarith [(orbitPhysical p 0 hs K).2.1]
  have hshare_lb : ∀ m, (orbit p 0 s K).1 * (1 - ρq ^ K * (1 - ρq ^ m) / (1 - ρq)) ≤
      (orbit p 0 s (K + m)).1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hp := orbitPhysical p 0 hs (K + m)
      have hqm := hq_lb (K + m)
      have hpow_le : ρq ^ (K + m) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
      have hstep_x : (1 - ρq ^ (K + m)) * (orbit p 0 s (K + m)).1 ≤ (orbit p 0 s (K + m + 1)).1 := by
        have hpow_nn : 0 ≤ ρq ^ (K + m) := pow_nonneg hρ0 (K + m)
        apply clip01Ge (by nlinarith [hp.1, hp.2.1, hpow_nn])
        have h1 : -p.θ * ρq ^ (K + m) ≤ (orbit p 0 s (K + m)).2.1 - p.θ := by linarith
        have h2 : -p.f * p.θ * ρq ^ (K + m) ≤ p.f * ((orbit p 0 s (K + m)).2.1 - p.θ) := by
          linarith [mul_le_mul_of_nonneg_left h1 p.hf.le]
        have hcoef : 0 ≤ p.η * (orbit p 0 s (K + m)).1 * (1 - (orbit p 0 s (K + m)).1) :=
          mul_nonneg (mul_nonneg p.hη.le hp.1) (by linarith [hp.2.1])
        have h3 := mul_le_mul_of_nonneg_left h2 hcoef
        have hft0 : 0 ≤ p.η * p.f * p.θ * ρq ^ (K + m) * (orbit p 0 s (K + m)).1 :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p.hη.le p.hf.le) p.hθ.le) hpow_nn) hp.1
        have h4 : (1 - (orbit p 0 s (K + m)).1) * (p.η * p.f * p.θ * ρq ^ (K + m) * (orbit p 0 s (K + m)).1)
            ≤ p.η * p.f * p.θ * ρq ^ (K + m) * (orbit p 0 s (K + m)).1 := by
          have := mul_le_mul_of_nonneg_right (by linarith [hp.1] : 1 - (orbit p 0 s (K + m)).1 ≤ 1) hft0
          linarith
        have h5 : p.η * p.f * p.θ * ρq ^ (K + m) * (orbit p 0 s (K + m)).1
            ≤ ρq ^ (K + m) * (orbit p 0 s (K + m)).1 := by
          have := mul_le_mul_of_nonneg_right p.hstep (mul_nonneg hpow_nn hp.1)
          linarith
        change (1 - ρq ^ (K + m)) * (orbit p 0 s (K + m)).1 ≤
          (orbit p 0 s (K + m)).1 + p.η * (orbit p 0 s (K + m)).1 * (1 - (orbit p 0 s (K + m)).1) *
            (p.f * ((orbit p 0 s (K + m)).2.1 - p.θ))
        linarith
      let sm := ρq ^ K * (1 - ρq ^ m) / (1 - ρq)
      have hsm0 : 0 ≤ sm :=
        div_nonneg (mul_nonneg (pow_nonneg hρ0 K) (by linarith [pow_le_one₀ hρ0 hρ1.le (n := m)])) h1ρ.le
      have hrec : sm + ρq ^ (K + m) = ρq ^ K * (1 - ρq ^ (m + 1)) / (1 - ρq) := by
        dsimp [sm]; rw [pow_add, pow_succ]; field_simp [h1ρ.ne']; ring
      calc (orbit p 0 s K).1 * (1 - ρq ^ K * (1 - ρq ^ (m + 1)) / (1 - ρq))
          = (orbit p 0 s K).1 * (1 - (sm + ρq ^ (K + m))) := by rw [← hrec]
        _ ≤ (orbit p 0 s K).1 * ((1 - ρq ^ (K + m)) * (1 - sm)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hρ0 (K + m)]) (hx_pos K).le
        _ = (1 - ρq ^ (K + m)) * ((orbit p 0 s K).1 * (1 - sm)) := by ring
        _ ≤ (1 - ρq ^ (K + m)) * (orbit p 0 s (K + m)).1 :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ (orbit p 0 s (K + m + 1)).1 := hstep_x
  have hx_ge_a : ∀ n, K ≤ n → a ≤ (orbit p 0 s n).1 := by
    intro n hn
    have h := hshare_lb (n - K); rw [Nat.add_sub_of_le hn] at h
    have hb : ρq ^ K * (1 - ρq ^ (n - K)) / (1 - ρq) ≤ 1 / 2 := by
      rw [div_le_iff₀ h1ρ]; nlinarith [pow_nonneg hρ0 (n - K), pow_nonneg hρ0 K]
    dsimp [a]; nlinarith [hx_pos K]
  -- 3. Influence relaxes below `W := lam * (1 - a / 2)`.
  let ρw := 1 - p.μ
  have hρw0 : 0 ≤ ρw := by dsimp [ρw]; linarith [p.hμ1]
  have hρw1 : ρw < 1 := by dsimp [ρw]; linarith [p.hμ]
  have hinf_decay : ∀ (start : ℕ) (c : ℚ), c ≤ 1 → (∀ n, start ≤ n → c ≤ (orbit p 0 s n).1) →
      ∀ j, (orbit p 0 s (start + j)).2.2 ≤ p.lam * (1 - c) + ρw ^ j * p.lam := by
    intro start c hc1 hxc j; induction j with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith [hw_lam start, mul_nonneg p.hlam.le (by linarith : 0 ≤ 1 - c)]
    | succ j ih =>
      have hsh := hxc (start + j) (by omega)
      change influenceStep _ _ _ _ ≤ _; unfold influenceStep; rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_left ih hρw0
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 - (orbit p 0 s (start + j)).1 ≤ 1 - c)
        (mul_nonneg p.hμ.le p.hlam.le)
      dsimp [ρw] at h1 ⊢; linarith
  obtain ⟨j1, hj1⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < a / 2) hρw1
  let N1 := K + j1; let W := p.lam * (1 - a / 2)
  have hW_le : W ≤ p.lam := by dsimp [W]; nlinarith [p.hlam, ha0]
  have hw_N1 : ∀ n, N1 ≤ n → (orbit p 0 s n).2.2 ≤ W := by
    intro n hn
    have h := hinf_decay K a (by linarith [ha1]) hx_ge_a (n - K); rw [Nat.add_sub_of_le (by omega)] at h
    have hp := pow_le_pow_of_le_one hρw0 hρw1.le (by omega : j1 ≤ n - K)
    dsimp [W]; nlinarith [p.hlam]
  -- 4. Quality climbs strictly above `θ` to `T := θ + Δ`.
  have hαβ_pos : 0 < p.α + p.β := by linarith [p.hα, p.hβ]
  let Δ := min ((1 - p.θ) / 2) (p.α * (1 - p.θ) * a / (4 * (p.α + p.β)))
  have hΔ0 : 0 < Δ := lt_min (by linarith [p.hθ1])
    (div_pos (mul_pos (mul_pos p.hα (sub_pos.mpr p.hθ1)) ha0) (by linarith))
  have hΔ_hi : Δ ≤ (1 - p.θ) / 2 := min_le_left _ _
  have hΔ_m : Δ * (p.α + p.β) ≤ p.α * (1 - p.θ) * a / 4 := by
    have hmr : Δ ≤ p.α * (1 - p.θ) * a / (4 * (p.α + p.β)) :=
      min_le_right ((1 - p.θ) / 2) (p.α * (1 - p.θ) * a / (4 * (p.α + p.β)))
    linarith [(le_div_iff₀ (by linarith : 0 < 4 * (p.α + p.β))).mp hmr]
  let T := p.θ + Δ; let gq := p.α * (1 - p.θ) * a / 4
  have hgq0 : 0 < gq := div_pos (mul_pos (mul_pos p.hα (sub_pos.mpr p.hθ1)) ha0) (by norm_num)
  have hW0 : 0 ≤ W := mul_nonneg p.hlam.le (by linarith [ha1])
  have hT0 : 0 ≤ T := by dsimp [T]; linarith [p.hθ]
  have hT1 : T ≤ 1 := by dsimp [T]; linarith [p.hθ1]
  have hm_T : gq ≤ p.α * (1 - T) - p.β * W * T := by
    unfold AdmissibleMarketParams.margin at hm
    have hΔW := mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left (le_trans hW_le p.hlam1) p.hβ] : p.α + p.β * W ≤ p.α + p.β) hΔ0.le
    have hterm : p.α * (1 - p.θ) * (a / 2) ≤ p.α * (1 - p.θ) - p.β * p.lam * (1 - a / 2) * p.θ := by
      nlinarith [hm, ha1]
    have hexp : p.α * (1 - T) - p.β * W * T =
        (p.α * (1 - p.θ) - p.β * p.lam * (1 - a / 2) * p.θ) - Δ * (p.α + p.β * W) := by
      dsimp [T, W]; ring
    dsimp [gq]; linarith
  obtain ⟨N2, hN2_ge, hq_N2⟩ := eventual_floor (fun n => (orbit p 0 s n).2.1) T gq N1 hgq0
    (fun n => (orbitPhysical p 0 hs n).2.2.2.1)
    (fun n hn hqt => by
      right
      have hp := orbitPhysical p 0 hs n; have hwn := hw_N1 n hn
      have hα1T : p.α * (1 - T) ≤ 1 - T := by
        have := mul_le_mul_of_nonneg_right (by linarith [p.hαβ, p.hβ] : p.α ≤ 1) (by linarith : 0 ≤ 1 - T)
        linarith
      have hle1 : (orbit p 0 s n).2.1 + gq ≤ 1 := by
        linarith [hm_T, hα1T, mul_nonneg (mul_nonneg p.hβ hW0) hT0]
      apply clip01Ge hle1
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwn p.hβ) hT0
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 0 ≤ T - (orbit p 0 s n).2.1)
        (by linarith [p.hα, mul_nonneg p.hβ hp.2.2.2.2.1] : 0 ≤ p.α + p.β * (orbit p 0 s n).2.2)
      linarith [hm_T])
    (fun n hn hqt =>
      (quality_preserves_floor p hqt (by dsimp [T]; linarith [p.hθ]) hT1
        (hw_N1 n hn) (le_trans (hw_N1 n hn) (le_trans hW_le p.hlam1)) (le_refl 0) (by linarith)).1)
  -- 5. Share climbs to `7/8`, then influence drops below `lam / 4`.
  let gx := p.η * a * p.f * Δ / 8
  have hgx0 : 0 < gx := div_pos (mul_pos (mul_pos (mul_pos p.hη ha0) p.hf) hΔ0) (by norm_num)
  obtain ⟨N3, _, hx_N3⟩ := eventual_floor (fun n => (orbit p 0 s n).1) (7 / 8 : ℚ) gx N2
    hgx0 (fun n => (orbitPhysical p 0 hs n).2.1)
    (fun n hn hxt => by
      have hp := orbitPhysical p 0 hs n
      have hxa := hx_ge_a n (by omega)
      have hqΔ : Δ ≤ (orbit p 0 s n).2.1 - p.θ := by linarith [hq_N2 n hn]
      have hraw : (orbit p 0 s n).1 + gx ≤
          (orbit p 0 s n).1 + p.η * (orbit p 0 s n).1 * (1 - (orbit p 0 s n).1) *
            (p.f * ((orbit p 0 s n).2.1 - p.θ)) := by
        have h1 : a * (1 / 8) ≤ (orbit p 0 s n).1 * (1 - (orbit p 0 s n).1) := by
          linarith [mul_le_mul hxa (by linarith : (1 / 8 : ℚ) ≤ 1 - (orbit p 0 s n).1)
            (by norm_num) hp.1]
        have h2 := mul_le_mul_of_nonneg_left hqΔ p.hf.le
        have h3 := mul_le_mul h1 h2 (mul_nonneg p.hf.le hΔ0.le)
          (mul_nonneg hp.1 (by linarith [hp.2.1]))
        have h4 := mul_le_mul_of_nonneg_left h3 p.hη.le
        have heq : p.η * (a * (1 / 8) * (p.f * Δ)) = gx := by dsimp [gx]; ring
        linarith
      change (7 / 8 : ℚ) ≤ clip01 _ ∨ (orbit p 0 s n).1 + gx ≤ clip01 _
      unfold clip01; simp only [min_def, max_def]; split_ifs
      · left; linarith
      · right; linarith
      · right; linarith
      · right; linarith)
    (fun n hn hxt => by
      have hp := orbitPhysical p 0 hs n
      have hpos : 0 ≤ p.η * (orbit p 0 s n).1 * (1 - (orbit p 0 s n).1) *
          (p.f * ((orbit p 0 s n).2.1 - p.θ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg p.hη.le hp.1) (by linarith [hp.2.1]))
          (mul_nonneg p.hf.le (by linarith [hq_N2 n hn]))
      exact clip01Ge (by norm_num) (by linarith))
  obtain ⟨j2, hj2⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℚ) < 1 / 8) hρw1
  refine ⟨N3 + j2, orbitPhysical p 0 hs _, by linarith [hx_N3 (N3 + j2) (by omega)],
    by linarith [hq_N2 (N3 + j2) (by omega)], ?_⟩
  nlinarith [hinf_decay N3 (7 / 8) (by norm_num) hx_N3 j2, p.hlam]

/-- Critical noise internal equilibrium (`(32e/5, 3/8, 1 - 32e/5)` on the archived section). -/
def noiseBalance (p : AdmissibleMarketParams) (e : ℚ) : OperatingState :=
  (e / (p.α * (1 - p.θ)), p.θ, p.lam * (1 - e / (p.α * (1 - p.θ))))

theorem critical_noise_fixed (p : AdmissibleMarketParams) (hm : p.margin = 0)
    {e : ℚ} (he0 : 0 < e) (he1 : e ≤ p.ePhysMax) :
    physical (noiseBalance p e) ∧ 0 < (noiseBalance p e).1 ∧
    step p e (noiseBalance p e) = noiseBalance p e ∧ ¬ Landing p (noiseBalance p e) := by
  have hd : 0 < p.α * (1 - p.θ) := mul_pos p.hα (sub_pos.mpr p.hθ1)
  let x := e / (p.α * (1 - p.θ))
  have hx0 : 0 < x := div_pos he0 hd
  have hx_half : x ≤ 1 / 2 := (div_le_iff₀ hd).mpr (by unfold AdmissibleMarketParams.ePhysMax at he1; linarith)
  have hxeq : x * (p.α * (1 - p.θ)) = e := div_mul_cancel₀ e hd.ne'
  refine ⟨⟨hx0.le, show x ≤ 1 by linarith, p.hθ.le, p.hθ1.le,
    mul_nonneg p.hlam.le (by linarith),
    show p.lam * (1 - x) ≤ 1 by nlinarith [p.hlam, p.hlam1, hx0]⟩, hx0, ?_,
    fun hl => by have : (3 / 4 : ℚ) ≤ x := hl.2.1; linarith⟩
  unfold step noiseBalance
  have hsh : shareStep x p.η p.f p.θ p.θ = x := by
    unfold shareStep; simp [clip01EqSelf hx0.le (by linarith : x ≤ 1)]
  have hqu : qualityStep p.θ p.α p.β (p.lam * (1 - x)) e = p.θ := by
    unfold qualityStep
    have hraw : (1 - p.α - p.β * (p.lam * (1 - x))) * p.θ + p.α - e = p.θ := by
      unfold AdmissibleMarketParams.margin at hm; nlinarith
    rw [hraw, clip01EqSelf p.hθ.le p.hθ1.le]
  have hinf : influenceStep (p.lam * (1 - x)) p.μ p.lam x = p.lam * (1 - x) := by
    unfold influenceStep; ring
  exact Prod.ext hsh (Prod.ext hqu hinf)

/-- **Sharp fragility at `margin = 0` (repaired quantifier):**
`∀ ε > 0, ∃ e, 0 < e ∧ e < ε ∧ e ≤ p.ePhysMax ∧ ...`. -/
theorem arbitrarily_small_error_blocks_universal_landing
    (p : AdmissibleMarketParams) (hm : p.margin = 0) (ε : ℚ) (hε : 0 < ε) :
    ∃ e s, 0 < e ∧ e < ε ∧ e ≤ p.ePhysMax ∧
      physical s ∧ 0 < s.1 ∧ ∀ n, ¬ Landing p (orbit p e s n) := by
  have hemax_pos : 0 < p.ePhysMax :=
    div_pos (mul_pos p.hα (sub_pos.mpr p.hθ1)) (by norm_num)
  have he0 : 0 < min (ε / 2) p.ePhysMax := lt_min (by linarith) hemax_pos
  have he1 : min (ε / 2) p.ePhysMax ≤ p.ePhysMax := min_le_right (ε / 2) p.ePhysMax
  have hc := critical_noise_fixed p hm he0 he1
  have hconst : ∀ n, orbit p (min (ε / 2) p.ePhysMax) (noiseBalance p (min (ε / 2) p.ePhysMax)) n =
      noiseBalance p (min (ε / 2) p.ePhysMax) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [orbit, ih]; exact hc.2.2.1
  exact ⟨min (ε / 2) p.ePhysMax, noiseBalance p (min (ε / 2) p.ePhysMax),
    he0, lt_of_le_of_lt (min_le_left (ε / 2) p.ePhysMax) (by linarith),
    he1, hc.1, hc.2.1, fun n => by rw [hconst n]; exact hc.2.2.2⟩

/-! ## 4. Family C: Exact Zero-Share Support Cover (`coverExactIff`) -/

/-- Worst-case (`x ≡ 0`) support cover required to stay at or above `L` for `n` steps. -/
def cover (p : AdmissibleMarketParams) (κ : ℚ) : ℕ → ℚ
  | 0 => p.L
  | n + 1 => (cover p κ n + p.d + κ) / (1 - p.δ)

theorem coverFloor (p : AdmissibleMarketParams) (κ : ℚ) (hκ : 0 ≤ κ) :
    ∀ n, p.L ≤ cover p κ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := coverFloor p κ hκ n
    unfold cover; rw [le_div_iff₀ (sub_pos.mpr p.hδ1)]; nlinarith [p.hδ, p.hL, p.hd]

def worstSupport (p : AdmissibleMarketParams) (κ stock : ℚ) : ℚ :=
  supportStep stock p.δ p.r p.d 0 κ

def lastsAtFloor (p : AdmissibleMarketParams) (κ : ℚ) : ℕ → ℚ → Prop
  | 0, stock => p.L ≤ stock
  | n + 1, stock => p.L ≤ stock ∧ lastsAtFloor p κ n (worstSupport p κ stock)

/-- **Exact support cover (strictly scoped to worst-case zero share `x ≡ 0`).** -/
theorem coverExactIff (p : AdmissibleMarketParams) (κ : ℚ) (hκ : 0 ≤ κ)
    (n : ℕ) (stock : ℚ) : lastsAtFloor p κ n stock ↔ cover p κ n ≤ stock := by
  induction n generalizing stock with
  | zero => rfl
  | succ n ih =>
    have hcf := coverFloor p κ hκ n
    have hpos : 0 < cover p κ n := lt_of_lt_of_le p.hL hcf
    have h1δ : 0 < 1 - p.δ := sub_pos.mpr p.hδ1
    unfold lastsAtFloor worstSupport supportStep cover; rw [ih]
    constructor
    · rintro ⟨_, hnext⟩; rw [div_le_iff₀ h1δ]
      by_cases hraw : 0 ≤ (1 - p.δ) * stock + (p.r + p.d) * 0 - p.d - κ
      · rw [max_eq_right hraw] at hnext; linarith
      · rw [max_eq_left (le_of_not_ge hraw)] at hnext; linarith
    · intro h
      have hmul := (div_le_iff₀ h1δ).mp h
      exact ⟨by nlinarith [p.hδ, p.hL, p.hd], le_trans (by linarith) (le_max_right 0 _)⟩

/-- Conservative **sufficient** cover bound for general nonnegative share `x_t ≥ 0`. -/
theorem coverSufficientNonnegShare (p : AdmissibleMarketParams) (κ : ℚ) (_hκ : 0 ≤ κ)
    (xs shocks stock : ℕ → ℚ) (hxs : ∀ t, 0 ≤ xs t) (hsh : ∀ t, shocks t ≤ κ)
    (hrec : ∀ t, stock (t + 1) = supportStep (stock t) p.δ p.r p.d (xs t) (shocks t))
    (N : ℕ) (hi : cover p κ N ≤ stock 0) :
    ∀ t, t ≤ N → cover p κ (N - t) ≤ stock t := by
  intro t; induction t with
  | zero => intro _; simpa using hi
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    rw [show N - t = (N - (t + 1)) + 1 by omega] at hprev
    have hmul := (div_le_iff₀ (sub_pos.mpr p.hδ1)).mp hprev
    rw [hrec t]; unfold supportStep
    exact le_trans (by nlinarith [p.hr, p.hd, hxs t, hsh t]) (le_max_right 0 _)

/-! ## 5. Family D: Rational Finite-Support Obstruction & No Uniform Pulse Duration -/

def AdmissibleMarketParams.netDrain (p : AdmissibleMarketParams) (xc : ℚ) : ℚ :=
  p.δ * p.L + p.d - (p.r + p.d) * xc

def AdmissibleMarketParams.lowShareCutoff (p : AdmissibleMarketParams) : ℚ :=
  min (1 / 2) ((p.δ * p.L + p.d) / (2 * (p.r + p.d)))

theorem lowShareCutoff_props (p : AdmissibleMarketParams) :
    0 < p.lowShareCutoff ∧ p.lowShareCutoff ≤ 1 / 2 ∧ 0 < p.netDrain p.lowShareCutoff := by
  have hnum : 0 < p.δ * p.L + p.d := by nlinarith [p.hδ, p.hL, p.hd]
  have hden : 0 < 2 * (p.r + p.d) := by linarith [p.hr, p.hd]
  refine ⟨lt_min (by norm_num) (div_pos hnum hden), min_le_left _ _, ?_⟩
  have hmul := (le_div_iff₀ hden).mp (min_le_right (1 / 2 : ℚ) ((p.δ * p.L + p.d) / (2 * (p.r + p.d))))
  change p.lowShareCutoff * (2 * (p.r + p.d)) ≤ p.δ * p.L + p.d at hmul
  unfold AdmissibleMarketParams.netDrain; linarith

/-- Coupled operating + support state (no external stock injection or direct entry at `x = 0`). -/
structure CoupledState where
  op : OperatingState
  stock : ℚ

def coupledStep (p : AdmissibleMarketParams) (βt et shockt : ℚ) (s : CoupledState) : CoupledState :=
  ⟨(shareStep s.op.1 p.η p.f s.op.2.1 p.θ, qualityStep s.op.2.1 p.α βt s.op.2.2 et,
    influenceStep s.op.2.2 p.μ p.lam s.op.1), supportStep s.stock p.δ p.r p.d s.op.1 shockt⟩

def coupledRun (p : AdmissibleMarketParams) (βs es shocks : ℕ → ℚ) (s₀ : CoupledState) : ℕ → CoupledState
  | 0 => s₀
  | n + 1 => coupledStep p (βs n) (es n) (shocks n) (coupledRun p βs es shocks s₀ n)

def guardedRun (p : AdmissibleMarketParams) (βs es shocks : ℕ → ℚ) (s₀ : CoupledState) : ℕ → Option CoupledState
  | 0 => some s₀
  | n + 1 =>
    match guardedRun p βs es shocks s₀ n with
    | none => none
    | some prev =>
      let next := coupledStep p (βs n) (es n) (shocks n) prev
      if p.L ≤ prev.stock ∧ p.L ≤ next.stock then some next else none

def seedLimit (p : AdmissibleMarketParams) (xc : ℚ) (N : ℕ) : ℚ := xc / p.gMax ^ N

theorem seedLimit_props (p : AdmissibleMarketParams) {xc : ℚ} (hxc : 0 < xc) (N : ℕ) :
    0 < seedLimit p xc N ∧ seedLimit p xc N ≤ xc ∧ seedLimit p xc N * p.gMax ^ N = xc := by
  have hgp := pow_pos (gMax_pos p) N
  have hg1 : 1 ≤ p.gMax ^ N := one_le_pow₀ (gMax_gt_one p).le
  exact ⟨div_pos hxc hgp, (div_le_iff₀ hgp).mpr (by nlinarith), div_mul_cancel₀ xc hgp.ne'⟩

private theorem coupledRun_share_upper (p : AdmissibleMarketParams) (βs es shocks : ℕ → ℚ)
    {s₀ : CoupledState} (hx0 : 0 ≤ s₀.op.1) (hx1 : s₀.op.1 ≤ 1) (hq1 : s₀.op.2.1 ≤ 1) :
    ∀ n, (coupledRun p βs es shocks s₀ n).op.1 ≤ s₀.op.1 * p.gMax ^ n := by
  have hpb : ∀ n, 0 ≤ (coupledRun p βs es shocks s₀ n).op.1 ∧
      (coupledRun p βs es shocks s₀ n).op.1 ≤ 1 ∧ (coupledRun p βs es shocks s₀ n).op.2.1 ≤ 1 := by
    intro n; cases n with
    | zero => exact ⟨hx0, hx1, hq1⟩
    | succ n => exact ⟨(clip01Bounds _).1, (clip01Bounds _).2, (clip01Bounds _).2⟩
  intro n; induction n with
  | zero => simp [coupledRun]
  | succ n ih =>
    have hp := hpb n
    have hstep := shareStep_upper_gMax p hp.1 hp.2.1 hp.2.2
    have hmul := mul_le_mul_of_nonneg_left ih (gMax_pos p).le
    change shareStep _ _ _ _ _ ≤ _; rw [pow_succ]; linarith

private theorem guardedRun_sound (p : AdmissibleMarketParams) (βs es shocks : ℕ → ℚ)
    {s₀ : CoupledState} (hL0 : p.L ≤ s₀.stock) :
    ∀ n s, guardedRun p βs es shocks s₀ n = some s →
      s = coupledRun p βs es shocks s₀ n ∧
      ∀ t, t ≤ n → p.L ≤ (coupledRun p βs es shocks s₀ t).stock := by
  intro n; induction n with
  | zero =>
    intro s h; cases Option.some.inj h
    exact ⟨rfl, fun t ht => by cases Nat.eq_zero_of_le_zero ht; exact hL0⟩
  | succ n ih =>
    intro s h
    cases hp : guardedRun p βs es shocks s₀ n with
    | none => simp [guardedRun, hp] at h
    | some prev =>
      obtain ⟨rfl, hhall⟩ := ih prev hp
      simp only [guardedRun, hp] at h; split_ifs at h with hr
      exact ⟨(Option.some.inj h).symm, fun t ht =>
        if htn : t ≤ n then hhall t htn else by rw [show t = n + 1 by omega]; exact hr.2⟩

/-- **Finite-support obstruction (derived `gMax`, arbitrary time-varying schedules).** -/
theorem everyFiniteStockHasObstructedPositiveSeeds
    (p : AdmissibleMarketParams) {xc stock₀ : ℚ}
    (hxc0 : 0 < xc) (hxc1 : xc ≤ 1) (hΔ : 0 < p.netDrain xc) (hL0 : p.L ≤ stock₀) :
    ∃ N, 0 < N ∧ 0 < seedLimit p xc N ∧
      ∀ x q w, 0 < x → x ≤ seedLimit p xc N → 0 ≤ q → q ≤ 1 →
      ∀ βs es shocks, (∀ n, 0 ≤ shocks n) →
        ∃ k, k ≤ N ∧ guardedRun p βs es shocks ⟨(x, q, w), stock₀⟩ k = none := by
  let Δ := p.netDrain xc
  obtain ⟨N, hNgt⟩ := exists_nat_gt ((stock₀ - p.L) / Δ)
  have hNpos : 0 < N := by
    by_contra h0; rw [show N = 0 by omega, Nat.cast_zero] at hNgt
    linarith [div_nonneg (by linarith : 0 ≤ stock₀ - p.L) hΔ.le]
  have hstock_lt : stock₀ < p.L + (N : ℚ) * Δ := by linarith [(div_lt_iff₀ hΔ).mp hNgt]
  refine ⟨N, hNpos, (seedLimit_props p hxc0 N).1, fun x q w hx0 hxsm hq0 hq1 βs es shocks hsh =>
    ⟨N, le_rfl, ?_⟩⟩
  by_contra hne
  cases hres : guardedRun p βs es shocks ⟨(x, q, w), stock₀⟩ N with
  | none => exact hne hres
  | some final =>
    have hall := (guardedRun_sound p βs es shocks hL0 N final hres).2
    have hlim := seedLimit_props p hxc0 N
    have hx1 : x ≤ 1 := le_trans hxsm (le_trans hlim.2.1 hxc1)
    have hdrain : ∀ t, t ≤ N →
        (coupledRun p βs es shocks ⟨(x, q, w), stock₀⟩ t).stock + (t : ℚ) * Δ ≤ stock₀ := by
      intro t; induction t with
      | zero => intro _; simp [coupledRun]
      | succ t ih =>
        intro ht
        have hxt_hi : (coupledRun p βs es shocks ⟨(x, q, w), stock₀⟩ t).op.1 ≤ xc := by
          have h1 := coupledRun_share_upper p βs es shocks (s₀ := ⟨(x, q, w), stock₀⟩) hx0.le hx1 hq1 t
          have h2 := pow_le_pow_right₀ (gMax_gt_one p).le (by omega : t ≤ N)
          linarith [mul_le_mul hxsm h2 (pow_nonneg (gMax_pos p).le t) hlim.1.le, hlim.2.2]
        have hdrop : (coupledRun p βs es shocks ⟨(x, q, w), stock₀⟩ (t + 1)).stock ≤
            (coupledRun p βs es shocks ⟨(x, q, w), stock₀⟩ t).stock - Δ := by
          let st := (coupledRun p βs es shocks ⟨(x, q, w), stock₀⟩ t).stock
          let xt := (coupledRun p βs es shocks ⟨(x, q, w), stock₀⟩ t).op.1
          let raw := (1 - p.δ) * st + (p.r + p.d) * xt - p.d - shocks t
          have hnext : (coupledRun p βs es shocks ⟨(x, q, w), stock₀⟩ (t + 1)).stock = max 0 raw := rfl
          by_cases hraw : 0 ≤ raw
          · rw [hnext, max_eq_right hraw]
            have hstL : p.L ≤ st := hall t (by omega)
            have h1 := mul_le_mul_of_nonneg_left hstL p.hδ.le
            have h2 := mul_le_mul_of_nonneg_left hxt_hi (by linarith [p.hr, p.hd] : 0 ≤ p.r + p.d)
            change raw ≤ st - Δ
            dsimp [raw, Δ]; unfold AdmissibleMarketParams.netDrain; linarith [hsh t]
          · exfalso
            have hfl := hall (t + 1) ht
            rw [hnext, max_eq_left (le_of_not_ge hraw)] at hfl
            linarith [p.hL]
        push_cast; linarith [ih (by omega)]
    linarith [hdrain N le_rfl, hall N le_rfl]

/-- **Projected landing vs guarded failure (`∃ k ≤ N`) on the very same positive state.**
The projected orbit follows the operating state only and ignores the support stock. -/
theorem projected_recovery_and_actual_failure
    (p : AdmissibleMarketParams) (hm : 0 ≤ p.margin) {stock₀ : ℚ} (hL0 : p.L ≤ stock₀) :
    ∃ s : OperatingState, physical s ∧ 0 < s.1 ∧ s.2.2 ≤ p.lam ∧
      (∃ T, Landing p (orbit p 0 s T)) ∧
      (∃ N k, k ≤ N ∧
        guardedRun p (fun _ => p.β) (fun _ => 0) (fun _ => 0) ⟨s, stock₀⟩ k = none) := by
  have hcut := lowShareCutoff_props p
  obtain ⟨N, _, hpos, hfail⟩ := everyFiniteStockHasObstructedPositiveSeeds
    p hcut.1 (by linarith [hcut.2.1]) hcut.2.2 hL0
  let s : OperatingState := (seedLimit p p.lowShareCutoff N, 1, 0)
  have hlim := seedLimit_props p hcut.1 N
  have hp : physical s := ⟨hpos.le, by linarith [hlim.2.1, hcut.2.1], by norm_num, le_rfl, le_rfl, by norm_num⟩
  obtain ⟨k, hk, hnone⟩ := hfail s.1 1 0 hpos le_rfl (by norm_num) le_rfl
    (fun _ => p.β) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl)
  exact ⟨s, hp, hpos, p.hlam.le, critical_finite_landing p hm hp p.hlam.le hpos, N, k, hk, hnone⟩

/-- **No uniform pulse duration:** for every `N`, some positive-seed state has not landed by `N`. -/
theorem noUniformPulseDuration (p : AdmissibleMarketParams) (N : ℕ) :
    ∃ s : OperatingState, physical s ∧ 0 < s.1 ∧ ¬ Landing p (orbit p 0 s N) := by
  have hlim := seedLimit_props p (by norm_num : (0 : ℚ) < 1 / 2) N
  let s : OperatingState := (seedLimit p (1 / 2) N, 1, 1)
  have hp : physical s := ⟨hlim.1.le, by linarith [hlim.2.1], by norm_num, le_rfl, by norm_num, le_rfl⟩
  have hfull : ∀ m, orbit p 0 s m =
      (coupledRun p (fun _ => p.β) (fun _ => 0) (fun _ => 0) ⟨s, p.L⟩ m).op := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [orbit, coupledRun, coupledStep, step, ih]
  have hup := coupledRun_share_upper p (fun _ => p.β) (fun _ => 0) (fun _ => 0)
    (s₀ := ⟨s, p.L⟩) hp.1 hp.2.1 hp.2.2.2.1 N
  rw [← congrArg Prod.fst (hfull N)] at hup
  exact ⟨s, hp, hlim.1, fun hl => by linarith [hl.2.1, hup, hlim.2.2]⟩

/-! ## 6. Archived Cross-Section Regression Witnesses -/

def archivedParams (β : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 3 / 4) : AdmissibleMarketParams where
  α := 1 / 4; β := β; lam := 1; θ := 3 / 8; η := 1 / 5; f := 4; μ := 1 / 4
  δ := 1 / 10; r := 2; d := 1; L := 5
  hα := by norm_num
  hβ := hβ
  hlam := by norm_num
  hθ := by norm_num
  hη := by norm_num
  hf := by norm_num
  hμ := by norm_num
  hδ := by norm_num
  hr := by norm_num
  hd := by norm_num
  hL := by norm_num
  hθ1 := by norm_num
  hδ1 := by norm_num
  hαβ := by linarith
  hlam1 := by norm_num
  hμ1 := by norm_num
  hstep := by norm_num

example : (archivedParams (5 / 12) (by norm_num) (by norm_num)).gMax = 3 / 2 ∧
    (archivedParams (5 / 12) (by norm_num) (by norm_num)).margin = 0 ∧
    (archivedParams (5 / 12) (by norm_num) (by norm_num)).betaCritical = 5 / 12 ∧
    (archivedParams (5 / 12) (by norm_num) (by norm_num)).ePhysMax = 5 / 64 ∧
    (archivedParams (5 / 12) (by norm_num) (by norm_num)).netDrain (1 / 6) = 1 := by
  unfold archivedParams AdmissibleMarketParams.gMax AdmissibleMarketParams.margin
    AdmissibleMarketParams.betaCritical AdmissibleMarketParams.ePhysMax
    AdmissibleMarketParams.netDrain
  norm_num

example : (archivedParams (1 / 2) (by norm_num) (by norm_num)).margin = -1 / 32 ∧
    LowCertificate (archivedParams (1 / 2) (by norm_num) (by norm_num)) (1 / 10) (9 / 25) (9 / 10) := by
  unfold archivedParams AdmissibleMarketParams.margin LowCertificate; norm_num

example (κ : ℚ) (n : ℕ) :
    cover (archivedParams (5 / 12) (by norm_num) (by norm_num)) κ (n + 1) =
      (10 / 9) * (cover (archivedParams (5 / 12) (by norm_num) (by norm_num)) κ n + 1 + κ) := by
  simp only [cover, archivedParams]; ring

/-- Counterexample showing why `α + β ≤ 1` is required: `margin = 0` yet `1 - α - β = -1 < 0`. -/
example : let α : ℚ := 1 / 2; let β : ℚ := 3 / 2; let lam : ℚ := 1; let θ : ℚ := 1 / 4
    α * (1 - θ) - β * lam * θ = 0 ∧ 1 - α - β < 0 := by norm_num

end Dao.Alignment.Quantitative.MarketRegimeDynamics
