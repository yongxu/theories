import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import ObservationalFidelity
import OperationalSpace.DonskerVaradhan
import ConstructiveSynthesis.VilleSupermartingale

/-!
# Exponential Bound on Barrier Crossing (`ConstructiveSynthesis.BarrierCrossing`)

Wave 3B Pillar 5c, 28 November 2026.

Combines `ConstructiveSynthesis.Ville` (anytime-valid finite-tree Ville maximal inequalities)
and `OperationalSpace.DonskerVaradhan` (risk-sensitive certainty equivalent and variational
KL duality) into an exponential-supermartingale (Cramér–Lundberg-type) bound on the
probability that a storage process crosses a barrier. No exit-time asymptotics are proved.

1. **Exponential bound on crossing (`crossing_le_exp`):**
   Given a finite observation tree `K`, real-valued storage process `V : List Obs → ℝ`,
   `β > 0`, and barrier `U : ℝ`, if at every live history `h`
   (`¬ Ville.crossed V U h`) the one-step exponential moment satisfies
   `∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h)) ≤ 1`
   (`ExpSupermartingaleBarrier K V U β`), then for EVERY horizon `T : ℕ`,
   `Ville.treeProb K (Ville.crossed V U) [] T ≤ Real.exp (-β * (U - V []))`.
2. **Donsker–Varadhan form of the premise (`exp_barrier_from_donsker_varadhan`,
   `crossing_le_exp_of_riskSensitiveValue`, `crossing_le_exp_of_dvObjective`):**
   Nonpositive risk-sensitive increment value
   `OperationalSpace.DonskerVaradhan.riskSensitiveValue Finset.univ (K h).w (fun o => V (o :: h) - V h) β ≤ 0`
   at every live history (or, under full-support kernels, the variational bound
   `E_q[V(o :: h) - V(h)] ≤ (1 / β) * D_KL(q ‖ K h)` for every simplex law `q`) implies
   `ExpSupermartingaleBarrier` and hence the exponential bound on crossing.
3. **Additive-slack finite-horizon bound (`treeExp_stopped_unnormExp_le`,
   `crossing_le_of_additive_slack`):**
   When unnormalized exponential storage satisfies bounded one-step leakage
   `∑ o, (K h).w o * Real.exp (β * V (o :: h)) ≤ Real.exp (β * V h) + ε` (`0 ≤ ε`) at every
   live history `h`, proves
   `Ville.treeExp K (Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U))) [] T ≤ Real.exp (β * V []) + (T : ℝ) * ε`
   and derives the finite-horizon crossing bound with the added factor
   `(1 + T * ε * exp (-β * V []))`:
   `Ville.treeProb K (Ville.crossed V U) [] T ≤ (1 + (T : ℝ) * ε * Real.exp (-β * V [])) * Real.exp (-β * (U - V []))`.
4. **A ±1 walk instance (`biasedWalk_crossing_le_ratio_pow`):**
   A ±1 walk with up-probability `0 < p < 1 / 2`, which drifts away from the barrier, with
   the Cramér tilt `β = Real.log ((1 - p) / p) > 0`; its risk-sensitive increment value is
   exactly zero, giving the bound `(p / (1 - p)) ^ k` on reaching level `k` within every
   horizon `T : ℕ`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`,
`admit`, `axiom`, `unsafe`, or `native_decide`, contain zero forbidden market words, and
depend only on Lean's standard axioms via Mathlib.
-/

namespace ConstructiveSynthesis.BarrierCrossing

open scoped BigOperators
open Classical

/-! ## 1. Exponential Barrier Premise & Bound on Crossing -/

/-- Live-history exponential supermartingale barrier condition: at every live (un-crossed)
prefix `h` (including transitions that jump over barrier `U`), the one-step conditional
exponential moment of the storage increment `V (o :: h) - V h` at exponential rate `β`
is at most `1`. -/
def ExpSupermartingaleBarrier {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) (U β : ℝ) : Prop :=
  ∀ h, ¬ Ville.crossed V U h →
    ∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h)) ≤ 1

/-- Normalized exponential storage wealth `exp (β * (V h - V []))`, starting at `1`. -/
noncomputable def expWealth {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) (h : List Obs) : ℝ :=
  Real.exp (β * (V h - V []))

theorem expWealth_nil {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) :
    expWealth V β [] = 1 := by
  simp [expWealth]

theorem expWealth_pos {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) (h : List Obs) :
    0 < expWealth V β h :=
  Real.exp_pos _

theorem expWealth_nonneg {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) (h : List Obs) :
    0 ≤ expWealth V β h :=
  (expWealth_pos V β h).le

theorem expWealth_ge_iff {Obs : Type*} (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (h : List Obs) :
    Real.exp (β * (U - V [])) ≤ expWealth V β h ↔ U ≤ V h := by
  unfold expWealth
  rw [Real.exp_le_exp, mul_le_mul_iff_right₀ hβ, sub_le_sub_iff_right]

theorem crossed_expWealth_iff {Obs : Type*} (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (h : List Obs) :
    Ville.crossed (expWealth V β) (Real.exp (β * (U - V []))) h ↔ Ville.crossed V U h :=
  Ville.crossed_congr_iff (expWealth_ge_iff V hβ) h

theorem expWealth_live_step_le {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β : ℝ}
    (hbar : ExpSupermartingaleBarrier K V U β)
    {h : List Obs} (hlive : ¬ Ville.crossed V U h) :
    ∑ o : Obs, (K h).w o * expWealth V β (o :: h) ≤ expWealth V β h := by
  have hstep := hbar h hlive
  have hfactor :
      ∑ o : Obs, (K h).w o * expWealth V β (o :: h) =
        expWealth V β h * ∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold expWealth
    have hexp :
        Real.exp (β * (V (o :: h) - V [])) =
          Real.exp (β * (V h - V [])) * Real.exp (β * (V (o :: h) - V h)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hfactor]
  calc
    expWealth V β h * ∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h))
        ≤ expWealth V β h * 1 := mul_le_mul_of_nonneg_left hstep (expWealth_nonneg V β h)
    _ = expWealth V β h := mul_one _

theorem stopped_expWealth_supermartingale_step {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hbar : ExpSupermartingaleBarrier K V U β) (h : List Obs) :
    ∑ o : Obs, (K h).w o *
        Ville.stoppedWealth (expWealth V β) (Real.exp (β * (U - V []))) (o :: h) ≤
      Ville.stoppedWealth (expWealth V β) (Real.exp (β * (U - V []))) h :=
  Ville.stoppedWealth_supermartingale_step K (expWealth V β) (Real.exp (β * (U - V [])))
    (fun h' hnc =>
      expWealth_live_step_le K V hbar (mt (crossed_expWealth_iff V hβ h').mpr hnc))
    h

/-- **Exponential bound on crossing (`crossing_le_exp`):**
Under `ExpSupermartingaleBarrier K V U β` with `0 < β`, the probability that storage `V`
reaches or exceeds barrier `U` within any horizon `T : ℕ` is at most
`Real.exp (-β * (U - V []))`. -/
theorem crossing_le_exp {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hbar : ExpSupermartingaleBarrier K V U β) (T : ℕ) :
    Ville.treeProb K (Ville.crossed V U) [] T ≤ Real.exp (-β * (U - V [])) := by
  let α : ℝ := Real.exp (-β * (U - V []))
  have hα : 0 < α := Real.exp_pos _
  have hthresh : 1 / α = Real.exp (β * (U - V [])) := by
    dsimp only [α]
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  have hprob :
      Ville.treeProb K (Ville.crossed V U) [] T =
        Ville.treeProb K (Ville.crossed (expWealth V β) (1 / α)) [] T := by
    rw [hthresh]
    exact Ville.treeProb_congr K (fun h => (crossed_expWealth_iff V hβ h).symm) [] T
  rw [hprob]
  exact Ville.anytime_ville_inequality_live K (expWealth V β) hα
    (expWealth_nonneg V β)
    (by rw [expWealth_nil])
    (fun h hnc => by
      rw [hthresh] at hnc
      exact expWealth_live_step_le K V hbar (mt (crossed_expWealth_iff V hβ h).mpr hnc))
    T

/-- Whenever the barrier lies strictly above initial storage (`V [] < U`) and `0 < β`,
the exponential bound `Real.exp (-β * (U - V []))` is strictly less than `1`. -/
theorem exp_bound_lt_one {Obs : Type*}
    (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β) (hU : V [] < U) :
    Real.exp (-β * (U - V [])) < 1 := by
  have hneg : -β * (U - V []) < 0 := by
    have hpos : 0 < β * (U - V []) := mul_pos hβ (sub_pos.mpr hU)
    linarith
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hneg

/-! ## 2. Donsker–Varadhan Premise Verification & Variational Barrier Exit -/

/-- Every finite probability distribution `p : FinDist Obs` yields a strictly positive
Donsker–Varadhan partition function, even when `p` puts zero weight on some observations. -/
theorem partitionFn_pos_of_finDist {Obs : Type*} [Fintype Obs]
    (p : ObservationalFidelity.FinDist Obs) (ℓ : Obs → ℝ) (β : ℝ) :
    0 < OperationalSpace.DonskerVaradhan.partitionFn Finset.univ p.w ℓ β := by
  have hex : ∃ o₀ : Obs, 0 < p.w o₀ := by
    by_contra hno
    have hzero : ∀ o : Obs, p.w o = 0 :=
      fun o => le_antisymm (not_lt.mp fun hpos => hno ⟨o, hpos⟩) (p.nonneg o)
    have hsum : ∑ o : Obs, p.w o = 0 := Finset.sum_eq_zero fun o _ => hzero o
    linarith [p.sum_eq_one]
  obtain ⟨o₀, ho₀⟩ := hex
  have hnonneg : ∀ o ∈ (Finset.univ : Finset Obs), 0 ≤ p.w o * Real.exp (β * ℓ o) :=
    fun o _ => mul_nonneg (p.nonneg o) (Real.exp_pos _).le
  have hpos : 0 < p.w o₀ * Real.exp (β * ℓ o₀) := mul_pos ho₀ (Real.exp_pos _)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ o₀))

/-- Exact equivalence between nonpositive Donsker–Varadhan risk-sensitive increment value
and the unit exponential-moment supermartingale condition. -/
theorem riskSensitiveValue_nonpos_iff_exp_moment_le_one {Obs : Type*} [Fintype Obs]
    (p : ObservationalFidelity.FinDist Obs) (ℓ : Obs → ℝ) {β : ℝ} (hβ : 0 < β) :
    OperationalSpace.DonskerVaradhan.riskSensitiveValue Finset.univ p.w ℓ β ≤ 0 ↔
      ∑ o : Obs, p.w o * Real.exp (β * ℓ o) ≤ 1 := by
  have hZpos : 0 < OperationalSpace.DonskerVaradhan.partitionFn Finset.univ p.w ℓ β :=
    partitionFn_pos_of_finDist p ℓ β
  have hinvpos : 0 < 1 / β := one_div_pos.mpr hβ
  unfold OperationalSpace.DonskerVaradhan.riskSensitiveValue
  constructor
  · intro hle
    have hlog : Real.log (OperationalSpace.DonskerVaradhan.partitionFn Finset.univ p.w ℓ β) ≤ 0 :=
      nonpos_of_mul_nonpos_right hle hinvpos
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hZpos, Real.exp_zero] at hexp
    exact hexp
  · intro hsum
    have hlog :
        Real.log (OperationalSpace.DonskerVaradhan.partitionFn Finset.univ p.w ℓ β) ≤ 0 := by
      have hle := Real.log_le_log hZpos hsum
      simpa only [Real.log_one] using hle
    exact mul_nonpos_of_nonneg_of_nonpos hinvpos.le hlog

/-- **Donsker–Varadhan Premise Verification:**
Nonpositive `OperationalSpace.DonskerVaradhan.riskSensitiveValue` of the storage increment
at every live history implies `ExpSupermartingaleBarrier`. -/
theorem exp_barrier_from_donsker_varadhan {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hdv : ∀ h, ¬ Ville.crossed V U h →
      OperationalSpace.DonskerVaradhan.riskSensitiveValue
        Finset.univ (fun o => (K h).w o) (fun o => V (o :: h) - V h) β ≤ 0) :
    ExpSupermartingaleBarrier K V U β :=
  fun h hlive =>
    (riskSensitiveValue_nonpos_iff_exp_moment_le_one (K h)
      (fun o => V (o :: h) - V h) hβ).mp (hdv h hlive)

/-- Nonpositive risk-sensitive increment value at every live history (with `0 < β`) gives the
exponential bound on crossing `Real.exp (-β * (U - V []))` within every horizon `T`, by
`exp_barrier_from_donsker_varadhan` and `crossing_le_exp`. -/
theorem crossing_le_exp_of_riskSensitiveValue {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hdv : ∀ h, ¬ Ville.crossed V U h →
      OperationalSpace.DonskerVaradhan.riskSensitiveValue
        Finset.univ (fun o => (K h).w o) (fun o => V (o :: h) - V h) β ≤ 0)
    (T : ℕ) :
    Ville.treeProb K (Ville.crossed V U) [] T ≤ Real.exp (-β * (U - V [])) :=
  crossing_le_exp K V hβ
    (exp_barrier_from_donsker_varadhan K V hβ hdv) T

/-- **Variational Donsker–Varadhan form of the premise:**
If at every live full-support history `h`, every alternative simplex law `q` satisfies
`E_q[V(o :: h) - V(h)] ≤ (1 / β) * D_KL(q ‖ K h)` (equivalently `dvObjective ≤ 0`), then
`OperationalSpace.DonskerVaradhan.dvObjective_tiltedLaw` certifies `riskSensitiveValue ≤ 0`,
giving the bound `Real.exp (-β * (U - V []))` on crossing within every horizon `T`. -/
theorem crossing_le_exp_of_dvObjective {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hfull : ∀ h, ¬ Ville.crossed V U h →
      OperationalSpace.DonskerVaradhan.IsFullSupportPrior Finset.univ (fun o => (K h).w o))
    (hvar : ∀ h, ¬ Ville.crossed V U h →
      ∀ q : Obs → ℝ, OperationalSpace.DonskerVaradhan.IsSimplexDist Finset.univ q →
        OperationalSpace.DonskerVaradhan.dvObjective
          Finset.univ (fun o => (K h).w o) (fun o => V (o :: h) - V h) β q ≤ 0)
    (T : ℕ) :
    Ville.treeProb K (Ville.crossed V U) [] T ≤ Real.exp (-β * (U - V [])) := by
  refine crossing_le_exp_of_riskSensitiveValue K V hβ (fun h hlive => ?_) T
  have hπ := hfull h hlive
  have hEq := OperationalSpace.DonskerVaradhan.dvObjective_tiltedLaw
    Finset.univ (fun o => (K h).w o) (fun o => V (o :: h) - V h) hπ hβ
  have hTilt := OperationalSpace.DonskerVaradhan.tiltedLaw_isSimplexDist
    Finset.univ (fun o => (K h).w o) (fun o => V (o :: h) - V h) β hπ
  rw [← hEq]
  exact hvar h hlive _ hTilt

/-! ## 3. Additive-Slack Finite-Horizon Bound on Crossing -/

/-- Unnormalized exponential storage `exp (β * V h)`. -/
noncomputable def unnormExp {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) (h : List Obs) : ℝ :=
  Real.exp (β * V h)

theorem unnormExp_nonneg {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) (h : List Obs) :
    0 ≤ unnormExp V β h :=
  (Real.exp_pos _).le

theorem unnormExp_ge_iff {Obs : Type*} (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (h : List Obs) :
    Real.exp (β * U) ≤ unnormExp V β h ↔ U ≤ V h := by
  unfold unnormExp
  rw [Real.exp_le_exp, mul_le_mul_iff_right₀ hβ]

theorem crossed_unnormExp_iff {Obs : Type*} (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (h : List Obs) :
    Ville.crossed (unnormExp V β) (Real.exp (β * U)) h ↔ Ville.crossed V U h :=
  Ville.crossed_congr_iff (unnormExp_ge_iff V hβ) h

/-- Additive-slack live-history exponential barrier premise: at every live prefix `h`,
the expected unnormalized exponential storage grows by at most an additive leakage `ε`. -/
def ExpAdditiveSlackBarrier {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) (U β ε : ℝ) : Prop :=
  ∀ h, ¬ Ville.crossed V U h →
    ∑ o : Obs, (K h).w o * Real.exp (β * V (o :: h)) ≤ Real.exp (β * V h) + ε

/-- Exact zero-leakage specialization: `ExpSupermartingaleBarrier` implies
`ExpAdditiveSlackBarrier` with `ε = 0`. -/
theorem exp_additive_slack_from_exp_barrier {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β : ℝ}
    (hbar : ExpSupermartingaleBarrier K V U β) :
    ExpAdditiveSlackBarrier K V U β 0 := by
  intro h hlive
  have hstep := hbar h hlive
  have hfactor :
      ∑ o : Obs, (K h).w o * Real.exp (β * V (o :: h)) =
        Real.exp (β * V h) * ∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hexp :
        Real.exp (β * V (o :: h)) =
          Real.exp (β * V h) * Real.exp (β * (V (o :: h) - V h)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hfactor, add_zero]
  calc
    Real.exp (β * V h) * ∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h))
        ≤ Real.exp (β * V h) * 1 := mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    _ = Real.exp (β * V h) := mul_one _

/-- Stopped unnormalized exponential storage obeys the global one-step additive-slack bound
for every `ε ≥ 0`, because frozen histories preserve expectation with zero leakage (`≤ ε`). -/
theorem stopped_unnormExp_additive_slack_step {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (hslack : ExpAdditiveSlackBarrier K V U β ε) (h : List Obs) :
    ∑ o : Obs, (K h).w o *
        Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) (o :: h) ≤
      Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) h + ε := by
  by_cases hc : Ville.crossed (unnormExp V β) (Real.exp (β * U)) h
  · calc
      ∑ o : Obs, (K h).w o *
          Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) (o :: h)
          = ∑ o : Obs, (K h).w o *
              Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) h :=
            Finset.sum_congr rfl fun o _ => by
              rw [Ville.stoppedWealth_step_of_crossed _ _ hc o]
      _ = (∑ o : Obs, (K h).w o) *
            Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) h :=
            (Finset.sum_mul _ _ _).symm
      _ = Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) h := by
            rw [(K h).sum_eq_one, one_mul]
      _ ≤ Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) h + ε :=
            le_add_of_nonneg_right hε
  · have hliveV : ¬ Ville.crossed V U h := mt (crossed_unnormExp_iff V hβ h).mpr hc
    calc
      ∑ o : Obs, (K h).w o *
          Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) (o :: h)
          = ∑ o : Obs, (K h).w o * unnormExp V β (o :: h) :=
            Finset.sum_congr rfl fun o _ => by
              rw [Ville.stoppedWealth_step_of_not_crossed _ _ hc o]
      _ ≤ Real.exp (β * V h) + ε := hslack h hliveV
      _ = Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U)) h + ε := by
            rw [Ville.stoppedWealth_of_not_crossed _ _ hc]
            rfl

/-- Expected stopped unnormalized exponential storage at horizon `T` grows at most linearly
with `T * ε`. -/
theorem treeExp_stopped_unnormExp_le {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (hslack : ExpAdditiveSlackBarrier K V U β ε) (T : ℕ) :
    Ville.treeExp K (Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U))) [] T ≤
      Real.exp (β * V []) + (T : ℝ) * ε :=
  Ville.treeExp_le_of_additive_slack K
    (Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U))) ε
    (stopped_unnormExp_additive_slack_step K V hβ hε hslack) [] T

/-- **Additive-slack finite-horizon bound on crossing (`crossing_le_of_additive_slack`):**
Under live-history additive leakage `ExpAdditiveSlackBarrier K V U β ε` (`0 < β`, `0 ≤ ε`),
the probability of crossing within horizon `T : ℕ` satisfies
`treeProb K (crossed V U) [] T ≤ (1 + T * ε * exp (-β * V [])) * exp (-β * (U - V []))`. -/
theorem crossing_le_of_additive_slack {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (hslack : ExpAdditiveSlackBarrier K V U β ε) (T : ℕ) :
    Ville.treeProb K (Ville.crossed V U) [] T ≤
      (1 + (T : ℝ) * ε * Real.exp (-β * V [])) * Real.exp (-β * (U - V [])) := by
  have hexpUpos : 0 < Real.exp (β * U) := Real.exp_pos _
  have hprob :
      Ville.treeProb K (Ville.crossed V U) [] T =
        Ville.treeProb K (Ville.crossed (unnormExp V β) (Real.exp (β * U))) [] T :=
    Ville.treeProb_congr K (fun h => (crossed_unnormExp_iff V hβ h).symm) [] T
  have hmul :
      Real.exp (β * U) * Ville.treeProb K (Ville.crossed V U) [] T ≤
        Real.exp (β * V []) + (T : ℝ) * ε := by
    rw [hprob]
    calc
      Real.exp (β * U) *
          Ville.treeProb K (Ville.crossed (unnormExp V β) (Real.exp (β * U))) [] T
          = Ville.treeExp K
              (fun h => Real.exp (β * U) *
                (if Ville.crossed (unnormExp V β) (Real.exp (β * U)) h then (1 : ℝ) else 0))
              [] T :=
            (Ville.treeExp_smul K (Real.exp (β * U))
              (fun h => if Ville.crossed (unnormExp V β) (Real.exp (β * U)) h then (1 : ℝ) else 0)
              [] T).symm
      _ ≤ Ville.treeExp K (Ville.stoppedWealth (unnormExp V β) (Real.exp (β * U))) [] T :=
            Ville.treeExp_mono K
              (Ville.thresh_mul_indicator_le_stoppedWealth
                (unnormExp V β) (Real.exp (β * U)) (unnormExp_nonneg V β))
              [] T
      _ ≤ Real.exp (β * V []) + (T : ℝ) * ε :=
            treeExp_stopped_unnormExp_le K V hβ hε hslack T
  have hdiv :
      Ville.treeProb K (Ville.crossed V U) [] T ≤
        (Real.exp (β * V []) + (T : ℝ) * ε) / Real.exp (β * U) :=
    (le_div_iff₀ hexpUpos).mpr (by linarith)
  have halg :
      (Real.exp (β * V []) + (T : ℝ) * ε) / Real.exp (β * U) =
        (1 + (T : ℝ) * ε * Real.exp (-β * V [])) * Real.exp (-β * (U - V [])) := by
    have h1 : Real.exp (β * V []) / Real.exp (β * U) = Real.exp (-β * (U - V [])) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have h2 :
        Real.exp (-β * V []) * Real.exp (-β * (U - V [])) = (Real.exp (β * U))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]
      congr 1
      ring
    rw [add_div, h1, add_mul, one_mul, mul_assoc, h2, div_eq_mul_inv]
  rw [← halg]
  exact hdiv

/-! ## 4. A ±1 Walk Instance with the Cramér Tilt -/

/-- One-dimensional discrete storage process stepping `+1` on `true` and `-1` on `false`,
starting at `0`. -/
noncomputable def biasedWalkStorage (h : List Bool) : ℝ :=
  List.rec (0 : ℝ) (fun o _ acc => if o then acc + 1 else acc - 1) h

theorem biasedWalkStorage_nil : biasedWalkStorage [] = 0 := rfl

theorem biasedWalkStorage_true (h : List Bool) :
    biasedWalkStorage (true :: h) = biasedWalkStorage h + 1 := rfl

theorem biasedWalkStorage_false (h : List Bool) :
    biasedWalkStorage (false :: h) = biasedWalkStorage h - 1 := rfl

/-- For the ±1 walk with up-probability `0 < p < 1 / 2`, which drifts away from the barrier,
the Cramér tilt `β = log ((1 - p) / p) > 0`
gives exact zero Donsker–Varadhan risk-sensitive value at every history. -/
theorem biasedWalk_riskSensitiveValue_eq_zero {p : ℝ} (hp0 : 0 < p) (hpHalf : p < 1 / 2)
    (h : List Bool) :
    let K : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => Ville.bernoulliDist p hp0.le (by linarith)
    let β : ℝ := Real.log ((1 - p) / p)
    OperationalSpace.DonskerVaradhan.riskSensitiveValue
      Finset.univ (fun o => (K h).w o)
      (fun o => biasedWalkStorage (o :: h) - biasedWalkStorage h) β = 0 := by
  dsimp only
  have h1mp : 0 < 1 - p := by linarith
  have hratio_pos : 0 < (1 - p) / p := div_pos h1mp hp0
  have hpart :
      OperationalSpace.DonskerVaradhan.partitionFn Finset.univ
        (fun o => (Ville.bernoulliDist p hp0.le (by linarith)).w o)
        (fun o => biasedWalkStorage (o :: h) - biasedWalkStorage h)
        (Real.log ((1 - p) / p)) = 1 := by
    unfold OperationalSpace.DonskerVaradhan.partitionFn
    simp only [Fintype.sum_bool, Ville.bernoulliDist, biasedWalkStorage_true,
      biasedWalkStorage_false, ↓reduceIte, Bool.false_eq_true]
    have hpos_step : biasedWalkStorage h + 1 - biasedWalkStorage h = 1 := by ring
    have hneg_step : biasedWalkStorage h - 1 - biasedWalkStorage h = -1 := by ring
    rw [hpos_step, hneg_step, mul_one, mul_neg_one, Real.exp_neg, Real.exp_log hratio_pos]
    have hpne : p ≠ 0 := hp0.ne'
    have h1mpne : 1 - p ≠ 0 := h1mp.ne'
    field_simp [hpne, h1mpne]
    ring
  unfold OperationalSpace.DonskerVaradhan.riskSensitiveValue
  rw [hpart, Real.log_one, mul_zero]

/-- **A ±1 walk instance:**
For the ±1 walk with up-probability `0 < p < 1 / 2` (drifting away from the barrier) and any
level `k : ℕ`, the probability of reaching level `k` within ANY horizon `T : ℕ` is at most
`(p / (1 - p)) ^ k`, by `crossing_le_exp_of_riskSensitiveValue` at the Cramér tilt
`β = Real.log ((1 - p) / p)`. -/
theorem biasedWalk_crossing_le_ratio_pow {p : ℝ} (hp0 : 0 < p) (hpHalf : p < 1 / 2)
    (k T : ℕ) :
    let K : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => Ville.bernoulliDist p hp0.le (by linarith)
    Ville.treeProb K (Ville.crossed biasedWalkStorage (k : ℝ)) [] T ≤
      (p / (1 - p)) ^ k := by
  dsimp only
  have h1mp : 0 < 1 - p := by linarith
  have hratio_gt_one : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have hβ : 0 < Real.log ((1 - p) / p) := Real.log_pos hratio_gt_one
  have hexit := crossing_le_exp_of_riskSensitiveValue
    (fun _ => Ville.bernoulliDist p hp0.le (by linarith))
    biasedWalkStorage (U := (k : ℝ)) hβ
    (fun h _ => le_of_eq (biasedWalk_riskSensitiveValue_eq_zero hp0 hpHalf h))
    T
  have hrhs :
      Real.exp (-Real.log ((1 - p) / p) * ((k : ℝ) - biasedWalkStorage [])) =
        (p / (1 - p)) ^ k := by
    have hbase_pos : 0 < p / (1 - p) := div_pos hp0 h1mp
    have hneg_log : -Real.log ((1 - p) / p) = Real.log (p / (1 - p)) := by
      rw [← Real.log_inv, inv_div]
    calc
      Real.exp (-Real.log ((1 - p) / p) * ((k : ℝ) - biasedWalkStorage []))
          = Real.exp ((k : ℝ) * Real.log (p / (1 - p))) := by
            rw [biasedWalkStorage_nil, sub_zero, hneg_log, mul_comm]
      _ = (Real.exp (Real.log (p / (1 - p)))) ^ k := by
            rw [Real.exp_nat_mul]
      _ = (p / (1 - p)) ^ k := by
            rw [Real.exp_log hbase_pos]
  rw [← hrhs]
  exact hexit

end ConstructiveSynthesis.BarrierCrossing
