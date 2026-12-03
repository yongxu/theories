import Mathlib.Algebra.Order.Archimedean.Basic
import ConstructiveSynthesis.VilleSupermartingale
import ConstructiveSynthesis.WaldChernoffDetection

/-!
# Societal allostasis: moving bands, coupled reserves, transition stages and probing

These real-valued recurrences specify the modeled dynamics. Applying them to societies
requires empirical recognition of their premises. The probe experiment and the supplied
conditional-null kernel are separate objects; neither establishes the other's premises.
-/

namespace SocietalAllostasisDynamics

def movingTarget (w₀ v : ℝ) (t : ℕ) : ℝ := w₀ + v * t

def tracker (w₀ v η anticipation : ℝ) : ℕ → ℝ
  | 0 => w₀
  | t + 1 => tracker w₀ v η anticipation t +
      η * (movingTarget w₀ v t - tracker w₀ v η anticipation t) + anticipation

def scaleError (e₀ gain : ℝ) : ℕ → ℝ
  | 0 => e₀
  | t + 1 => gain * scaleError e₀ gain t

def reserve (r₀ e₀ gain : ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => reserve r₀ e₀ gain t - scaleError e₀ gain t

-- Additive recovery occurs after each shock; the nadir is measured before recovery.
def stageReserve (r₀ shock recovery : ℝ) : ℕ → ℝ
  | 0 => r₀
  | k + 1 => stageReserve r₀ shock recovery k - shock + recovery

def stageNadir (r₀ shock recovery : ℝ) (k : ℕ) : ℝ :=
  stageReserve r₀ shock recovery k - shock

/-- For arbitrary real initial target, drift and anticipation, and η ≠ 0,
the recursively updated tracker has the displayed exact lag at every natural time. -/
theorem tracker_lag_identity (w₀ v η anticipation : ℝ) (hη : η ≠ 0) (t : ℕ) :
    movingTarget w₀ v t - tracker w₀ v η anticipation t =
      ((v - anticipation) / η) * (1 - (1 - η) ^ t) := by
  induction t with
  | zero => simp [movingTarget, tracker]
  | succ t ih =>
    simp only [tracker, movingTarget, Nat.cast_add, Nat.cast_one, pow_succ] at *
    calc
      _ = (1 - η) * (w₀ + v * (t : ℝ) - tracker w₀ v η anticipation t) +
          v - anticipation := by ring
      _ = _ := by rw [ih]; field_simp; ring

/-- For v > 0 and arbitrary real w₀, static tracking has lag v*t at every
natural time, and every positive real band R is eventually strictly breached. -/
theorem static_homeostasis_unbounded_drift (w₀ v : ℝ) (hv : 0 < v) :
    (∀ t : ℕ, |movingTarget w₀ v t - w₀| = v * t) ∧
    ∀ R : ℝ, 0 < R → ∃ T : ℕ, R < |movingTarget w₀ v T - w₀| := by
  have hid (t : ℕ) : |movingTarget w₀ v t - w₀| = v * t := by
    simp [movingTarget, abs_of_nonneg (mul_nonneg hv.le (Nat.cast_nonneg t))]
  refine ⟨hid, fun R hR => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (R / v)
  refine ⟨T, ?_⟩
  rw [hid]
  have := (div_lt_iff₀ hv).mp hT
  nlinarith [hR]

/-- For arbitrary real w₀ and v and 0 < η < 1, the zero-anticipation
tracker has the exact closed-form lag; its geometric factor lies in (0,1]. -/
theorem allostatic_tracker_lag_closed_form (w₀ v η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℕ) :
    movingTarget w₀ v t - tracker w₀ v η 0 t =
      (v / η) * (1 - (1 - η) ^ t) ∧
    0 < (1 - η) ^ t ∧ (1 - η) ^ t ≤ 1 := by
  refine ⟨?_, pow_pos (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  simpa using tracker_lag_identity w₀ v η 0 (ne_of_gt hη0) t

/-- For arbitrary real w₀ and R, v > 0, and 0 < η < 1, v ≤ η*R
implies strict containment at every natural time, whereas η*R < v implies
a strict breach at some natural time, including the exact safe boundary v = η*R. -/
theorem allostatic_viable_band_dichotomy (w₀ v η R : ℝ)
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) :
    (v ≤ η * R → ∀ t : ℕ, |movingTarget w₀ v t - tracker w₀ v η 0 t| < R) ∧
    (η * R < v → ∃ T : ℕ, R < |movingTarget w₀ v T - tracker w₀ v η 0 T|) := by
  have hlag (t : ℕ) : |movingTarget w₀ v t - tracker w₀ v η 0 t| =
      (v / η) * (1 - (1 - η) ^ t) := by
    obtain ⟨heq, _, hle⟩ := allostatic_tracker_lag_closed_form w₀ v η hη0 hη1 t
    rw [heq, abs_of_nonneg (mul_nonneg (div_pos hv hη0).le (sub_nonneg.mpr hle))]
  constructor
  · intro hsafe t
    rw [hlag]
    have hq : v / η ≤ R := (div_le_iff₀ hη0).mpr (by nlinarith)
    have hp := pow_pos (show 0 < 1 - η by linarith) t
    have hprod := mul_pos (div_pos hv hη0) hp
    nlinarith
  · intro hfail
    have heps : 0 < 1 - η * R / v := by
      have := (div_lt_one₀ hv).mpr hfail
      linarith
    obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one heps (show 1 - η < 1 by linarith)
    refine ⟨T, ?_⟩
    rw [hlag]
    have he : (1 - η) ^ T * v < v - η * R := by
      have hcancel := div_mul_cancel₀ (η * R) (ne_of_gt hv)
      have hpositive := mul_pos hv (sub_pos.mpr hT)
      nlinarith
    rw [div_mul_eq_mul_div₀]
    exact (lt_div_iff₀ hη0).mpr (by nlinarith [he])

/-- For arbitrary real w₀, v > 0, 0 < η < 1 and 0 < anticipation ≤ v,
the lag has the exact displayed formula at every natural time and is strictly
smaller than without anticipation at every positive time. Anticipation equal to v
has zero lag at every natural time. -/
theorem anticipatory_allostasis_tightens_lag (w₀ v η anticipation : ℝ)
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1)
    (ha0 : 0 < anticipation) (hav : anticipation ≤ v) :
    (∀ t : ℕ, movingTarget w₀ v t - tracker w₀ v η anticipation t =
      ((v - anticipation) / η) * (1 - (1 - η) ^ t)) ∧
    (∀ t : ℕ, 0 < t →
      |movingTarget w₀ v t - tracker w₀ v η anticipation t| <
        |movingTarget w₀ v t - tracker w₀ v η 0 t|) ∧
    (∀ t : ℕ, movingTarget w₀ v t - tracker w₀ v η v t = 0) := by
  refine ⟨tracker_lag_identity w₀ v η anticipation (ne_of_gt hη0), ?_, ?_⟩
  · intro t ht
    have hp : 0 < 1 - (1 - η) ^ t := by
      have := pow_lt_one₀ (show 0 ≤ 1 - η by linarith) (show 1 - η < 1 by linarith)
        (Nat.ne_of_gt ht)
      linarith
    rw [tracker_lag_identity w₀ v η anticipation (ne_of_gt hη0),
      tracker_lag_identity w₀ v η 0 (ne_of_gt hη0), sub_zero]
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hav) hη0.le) hp.le),
      abs_of_nonneg (mul_pos (div_pos hv hη0) hp).le]
    exact mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hη0).mpr (by linarith)) hp
  · intro t
    simp [tracker_lag_identity w₀ v η v (ne_of_gt hη0)]

/-- For H₀ > 0, v₀ > 0 and κ > 1, the erosion horizon strictly contracts,
and multiplying the accelerated horizon by κ recovers the original horizon. -/
theorem ai_speedup_horizon_compression (H₀ v₀ κ : ℝ)
    (hH : 0 < H₀) (hv : 0 < v₀) (hκ : 1 < κ) :
    H₀ / (κ * v₀) < H₀ / v₀ ∧ (H₀ / (κ * v₀)) * κ = H₀ / v₀ := by
  constructor
  · exact div_lt_div_of_pos_left hH hv (by nlinarith)
  · have hκ0 : κ ≠ 0 := by linarith
    field_simp

/-- Given v₀*τ < H₀ < κ*v₀*τ and κ*v₀*τ_pre < H₀, the original
reactive reserve is positive, the accelerated reactive reserve is negative and
the early-intervention reserve is positive. These exact inequalities suffice;
no additional sign assumptions are needed. -/
theorem ai_speedup_reactive_failure_vs_precommit_separation (H₀ v₀ κ τ τ_pre : ℝ)
    (hbefore : v₀ * τ < H₀) (hafter : H₀ < κ * v₀ * τ)
    (hpre : κ * v₀ * τ_pre < H₀) :
    0 < H₀ - v₀ * τ ∧ H₀ - κ * v₀ * τ < 0 ∧ 0 < H₀ - κ * v₀ * τ_pre := by
  exact ⟨sub_pos.mpr hbefore, sub_neg.mpr hafter, sub_pos.mpr hpre⟩

/-- For arbitrary real r₀, e₀ and gain, deviations equal gain^t*e₀.
If gain ≠ 1, cumulative reserve drain equals the geometric-series expression. -/
theorem coupled_recurrence_closed_forms (r₀ e₀ gain : ℝ) :
    (∀ t : ℕ, scaleError e₀ gain t = gain ^ t * e₀) ∧
    (gain ≠ 1 → ∀ t : ℕ, r₀ - reserve r₀ e₀ gain t =
      e₀ * (1 - gain ^ t) / (1 - gain)) := by
  have herr (t : ℕ) : scaleError e₀ gain t = gain ^ t * e₀ := by
    induction t with
    | zero => simp [scaleError]
    | succ t ih => simp [scaleError, ih, pow_succ]; ring
  refine ⟨herr, fun hg t => ?_⟩
  have hd : 1 - gain ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  induction t with
  | zero => simp [reserve]
  | succ t ih =>
    rw [reserve, herr, pow_succ]
    calc
      _ = (r₀ - reserve r₀ e₀ gain t) + gain ^ t * e₀ := by ring
      _ = _ := by rw [ih]; field_simp; ring

/-- For e₀ > 0, 0 ≤ ρ < 1 and e₀/(1-ρ) ≤ r₀-floor, the coupled
recursive micro–meso error has the exact geometric form, its cumulative system
drain has the exact closed form, and system reserve stays at or above floor at all times. -/
theorem three_scale_contraction_preserves_macro_floor (r₀ e₀ ρ floor : ℝ)
    (he : 0 < e₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbudget : e₀ / (1 - ρ) ≤ r₀ - floor) :
    (∀ t : ℕ, scaleError e₀ ρ t = ρ ^ t * e₀) ∧
    (∀ t : ℕ, r₀ - reserve r₀ e₀ ρ t = e₀ * (1 - ρ ^ t) / (1 - ρ)) ∧
    (∀ t : ℕ, floor ≤ reserve r₀ e₀ ρ t) := by
  obtain ⟨herr, hdrain⟩ := coupled_recurrence_closed_forms r₀ e₀ ρ
  have hid := hdrain (ne_of_lt hρ1)
  refine ⟨herr, hid, fun t => ?_⟩
  have hbound : e₀ * (1 - ρ ^ t) / (1 - ρ) ≤ e₀ / (1 - ρ) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith [pow_nonneg hρ0 t]
  linarith [hid t]

/-- For g ≥ 1 and e₀ > 0, every deviation g^t*e₀ is at least e₀,
and for arbitrary real initial reserve r₀ and floor the recursively drained reserve
strictly breaches floor at some natural time. The boundary g=1 gives linear drain. -/
theorem meso_amplifier_exponential_runaway_breaches_any_reserve (g e₀ : ℝ)
    (hg : 1 ≤ g) (he : 0 < e₀) :
    (∀ t : ℕ, e₀ ≤ g ^ t * e₀) ∧
    ∀ r₀ floor : ℝ, ∃ T : ℕ, reserve r₀ e₀ g T < floor := by
  have hlower (t : ℕ) : e₀ ≤ g ^ t * e₀ := by
    have := one_le_pow₀ hg (n := t)
    nlinarith
  refine ⟨hlower, fun r₀ floor => ?_⟩
  have hbound (t : ℕ) : reserve r₀ e₀ g t ≤ r₀ - (t : ℝ) * e₀ := by
    induction t with
    | zero => simp [reserve]
    | succ t ih =>
      rw [reserve, (coupled_recurrence_closed_forms r₀ e₀ g).1 t]
      push_cast
      linarith [hlower t]
  obtain ⟨T, hT⟩ := exists_nat_gt ((r₀ - floor) / e₀)
  refine ⟨T, ?_⟩
  have := (div_lt_iff₀ he).mp hT
  linarith [hbound T]

/-- For C > 0, H₀ > 0 and recovery > 0, there exists a positive natural
stage count whose shock C/N fits both headroom and per-stage recovery. -/
theorem safe_stage_count_exists (C H₀ recovery : ℝ)
    (hC : 0 < C) (hH : 0 < H₀) (hr : 0 < recovery) :
    ∃ N : ℕ, 0 < N ∧ C / (N : ℝ) ≤ H₀ ∧ C / (N : ℝ) ≤ recovery := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (C / H₀) (C / recovery))
  have hNH := lt_of_le_of_lt (le_max_left _ _) hN
  have hNr := lt_of_le_of_lt (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := lt_trans (div_pos hC hH) hNH
  refine ⟨N, Nat.cast_pos.mp hN0, ?_, ?_⟩
  · apply (div_le_iff₀ hN0).mpr
    have := (div_lt_iff₀ hH).mp hNH
    nlinarith
  · apply (div_le_iff₀ hN0).mpr
    have := (div_lt_iff₀ hr).mp hNr
    nlinarith

/-- For C > 0, r₀-floor > 0, recovery > 0 and r₀-floor < C, one large
shock breaches floor. Every positive natural N with C/N ≤ r₀-floor and
C/N ≤ recovery keeps every stage k < N at or above floor (`floor ≤ stageNadir`)
and delivers N*(C/N)=C; such an N exists. Recovery is additive after each shock. -/
theorem big_bang_vs_staged_reform_dichotomy (r₀ floor C recovery : ℝ)
    (hC : 0 < C) (hH : 0 < r₀ - floor) (hr : 0 < recovery)
    (hbig : r₀ - floor < C) :
    r₀ - C < floor ∧
    (∀ N : ℕ, 0 < N → C / (N : ℝ) ≤ r₀ - floor → C / (N : ℝ) ≤ recovery →
      (∀ k : ℕ, k < N → floor ≤ stageNadir r₀ (C / (N : ℝ)) recovery k) ∧
      (N : ℝ) * (C / (N : ℝ)) = C) ∧
    (∃ N : ℕ, 0 < N ∧ C / (N : ℝ) ≤ r₀ - floor ∧ C / (N : ℝ) ≤ recovery) := by
  refine ⟨by linarith, ?_, safe_stage_count_exists C (r₀ - floor) recovery hC hH hr⟩
  intro N hN hshock hrecovery
  have hreserve (k : ℕ) : r₀ ≤ stageReserve r₀ (C / (N : ℝ)) recovery k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [stageReserve]; linarith
  refine ⟨fun k _ => ?_, ?_⟩
  · unfold stageNadir
    linarith [hreserve k]
  · have hN0 : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
    field_simp

open ConstructiveSynthesis.WaldChernoff ConstructiveSynthesis.Ville

def ActiveProbeSeparation : Prop :=
  (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
    ∀ (test : SeqTest Unit Bool) (T : ℕ),
      alarmProb passiveChannel0 test [] T = alarmProb passiveChannel1 test [] T ∧
      alarmProb passiveChannel0 test [] T + (1 - alarmProb passiveChannel1 test [] T) = 1) ∧
  (0 < actionKL activeChannel1 activeChannel0 true ∧
    alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
    1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
    expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 ∧
    binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) / maxActionKL activeChannel1 activeChannel0 =
      expectedStop activeChannel1 oneStepProbeTest [] 1)

def AnytimeProbeSafety (K : List Bool → ObservationalFidelity.FinDist Bool)
    (p₀ α : ℝ) : Prop :=
  ∀ T : ℕ, treeProb K
    (crossed (bernoulliEProcess p₀
      (ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α)) [] T ≤ α

/-- For a separately supplied kernel K : List Bool → FinDist Bool, 0 < α,
0 < p₀, p₀ < 1 and ∀ h, (K h).w true ≤ p₀, the concrete passive/active
probe separation holds and the Jeffreys e-process false-alarm probability under K
is at most α at every finite natural horizon T. No relation between K and the
concrete active experiment is assumed or inferred. -/
theorem guardian_free_active_probe_and_ville_safety
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    (p₀ α : ℝ) (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) :
    ActiveProbeSeparation ∧ AnytimeProbeSafety K p₀ α := by
  exact ⟨passive_blindness_vs_active_probe_separation,
    fun T => kt_jeffreys_eprocess_anytime_valid K hα hp₀0 hp₀1 hnull T⟩

/-- For a separately supplied kernel K : List Bool → FinDist Bool, 0 < α,
0 < p₀, p₀ < 1 and ∀ h, (K h).w true ≤ p₀, concrete witnesses join D1–D4:
v=1/4, η=1/2, R=1 tracks safely; static drift and v=1 tracking breach;
ρ=1/2, e₀=1/2, r₀=3 preserve floor=1, whereas gain=2 eventually breaches;
H₀=2, v₀=1/2, κ=5 compress the horizon to 4/5, so latency 1 fails
and latency 1/5 succeeds; C=3 in N=4 stages with recovery=1 stays above
floor=1 although one shock fails. The concrete probe separation and the supplied
kernel's anytime false-alarm bound hold alongside these deterministic witnesses. -/
theorem societal_allostasis_dynamics_master_synthesis
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    (p₀ α : ℝ) (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) :
    (∀ t : ℕ, |movingTarget 0 (1/4) t - tracker 0 (1/4) (1/2) 0 t| < 1) ∧
    (∃ T : ℕ, 1 < |movingTarget 0 (1/4) T - 0|) ∧
    (∃ T : ℕ, 1 < |movingTarget 0 1 T - tracker 0 1 (1/2) 0 T|) ∧
    (∀ t : ℕ, movingTarget 0 (1/4) t - tracker 0 (1/4) (1/2) (1/4) t = 0) ∧
    (∀ t : ℕ, 1 ≤ reserve 3 (1/2) (1/2) t) ∧
    (∃ T : ℕ, reserve 3 (1/2) 2 T < 1) ∧
    ((2 : ℝ) / (5 * (1/2)) < 2 / (1/2) ∧
      ((2 : ℝ) / (5 * (1/2))) * 5 = 2 / (1/2)) ∧
    ((2 : ℝ) / (5 * (1/2)) = 4/5 ∧
      0 < (2 : ℝ) - (1/2) * 1 ∧
      (2 : ℝ) - 5 * (1/2) * 1 < 0 ∧
      0 < (2 : ℝ) - 5 * (1/2) * (1/5)) ∧
    ((3 : ℝ) - 3 < 1 ∧
      (∀ k : ℕ, k < 4 → 1 ≤ stageNadir 3 (3/4) 1 k) ∧
      (4 : ℝ) * (3/4) = 3) ∧
    ActiveProbeSeparation ∧ AnytimeProbeSafety K p₀ α := by
  have htrack := allostatic_viable_band_dichotomy 0 (1/4) (1/2) 1
    (by norm_num) (by norm_num) (by norm_num)
  have hfail := allostatic_viable_band_dichotomy 0 1 (1/2) 1
    (by norm_num) (by norm_num) (by norm_num)
  have hanticipate := anticipatory_allostasis_tightens_lag 0 (1/4) (1/2) (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcontract := three_scale_contraction_preserves_macro_floor 3 (1/2) (1/2) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstages := big_bang_vs_staged_reform_dichotomy 3 1 3 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨htrack.1 (by norm_num),
    (static_homeostasis_unbounded_drift 0 (1/4) (by norm_num)).2 1 (by norm_num),
    hfail.2 (by norm_num), hanticipate.2.2, hcontract.2.2,
    (meso_amplifier_exponential_runaway_breaches_any_reserve 2 (1/2)
      (by norm_num) (by norm_num)).2 3 1,
    ai_speedup_horizon_compression 2 (1/2) 5 (by norm_num) (by norm_num) (by norm_num),
    ⟨by norm_num, ?_⟩, ⟨hstages.1, ?_⟩,
    guardian_free_active_probe_and_ville_safety K p₀ α hα hp₀0 hp₀1 hnull⟩
  · exact ai_speedup_reactive_failure_vs_precommit_separation 2 (1/2) 5 1 (1/5)
      (by norm_num) (by norm_num) (by norm_num)
  · exact hstages.2.1 4 (by norm_num) (by norm_num) (by norm_num)

end SocietalAllostasisDynamics
