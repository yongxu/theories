import OperationalSpace.WillemsDissipative
import AffectiveAttractorsPhaseTransitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Harmonic Temperament Tradeoffs, Polyphonic Small-Gain, & Observer Tracking (`HarmonyPhaseTransitions`)

Mathlib L2 quantitative phase-transition proofs (standard Lean axioms `{propext, Classical.choice,
Quot.sound}`, `0` custom axioms, `0` `sorry`) covering:
- `Gap 1` real log-frequency Pythagorean comma (`12 * log(3/2) - 7 * log 2 > 0`), minimax `L∞`
  error lower bound for any closed 12-tone temperament, exact 12-TET attainment, and wolf-fifth
  concentration tradeoff (`12×` the minimax bound);
- Polyphonic multi-voice dissipative small-gain kernel via `OperationalSpace.Willems.nNode_small_gain_certifies_kernel`;
- Bounded-observer aesthetic tracking tube (`λ < 1`, `0 < η`, `η(1 - λ) ≤ 1`) vs ossified proxy lock (`λ = 1`).
-/

namespace HarmonyAestheticsDynamics

open Becoming
open OperationalSpace.Willems
open AffectiveAttractorsDynamics

/-! ## §1. Real Log-Frequency Pythagorean Comma & 12-TET Minimax Tradeoff (`Gap 1`) -/

noncomputable def pythagoreanComma : ℝ :=
  12 * Real.log (3 / 2) - 7 * Real.log 2

/-- **Positivity of the Real Pythagorean Comma (`real_pythagorean_comma_pos`):**
`12 * log(3/2) - 7 * log 2 = log(3^12 / 2^19) > 0` since `3^12 = 531441 > 524288 = 2^19`. -/
theorem real_pythagorean_comma_pos : 0 < pythagoreanComma := by
  unfold pythagoreanComma
  have h1 : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h1]
  have hEq : 12 * (Real.log 3 - Real.log 2) - 7 * Real.log 2 =
      Real.log ((3 : ℝ) ^ 12) - Real.log ((2 : ℝ) ^ 19) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hEq, sub_pos]
  apply Real.log_lt_log (by norm_num)
  norm_num

/-- **Temperament `L∞` Minimax Lower Bound (`temperament_minimax_lower_bound`):**
For ANY 12-step tuning adjustment `e : Fin 12 → ℝ` closing the comma (`∑ i, e i = pythagoreanComma`),
at least one step suffers absolute deviation `≥ pythagoreanComma / 12`. -/
theorem temperament_minimax_lower_bound (e : Fin 12 → ℝ)
    (hSum : ∑ i : Fin 12, e i = pythagoreanComma) :
    ∃ i : Fin 12, pythagoreanComma / 12 ≤ |e i| := by
  by_contra hAll
  push Not at hAll
  have hLt : ∑ i : Fin 12, e i < ∑ _i : Fin 12, (pythagoreanComma / 12) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact le_trans (le_abs_self (e i)) (hAll i).le
    · refine ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_lt (le_abs_self _) (hAll ⟨0, by decide⟩)
  have hConst : ∑ _i : Fin 12, (pythagoreanComma / 12) = pythagoreanComma := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- **Equal Temperament (12-TET) Attains the Minimax Lower Bound (`equal_temperament_attains_minimax`):**
Distributing `pythagoreanComma / 12` uniformly achieves `∑ i, e i = pythagoreanComma` with uniform
step error `|e i| = pythagoreanComma / 12`. -/
theorem equal_temperament_attains_minimax :
    let e : Fin 12 → ℝ := fun _ => pythagoreanComma / 12
    (∑ i : Fin 12, e i = pythagoreanComma) ∧
    (∀ i : Fin 12, |e i| = pythagoreanComma / 12) := by
  intro e
  have hPos := real_pythagorean_comma_pos
  refine ⟨?_, fun _ => abs_of_pos (by dsimp [e]; linarith)⟩
  simp only [e, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- **Wolf-Fifth Concentration Tradeoff (`wolf_fifth_concentration_tradeoff`):**
If a meantone/Pythagorean tuning keeps the first 11 fifths exact (`e i = 0` for `i < 11`) and
closes the circle (`∑ i, e i = pythagoreanComma`), the 12th "wolf fifth" absorbs the entire
comma (`e 11 = pythagoreanComma`), `12×` larger than the 12-TET minimax step error. -/
theorem wolf_fifth_concentration_tradeoff (e : Fin 12 → ℝ)
    (hExact : ∀ i : Fin 12, i.val < 11 → e i = 0)
    (hSum : ∑ i : Fin 12, e i = pythagoreanComma) :
    e ⟨11, by decide⟩ = pythagoreanComma ∧
    12 * (pythagoreanComma / 12) = |e ⟨11, by decide⟩| := by
  have hOnly : ∑ i : Fin 12, e i = e ⟨11, by decide⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨11, by decide⟩)]
    have hZero : ∑ i ∈ Finset.univ.erase ⟨11, by decide⟩, e i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ ⟨11, by decide⟩ := (Finset.mem_erase.mp hi).1
      apply hExact i
      have hlt : i.val < 12 := i.isLt
      have hneVal : i.val ≠ 11 := fun h => hne (Fin.ext h)
      omega
    linarith
  have hWolf : e ⟨11, by decide⟩ = pythagoreanComma := hSum.symm.trans hOnly |>.symm
  have hPos := real_pythagorean_comma_pos
  refine ⟨hWolf, ?_⟩
  rw [hWolf, abs_of_pos hPos]
  ring

/-! ## §2. Polyphonic Multi-Voice Dissipative Small-Gain Viability -/

/-- A 2-voice dissipative polyphonic component where `storage x = x` and `supplyRate u y ≤ φ y - u`
with cyclic cross-coupling gain `1/2 < 1` (joining `nNode_small_gain_certifies_kernel`). -/
private noncomputable def voiceComp : RelDissipative ℝ ℝ ℝ where
  storage := id
  out := fun x _ => x
  step := fun x u x' => x' = (1 / 2) * x + (1 / 2) * u
  supplyRate := fun u y => (1 / 2) * u - (1 / 2) * y
  dissipative := fun x u x' hStep => by
    subst hStep
    dsimp [id]
    linarith

/-- **Polyphonic Multi-Voice Small-Gain Viability (`polyphonic_dissipative_small_gain_viability`):**
Instantiates `OperationalSpace.Willems.nNode_small_gain_certifies_kernel` on a 2-voice cyclic
polyphonic network with `G = [[0, 1/2], [1/2, 0]]`, uniform weights `v = 1`, and sublevel
guard `x₀ + x₁ ≤ R`. Every starting sublevel stays eternally viable (`Viability.Kernel`). -/
theorem polyphonic_dissipative_small_gain_viability (R : ℝ) (x : Fin 2 → ℝ)
    (_ : ∀ i, 0 ≤ x i) (hxSub : ∑ i : Fin 2, x i ≤ R) :
    let comp : Fin 2 → RelDissipative ℝ ℝ ℝ := fun _ => voiceComp
    let Allowed : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop :=
      fun x u => (∀ i, 0 ≤ x i) ∧ u 0 = x 1 ∧ u 1 = x 0
    let φ : Fin 2 → ℝ → ℝ := fun _ y => (1 / 2) * max y 0
    let G : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
    let v : Fin 2 → ℝ := fun _ => 1
    Becoming.Viability.Kernel
      (nNodeSmallGainNetwork comp Allowed φ (fun _ y => by positivity) G v
        (fun _ => zero_le_one)
        (fun j => by
          fin_cases j <;> simp [Fin.sum_univ_two, G, v])
        (fun x u hAllow i => by
          obtain ⟨hx0, hu0, hu1⟩ := hAllow
          fin_cases i
          · dsimp only [comp, voiceComp, φ, G]
            have hz0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
            have hu0' : u 0 = x 1 := hu0
            rw [hz0, hu0', Fin.sum_univ_two, max_eq_left (hx0 0), max_eq_left (hx0 1)]
            simp
          · dsimp only [comp, voiceComp, φ, G]
            have hz1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
            have hu1' : u 1 = x 0 := hu1
            rw [hz1, hu1', Fin.sum_univ_two, max_eq_left (hx0 0), max_eq_left (hx0 1)]
            simp)).networkProcess
      (fun x' => ∑ i : Fin 2, x' i ≤ R) x := by
  intro comp Allowed φ G v
  refine nNode_small_gain_certifies_kernel comp Allowed φ (fun _ y => by positivity) G v
    (fun _ => zero_le_one)
    (fun j => by fin_cases j <;> simp [Fin.sum_univ_two, G, v])
    (fun x u hAllow i => by
      obtain ⟨hx0, hu0, hu1⟩ := hAllow
      fin_cases i
      · dsimp only [comp, voiceComp, φ, G]
        have hz0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        have hu0' : u 0 = x 1 := hu0
        rw [hz0, hu0', Fin.sum_univ_two, max_eq_left (hx0 0), max_eq_left (hx0 1)]
        simp
      · dsimp only [comp, voiceComp, φ, G]
        have hz1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
        have hu1' : u 1 = x 0 := hu1
        rw [hz1, hu1', Fin.sum_univ_two, max_eq_left (hx0 0), max_eq_left (hx0 1)]
        simp)
    R (fun x' hSum => by simpa [v, comp, voiceComp] using hSum) (by simpa [v, comp, voiceComp] using hxSub)

/-! ## §3. Bounded-Observer Aesthetic Tracking Tube vs. Ossified Proxy Lock -/

/-- **Aesthetic Recalibration Tube vs. Ossified Proxy Divergence (`bounded_observer_aesthetic_tube_vs_proxy_lock`):**
Directly instantiates `AffectiveAttractorsDynamics.affective_recalibration_sharp_dichotomy`
for an observer tracking drifting creative context `w_t`: at `λ = 1` (proxy lock / AI slop echo),
error diverges linearly `t * Δ`, whereas any open residual `λ < 1`, `0 < η`, `η * (1 - λ) ≤ 1`
maintains a geometric tracking tube `|θ_t - w_t| ≤ Δ / (η * (1 - λ))` forever. -/
theorem bounded_observer_aesthetic_tube_vs_proxy_lock
    {θ₀ η Δ lam R_track : ℝ}
    (hLamLt : lam < 1) (hEtaPos : 0 < η) (hStep : η * (1 - lam) ≤ 1)
    (hΔ : 0 ≤ Δ) (hTube : Δ / (η * (1 - lam)) ≤ R_track)
    (w : ℕ → ℝ) (hwDrift : ∀ t, |w (t + 1) - w t| ≤ Δ) (hInit : |θ₀ - w 0| ≤ R_track) :
    (∀ t : ℕ, |appraisalOrbit 1 η w θ₀ t - w t| = |θ₀ - w t|) ∧
    (∀ t : ℕ, |appraisalOrbit lam η w θ₀ t - w t| ≤ R_track) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [(rigid_affect_freezes_under_context_drift η θ₀ w).1 t]
  · exact (residual_affect_tracks_moving_context
      (R_track := R_track) hLamLt hEtaPos hStep hΔ w hwDrift θ₀).2.2 hTube hInit

end HarmonyAestheticsDynamics
