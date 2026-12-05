import OpenOntology.ContinuousCondensationTheory

/-!
# Continuous Condensation Fast-Slow Manifold Witnesses (`OpenOntology.ContinuousCondensationWitnesses`)

Split leaf for `OpenOntology.ContinuousCondensation`: concrete 2D `FastSlowManifold` witnesses.
-/

namespace OpenOntology.ContinuousCondensation

open scoped BigOperators
open ObservationalFidelity
open OperationalSpace

/-- Non-vacuous concrete 2D spectral-gap witness (`Macro = ℝ, Fast = ℝ`):
`slowStep x y = (1/2)x + (1/4)y`, `fastStep x y = (1/4)y + 1/8`, `manifold _ = 0`, `macroRef _ = 0`,
with `RFast = 1/6`, `RSlow = 1/12`. -/
noncomputable def linearFastSlowWitness : FastSlowManifold ℝ ℝ where
  dMacro := realAbsDistinguishability
  dFast := realAbsDistinguishability
  slowStep x y := (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y
  fastStep _ y := (1 / 4 : ℝ) * y + (1 / 8 : ℝ)
  condMacroStep x := (1 / 2 : ℝ) * x
  manifold _ := 0
  macroRef _ := 0
  lamFast := 1 / 4
  δFast := 1 / 8
  lamSlow := 1 / 2
  δSlow := 0
  lipCouple := 1 / 4
  lipRef := 0
  hLamFastNonneg := by norm_num
  hLamFastLtOne := by norm_num
  hDeltaFastNonneg := by norm_num
  hLamSlowNonneg := by norm_num
  hLamSlowLtOne := by norm_num
  hDeltaSlowNonneg := by norm_num
  hLipCoupleNonneg := by norm_num
  hLipRefNonneg := by norm_num
  hFastContract _ y := by
    change |(1 / 4 : ℝ) * y + (1 / 8 : ℝ) - 0| ≤ (1 / 4 : ℝ) * |y - 0| + (1 / 8 : ℝ)
    rw [sub_zero, sub_zero]
    calc |(1 / 4 : ℝ) * y + (1 / 8 : ℝ)|
        ≤ |(1 / 4 : ℝ) * y| + |(1 / 8 : ℝ)| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |y| + (1 / 8 : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  hSlowCouple x y := by
    change |(1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y - (1 / 2 : ℝ) * x| ≤ (1 / 4 : ℝ) * |y - 0|
    rw [sub_zero, show (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y - (1 / 2 : ℝ) * x = (1 / 4 : ℝ) * y by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  hCondContract x := by
    change |(1 / 2 : ℝ) * x - 0| ≤ (1 / 2 : ℝ) * |x - 0| + 0
    rw [sub_zero, sub_zero, add_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  hRefLip _ _ := by
    change |(0 : ℝ) - 0| ≤ 0 * |_ - _|
    simp

theorem linearFastSlow_certifies_viability :
    (∀ x₀ : ℝ, |x₀| ≤ 1 / 12 →
      Becoming.Viability.Kernel (detProcess linearFastSlowWitness.condMacroStep)
        (fun x => |x| ≤ 1 / 12) x₀) ∧
    (∀ s₀ : linearFastSlowWitness.FastTubeState (1 / 6), |s₀.1.1| ≤ 1 / 12 →
      Becoming.Viability.Kernel
        (detProcess (linearFastSlowWitness.coupledMacroTube
          (fun x => |x| ≤ 1 / 12) (1 / 6) (1 / 12) (by norm_num)
          (by change (1 / 4 : ℝ) * (1 / 6) + 1 / 8 ≤ 1 / 6; norm_num)
          (by change (1 / 2 : ℝ) * (1 / 12) + (0 + (1 + 0) * (1 / 4) * (1 / 6)) ≤ 1 / 12; norm_num)
          (fun x hx => by simpa [linearFastSlowWitness, realAbsDistinguishability] using hx)).step)
        (fun s => |s.1.1| ≤ 1 / 12) s₀) := by
  have hMain := fastSlow_induces_macro_contractive_tube linearFastSlowWitness
    (fun x => |x| ≤ 1 / 12) (1 / 6) (1 / 12) (by norm_num)
    (by change (1 / 4 : ℝ) * (1 / 6) + 1 / 8 ≤ 1 / 6; norm_num)
    (by change (1 / 2 : ℝ) * (1 / 12) + (0 + (1 + 0) * (1 / 4) * (1 / 6)) ≤ 1 / 12; norm_num)
    (fun x hx => by simpa [linearFastSlowWitness, realAbsDistinguishability] using hx)
  refine ⟨fun x₀ hx₀ => hMain.1 x₀ (by simpa [linearFastSlowWitness, realAbsDistinguishability] using hx₀),
          fun s₀ hs₀ => hMain.2 s₀ (by simpa [linearFastSlowWitness, realAbsDistinguishability] using hs₀)⟩

/-- Coupled `n`-step fast-slow orbit `(x_n, y_n)` for any `FastSlowManifold`. -/
def FastSlowManifold.coupledOrbit {Macro Fast : Type*}
    (M : FastSlowManifold Macro Fast) (x₀ : Macro) (y₀ : Fast) : ℕ → Macro × Fast
  | 0 => (x₀, y₀)
  | n + 1 =>
    let s := M.coupledOrbit x₀ y₀ n
    (M.slowStep s.1 s.2, M.fastStep s.1 s.2)

/-- **Exact Zero-Residual Slow-Manifold Convergence (`fastSlow_exact_decay_to_manifold`):**
When `M.δFast = 0`, the fast-mode distance to the slow manifold contracts geometrically at rate
`M.lamFast ^ n` along every coupled orbit and decays below every positive threshold `ε > 0`. -/
theorem fastSlow_exact_decay_to_manifold {Macro Fast : Type*}
    (M : FastSlowManifold Macro Fast) (hZero : M.δFast = 0) (x₀ : Macro) (y₀ : Fast) :
    (∀ n : ℕ,
      M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) ≤
        M.lamFast ^ n * M.dFast.dist y₀ (M.manifold x₀)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) < ε) := by
  have hGeom : ∀ n : ℕ,
      M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) ≤
        M.lamFast ^ n * M.dFast.dist y₀ (M.manifold x₀) := by
    intro n
    induction n with
    | zero => simp [FastSlowManifold.coupledOrbit]
    | succ n ih =>
      dsimp only [FastSlowManifold.coupledOrbit]
      have hStep := M.hFastContract (M.coupledOrbit x₀ y₀ n).1 (M.coupledOrbit x₀ y₀ n).2
      rw [hZero, add_zero] at hStep
      have hMul := mul_le_mul_of_nonneg_left ih M.hLamFastNonneg
      rw [pow_succ']
      linarith
  refine ⟨hGeom, fun ε hε => ?_⟩
  let d₀ := M.dFast.dist y₀ (M.manifold x₀)
  have hd₀ : 0 ≤ d₀ := M.dFast.dist_nonneg y₀ (M.manifold x₀)
  by_cases hLam0 : M.lamFast = 0
  · refine ⟨1, fun n hn => ?_⟩
    have hPow0 : M.lamFast ^ n = 0 := by
      rw [hLam0, zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))]
    have hLe := hGeom n
    rw [hPow0, zero_mul] at hLe
    linarith
  · have hLamPos : 0 < M.lamFast := lt_of_le_of_ne M.hLamFastNonneg (Ne.symm hLam0)
    let r : ℝ := 1 / M.lamFast - 1
    have hrPos : 0 < r := by
      dsimp only [r]
      have hGt : (1 : ℝ) < 1 / M.lamFast := (one_lt_div hLamPos).mpr M.hLamFastLtOne
      linarith
    have hOnePlus : (1 + r) * M.lamFast = 1 := by
      dsimp only [r]
      field_simp [hLamPos.ne']
      ring
    have hBern : ∀ m : ℕ, 1 + (m : ℝ) * r ≤ (1 + r) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        push_cast
        have hNonneg : 0 ≤ (m : ℝ) * r * r :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hrPos.le) hrPos.le
        nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((d₀ / ε) / r)
    refine ⟨N, fun n hn => ?_⟩
    have hNReal : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hDenPos : 0 < 1 + (n : ℝ) * r := by
      have hNr : 0 ≤ (n : ℝ) * r := mul_nonneg (Nat.cast_nonneg n) hrPos.le
      linarith
    have hProdLe : (1 + (n : ℝ) * r) * M.lamFast ^ n ≤ 1 := by
      have hPowNonneg : 0 ≤ M.lamFast ^ n := pow_nonneg M.hLamFastNonneg n
      calc (1 + (n : ℝ) * r) * M.lamFast ^ n
          ≤ (1 + r) ^ n * M.lamFast ^ n := mul_le_mul_of_nonneg_right (hBern n) hPowNonneg
        _ = ((1 + r) * M.lamFast) ^ n := (mul_pow (1 + r) M.lamFast n).symm
        _ = 1 := by rw [hOnePlus, one_pow]
    have hLamBound : M.lamFast ^ n ≤ 1 / (1 + (n : ℝ) * r) := by
      rw [le_div_iff₀ hDenPos]
      linarith
    have hStrictDen : d₀ / ε < 1 + (n : ℝ) * r := by
      have h1 : d₀ / ε < (N : ℝ) * r := (div_lt_iff₀ hrPos).mp hN
      have h2 : (N : ℝ) * r ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_right hNReal hrPos.le
      linarith
    have hScaled : M.lamFast ^ n * d₀ < ε := by
      have h1 : M.lamFast ^ n * d₀ ≤ d₀ / (1 + (n : ℝ) * r) := by
        calc M.lamFast ^ n * d₀
            ≤ (1 / (1 + (n : ℝ) * r)) * d₀ := mul_le_mul_of_nonneg_right hLamBound hd₀
          _ = d₀ / (1 + (n : ℝ) * r) := by ring
      have h2 : d₀ / (1 + (n : ℝ) * r) < ε := by
        rw [div_lt_iff₀ hDenPos]
        have h3 : d₀ < (1 + (n : ℝ) * r) * ε := (div_lt_iff₀ hε).mp hStrictDen
        linarith
      linarith
    exact lt_of_le_of_lt (hGeom n) hScaled

/-- Zero-residual exact 2D fast-slow witness (`fastStep x y = (1/4) y`, `δFast = 0`, `manifold _ = 0`),
demonstrating genuine asymptotic decay to the slow manifold `y = 0`. -/
noncomputable def exactLinearFastSlowWitness : FastSlowManifold ℝ ℝ where
  dMacro := realAbsDistinguishability
  dFast := realAbsDistinguishability
  slowStep x y := (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y
  fastStep _ y := (1 / 4 : ℝ) * y
  condMacroStep x := (1 / 2 : ℝ) * x
  manifold _ := 0
  macroRef _ := 0
  lamFast := 1 / 4
  δFast := 0
  lamSlow := 1 / 2
  δSlow := 0
  lipCouple := 1 / 4
  lipRef := 0
  hLamFastNonneg := by norm_num
  hLamFastLtOne := by norm_num
  hDeltaFastNonneg := le_rfl
  hLamSlowNonneg := by norm_num
  hLamSlowLtOne := by norm_num
  hDeltaSlowNonneg := le_rfl
  hLipCoupleNonneg := by norm_num
  hLipRefNonneg := le_rfl
  hFastContract _ y := by
    change |(1 / 4 : ℝ) * y - 0| ≤ (1 / 4 : ℝ) * |y - 0| + 0
    rw [sub_zero, sub_zero, add_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  hSlowCouple x y := by
    change |(1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y - (1 / 2 : ℝ) * x| ≤ (1 / 4 : ℝ) * |y - 0|
    rw [sub_zero, show (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y - (1 / 2 : ℝ) * x = (1 / 4 : ℝ) * y by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  hCondContract x := by
    change |(1 / 2 : ℝ) * x - 0| ≤ (1 / 2 : ℝ) * |x - 0| + 0
    rw [sub_zero, sub_zero, add_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  hRefLip _ _ := by
    change |(0 : ℝ) - 0| ≤ 0 * |_ - _|
    simp

/-- Concrete instantiation of `fastSlow_exact_decay_to_manifold` + `fastSlow_induces_macro_contractive_tube`
on `exactLinearFastSlowWitness` (`δFast = 0`, `RFast = 1`, `RSlow = 1/2`). -/
theorem exactLinearFastSlow_decays_and_certifies :
    exactLinearFastSlowWitness.δFast = 0 ∧
    (∀ (x₀ y₀ : ℝ) (n : ℕ),
      |(exactLinearFastSlowWitness.coupledOrbit x₀ y₀ n).2| ≤ (1 / 4 : ℝ) ^ n * |y₀|) ∧
    (∀ (x₀ y₀ ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(exactLinearFastSlowWitness.coupledOrbit x₀ y₀ n).2| < ε) ∧
    (∀ s₀ : exactLinearFastSlowWitness.FastTubeState 1, |s₀.1.1| ≤ 1 / 2 →
      Becoming.Viability.Kernel
        (detProcess (exactLinearFastSlowWitness.coupledMacroTube
          (fun x => |x| ≤ 1 / 2) 1 (1 / 2) (by norm_num)
          (by change (1 / 4 : ℝ) * 1 + 0 ≤ 1; norm_num)
          (by change (1 / 2 : ℝ) * (1 / 2) + (0 + (1 + 0) * (1 / 4) * 1) ≤ 1 / 2; norm_num)
          (fun x hx => by simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using hx)).step)
        (fun s => |s.1.1| ≤ 1 / 2) s₀) := by
  have hTube := (fastSlow_induces_macro_contractive_tube exactLinearFastSlowWitness
    (fun x => |x| ≤ 1 / 2) 1 (1 / 2) (by norm_num)
    (by change (1 / 4 : ℝ) * 1 + 0 ≤ 1; norm_num)
    (by change (1 / 2 : ℝ) * (1 / 2) + (0 + (1 + 0) * (1 / 4) * 1) ≤ 1 / 2; norm_num)
    (fun x hx => by simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using hx)).2
  refine ⟨rfl, ?_, ?_, fun s₀ hs₀ =>
    hTube s₀ (by simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using hs₀)⟩
  · intro x₀ y₀ n
    have h := (fastSlow_exact_decay_to_manifold exactLinearFastSlowWitness rfl x₀ y₀).1 n
    simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using h
  · intro x₀ y₀ ε hε
    obtain ⟨N, hN⟩ := (fastSlow_exact_decay_to_manifold exactLinearFastSlowWitness rfl x₀ y₀).2 ε hε
    exact ⟨N, fun n hn => by simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using hN n hn⟩

/-- Non-contractive (`lamFast = 1`) coupled fast-slow step preserving the fast coordinate `y` verbatim. -/
noncomputable def noncontractiveFastStep (s : ℝ × ℝ) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * s.1 + (1 / 4 : ℝ) * s.2, s.2)

/-- **Sharpness Witness 1 (`noncontractive_fast_mode_never_decays_witness`, backing `lamFast < 1`):**
At `lamFast = 1`, `noncontractiveFastStep` satisfies `|y' - 0| = 1 * |y - 0|`, yet starting at `(0, 1)`
the fast distance stays `= 1` forever (`¬ ∃ N, |y_N - 0| < 1`), while the slow coordinate drifts
away from `0` to `(1 / 2) * (1 - (1 / 2)^n)`. -/
theorem noncontractive_fast_mode_never_decays_witness :
    (∀ x y : ℝ, |(noncontractiveFastStep (x, y)).2 - 0| = 1 * |y - 0|) ∧
    (∀ n : ℕ,
      (Nat.iterate noncontractiveFastStep n (0, 1)).2 = 1 ∧
      |(Nat.iterate noncontractiveFastStep n (0, 1)).2 - 0| = 1 ∧
      (Nat.iterate noncontractiveFastStep n (0, 1)).1 = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n)) ∧
    ¬ (∃ N : ℕ, |(Nat.iterate noncontractiveFastStep N (0, 1)).2 - 0| < 1) := by
  have hIter : ∀ n : ℕ,
      Nat.iterate noncontractiveFastStep n (0, 1) =
        ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n), 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, noncontractiveFastStep]
      congr 1
      ring
  refine ⟨fun x y => by simp [noncontractiveFastStep], fun n => ?_, ?_⟩
  · rw [hIter n]
    exact ⟨rfl, by norm_num, rfl⟩
  · rintro ⟨N, hLt⟩
    rw [hIter N] at hLt
    norm_num at hLt

/-- 1D scalar contractive step `x ↦ (1 / 2) x + 1` with `α = 1 / 2`, `δ = 1`, exceeding the
slack bound `(1 - α) * Δ = 1 / 2` for target tube radius `Δ = 1`. -/
noncomputable def leakageExcessStep (x : ℝ) : ℝ := (1 / 2 : ℝ) * x + 1

/-- **Sharpness Witness 2 (`leakage_excess_escapes_tube_witness`, backing `δ ≤ (1 - α) * Δ`):**
1. *(Scalar tube escape):* With `α = 1 / 2`, `δ = 1`, `Δ = 1`, the slack bound fails
   (`(1 - 1 / 2) * 1 < 1`), and starting at `x₀ = 0` inside the tube (`|0| ≤ 1`), step `n = 2`
   hits `3 / 2 > 1`, refuting `Becoming.Viability.Kernel (detProcess leakageExcessStep) (fun x => |x| ≤ 1) 0`.
2. *(Stochastic `ApproxCondensation` escape):* With `lamMacro = 1 / 2`, `δ = 1 / 2`, `Δ = 1 / 4`,
   the slack bound fails (`(1 - 1 / 2) * (1 / 4) < 1 / 2`), and `sharpBoolKernel (1 / 2) (1 / 2)`
   escapes the `Δ`-tube at `n = 1` (`tvDist = 1 / 2 > 1 / 4`). -/
theorem leakage_excess_escapes_tube_witness :
    ((1 - (1 / 2 : ℝ)) * 1 < 1 ∧
     (∀ x : ℝ, |leakageExcessStep x - 0| ≤ (1 / 2 : ℝ) * |x - 0| + 1) ∧
     (∀ n : ℕ, Nat.iterate leakageExcessStep n 0 = 2 * (1 - (1 / 2 : ℝ) ^ n)) ∧
     Nat.iterate leakageExcessStep 2 0 = 3 / 2 ∧
     (1 : ℝ) < |Nat.iterate leakageExcessStep 2 0| ∧
     ¬ Becoming.Viability.Kernel (detProcess leakageExcessStep) (fun x => |x| ≤ 1) 0) ∧
    (let f : Unit → Bool := fun _ => false
     let K : FinKernel Unit Unit := fun _ => diracDist ()
     let L : FinKernel Bool Bool := sharpBoolKernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
     ∃ C : ApproxCondensation f K L,
       C.lamMacro = 1 / 2 ∧ C.δ = 1 / 2 ∧
       (1 - C.lamMacro) * (1 / 4 : ℝ) < C.δ ∧
       tvDist (pushforward f (iterKernel K 0 (diracDist ()))) (iterKernel L 0 (diracDist false)) = 0 ∧
       (1 / 4 : ℝ) <
         tvDist (pushforward f (iterKernel K 1 (diracDist ()))) (iterKernel L 1 (diracDist false))) := by
  have hIter : ∀ n : ℕ, Nat.iterate leakageExcessStep n 0 = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, leakageExcessStep]
      ring
  have hStep2 : Nat.iterate leakageExcessStep 2 0 = 3 / 2 := by
    rw [hIter 2]; norm_num
  have hReach2 : Becoming.Reach (detProcess leakageExcessStep) 0 (3 / 2) := by
    have h1 : Becoming.Reach (detProcess leakageExcessStep) 0 1 :=
      Becoming.Reach.of_step (a := ()) (by change (1 : ℝ) = (1 / 2 : ℝ) * 0 + 1; norm_num)
    have h2 : Becoming.Reach (detProcess leakageExcessStep) 1 (3 / 2) :=
      Becoming.Reach.of_step (a := ()) (by change (3 / 2 : ℝ) = (1 / 2 : ℝ) * 1 + 1; norm_num)
    exact Becoming.Reach.trans h1 h2
  have hNotKernel : ¬ Becoming.Viability.Kernel (detProcess leakageExcessStep) (fun x => |x| ≤ 1) 0 := by
    intro hK
    have hLe := hK (3 / 2) hReach2
    norm_num at hLe
  have hSharp := sharp_oplax_dobrushin_attainment (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, fun x => ?_, hIter, hStep2, by rw [hStep2]; norm_num, hNotKernel⟩, ?_⟩
  · rw [sub_zero, sub_zero, leakageExcessStep]
    calc |(1 / 2 : ℝ) * x + 1|
        ≤ |(1 / 2 : ℝ) * x| + |1| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |x| + 1 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_one]
  · let f : Unit → Bool := fun _ => false
    let K : FinKernel Unit Unit := fun _ => diracDist ()
    let L : FinKernel Bool Bool := sharpBoolKernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨{ lamMacro := 1 / 2
              δ := 1 / 2
              hLamNonneg := by norm_num
              hLamLtOne := by norm_num
              hDeltaNonneg := by norm_num
              hMacroContract := hSharp.1
              hRowDefect := fun u => by cases u; exact le_of_eq hSharp.2.2.1 },
      rfl, rfl, by norm_num, ?_, ?_⟩
    · have h0 := hSharp.2.2.2.2 0
      simpa using h0
    · have h1 := hSharp.2.2.2.2 1
      have hVal : tvDist (pushforward f (iterKernel K 1 (diracDist ()))) (iterKernel L 1 (diracDist false)) = 1 / 2 := by
        simpa using (h1.trans (by norm_num : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ 1) / (1 - 1 / 2) = 1 / 2))
      linarith


end OpenOntology.ContinuousCondensation
