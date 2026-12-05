import ProbabilityCore.RelativeEntropyDPI

/-!
# Pillar 2 — One conditioning identity for relative entropy
(`CrossScaleUnification.ConditioningLedger`)

Joins `ProbabilityCore.{FiniteProbKrylov, DonskerVaradhan, RelativeEntropyDPI}` with no new
divergence. For a distribution `q` on `S` supported inside `E ⊆ S` and weights `π` positive on `E`
with mass `P = ∑_{E} π`:

1. **`kl_supported_chain_rule`:** `KL_S(q ‖ π) = KL_E(q ‖ π / P) + log (1 / P)`, an exact identity
   whose remainder `KL_E(q ‖ π / P)` is the divergence from the conditioned law.
2. **`log_inv_mass_le_kl`, `exp_neg_kl_le_mass`:** `log (1 / P) ≤ KL_S(q ‖ π)`, i.e.
   `e^{-KL} ≤ P`, for every prior positive on `E`. `KRW1`'s `SC5` density lemma
   (`kl_support_density_lower_bound`) is the uniform-prior case
   (`kl_support_density_uniform_case`).
3. **`kl_condLaw_eq_log_inv_mass`:** the conditioned law `π|_E` attains the bound:
   `KL_S(π|_E ‖ π) = log (1 / P)`. The Dirac identity `KL(δ_h ‖ π) = log (1 / π h)` (studied in
   `WF1`'s `PACBayes`, not yet on `main`) is the case `E = {h}` (`kl_dirac_eq_log_inv_mass`).
4. **`kl_exceeds_of_small_mass`:** a distribution living on a set of mass `< e^{-M}` has
   divergence `> M` from the prior (the general form of the vanishing-prior wall).
5. **`dv_conditioning_gap_eq`, `dv_conditioning_le`:** on the Donsker–Varadhan axis
   `θ ∈ (0, ∞)`, entering `E` lowers the variational objective by exactly `(1 / θ) log (1 / P)`,
   and the remaining gap to the risk-sensitive value is `(1 / θ) KL(π|_E ‖ π_θ)`.

The identity in (1) is algebra on `ProbabilityCore.klDiv` (`divergence_div_const` and support
restriction); Donsker–Varadhan enters only in (5), and only for `0 < θ` (finite `θ`). The
`θ → ∞` (min-entropy) end is not stated or called here: it is proved on `main` in
`ScaleRenormalization.PhaseTransitionAndRG.rg_dv_averaging_to_minimax_axis` and
`KRWComposition.min_entropy_heavy_branch_drift`, and joining it to (5) is a later step.
-/

namespace CrossScaleUnification

open ProbabilityCore.DonskerVaradhan
open ProbabilityCore.RelativeEntropyDPI

noncomputable section

/-! ## 1. The conditioning chain rule -/

/-- A distribution on `S` vanishing off `E ⊆ S` has total mass `1` on `E`. -/
theorem supported_sum_eq_one {U : Type*} {S E : Finset U} {q : U → ℝ}
    (hq : IsSimplexDist S q) (hES : E ⊆ S) (hsupp : ∀ u ∈ S, u ∉ E → q u = 0) :
    ∑ u ∈ E, q u = 1 := by
  rw [← hq.2]
  exact Finset.sum_subset hES hsupp

/-- Weights positive on the support `E` of a distribution have positive mass on `E`. -/
theorem supported_mass_pos {U : Type*} {S E : Finset U} {π q : U → ℝ}
    (hπE : ∀ u ∈ E, 0 < π u) (hq : IsSimplexDist S q) (hES : E ⊆ S)
    (hsupp : ∀ u ∈ S, u ∉ E → q u = 0) :
    0 < ∑ u ∈ E, π u := by
  have hE : E.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := supported_sum_eq_one hq hES hsupp
    rw [hemp, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact Finset.sum_pos hπE hE

/-- **Conditioning chain rule.** For `q` on `S` supported inside `E ⊆ S` and `π` positive on `E`
with mass `P = ∑_{E} π`: `KL_S(q ‖ π) = KL_E(q ‖ π / P) + log (1 / P)`. -/
theorem kl_supported_chain_rule {U : Type*} (S E : Finset U) (π q : U → ℝ)
    (hπE : ∀ u ∈ E, 0 < π u) (hq : IsSimplexDist S q) (hES : E ⊆ S)
    (hsupp : ∀ u ∈ S, u ∉ E → q u = 0) :
    ProbabilityCore.klDiv S q π =
      ProbabilityCore.klDiv E q (fun u => π u / ∑ v ∈ E, π v) +
        Real.log (1 / ∑ v ∈ E, π v) := by
  have hP := supported_mass_pos hπE hq hES hsupp
  have hSE : ProbabilityCore.klDiv S q π = ProbabilityCore.klDiv E q π := by
    unfold ProbabilityCore.klDiv
    exact (Finset.sum_subset hES fun u hu hnot => by rw [hsupp u hu hnot, zero_mul]).symm
  rw [hSE, divergence_div_const E q π (fun u hu => (hπE u hu).ne') hP.ne'
    (supported_sum_eq_one hq hES hsupp), one_div, Real.log_inv]
  ring

/-- **Support bound.** Every distribution supported inside `E` lies at divergence at least
`log (1 / P)` from a prior positive on `E`. -/
theorem log_inv_mass_le_kl {U : Type*} (S E : Finset U) (π q : U → ℝ)
    (hπE : ∀ u ∈ E, 0 < π u) (hq : IsSimplexDist S q) (hES : E ⊆ S)
    (hsupp : ∀ u ∈ S, u ∉ E → q u = 0) :
    Real.log (1 / ∑ v ∈ E, π v) ≤ ProbabilityCore.klDiv S q π := by
  have hP := supported_mass_pos hπE hq hES hsupp
  have hNonneg : 0 ≤ ProbabilityCore.klDiv E q (fun u => π u / ∑ v ∈ E, π v) :=
    ProbabilityCore.klDiv_nonneg E q (fun u => π u / ∑ v ∈ E, π v)
      (fun u hu => hq.1 u (hES hu)) (supported_sum_eq_one hq hES hsupp)
      (fun u hu => div_nonneg (hπE u hu).le hP.le)
      (by rw [← Finset.sum_div]; exact div_self hP.ne')
      (fun u hu h0 => absurd h0 (div_pos (hπE u hu) hP).ne')
  rw [kl_supported_chain_rule S E π q hπE hq hES hsupp]
  linarith

/-- **Density form of the support bound:** `e^{-KL_S(q ‖ π)} ≤ ∑_{E} π`. -/
theorem exp_neg_kl_le_mass {U : Type*} (S E : Finset U) (π q : U → ℝ)
    (hπE : ∀ u ∈ E, 0 < π u) (hq : IsSimplexDist S q) (hES : E ⊆ S)
    (hsupp : ∀ u ∈ S, u ∉ E → q u = 0) :
    Real.exp (-ProbabilityCore.klDiv S q π) ≤ ∑ v ∈ E, π v := by
  have hP := supported_mass_pos hπE hq hES hsupp
  have hLow := log_inv_mass_le_kl S E π q hπE hq hES hsupp
  rw [one_div, Real.log_inv] at hLow
  calc Real.exp (-ProbabilityCore.klDiv S q π)
      ≤ Real.exp (Real.log (∑ v ∈ E, π v)) := Real.exp_le_exp.mpr (by linarith)
    _ = ∑ v ∈ E, π v := Real.exp_log hP

/-- **`KRW1`'s `SC5` density lemma is the uniform-prior case.** The hypotheses and conclusion of
`KRWComposition.kl_support_density_lower_bound`, derived from `exp_neg_kl_le_mass`. -/
theorem kl_support_density_uniform_case {U : Type*} (Z E : Finset U) (q : U → ℝ) {B : ℝ}
    (hEZ : E ⊆ Z) (hZ : Z.Nonempty) (hq : IsSimplexDist Z q)
    (hsupp : ∀ u ∈ Z, u ∉ E → q u = 0)
    (hkl : ProbabilityCore.klDiv Z q (fun _ => (1 : ℝ) / (Z.card : ℝ)) ≤ B) :
    Real.exp (-B) ≤ (E.card : ℝ) / (Z.card : ℝ) := by
  have hZpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast hZ.card_pos
  have hMass : Real.exp (-ProbabilityCore.klDiv Z q (fun _ => (1 : ℝ) / (Z.card : ℝ))) ≤
      ∑ _v ∈ E, (1 : ℝ) / (Z.card : ℝ) :=
    exp_neg_kl_le_mass Z E (fun _ => (1 : ℝ) / (Z.card : ℝ)) q
      (fun _ _ => div_pos one_pos hZpos) hq hEZ hsupp
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hMass
  calc Real.exp (-B)
      ≤ Real.exp (-ProbabilityCore.klDiv Z q (fun _ => (1 : ℝ) / (Z.card : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ (E.card : ℝ) / (Z.card : ℝ) := hMass

/-- **Vanishing-mass wall.** A distribution supported on a set of mass below `e^{-M}` lies at
divergence greater than `M` from the prior. -/
theorem kl_exceeds_of_small_mass {U : Type*} (S E : Finset U) (π q : U → ℝ)
    (hπE : ∀ u ∈ E, 0 < π u) (hq : IsSimplexDist S q) (hES : E ⊆ S)
    (hsupp : ∀ u ∈ S, u ∉ E → q u = 0) {M : ℝ}
    (hsmall : ∑ v ∈ E, π v < Real.exp (-M)) :
    M < ProbabilityCore.klDiv S q π := by
  have hP := supported_mass_pos hπE hq hES hsupp
  have hLow := log_inv_mass_le_kl S E π q hπE hq hES hsupp
  rw [one_div, Real.log_inv] at hLow
  have hlog : Real.log (∑ v ∈ E, π v) < -M := by
    have h := Real.log_lt_log hP hsmall
    rwa [Real.log_exp] at h
  linarith

/-! ## 2. The conditioned law attains the bound -/

/-- The prior conditioned on `E`: `π u / P` on `E` and `0` off `E`. -/
def condLaw {U : Type*} [DecidableEq U] (E : Finset U) (π : U → ℝ) (u : U) : ℝ :=
  if u ∈ E then π u / ∑ v ∈ E, π v else 0

/-- The conditioned law vanishes off `E`. -/
theorem condLaw_supported {U : Type*} [DecidableEq U] (E : Finset U) (π : U → ℝ)
    {u : U} (hu : u ∉ E) : condLaw E π u = 0 := by
  unfold condLaw
  exact if_neg hu

/-- The conditioned law of weights positive on a nonempty `E ⊆ S` is a distribution on `S`. -/
theorem condLaw_isSimplexDist {U : Type*} [DecidableEq U] {S E : Finset U} {π : U → ℝ}
    (hπE : ∀ u ∈ E, 0 < π u) (hES : E ⊆ S) (hE : E.Nonempty) :
    IsSimplexDist S (condLaw E π) := by
  have hP : 0 < ∑ v ∈ E, π v := Finset.sum_pos hπE hE
  refine ⟨fun u _ => ?_, ?_⟩
  · unfold condLaw
    by_cases hu : u ∈ E
    · rw [if_pos hu]
      exact div_nonneg (hπE u hu).le hP.le
    · simp only [if_neg hu, le_refl]
  · have h1 : ∑ u ∈ S, condLaw E π u = ∑ u ∈ E, condLaw E π u :=
      (Finset.sum_subset hES (fun _ _ hu => condLaw_supported E π hu)).symm
    have h2 : ∑ u ∈ E, condLaw E π u = ∑ u ∈ E, π u / ∑ v ∈ E, π v :=
      Finset.sum_congr rfl fun u hu => by
        unfold condLaw
        exact if_pos hu
    rw [h1, h2, ← Finset.sum_div, div_self hP.ne']

/-- **Conditioning attains the support bound:** `KL_S(π|_E ‖ π) = log (1 / ∑_{E} π)`. -/
theorem kl_condLaw_eq_log_inv_mass {U : Type*} [DecidableEq U] (S E : Finset U) (π : U → ℝ)
    (hπE : ∀ u ∈ E, 0 < π u) (hES : E ⊆ S) (hE : E.Nonempty) :
    ProbabilityCore.klDiv S (condLaw E π) π = Real.log (1 / ∑ v ∈ E, π v) := by
  rw [kl_supported_chain_rule S E π (condLaw E π) hπE (condLaw_isSimplexDist hπE hES hE) hES
    (fun _ _ hu => condLaw_supported E π hu)]
  have hZero : ProbabilityCore.klDiv E (condLaw E π) (fun u => π u / ∑ v ∈ E, π v) = 0 := by
    unfold ProbabilityCore.klDiv
    refine Finset.sum_eq_zero fun u hu => ?_
    have hc : condLaw E π u = π u / ∑ v ∈ E, π v := by
      unfold condLaw
      exact if_pos hu
    rw [hc, sub_self, mul_zero]
  rw [hZero, zero_add]

/-- The conditioned law on a singleton `{h}` with `0 < π h` is the Dirac law at `h`. -/
theorem condLaw_singleton {U : Type*} [DecidableEq U] (π : U → ℝ) {h : U} (hpos : 0 < π h)
    (u : U) : condLaw {h} π u = if u = h then 1 else 0 := by
  unfold condLaw
  rw [Finset.sum_singleton]
  by_cases hu : u = h
  · rw [if_pos (Finset.mem_singleton.mpr hu), if_pos hu, hu, div_self hpos.ne']
  · rw [if_neg (fun hm => hu (Finset.mem_singleton.mp hm)), if_neg hu]

/-- **The Dirac identity is the singleton case:** `KL_S(δ_h ‖ π) = log (1 / π h)` for `h ∈ S`
and `0 < π h`. -/
theorem kl_dirac_eq_log_inv_mass {U : Type*} [DecidableEq U] (S : Finset U) (π : U → ℝ)
    {h : U} (hh : h ∈ S) (hpos : 0 < π h) :
    ProbabilityCore.klDiv S (fun u => if u = h then (1 : ℝ) else 0) π = Real.log (1 / π h) := by
  have hπE : ∀ u ∈ ({h} : Finset U), 0 < π u := fun u hu => by
    rw [Finset.mem_singleton.mp hu]
    exact hpos
  have hcond := kl_condLaw_eq_log_inv_mass S {h} π hπE (Finset.singleton_subset_iff.mpr hh)
    (Finset.singleton_nonempty h)
  rw [Finset.sum_singleton] at hcond
  rw [← hcond]
  exact ProbabilityCore.klDiv_congr S (fun u _ => (condLaw_singleton π hpos u).symm)
    (fun _ _ => rfl)

/-! ## 3. Conditioning on the Donsker–Varadhan axis -/

/-- **Exact conditioning gap on the `θ`-axis.** For a full-support prior, `θ > 0` and nonempty
`E ⊆ S`: the risk-sensitive value exceeds the conditioned expectation minus
`(1 / θ) log (1 / ∑_{E} π)` by exactly `(1 / θ) KL(π|_E ‖ π_θ)`. -/
theorem dv_conditioning_gap_eq {U : Type*} [DecidableEq U] (S E : Finset U) (π ℓ : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hES : E ⊆ S) (hE : E.Nonempty) {θ : ℝ} (hθ : 0 < θ) :
    riskSensitiveValue S π ℓ θ -
        ((∑ u ∈ S, condLaw E π u * ℓ u) - (1 / θ) * Real.log (1 / ∑ v ∈ E, π v)) =
      (1 / θ) * ProbabilityCore.klDiv S (condLaw E π) (tiltedLaw S π ℓ θ) := by
  have hπE : ∀ u ∈ E, 0 < π u := fun u hu => hπ.1 u (hES hu)
  have hGap := dv_gap_eq_kl S π ℓ (condLaw E π) hπ (condLaw_isSimplexDist hπE hES hE) hθ
  unfold dvObjective at hGap
  rw [kl_condLaw_eq_log_inv_mass S E π hπE hES hE] at hGap
  exact hGap

/-- **Conditioning bound on the `θ`-axis:**
`E_{π|_E}[ℓ] - (1 / θ) log (1 / ∑_{E} π) ≤ (1 / θ) log E_π[e^{θ ℓ}]`. -/
theorem dv_conditioning_le {U : Type*} [DecidableEq U] (S E : Finset U) (π ℓ : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hES : E ⊆ S) (hE : E.Nonempty) {θ : ℝ} (hθ : 0 < θ) :
    (∑ u ∈ S, condLaw E π u * ℓ u) - (1 / θ) * Real.log (1 / ∑ v ∈ E, π v) ≤
      riskSensitiveValue S π ℓ θ := by
  have hπE : ∀ u ∈ E, 0 < π u := fun u hu => hπ.1 u (hES hu)
  have hle := dvObjective_le_riskSensitiveValue S π ℓ (condLaw E π) hπ
    (condLaw_isSimplexDist hπE hES hE) hθ
  unfold dvObjective at hle
  rwa [kl_condLaw_eq_log_inv_mass S E π hπE hES hE] at hle

end

end CrossScaleUnification
