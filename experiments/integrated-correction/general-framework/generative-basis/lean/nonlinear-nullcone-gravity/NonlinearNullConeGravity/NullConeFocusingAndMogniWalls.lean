import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import GravityAttractionBridge.RaychaudhuriToEinstein
import CFP9AnalyticFrontiers.UnifiedMotherLaw
import Mathlib.Tactic

/-!
# Finite-`G_N` Null-Cone Focusing UV Damping & Mogni's Three Walls (`CFP12`)

Part 3 of `NonlinearNullConeGravity` (`CFP12`, Mathlib analytic lane).
Formalizes the nonperturbative null-cone focusing UV suppression mechanism proposed in
Chandrasekaran (`arXiv:2611.34924`) alongside explicit Lean 4 countermodels for all three
unproved mathematical gaps identified by Christopher J. Mogni:

1. **Finite-`G_N` Null-Cone Gaussian Focusing UV Damping
   (`finite_GN_null_focusing_damps_uv`, `perturbative_GN_zero_limit_no_damping`):**
   At finite `G_N > 0, hbar > 0`, Gaussian wavepacket overlaps
   `exp(-c * G_N * hbar * k²)` vanish as `k → +∞`, whereas expanding first at `G_N = 0` leaves
   the overlap identically `1` (perturbative UV failure).
2. **Mogni Wall 1 — Clock-Cap Spectral Divergence & Refinement Fiber Split
   (`mogni_wall1_clock_cap_spectral_divergence`, `mogni_wall1_refinement_fiber_split`):**
   Under radial refinement `N → ∞`, an unsubtracted linearized clock lower spectral edge
   `c₀ * N` (`c₀ > 0`) exceeds every finite cap `C : ℝ`, emptying the accepted sub-cap sector;
   moreover coarse resolution observables cannot separate sub-cap emptiness (`FiberSplit`).
3. **Mogni Wall 2 — Shear Commutator Focusing Breakdown & `ParamIndep`
   (`mogni_wall2_shear_commutator_breaks_focusing`,
   `mogni_wall2_classical_data_not_entails_zero_commutator`):**
   Adding an anomalous quantum shear commutator term `κ_comm` to `σ² + R_kk` flips
   `effectiveNullFocusing` strictly negative whenever `κ_comm > σ² + R_kk`, and classical
   background data (`σ², R_kk`) is `ParamIndep` of `κ_comm` (`cannot_entail` `κ_comm = 0`).
4. **Mogni Wall 3 — Identity-Gluing Dimension Circularity & Prefix Wall
   (`mogni_wall3_identity_gluing_circularity`, `mogni_wall3_unbounded_ladder_diverges`,
   `mogni_wall3_finite_rank_prefix_wall`):**
   The squared norm of identity gluing on a `d`-dimensional causal-diamond space equals `d`,
   so `normSq ≤ B ↔ d ≤ B` (bounded gluing presupposes finite dimension), unbounded dimension
   ladders diverge past every `B`, and finite-rank prefixes never certify finite dimension
   (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`).
-/

namespace NonlinearNullConeGravity

open scoped Topology
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open ScaleRenormalization.RenormalizationCore
open Filter

noncomputable section

/-! ## Section 1: Finite-`G_N` Null-Cone Gaussian Focusing UV Damping vs. `G_N = 0` -/

/-- Nonperturbative Gaussian wavepacket overlap on a null cone under gravitational focusing:
`exp(-c * G_N * hbar * k²)`. -/
def nullConeGaussianOverlap (c G_N hbar k : ℝ) : ℝ :=
  Real.exp (-c * G_N * hbar * k ^ 2)

/-- **Finite-`G_N` UV Damping (`finite_GN_null_focusing_damps_uv`):**
Whenever `c > 0`, `G_N > 0`, and `hbar > 0`, `nullConeGaussianOverlap c G_N hbar k → 0` as
wavenumber `k → +∞` (nonperturbative focusing suppresses arbitrarily short wavelengths). -/
theorem finite_GN_null_focusing_damps_uv {c G_N hbar : ℝ}
    (hc : 0 < c) (hGN : 0 < G_N) (hhbar : 0 < hbar) :
    Tendsto (fun k : ℝ => nullConeGaussianOverlap c G_N hbar k) atTop (𝓝 0) := by
  unfold nullConeGaussianOverlap
  have hExp : Tendsto (fun k : ℝ => -c * G_N * hbar * k ^ 2) atTop atBot := by
    have hCoef : 0 < c * G_N * hbar := mul_pos (mul_pos hc hGN) hhbar
    have hSq : Tendsto (fun k : ℝ => k ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hPos : Tendsto (fun k : ℝ => (c * G_N * hbar) * k ^ 2) atTop atTop :=
      hSq.const_mul_atTop hCoef
    have hNeg := tendsto_neg_atTop_atBot.comp hPos
    refine hNeg.congr (fun k => ?_)
    dsimp
    ring
  exact Real.tendsto_exp_atBot.comp hExp

/-- **Perturbative `G_N = 0` Breakdown (`perturbative_GN_zero_limit_no_damping`):**
Expanding at `G_N = 0` eliminates focusing damping identically (`overlap = 1` for all `k`),
showing why perturbative expansions miss finite-`G_N` UV suppression. -/
theorem perturbative_GN_zero_limit_no_damping (c hbar k : ℝ) :
    nullConeGaussianOverlap c 0 hbar k = 1 ∧
    Tendsto (fun x : ℝ => nullConeGaussianOverlap c 0 hbar x) atTop (𝓝 1) := by
  have hOne : ∀ x : ℝ, nullConeGaussianOverlap c 0 hbar x = 1 := by
    intro x
    unfold nullConeGaussianOverlap
    simp
  exact ⟨hOne k, tendsto_const_nhds.congr (fun x => (hOne x).symm)⟩

/-! ## Section 2: Mogni Wall 1 — Clock-Cap Spectral Divergence & Fiber Split -/

/-- Lower spectral edge of an unsubtracted linearized gravitational clock at radial refinement
depth `N : ℕ`: `E_min(N) = c₀ * N`. -/
def clockLowerEdge (c₀ : ℝ) (N : ℕ) : ℝ :=
  c₀ * (N : ℝ)

/-- Whether a refinement regime `(c₀, N)` admits continuum states below cap `C`. -/
def AdmitsStatesBelowCap (C : ℝ) (p : ℝ × ℕ) : Prop :=
  0 < p.1 ∧ clockLowerEdge p.1 p.2 ≤ C

/-- **Mogni Wall 1 — Clock-Cap Spectral Divergence (`mogni_wall1_clock_cap_spectral_divergence`):**
For any positive calibration `c₀ > 0` and any finite clock cap `C : ℝ`, there exists a refinement
threshold `N₀` beyond which `clockLowerEdge c₀ N > C` for all `N ≥ N₀` (the accepted continuum
subspace below cap `C` empties out under radial refinement). -/
theorem mogni_wall1_clock_cap_spectral_divergence {c₀ : ℝ} (hc₀ : 0 < c₀) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C < clockLowerEdge c₀ N ∧ ¬ AdmitsStatesBelowCap C (c₀, N) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / c₀)
  refine ⟨N₀, fun N hN => ?_⟩
  have hCast : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hLt : C / c₀ < (N : ℝ) := lt_of_lt_of_le hN₀ hCast
  have hEdge : C < clockLowerEdge c₀ N := by
    unfold clockLowerEdge
    exact (div_lt_iff₀' hc₀).mp hLt
  exact ⟨hEdge, fun hAdm => not_le_of_gt hEdge hAdm.2⟩

/-- Coarse macroscopic readout retaining only `c₀` while erasing radial refinement `N`. -/
def coarseClockProj (p : ℝ × ℕ) : ℝ :=
  p.1

/-- **Mogni Wall 1 — Coarse Clock Fiber Split (`mogni_wall1_refinement_fiber_split`):**
Two clock configurations with identical macroscopic coefficient `c₀ > 0` at `N = 0` vs. `N` past
the divergence threshold share `coarseClockProj` yet split `AdmitsStatesBelowCap C`, refuting
every `coarseClockProj`-closed certificate via `Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem mogni_wall1_refinement_fiber_split {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (cert : (ℝ × ℕ) → Prop)
    (hClosed : Closed (FiberRel coarseClockProj) cert) :
    let pGood : ℝ × ℕ := (c₀, 0)
    ∃ pBad : ℝ × ℕ,
      FiberRel coarseClockProj pGood pBad ∧
      AdmitsStatesBelowCap C pGood ∧
      ¬ AdmitsStatesBelowCap C pBad ∧
      ((∀ p, cert p → AdmitsStatesBelowCap C p) → ¬ cert pGood) ∧
      ¬ ((∀ p, AdmitsStatesBelowCap C p → cert p) ∧
         (∀ p, cert p → AdmitsStatesBelowCap C p)) := by
  obtain ⟨N₀, hDiv⟩ := mogni_wall1_clock_cap_spectral_divergence hc₀ C
  let pGood : ℝ × ℕ := (c₀, 0)
  let pBad : ℝ × ℕ := (c₀, N₀)
  have hAgree : FiberRel coarseClockProj pGood pBad := rfl
  have hYes : AdmitsStatesBelowCap C pGood := by
    refine ⟨hc₀, ?_⟩
    unfold clockLowerEdge
    simpa using hC
  have hNo : ¬ AdmitsStatesBelowCap C pBad := (hDiv N₀ (le_refl N₀)).2
  have hRef := agree_refutes_closed_cert hAgree hYes hNo cert hClosed
  exact ⟨pBad, hAgree, hYes, hNo, hRef.1, hRef.2.2⟩

/-! ## Section 3: Mogni Wall 2 — Shear Commutator Focusing Breakdown & `ParamIndep` -/

/-- Effective quantum null focusing scalar `σ² + R_kk - κ_comm` including an unrenormalized
short-distance shear commutator contribution `κ_comm`. -/
def effectiveNullFocusing (σSq Rkk κ_comm : ℝ) : ℝ :=
  σSq + Rkk - κ_comm

/-- **Mogni Wall 2 — Shear Commutator Focusing Breakdown
(`mogni_wall2_shear_commutator_breaks_focusing`):**
At `κ_comm = 0` with `0 ≤ σSq, 0 ≤ Rkk`, focusing holds (`0 ≤ effectiveNullFocusing`); whenever
`κ_comm > σSq + Rkk`, the effective focusing scalar flips strictly negative (`< 0`), breaking
Raychaudhuri concavity even when classical `σ²` and `R_kk` are nonnegative. -/
theorem mogni_wall2_shear_commutator_breaks_focusing {σSq Rkk κ_comm : ℝ}
    (hσ : 0 ≤ σSq) (hR : 0 ≤ Rkk) (hBad : σSq + Rkk < κ_comm) :
    0 ≤ effectiveNullFocusing σSq Rkk 0 ∧
    effectiveNullFocusing σSq Rkk κ_comm < 0 := by
  unfold effectiveNullFocusing
  exact ⟨by linarith, by linarith⟩

/-- Classical background focusing law `(σSq, Rkk)` independent of the UV shear commutator `κ_comm`. -/
def ClassicalBackgroundLaw (bg : ℝ × ℝ) (_κ_comm : ℝ) : Prop :=
  0 ≤ bg.1 ∧ 0 ≤ bg.2

/-- **Mogni Wall 2 — Classical Data Never Entails Zero Shear Commutator
(`mogni_wall2_classical_data_not_entails_zero_commutator`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, nonnegative classical shear and Ricci
curvatures never entail `κ_comm = 0` or `0 ≤ effectiveNullFocusing bg.1 bg.2 κ_comm`. -/
theorem mogni_wall2_classical_data_not_entails_zero_commutator (σSq Rkk : ℝ)
    (hσ : 0 ≤ σSq) (hR : 0 ≤ Rkk) :
    ParamIndep ClassicalBackgroundLaw ∧
    (¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm → κ_comm = 0) ∧
    (¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm → 0 ≤ effectiveNullFocusing bg.1 bg.2 κ_comm) := by
  have hInd : ParamIndep ClassicalBackgroundLaw := fun _ _ _ h => h
  have hWit : ClassicalBackgroundLaw (σSq, Rkk) 0 := ⟨hσ, hR⟩
  have hNoZero : ¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm → κ_comm = 0 :=
    hInd.cannot_entail (Target := fun k : ℝ => k = 0)
      (d := (σSq, Rkk)) (v := 0) (v₀ := 1) hWit one_ne_zero
  have hNoFocus : ¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm →
      0 ≤ effectiveNullFocusing bg.1 bg.2 κ_comm := by
    intro hAll
    have hNeg := hAll (σSq, Rkk) (σSq + Rkk + 1) ⟨hσ, hR⟩
    unfold effectiveNullFocusing at hNeg
    linarith
  exact ⟨hInd, hNoZero, hNoFocus⟩

/-! ## Section 4: Mogni Wall 3 — Identity-Gluing Dimension Circularity & Prefix Wall -/

/-- Squared norm `Tr(I_d) = d` of identity gluing across an overlapping `d`-dimensional
causal-diamond Hilbert space. -/
def identityGluingNormSq (d : ℕ) : ℝ :=
  (d : ℝ)

/-- **Mogni Wall 3 — Identity-Gluing Circularity (`mogni_wall3_identity_gluing_circularity`):**
Bounded identity-gluing norm `identityGluingNormSq d ≤ B` holds if and only if the Hilbert
dimension `d` itself satisfies `(d : ℝ) ≤ B` (finite-norm gluing presupposes finite dimension). -/
theorem mogni_wall3_identity_gluing_circularity (d : ℕ) (B : ℝ) :
    identityGluingNormSq d ≤ B ↔ (d : ℝ) ≤ B :=
  Iff.rfl

/-- **Mogni Wall 3 — Unbounded Dimension Ladder Diverges (`mogni_wall3_unbounded_ladder_diverges`):**
Along any unbounded Hilbert-space sequence `dims : ℕ → ℕ` (e.g. `dims n = n`), the identity-gluing
squared norm exceeds every finite bound `B : ℝ`. -/
theorem mogni_wall3_unbounded_ladder_diverges (dims : ℕ → ℕ)
    (hUnb : ∀ N : ℕ, ∃ n : ℕ, N ≤ dims n) (B : ℝ) :
    ∃ n : ℕ, B < identityGluingNormSq (dims n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨n, hn⟩ := hUnb N
  refine ⟨n, ?_⟩
  unfold identityGluingNormSq
  have hCast : (N : ℝ) ≤ (dims n : ℝ) := Nat.cast_le.mpr hn
  exact lt_of_lt_of_le hN hCast

/-- Prefix projection of a rank-truncated Hilbert-dimension sequence up to step `K`. -/
def rankPrefixAgree (K : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, k ≤ K → f k = g k

/-- Whether a rank sequence remains uniformly bounded by `Dmax`. -/
def UniformlyFiniteDim (Dmax : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, f k ≤ Dmax

/-- **Mogni Wall 3 — Finite-Rank Prefix Cannot Certify Finite Dimension (`mogni_wall3_finite_rank_prefix_wall`):**
For any finite truncation depth `K`, `min k K` and `fun k => k` agree identically on `[0, K]`
while splitting `UniformlyFiniteDim K`, refuting every `rankPrefixAgree K`-closed certificate via
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem mogni_wall3_finite_rank_prefix_wall (K : ℕ)
    (cert : (ℕ → ℕ) → Prop)
    (hClosed : Closed (rankPrefixAgree K) cert) :
    let fBounded : ℕ → ℕ := fun k => min k K
    let fUnbounded : ℕ → ℕ := fun k => k
    rankPrefixAgree K fBounded fUnbounded ∧
    UniformlyFiniteDim K fBounded ∧
    ¬ UniformlyFiniteDim K fUnbounded ∧
    ((∀ f, cert f → UniformlyFiniteDim K f) → ¬ cert fBounded) ∧
    ¬ ((∀ f, UniformlyFiniteDim K f → cert f) ∧
       (∀ f, cert f → UniformlyFiniteDim K f)) := by
  let fBounded : ℕ → ℕ := fun k => min k K
  let fUnbounded : ℕ → ℕ := fun k => k
  have hAgree : rankPrefixAgree K fBounded fUnbounded := by
    intro k hk
    exact Nat.min_eq_left hk
  have hYes : UniformlyFiniteDim K fBounded := fun k => Nat.min_le_right k K
  have hNo : ¬ UniformlyFiniteDim K fUnbounded := by
    intro hAll
    have hK := hAll (K + 1)
    change K + 1 ≤ K at hK
    omega
  have hRef := agree_refutes_exact_classifier hAgree hYes hNo cert hClosed
  exact ⟨hAgree, hYes, hNo, hRef.1, hRef.2.2⟩

end

end NonlinearNullConeGravity