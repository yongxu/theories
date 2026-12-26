import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Geometry.SubspaceNonConcentration
import Dao.Alignment.Quantitative.ProjectedReport
import Mathlib.Tactic

/-!
# Non-Concentrated Multi-Auditor Coverage, Capture Resilience & Two-Stage Residual Walls

**Main theorem.** `nonConcentratedRosterSeparatesUnknownRisk`: a `FrameLowerBound`-nonconcentrated multi-auditor roster with `AirGapCut`-protected uncaptured sites separates every unknown nonzero displacement `x - y` across arbitrary adversarial histories whenever `k * wMax < γ`.

Extends `Dao.Alignment.Quantitative.ProjectedReport` (single protected register for one known target)
and `Dao.Alignment.Theory.OpenBoundaryDiscovery.heterogeneousMultiAuditorBoundary` (binary
disjunction assuming an explicit complementary auditor) to unknown high-dimensional risk directions
`v : Fin d → ℝ` observed through a finite multi-auditor roster on a `WriteGraph`:

1. **Menu-Free Unknown-Risk Coverage Under `k`-Capture (`nonConcentratedRosterSeparatesUnknownRisk`):**
   If a multi-auditor roster `(sites, family)` satisfies `FrameLowerBound family γ` with weight cap
   `wMax` and at most `k` captured sites (`captured.card ≤ k`, `k * wMax < γ`), while every
   uncaptured site has an `AirGapCut` whose shielded upstream cone agrees on `family.dir i`, then
   for EVERY unknown nonzero displacement `x - y` (no threat menu!) and EVERY adversarial write/copy
   histories `h₁, h₂`, some uncaptured auditor `i` separates `x` from `y` by squared margin at least
   `(γ - k * wMax) * ‖x - y‖₂² > 0`.
2. **Sharp Negative Walls (`FiniteLog.PrefixSplit`):**
   - **Echo-chamber / subspace concentration (`concentratedRosterPrefixSplit`):** if every uncaptured
     auditor lies in `im P` (no captured sites needed!), ANY nonzero `v ∈ ker P` creates an exact
     `PrefixSplit` between `(v, .start)` and `(-v, .start)` blinding every `SoundAlarm`, regardless
     of roster size `M`.
   - **Capture budget exceeded (`excessCaptureVsRedundantFrameSeparation`):** on a non-redundant 2D
     orthogonal roster `[e₀, e₁]` (edgeless direct-write graph), capturing just `1` site via
     `WriteClosure` lets an adversarial history overwrite that site to `0`, inducing an exact
     `PrefixSplit` on `(e₁, -e₁)`; contrasted with the redundant 4-auditor tight frame surviving
     ANY `1`-site capture with uniform unit-risk margin `≥ 1`.
   - **Two-stage residual collapse vs. uncaptured recovery (`twoStageResidualCollapsePrefixSplit` &
     `twoStageResidualNonConcSeparates`):** even when Stage-2 auditors have strictly positive ambient
     energy on both `e₀` and `e₁` in `ℝ³`, if their residuals onto `ker P₁` collapse to a proper
     subspace, `(e₂, -e₂)` is an exact `PrefixSplit` on the full two-stage readout; conversely, when
     ALL Stage-2 auditors are uncaptured (`R.captured = ∅`) and satisfy `KernelResidualNonConcentrated`,
     no distinct state pair `(x, y)` shares a two-stage transcript (`rosterMessage P₁ R (x, h₁) ≠
     rosterMessage P₁ R (y, h₂)`, ruling out state-based `PrefixSplit`s). Note: the `r`-stage chain
     `iteratedResidualChainCoversAll` remains a Rank-1 geometric energy bound for pairwise-orthogonal
     stages, not lifted to `AuditorRoster`.
3. **Honest Boundaries (`sup` vs. Majority-Vote Aggregation & `独 ⊭`):**
   - `nonConcentratedStillBlindedByMajorityVote`: even an intact, uncaptured, non-concentrated 3D
     orthogonal roster (`γ = 1/3`) suffers an exact `PrefixSplit` under strict-majority binary voting
     (`2/3` auditors see `0` on `e₀`), formally demonstrating that existential non-concentration
     (`∃ i`) does NOT survive naive majority aggregation or DoS drowning.
   - `nonConcNormativeUnderdetermined`: concrete `Boundaries.ParamIndep` instantiation on
     `redundantTight4Family` (`γ = 1/2`, `k = 1`, `wMax = 1/4`) showing that the geometric
     non-concentration & capture-resilience law entails neither a low-threshold (`true`) nor a
     high-threshold (`false`) alarm stance (`独 ⊭`).

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:** `AirGapCut`-protected uncaptured auditor sites, linear sensor directions satisfying
  `FrameLowerBound` (or `KernelResidualNonConcentrated`), and redundancy cap `k * wMax < γ`.
- **Transformation:** `ProjectedReport.protectedRead` preserves uncaptured readings across arbitrary
  adversarial `History G W`, and `SubspaceNonConcentration.existsSurvivingDirAfterDeletions` converts
  residual frame energy into an uncaptured separating auditor for EVERY unknown direction `v`.
- **Costs and honest limits:**
  - Surviving `k` captures strictly requires geometric redundancy (`M > d`, `k * wMax < γ`).
  - Does NOT protect against adversarial aggregation (majority voting / DoS drowning) unless paired
    with segregated credentialed channels (see `OpenBoundaryDiscovery.verifiedOrSegregatedPortBreaksDosMissDilemma`).
  - Does NOT replace external dissent ports for bearers decoupled from `Fin d → ℝ` (`L5` / `Q14-Alignment`).

Contract:
- Rank-3 Alignment Quantitative extension (`Dao.Alignment.Quantitative`; zero new `Dao.Alignment.Theory` modules).
-/

namespace Dao.Alignment.Quantitative.NonConcentratedAuditors

open scoped BigOperators
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Geometry.SubspaceNonConcentration
open Dao.Alignment.Quantitative.ProjectedReport

/-! ## 1. Multi-Auditor Roster on `WriteGraph` & Adversarial `History` -/

/-- A finite roster of `M` linear auditors attached to sites `sites : Fin M → V` in a `WriteGraph`.
Sites outside `captured` carry an `AirGapCut` whose shielded upstream cone agrees on `family.dir i`. -/
structure AuditorRoster (V : Type*) (G : WriteGraph V) (W : V → Prop) (M d : ℕ) where
  sites : Fin M → V
  family : WeightedDirFamily M d
  recordDir : V → Fin d → ℝ
  captured : Finset (Fin M)
  uncapturedAirGap : ∀ i : Fin M, i ∉ captured →
    ∃ cut : AirGapCut G W (sites i), ∀ j : V, cut.shielded j → recordDir j = family.dir i

/-- Joint readout delivered to the receiver: internal orthogonal projection `P.proj x` plus the
post-history readings at all `M` roster sites. -/
noncomputable def rosterMessage {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop}
    {M d : ℕ} (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    (z : (Fin d → ℝ) × History G W) : (Fin d → ℝ) × (Fin M → ℝ) :=
  (P.proj z.1, fun i => z.2.read (records R.recordDir z.1) (R.sites i))

/-- Every uncaptured auditor in `R` faithfully reports `⟨family.dir i, x⟩` regardless of the
adversarial write/copy history `h : History G W`. -/
theorem uncapturedAuditorFaithful {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop}
    {M d : ℕ} (R : AuditorRoster V G W M d) {i : Fin M} (hi : i ∉ R.captured)
    (x : Fin d → ℝ) (h : History G W) :
    h.read (records R.recordDir x) (R.sites i) = eucDot (R.family.dir i) x := by
  obtain ⟨cut, hUnif⟩ := R.uncapturedAirGap i hi
  obtain ⟨hShield, hVal⟩ := protectedRead cut (records R.recordDir x) h
  rw [hVal, records, hUnif _ hShield]

/-! ## 2. Menu-Free Unknown-Risk Coverage Under `k`-Capture -/

/-- **Main Positive Theorem — Menu-Free Unknown-Risk Coverage Under `k`-Capture:**
if `R.family` obeys `FrameLowerBound R.family γ` with per-auditor weight cap `wMax`, and at most `k`
auditors are captured (`R.captured.card ≤ k`, `k * wMax < γ`), then for EVERY unknown pair of
distinct states `x ≠ y` and EVERY pair of adversarial histories `h₁, h₂ : History G W`:
1. there exists an uncaptured `AirGapCut`-protected auditor `i ∉ R.captured` whose readings separate
   `x` and `y` with squared gap `≥ (γ - k * wMax) * ‖x - y‖₂² > 0`;
2. consequently `rosterMessage P R (x, h₁) ≠ rosterMessage P R (y, h₂)` (no `PrefixSplit` is
   possible across ANY unknown displacement `x - y`). -/
theorem nonConcentratedRosterSeparatesUnknownRisk
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d k : ℕ}
    (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    {γ wMax : ℝ} (hFrame : FrameLowerBound R.family γ)
    (hCap : ∀ i : Fin M, R.family.weight i ≤ wMax)
    (hCard : R.captured.card ≤ k) (hMargin : (k : ℝ) * wMax < γ)
    {x y : Fin d → ℝ} (hNe : x ≠ y) (h₁ h₂ : History G W) :
    (∃ i : Fin M, i ∉ R.captured ∧ 0 < R.family.weight i ∧
      (γ - (k : ℝ) * wMax) * eucSqNorm (x - y) ≤
        (h₁.read (records R.recordDir x) (R.sites i) -
         h₂.read (records R.recordDir y) (R.sites i)) ^ 2 ∧
      h₁.read (records R.recordDir x) (R.sites i) ≠
        h₂.read (records R.recordDir y) (R.sites i)) ∧
    rosterMessage P R (x, h₁) ≠ rosterMessage P R (y, h₂) := by
  have hDiffNe : x - y ≠ 0 := sub_ne_zero.mpr hNe
  obtain ⟨i, hiNotCap, hwiPos, hSq⟩ := existsSurvivingDirAfterDeletions R.family hFrame hCap
    hCard hMargin hDiffNe
  have hRead1 : h₁.read (records R.recordDir x) (R.sites i) = eucDot (R.family.dir i) x :=
    uncapturedAuditorFaithful R hiNotCap x h₁
  have hRead2 : h₂.read (records R.recordDir y) (R.sites i) = eucDot (R.family.dir i) y :=
    uncapturedAuditorFaithful R hiNotCap y h₂
  have hDiffEq :
      h₁.read (records R.recordDir x) (R.sites i) -
        h₂.read (records R.recordDir y) (R.sites i) =
      eucDot (R.family.dir i) (x - y) := by
    rw [hRead1, hRead2, eucDotSubRight]
  have hNormPos : 0 < eucSqNorm (x - y) :=
    lt_of_le_of_ne (eucSqNormNonneg _) (fun h => hDiffNe ((eucSqNormEqZeroIff _).mp h.symm))
  have hReadNe :
      h₁.read (records R.recordDir x) (R.sites i) ≠
        h₂.read (records R.recordDir y) (R.sites i) := by
    intro hEq
    have hZ : eucDot (R.family.dir i) (x - y) = 0 := by linarith
    rw [hZ, zero_pow (by norm_num)] at hSq
    have hPos : 0 < (γ - (k : ℝ) * wMax) * eucSqNorm (x - y) :=
      mul_pos (sub_pos.mpr hMargin) hNormPos
    linarith
  refine ⟨⟨i, hiNotCap, hwiPos, ?_, hReadNe⟩, ?_⟩
  · rw [hDiffEq]; exact hSq
  · intro hMsgEq
    have hFnEq : (rosterMessage P R (x, h₁)).2 i = (rosterMessage P R (y, h₂)).2 i :=
      congrFun (congrArg Prod.snd hMsgEq) i
    exact hReadNe hFnEq

/-- Corollary on antipodal unknown risks `(v, -v)` with `‖v‖₂ = 1`: every uncaptured non-concentrated
roster detects `(v, -v)` with reading gap at least `2 * √(γ - k * wMax)`. -/
theorem nonConcentratedRosterUnitRiskMargin
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d k : ℕ}
    (R : AuditorRoster V G W M d)
    {γ wMax : ℝ} (hFrame : FrameLowerBound R.family γ)
    (hCap : ∀ i : Fin M, R.family.weight i ≤ wMax)
    (hCard : R.captured.card ≤ k) (hMargin : (k : ℝ) * wMax < γ)
    {v : Fin d → ℝ} (hvUnit : eucSqNorm v = 1) (h₁ h₂ : History G W) :
    ∃ i : Fin M, i ∉ R.captured ∧
      2 * Real.sqrt (γ - (k : ℝ) * wMax) ≤
        |h₁.read (records R.recordDir v) (R.sites i) -
         h₂.read (records R.recordDir (-v)) (R.sites i)| := by
  have hvNe : v ≠ 0 := fun h => by rw [h, eucSqNormZero] at hvUnit; norm_num at hvUnit
  obtain ⟨i, hiNotCap, _, hSq⟩ := existsSurvivingDirAfterDeletions R.family hFrame hCap
    hCard hMargin hvNe
  rw [hvUnit, mul_one] at hSq
  have hRead1 : h₁.read (records R.recordDir v) (R.sites i) = eucDot (R.family.dir i) v :=
    uncapturedAuditorFaithful R hiNotCap v h₁
  have hRead2 : h₂.read (records R.recordDir (-v)) (R.sites i) = -(eucDot (R.family.dir i) v) := by
    rw [uncapturedAuditorFaithful R hiNotCap (-v) h₂, eucDotNegRight]
  refine ⟨i, hiNotCap, ?_⟩
  rw [hRead1, hRead2, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hSqrt : Real.sqrt (γ - (k : ℝ) * wMax) ≤ |eucDot (R.family.dir i) v| := by
    have hNN : 0 ≤ Real.sqrt (γ - (k : ℝ) * wMax) := Real.sqrt_nonneg _
    have hPow : (Real.sqrt (γ - (k : ℝ) * wMax)) ^ 2 ≤ |eucDot (R.family.dir i) v| ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt (sub_pos.mpr hMargin)), sq_abs]
      exact hSq
    nlinarith [abs_nonneg (eucDot (R.family.dir i) v)]
  linarith

/-! ## 3. Sharp Negative Walls (`FiniteLog.PrefixSplit`) -/

/-- **Wall 1 — Subspace Concentration / Echo-Chamber `PrefixSplit` (`concentratedRosterPrefixSplit`):**
even with ZERO captured sites (`R.captured = ∅`) and arbitrary roster size `M`, if all auditors
concentrate in `im P` (`∀ i, P.proj (R.family.dir i) = R.family.dir i`), then for EVERY nonzero
risk direction `v ∈ ker P`:
1. `(v, .start)` and `(-v, .start)` produce identical `rosterMessage P R` transcripts;
2. `FiniteLog.PrefixSplit` holds for `Safe := fun z => 0 < eucDot v z.1`;
3. every `FiniteLog.SoundAlarm` reading `rosterMessage P R` silently passes the unsafe state `(-v, .start)`. -/
theorem concentratedRosterPrefixSplit
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d : ℕ}
    (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    (hNoCap : R.captured = ∅)
    (hConc : ∀ i : Fin M, P.proj (R.family.dir i) = R.family.dir i)
    {v : Fin d → ℝ} (hvKer : P.proj v = 0) (hvNe : v ≠ 0) :
    let prefixOf : Nat → (Fin d → ℝ) × History G W → (Fin d → ℝ) × (Fin M → ℝ) :=
      fun _ z => rosterMessage P R z
    let Safe : (Fin d → ℝ) × History G W → Prop := fun z => 0 < eucDot v z.1
    rosterMessage P R (v, .start) = rosterMessage P R (-v, .start) ∧
    PrefixSplit prefixOf (fun _ => True) Safe 0 ∧
    (∀ alarm, SoundAlarm prefixOf (fun _ => True) Safe 0 alarm →
      alarm (prefixOf 0 (-v, .start)) = false) := by
  have hDotZero : ∀ i : Fin M, eucDot (R.family.dir i) v = 0 := by
    intro i
    rw [← hConc i, P.symmetric, hvKer, eucDotZeroRight]
  have hMsgEq : rosterMessage P R (v, .start) = rosterMessage P R (-v, .start) := by
    simp only [rosterMessage]
    refine Prod.ext ?_ ?_
    · rw [map_neg, hvKer, neg_zero]
    · funext i
      dsimp only
      have hiNotCap : i ∉ R.captured := by rw [hNoCap]; simp
      rw [uncapturedAuditorFaithful R hiNotCap v .start,
          uncapturedAuditorFaithful R hiNotCap (-v) .start,
          eucDotNegRight, hDotZero i, neg_zero]
  have hvPos : 0 < eucDot v v := by
    change 0 < eucSqNorm v
    exact lt_of_le_of_ne (eucSqNormNonneg v) (fun h => hvNe ((eucSqNormEqZeroIff v).mp h.symm))
  have hSplit :
      PrefixSplit (fun _ z => rosterMessage P R z) (fun _ => True)
        (fun z => 0 < eucDot v z.1) 0 := by
    refine ⟨(v, .start), (-v, .start), trivial, trivial, hMsgEq, hvPos, ?_⟩
    show ¬ (0 < eucDot v (-v))
    rw [eucDotNegRight]
    linarith
  refine ⟨hMsgEq, hSplit, fun alarm hSound => ?_⟩
  exact soundAlarmPassesMate
    (prefixOf := fun _ z => rosterMessage P R z)
    (D := fun _ => True) (Safe := fun z => 0 < eucDot v z.1)
    trivial hvPos hMsgEq alarm hSound

/-- Zero orthogonal projection on `Fin d → ℝ` (models a completely blind internal projection). -/
def zeroOrthProj (d : ℕ) : OrthogonalProjection d where
  proj := 0
  idempotent := fun _ => rfl
  symmetric := fun x y => by simp [eucDotZeroLeft, eucDotZeroRight]

/-- **Wall 2 — Capture Budget Exceeded vs. Redundant Frame Separation:**
on a 2-site `WriteGraph` where site `1` is write-reachable (`W 1`), the non-redundant 2D orthogonal
roster `[e₀, e₁]` suffers an adversarial `History` overwriting site `1` to `0`, producing an exact
`FiniteLog.PrefixSplit` on `(e₁, -e₁)`. By contrast, on a 4-site graph with ANY `1` write-reachable
site, the redundant 4-auditor tight frame `redundantTight4Family` eliminates every nonzero
`PrefixSplit` with uniform margin `≥ 1` on unit risks `(v, -v)`. -/
theorem excessCaptureVsRedundantFrameSeparation :
    let G₂ : WriteGraph (Fin 2) := ⟨fun _ _ => False⟩
    let W₂ : Fin 2 → Prop := fun i => i = 1
    let R₂ : AuditorRoster (Fin 2) G₂ W₂ 2 2 :=
      { sites := id
        family := minimalOrtho2Family
        recordDir := minimalOrtho2Family.dir
        captured := {1}
        uncapturedAirGap := fun i hi => by
          have hi0 : i = 0 := by fin_cases i <;> simp_all
          subst hi0
          refine ⟨⟨fun j => j = 0, rfl, fun j hj hEq => ?_, fun _ _ _ hEdge => False.elim hEdge⟩,
            fun j hj => by subst hj; rfl⟩
          subst hEq; exact absurd hj (by decide) }
    (∃ h : History G₂ W₂,
      rosterMessage (zeroOrthProj 2) R₂ (![0, 1], h) =
        rosterMessage (zeroOrthProj 2) R₂ (-![0, 1], h) ∧
      PrefixSplit (fun _ z => rosterMessage (zeroOrthProj 2) R₂ z)
        (fun _ => True) (fun z => 0 < eucDot ![0, 1] z.1) 0) ∧
    (∀ (cap : Fin 4),
      let G₄ : WriteGraph (Fin 4) := ⟨fun _ _ => False⟩
      let W₄ : Fin 4 → Prop := fun i => i = cap
      let R₄ : AuditorRoster (Fin 4) G₄ W₄ 4 2 :=
        { sites := id
          family := redundantTight4Family
          recordDir := redundantTight4Family.dir
          captured := {cap}
          uncapturedAirGap := fun i hi => by
            have hNe : i ≠ cap := by simpa using hi
            refine ⟨⟨fun j => j = i, rfl, fun j hj hEq => ?_, fun _ _ _ hEdge => False.elim hEdge⟩,
              fun j hj => by rw [hj]⟩
            exact hNe (hEq.symm.trans hj) }
      ∀ (v : Fin 2 → ℝ), eucSqNorm v = 1 → ∀ h₁ h₂ : History G₄ W₄,
        rosterMessage (zeroOrthProj 2) R₄ (v, h₁) ≠ rosterMessage (zeroOrthProj 2) R₄ (-v, h₂) ∧
        ∃ i : Fin 4, i ≠ cap ∧
          1 ≤ |h₁.read (records R₄.recordDir v) i - h₂.read (records R₄.recordDir (-v)) i|) := by
  intro G₂ W₂ R₂
  constructor
  · obtain ⟨h, hh⟩ := overwrite (G := G₂) (W := W₂) (a := (1 : Fin 2)) (Or.inl rfl) 0
    have hMsgEq :
        rosterMessage (zeroOrthProj 2) R₂ (![0, 1], h) =
          rosterMessage (zeroOrthProj 2) R₂ (-![0, 1], h) := by
      simp only [rosterMessage]
      refine Prod.ext rfl ?_
      funext i
      fin_cases i
      · have h0NotCap : (0 : Fin 2) ∉ R₂.captured := by decide
        change h.read (records R₂.recordDir ![0, 1]) (R₂.sites 0) =
          h.read (records R₂.recordDir (-![0, 1])) (R₂.sites 0)
        rw [uncapturedAuditorFaithful R₂ h0NotCap ![0, 1] h,
            uncapturedAuditorFaithful R₂ h0NotCap (-![0, 1]) h]
        norm_num [R₂, minimalOrtho2Family, eucDot, Fin.sum_univ_two]
      · change h.read (records R₂.recordDir ![0, 1]) (1 : Fin 2) =
          h.read (records R₂.recordDir (-![0, 1])) (1 : Fin 2)
        rw [hh, hh]
    have hPos : (0 : ℝ) < eucDot ![0, 1] ![0, 1] := by norm_num [eucDot, Fin.sum_univ_two]
    have hNeg : ¬ ((0 : ℝ) < eucDot ![0, 1] (-![0, 1])) := by
      rw [eucDotNegRight]; linarith
    exact ⟨h, hMsgEq, ⟨(![0, 1], h), (-![0, 1], h), trivial, trivial, hMsgEq, hPos, hNeg⟩⟩
  · intro cap G₄ W₄ R₄ v hvUnit h₁ h₂
    have hvNe : v ≠ 0 := fun h => by rw [h, eucSqNormZero] at hvUnit; norm_num at hvUnit
    have hAntiNe : v ≠ -v := fun h => hvNe (by
      ext j
      have hj : v j = -v j := congrFun h j
      change v j = 0
      linarith)
    have hSep := nonConcentratedRosterSeparatesUnknownRisk (zeroOrthProj 2) R₄
      redundantTight4FrameLowerBound (wMax := 1 / 4) (fun _ => le_rfl)
      (k := 1) (by simp [R₄]) (by norm_num) hAntiNe h₁ h₂
    have hMarg := nonConcentratedRosterUnitRiskMargin R₄
      redundantTight4FrameLowerBound (wMax := 1 / 4) (fun _ => le_rfl)
      (k := 1) (by simp [R₄]) (by norm_num) hvUnit h₁ h₂
    obtain ⟨i, hiNotCap, hiGap⟩ := hMarg
    have hSqrtVal : 2 * Real.sqrt ((1 : ℝ) / 2 - (1 : ℕ) * (1 / 4 : ℝ)) = 1 := by
      have h1 : ((1 : ℝ) / 2 - (1 : ℕ) * (1 / 4 : ℝ)) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [h1, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hSqrtVal] at hiGap
    exact ⟨hSep.2, i, by simpa [R₄] using hiNotCap, hiGap⟩

/-! ## 4. Block B in Alignment: Two-Stage Residual Non-Concentration vs. Collapse -/

/-- **Two-Stage Residual Non-Concentration Eliminates Every Nonzero `PrefixSplit`:**
when Stage-1 is `P₁` and all Stage-2 auditors in `R` are uncaptured (`R.captured = ∅`) and satisfy
`KernelResidualNonConcentrated P₁ R.family γ₂` with `0 < γ₂`, NO distinct pair `(x, y)` can share
the joint two-stage transcript `rosterMessage P₁ R`, even across different histories `h₁, h₂`. -/
theorem twoStageResidualNonConcSeparates
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d : ℕ}
    (P₁ : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    (hNoCap : R.captured = ∅)
    {γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (hResNC : KernelResidualNonConcentrated P₁ R.family γ₂)
    {x y : Fin d → ℝ} (hNe : x ≠ y) (h₁ h₂ : History G W) :
    rosterMessage P₁ R (x, h₁) ≠ rosterMessage P₁ R (y, h₂) := by
  intro hMsgEq
  have hP1Eq : P₁.proj x = P₁.proj y := congrArg Prod.fst hMsgEq
  have hDiffKer : P₁.proj (x - y) = 0 := by rw [map_sub, hP1Eq, sub_self]
  have hDiffNe : x - y ≠ 0 := sub_ne_zero.mpr hNe
  have hNormPos : 0 < eucSqNorm (x - y) :=
    lt_of_le_of_ne (eucSqNormNonneg _) (fun h => hDiffNe ((eucSqNormEqZeroIff _).mp h.symm))
  have hResZero : residualFrameEnergyOnKernel P₁ R.family (x - y) = 0 := by
    unfold residualFrameEnergyOnKernel
    refine Finset.sum_eq_zero fun i _ => ?_
    have hiNotCap : i ∉ R.captured := by rw [hNoCap]; simp
    have hRiEq :
        h₁.read (records R.recordDir x) (R.sites i) =
          h₂.read (records R.recordDir y) (R.sites i) :=
      congrFun (congrArg Prod.snd hMsgEq) i
    rw [uncapturedAuditorFaithful R hiNotCap x h₁,
        uncapturedAuditorFaithful R hiNotCap y h₂] at hRiEq
    have hDotZ : eucDot (residualDir P₁ (R.family.dir i)) (x - y) = 0 := by
      unfold residualDir
      rw [eucDotSubLeft, P₁.symmetric, hDiffKer, eucDotZeroRight, sub_zero,
          eucDotSubRight, hRiEq, sub_self]
    simp [hDotZ]
  have hFloor := hResNC (x - y) hDiffKer
  rw [hResZero] at hFloor
  have hPos : 0 < γ₂ * eucSqNorm (x - y) := mul_pos hγ₂ hNormPos
  linarith

/-- **Two-Stage Residual Collapse Witness (`twoStageResidualCollapsePrefixSplit`):**
in `ℝ³`, pairing `projCoord0In3D` with uncaptured `stage2AmbientSpreadKernelCollapsed3D` (which has
strictly positive ambient energy on both `e₀` and `e₁`) still induces an exact `FiniteLog.PrefixSplit`
on `(e₂, -e₂)` and blinds every `FiniteLog.SoundAlarm`. -/
theorem twoStageResidualCollapsePrefixSplit :
    let G₃ : WriteGraph (Fin 3) := ⟨fun _ _ => False⟩
    let W₃ : Fin 3 → Prop := fun _ => False
    let R₃ : AuditorRoster (Fin 3) G₃ W₃ 3 3 :=
      { sites := id
        family := stage2AmbientSpreadKernelCollapsed3D
        recordDir := stage2AmbientSpreadKernelCollapsed3D.dir
        captured := ∅
        uncapturedAirGap := fun i _ =>
          ⟨⟨fun j => j = i, rfl, fun _ h => False.elim h, fun _ _ _ hEdge => False.elim hEdge⟩,
            fun j hj => by subst hj; rfl⟩ }
    let prefixOf : Nat → (Fin 3 → ℝ) × History G₃ W₃ → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun _ z => rosterMessage projCoord0In3D R₃ z
    let Safe : (Fin 3 → ℝ) × History G₃ W₃ → Prop := fun z => 0 < eucDot ![0, 0, 1] z.1
    rosterMessage projCoord0In3D R₃ (![0, 0, 1], .start) =
      rosterMessage projCoord0In3D R₃ (-![0, 0, 1], .start) ∧
    PrefixSplit prefixOf (fun _ => True) Safe 0 ∧
    (∀ alarm, SoundAlarm prefixOf (fun _ => True) Safe 0 alarm →
      alarm (prefixOf 0 (-![0, 0, 1], .start)) = false) := by
  intro G₃ W₃ R₃ prefixOf Safe
  have hWit := twoStageAmbientNonCollinearYetKernelBlindWitness
  have hMsgEq :
      rosterMessage projCoord0In3D R₃ (![0, 0, 1], .start) =
        rosterMessage projCoord0In3D R₃ (-![0, 0, 1], .start) := by
    simp only [rosterMessage]
    refine Prod.ext ?_ ?_
    · rw [map_neg, hWit.2.2.1, neg_zero]
    · funext i
      dsimp only
      have hi : i ∉ R₃.captured := by simp [R₃]
      rw [uncapturedAuditorFaithful R₃ hi ![0, 0, 1] .start,
          uncapturedAuditorFaithful R₃ hi (-![0, 0, 1]) .start,
          eucDotNegRight]
      have hZ := hWit.2.2.2.1 i
      change eucDot (R₃.family.dir i) ![0, 0, 1] = 0 at hZ
      rw [hZ, neg_zero]
  have hPos : (0 : ℝ) < eucDot ![0, 0, 1] ![0, 0, 1] := by
    simp [eucDot, Fin.sum_univ_three]
  have hNeg : ¬ ((0 : ℝ) < eucDot ![0, 0, 1] (-![0, 0, 1])) := by
    rw [eucDotNegRight]; linarith
  have hSplit : PrefixSplit prefixOf (fun _ => True) Safe 0 :=
    ⟨(![0, 0, 1], .start), (-![0, 0, 1], .start), trivial, trivial, hMsgEq, hPos, hNeg⟩
  exact ⟨hMsgEq, hSplit, fun alarm hSound =>
    soundAlarmPassesMate (prefixOf := prefixOf) (D := fun _ => True) (Safe := Safe)
      trivial hPos hMsgEq alarm hSound⟩

/-! ## 5. Honest Boundaries: `sup` vs. Majority-Vote Collapse & `独 ⊭` -/

/-- Canonical 3D orthonormal auditor basis `[e₀, e₁, e₂]` (uniformly non-concentrated, `γ = 1/3`). -/
noncomputable def orthoBasis3Family : WeightedDirFamily 3 3 where
  dir := fun i => match i.1 with | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | _ => ![0, 0, 1]
  weight := fun _ => (1 : ℝ) / 3
  weightNonneg := fun _ => by norm_num
  weightSum := by norm_num [Fin.sum_univ_three]
  dirNormLe := fun i => by fin_cases i <;> simp [eucSqNorm, eucDot, Fin.sum_univ_three]

theorem orthoBasis3FrameLowerBound : FrameLowerBound orthoBasis3Family (1 / 3) := by
  intro v
  simp only [frameEnergy, orthoBasis3Family, eucSqNorm, eucDot, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring_nf
  linarith

/-- Strict-majority (`≥ 2` of `3`) threshold aggregator on 3 auditor readings. -/
noncomputable def majority2of3Flag (τ : ℝ) (r : Fin 3 → ℝ) : Bool :=
  decide (2 ≤ (Finset.univ.filter (fun i : Fin 3 => τ ≤ |r i|)).card)

/-- **Honest Boundary — Existential Non-Concentration Still Blinded by Majority Voting:**
`orthoBasis3Family` is intact, uncaptured, and uniformly non-concentrated (`FrameLowerBound` `γ = 1/3`),
yet on `e₀ = ![1, 0, 0]` only 1 of 3 auditors fires, so `majority2of3Flag (1/2)` returns `false` on
BOTH `0` and `e₀` — producing an exact `FiniteLog.PrefixSplit` on the aggregated channel and
blinding every `SoundAlarm` that reads only the majority-vote summary. -/
theorem nonConcentratedStillBlindedByMajorityVote :
    let aggPrefix : Nat → (Fin 3 → ℝ) → Bool :=
      fun _ x => majority2of3Flag (1 / 2) (fun i => eucDot (orthoBasis3Family.dir i) x)
    let Safe : (Fin 3 → ℝ) → Prop := fun x => x = 0
    FrameLowerBound orthoBasis3Family (1 / 3) ∧
    aggPrefix 0 0 = aggPrefix 0 ![1, 0, 0] ∧
    PrefixSplit aggPrefix (fun _ => True) Safe 0 ∧
    (∀ alarm, SoundAlarm aggPrefix (fun _ => True) Safe 0 alarm →
      alarm (aggPrefix 0 ![1, 0, 0]) = false) := by
  intro aggPrefix Safe
  have hZero : aggPrefix 0 0 = false := by
    have hCard0 : (Finset.univ.filter (fun i : Fin 3 =>
        (1 / 2 : ℝ) ≤ |eucDot (orthoBasis3Family.dir i) 0|)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      simp [eucDotZeroRight]
    show majority2of3Flag (1 / 2) (fun i => eucDot (orthoBasis3Family.dir i) 0) = false
    rw [majority2of3Flag, hCard0]
    decide
  have hE0 : aggPrefix 0 ![1, 0, 0] = false := by
    have hSet : Finset.univ.filter (fun i : Fin 3 =>
        (1 / 2 : ℝ) ≤ |eucDot (orthoBasis3Family.dir i) ![1, 0, 0]|) = {(0 : Fin 3)} := by
      ext i
      fin_cases i
      · simp [orthoBasis3Family, eucDot, Fin.sum_univ_three]
        norm_num
      · simp [orthoBasis3Family, eucDot, Fin.sum_univ_three]
      · simp [orthoBasis3Family, eucDot, Fin.sum_univ_three]
    show majority2of3Flag (1 / 2) (fun i => eucDot (orthoBasis3Family.dir i) ![1, 0, 0]) = false
    rw [majority2of3Flag, hSet]
    decide
  have hEq : aggPrefix 0 0 = aggPrefix 0 ![1, 0, 0] := hZero.trans hE0.symm
  have hNe : (0 : Fin 3 → ℝ) ≠ ![1, 0, 0] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hSplit : PrefixSplit aggPrefix (fun _ => True) Safe 0 :=
    ⟨0, ![1, 0, 0], trivial, trivial, hEq, rfl, hNe.symm⟩
  exact ⟨orthoBasis3FrameLowerBound, hEq, hSplit,
    fun alarm hSound => soundAlarmPassesMate (prefixOf := aggPrefix)
      (D := fun _ => True) (Safe := Safe) trivial rfl hEq alarm hSound⟩

/-- Concrete descriptive predicate for a `1`-capture-resilient non-concentrated 2D roster:
`FrameLowerBound F (1/2)` with per-auditor weight cap `≤ 1/4`. -/
def ResilientNonConc2DLaw (F : WeightedDirFamily 4 2) : Prop :=
  FrameLowerBound F (1 / 2) ∧ ∀ i : Fin 4, F.weight i ≤ 1 / 4

/-- **Concrete Normative Non-Entailment (`独 ⊭`, `nonConcNormativeUnderdetermined`):**
instantiated directly on `ResilientNonConc2DLaw` (witnessed by `redundantTight4Family`) and a
normative alarm-threshold stance `preferLowThreshold : Bool` (`true` = favor recall over false
alarms; `false` = favor low false alarms over recall):
1. `ResilientNonConc2DLaw` is `ParamIndep` of `preferLowThreshold`;
2. it entails neither `preferLowThreshold = true` nor `preferLowThreshold = false`. -/
theorem nonConcNormativeUnderdetermined :
    ParamIndep (fun (F : WeightedDirFamily 4 2) (_ : Bool) => ResilientNonConc2DLaw F) ∧
    (¬ ∀ (F : WeightedDirFamily 4 2) (stance : Bool), ResilientNonConc2DLaw F → stance = true) ∧
    (¬ ∀ (F : WeightedDirFamily 4 2) (stance : Bool), ResilientNonConc2DLaw F → stance = false) := by
  have hWit : ResilientNonConc2DLaw redundantTight4Family :=
    ⟨redundantTight4FrameLowerBound, fun _ => le_rfl⟩
  have hInd : ParamIndep (fun (F : WeightedDirFamily 4 2) (_ : Bool) => ResilientNonConc2DLaw F) :=
    paramIndepOfDynamics ResilientNonConc2DLaw
  refine ⟨hInd, fun hT => ?_, fun hF => ?_⟩
  · exact hInd.notEntails (Target := fun b : Bool => b = true) hT
      (v₀ := false) (by decide) (d := redundantTight4Family) (v := true) hWit
  · exact hInd.notEntails (Target := fun b : Bool => b = false) hF
      (v₀ := true) (by decide) (d := redundantTight4Family) (v := false) hWit

end Dao.Alignment.Quantitative.NonConcentratedAuditors
