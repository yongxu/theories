## Slice report: `Operational.lean`, `Probability.lean`, `Dynamics.lean` (Rank 1, first half)

I read every statement and every `structure`/`def` in all three files, start to finish. I read the proofs of every pillar-tagged theorem, every atlas theorem and everything that looked suspicious. I ran nothing except `grep`.

**Short answer to "is Rank 1 the quantitative lift of Rank 0?"** Only in a few places.
- **Where it is a real lift:** Operational §4 (Willems dissipativity → `DiscreteDissipative`/`Network`/`neutralPairInvariant`/`ViabilityCert`), and the `IsScaleDPI`/`QuasiDist` companions of the base-norm DPI.
- **Partly real:** `parityZeroLinearCorrelation` (a `FiberSplit` on a space of distributions), and part 1 of `rmsTrackingBallInvariant` and `twoTimescaleDecouplingBound` (`Gfp`, `ViabilityCert`).
- **Not a lift:** most headline theorems (Welch, Ehrenfest, broadcast, Dobrushin, TUR, metastable escape, overshoot, Donsker–Varadhan) are standalone classical mathematics. Their statements and proofs use no Rank 0 notion; the link is the pillar tag.
- **The one Rank 0 mechanism these files keep re-proving, `ContractiveSublevel`/`ScaleTube` (Core/Composition.lean:91–187), is never used.**

---

### 1. Per-module verdicts

**`Operational.lean`** — Strength B−, Structure C, Elegance B.
- **Real content:**
  - A clean, general base-norm DPI: every positive trace-preserving map contracts the split base seminorm.
  - Exact Hahn–Banach order-unit duality, using Mathlib's `exists_extension_of_le_sublinear`.
  - The ℓ¹ simplex instance.
  - A real 2-component quadratic small-gain theorem, with a sharpness counterexample.
  - The full first-order Welch bound.
- **Mixed bag:** the file is five subjects: a real-scale bridge, base-norm/GPT, dissipativity, a hand-rolled Euclidean API, and physics illustrations.
- **The base-norm layer is an island:** `BaseNormSpace` has no user outside this file. The rest of the repo uses the parallel `tvDist`/`FinDist` from Probability.
- **Weakest flagships:**
  - `conditionalSpacetimeWindow3Plus1` is `omega` arithmetic.
  - `broadcastRedundancyCoherenceDecay` is Bessel's inequality plus the Archimedean property, under a physics name.

**`Probability.lean`** — Strength B, Structure C+, Elegance B−.
- **Real content:** finite TV distance with a full Dobrushin contraction; a TV perturbation bound; Gibbs' inequality; Donsker–Varadhan with attainment and a uniqueness characterisation; and a non-trivial KL DPI for Markov kernels, proved via DV on finsets.
- **The P1 flagship is a toy:** `zeroTvFiberSplitFloor` is a `Bool × Bool` example. Its general form, `zeroTvReadoutSplitGeneral` (line 1235), sits 50 lines above it, unflagged and unused.
- **Wrong place:** the Walsh/Boolean-Fourier section is not probability.
- **Representation cost of the file boundary:** `tvQuasiDist` has to take an arbitrary `OrderedScale ℝ` plus three equations, because `realOrderedScale` lives in Operational, which this file does not import.

**`Dynamics.lean`** — Strength B−, Structure C−, Elegance B−.
- **Real content:** the L-smooth descent lemma via the mean value theorem; the stochastic tracking recursion under one-point "cocoercivity"; and an exact birth–death hitting-time formula (it is shown to solve the hitting-time recurrence, no more) with matching exponential bounds and a log-limit.
- **Mixed bag:** seven subjects, listed in §4.
- **Three Markov representations:**
  - `FinKernel` from Probability.
  - `FiniteChain` here, which is used only by two unused conductance lemmas.
  - The implicit birth–death rates in `birthDeathHitTime`, which are tied to no chain object at all.
- **Re-proofs:** `discreteGronwallLe` wraps Mathlib and is used by nothing but the axiom test, while five results in the slice re-prove its affine special case by induction.
- **Flagship issues:** `threeRazorDissipativeSeparation` staples unrelated facts and partly restates its own hypothesis. `turPositiveEntropyRateFloor` is not the thermodynamic uncertainty relation.

---

### 2. Findings, most serious first

1. **`Dynamics.lean:1843` `threeRazorDissipativeSeparation` — stapled conjunction, conclusion in premises, name wider than statement. [read]**
   - It is six conjuncts over `FEq`, `FAct`, `V`, `tauRelax`, `tauCtrl`, `sigmaDiss`, `infoGain`, and no premise links them.
   - `sigmaDiss` and `infoGain` are free reals, not tied to `networkEntropyRate FAct` or anything else. So "passive regime fails viability / feedback expands viability" is `linarith` on `dissipativeViable w σ I := σ ≤ w + I`.
   - The conjunct `tauRelax < tauCtrl` is literally `hTauOrder.2`.
   - Only the timescale conjunct does work (via `metastableEscapeLowerBound`). The rest are equilibrium-edge identities, `turPositiveEntropyRateFloor` restated, and one example on `Unit`.
   - `@[refines metastableEscapeLowerBound]` marks a consumer, not a refinement.
   - The README describes it as "separating equilibrium, passive dissipative attractors, and feedback-sustained metastable regimes".
   - **Fix:** remove the flagship status. If a separation claim is wanted, tie `sigmaDiss := networkEntropyRate F` and state one theorem whose premises interact.

2. **`Operational.lean:1843` `conditionalSpacetimeWindow3Plus1` — toy as law; name and docstring far wider than the statement. [read]**
   - The statement is `((t = 1 ∧ d ≤ 3 ∧ 3 ≤ d) ↔ (d = 3 ∧ t = 1)) ∧ (d = 3 ∧ t = 1 → (Odd 3 ∧ 3 ≤ 3) ∧ Kepler minimum)`.
   - None of the "four physical boundary hypotheses" (Cauchy well-posedness, Ehrenfest stability, non-planar routing, strong Huygens) is formalised. They are numerals, and `Odd d` appears only in the conclusion.
   - Tagged `P2 construction`. The `[conditional]` marker is still present, but it does not reach the statement.
   - **Fix:** remove the theorem, or keep only `ehrenfestRadialStabilityDichotomy` and move the window argument to prose.

3. **`Operational.lean:1882` `broadcastRedundancyCoherenceDecay` — stapled conjunction; the "commuting pointer states" docstring is still present (line 1879). [read]**
   - Conjunct 1 is Bessel's inequality in the equal-overlap case (`K·x² ≤ 1`), proved by a 60-line coordinate expansion.
   - Conjunct 2 is `1/√K → 0`.
   - Conjunct 3 is "`K·x² ≤ 1` for all `K` ⇒ `x = 0`", the Archimedean property. No vectors appear in it.
   - Nothing about states, coherence or commutation is formalised.
   - Mathlib already has `Orthonormal.sum_inner_products_le` (Analysis/InnerProductSpace/Orthonormal.lean:436), which gives the general unequal-overlap Bessel inequality in one line.
   - **Fix:** state Bessel's inequality via Mathlib, delete conjuncts 2 and 3, and rename.

4. **`Probability.lean:1284` `zeroTvFiberSplitFloor` — toy as law, while the general theorem sits beside it. [read]**
   - A 9-way conjunction about one `Bool × Bool` example (`diagLift fairBool` vs. uniform).
   - Several conjuncts (`∃ a b, obs a ≠ obs b`, the `diagSupport` floor) describe that example only.
   - `zeroTvReadoutSplitGeneral` (line 1235) proves zero-TV, the expectation gap, the ½ readout floor, `¬Closed` and the certificate refutation from any `FiberSplit` on any finite types, and it is unflagged.
   - In both, the zero-TV claim comes from two Dirac masses, so it adds nothing beyond the fiber split itself.
   - **Fix:** move the pillar tag to the general theorem and demote the toy to an `example`.

5. **Missing use of Rank 0 `ContractiveSublevel` — parallel primitive / missing link. [read]**
   - The same pattern is re-proved by hand five times:
     - `rmsTrackingBallInvariant` part 1 (`Dynamics.lean:1239–1261`)
     - `twoTimescaleDecouplingBound` part 1 (`Dynamics.lean:821–872`)
     - the multi-step Dobrushin bound (`Dynamics.lean:650–683`)
     - `tvDistIterKernelBound` (`Probability.lean:397`)
     - `storageExpDecayRun` (`Operational.lean:786`)
   - The pattern: from `V(s') ≤ ρ·V(s) + δ` and `ρR + δ ≤ R`, conclude that the sublevel set {V ≤ R} is invariant, hence `Gfp`/viability; or the iterated form `ρ^t x₀ + δ(1−ρ^t)/(1−ρ)`.
   - That is exactly `ContractiveSublevel` (gain `ρ·`, `ε = δ`, `radiusClosed`), or `discrete_gronwall_prod_general`, which is wrapped at `Dynamics.lean:702` and then unused.
   - `@[refines gfpStepViability]` on `rmsTrackingBallInvariant` is real (it calls it), but it bypasses the Rank 0 structure built for this mechanism.
   - **Fix:** one Rank 1 lemma `ContractiveSublevel` over `realOrderedScale` with linear gain, plus one affine-recursion lemma from Gronwall, both in a shared base module. Derive the five results from them.

6. **`Probability.lean` `tvDist`/`tvDistDpi` vs. `Operational.lean` `simplexBaseNormSpace`/`baseSeminormDpi` — parallel primitives, no link. [read]**
   - `tvDist μ ν = baseDist (simplexBaseNormSpace α) μ.w ν.w`, by `simplexBaseSeminormEqL1`.
   - A stochastic matrix is a `PositiveUnitMap` on the simplex, so `tvDistDpi` is a corollary of the 4-line `baseSeminormDpi`.
   - Instead, `tvDistDpi` is derived from a 90-line Dobrushin proof with ρ = 1.
   - Nothing proves the two are the same, and `BaseNormSpace` has no user outside Operational.
   - **Fix:** prove `tvDist = (simplexBaseNormSpace _).baseDist` and `pushKernel K` is a `PositiveUnitMap`. Get `tvDistDpi` as a corollary and keep Dobrushin for ρ < 1 only.

7. **`Dynamics.lean:1755` `turPositiveEntropyRateFloor` — the known docstring/name issue is still present. [read]**
   - The theorem proves `J² ≤ Σ·D` with `D = Σ w²(f+b)/2`, a traffic/activity quantity.
   - `networkActivityVar` is documented as a "dynamical activity variance proxy". `networkCurrent` is documented as a "steady-state probability current", but `FluxNetwork` is four positive edge functions: it has no states, no conservation law and no stationarity.
   - The README says "exact continuous-time TUR bound" for a "Markov jump network … steady current".
   - The bound itself is correct and decent: the log-mean inequality plus Cauchy–Schwarz, a "pseudo-entropy/activity" bound. It is not the Barato–Seifert TUR, which is about the variance of the time-integrated current at steady state.
   - **Fix:** rename it something like `entropyRateGeActivityBound`, rename `networkActivityVar` to `networkTraffic`, and drop "steady-state".

8. **`Operational.lean:1238` `dpiIsZeroSupplyDissipativity` (pillar P2) — re-packing. [read]**
   - The existential is `⟨mapPairSystem Φ, Iff.rfl, rfl, rfl, neutralPairInvariant …⟩`.
   - The only content is "non-expansive maps keep `d ≤ ε` invariant", already given by `baseDistVecDpi`.
   - `pairDissipativeIffNonExpansive` is the definition unfolded.
   - The real dissipativity content (`CyclicNetwork`, `quadraticSmallGain`) is untagged.
   - **Fix:** move the pillar tag to `quadraticSmallGain` plus `smallGainGtOneEscapes`.

9. **`Operational.lean:450` `baseSeminormDpi` `@[refines Dao.Core.Composition.dpiScaleComp]` — nominal tag. [read]** The flagship proof uses no Core notion. The genuine link sits in the untagged companions `baseDistVecDpi`/`baseDistDpi` (`IsScaleDPI`) and `baseDistCompDpi` (`dpiScaleComp`). **Fix:** put the tag on `baseDistCompDpi`, or state the flagship as `IsScaleDPI`.

10. **`Dynamics.lean:1218` `rmsTrackingBallInvariant` — stapled conjunction. [read]**
    - Part 1 is an abstract process ball invariance.
    - Part 2 is a stochastic expectation-tree bound.
    - Part 2 neither uses part 1 nor yields a `Gfp`/`Process` statement: it is about `rmsTreeSqErr`, a number, not a reachable set.
    - **Fix:** split them. If the viability reading is wanted, express the noisy GD as a process on distributions and apply part 1.

11. **`Dynamics.lean:633` `dobrushinContraction` — re-packing / wrong place. [read]**
    - Conjunct 1 is `Probability.tvDistPushKernelDobrushin` verbatim. Conjunct 2 is a 6-line induction.
    - Conjunct 3, the non-stationary tracking bound, is the new content: a nice small result.
    - `dobrushinCoeff` (line 600) is defined just before and used nowhere, including here.
    - **Fix:** move it to Probability, state it with `dobrushinCoeff`, and keep only conjunct 3 as the new theorem.

12. **`Probability.lean:1635` `parityZeroLinearCorrelation` — stapled conjunction, missed generality, repeated blocks. [read]**
    - Conjunct 1 is `walshParityOrthogonal` verbatim.
    - `3 ≤ n` is unnecessary: every part goes through for `2 ≤ n`.
    - Only degree-1 statistics are used, though `lowDegreeZeroCorrelation` (line 1465, all degrees `< |S|`) is in the file. `degreeOneZeroFullParityCorrelation` is proved separately rather than as its corollary.
    - The `hUnivNeEmpty`/`hEmptySum` block is copied four times, and `posParityDist`/`negParityDist` duplicate a proof.
    - `notClosed`/`refute` are re-derived through `agreeRefutesClosedCert … .2.2`, although Core has `fiberSplitRefutesClosedCert` (Observation.lean:364).
    - On the good side, the distribution-level `FiberSplit obsLin targetDist` is the most genuine Rank 0 lift in this file.
    - **Fix:** state it for observations factoring through Walsh coefficients of degree `< k`, derived from `lowDegreeZeroCorrelation` plus `fiberSplitRefutesClosedCert`.

13. **`Dynamics.lean:312` `overshootInstabilityWall` — toy as law, pillar mismatch. [read]**
    - The statement is one example: the 1-D quadratic `β/2·w²` from `w₀ = 1` diverges when `η > 2/β`.
    - The Lean tag is `P2 obstruction`; the README atlas lists it under P4.
    - It is the sharpness half of `contractRateLtOne` (`η < 2/L`), but the two are not linked.
    - **Fix:** state "GD on `β/2‖w‖²` contracts iff `η < 2/β`" as one theorem, and make the tag and README agree.

14. **`Operational.lean:1861` `orthogonalRecordCapacityLeDim` — name encodes a story. [read]**
    - It says an orthonormal family in ℝᵈ has at most d members. Proving it from Welch is cute, and the `refines welch` tag is genuine.
    - In Mathlib it is `Orthonormal.linearIndependent` plus the finrank bound in `LinearAlgebra/Dimension/Finite.lean`.
    - "Records/distinguishable" is narrative, and the pillar is P1.
    - **Fix:** rename it, or mark it as a corollary.

15. **`Operational.lean:1739` `ehrenfestRadialStabilityDichotomy` — correct but mis-tagged. [read]** The facts about the power-law effective potential (d = 3 unique minimum, d = 4 no strict minimum, d ≥ 5 unbounded below) are right and elementary. The tag `P3 obstruction` ("composition") has no relation to the content.

16. **`Probability.lean:881` `dvFinsetLe` vs. `dvIdentity` (line 731); `Dynamics.lean:225–241` vs. `expectedSqNormZeroMeanNoise` (line 155); `Dynamics.lean:198` conjunct 1 = `smoothQuadraticUpperBound` — duplicated proofs and a re-packed conjunct. [read]**
    - The DV identity is computed twice, once over `Fintype` and once over `Finset`.
    - The zero-mean cross-term block is copied inline in `smoothStepDescent`.
    - **Fix:** state the `Finset` version once and derive the `Fintype` one.

17. **`Dynamics.lean:1439` `metastableEscapeLowerBound` — sound, with two caveats. [read]**
    - `birthDeathHitTime` is shown to solve the hitting-time recurrence, but uniqueness is not shown and it is tied to no chain object (`FinKernel` or `FiniteChain`). "Hitting time" is therefore established up to that standard uniqueness step.
    - The name says "lower bound", but the statement also gives the matching upper bound and the log-limit; the name is narrower than the content.
    - `FiniteChain`/`killedDist`/`conductanceSurvivalLower` (lines 1287–1409) are unused anywhere and unconnected to it.

18. **`Dynamics.lean:900` `IsStarCocoercive` — imprecise naming. [read]** The definition `‖g(w) − (L+μ)/2·(w−w*)‖ ≤ (L−μ)/2·‖w−w*‖` is a one-point sector condition, not cocoercivity in the usual sense. **Fix:** rename it, or add a docstring line stating the equivalence `(g − μe)·(Le − g) ≥ 0`.

---

### 3. Hand-rolled vs. Mathlib structures

These files use none of Mathlib's `MeasureTheory`, `ProbabilityTheory.Kernel`, `PMF`, `Matrix` stochastic API, or `EuclideanSpace` as the working type. They use `InnerProductSpace` only through a bridge, plus Hahn–Banach, `HasFDerivAt`, the mean value theorem and `discrete_gronwall_prod_general`.

| Private re-definition | Mathlib counterpart | What moving would take |
|---|---|---|
| `eucDot` (`Operational:1271`) | It **is** `Matrix.dotProduct` (`x ⬝ᵥ y`, same sum). `eucNorm` is `‖WithLp.toLp 2 x‖`. | About 30 bridge lemmas (1282–1435) would disappear. The cost is the 7 downstream files that use `eucDot`. The cheapest path is `abbrev eucDot := dotProduct` now, then move to `EuclideanSpace ℝ (Fin d)`. |
| `OrthogonalProjection d` (1438) | `LinearMap.IsSymmetricProjection` / `Submodule.orthogonalProjection` | Pythagoras and `‖Px‖ ≤ ‖x‖` come for free. |
| Bessel inequality in broadcast | `Orthonormal.sum_inner_products_le` | One line. |
| Record capacity | `Orthonormal.linearIndependent` plus the finrank bound | One line. |
| `FinDist` | `stdSimplex ℝ α` (Analysis/Convex/StdSimplex.lean) is the same notion; `PMF` is the ENNReal one | `FinDist` ≅ `stdSimplex` is cheap and keeps real weights. |
| `FinKernel`, `pushKernel`, `FiniteChain` | Stochastic matrices / `ProbabilityTheory.Kernel` | At minimum, unify the two internal ones. |
| `tvDist` | No finite-type TV distance found in this Mathlib. It equals the simplex `baseDist` (finding 6). | Use the internal link. |
| `klDiv`, `klDivNonneg`, `klDivEqZeroIff` | `InformationTheory.klDiv` on measures (ℝ≥0∞), with `klDiv_eq_zero_iff`, `klDiv_compProd_eq_add` | No marginal DPI found in this Mathlib, so the finite KL DPI here is a real addition. Stating it on Mathlib's `klDiv` would need a finite-measure bridge (`toReal_klDiv`, sums). |
| `tiltedLaw`, `riskSensitiveValue` | `Measure.tilted`, `ProbabilityTheory.cgf` | Bridge only. |
| Walsh characters | Character orthogonality in `Analysis/Fourier/FiniteAbelian/Orthogonality.lean` (Walsh characters are `AddChar`s of `(ZMod 2)ⁿ`) | `walshParityOrthogonal` would become a corollary. I did not check the exact lemma names. |

Not found in this Mathlib (these files add something real): the Welch bound; the Dobrushin coefficient bound; the finite KL DPI; a Donsker–Varadhan statement in this finite form (I am less sure of that one); the base-norm DPI and duality.

---

### 4. Module boundaries

All three files are mixed bags. A better cut, to be made in this order:
1. **`Analysis/RealScale`:** `realOrderedScale`, `realWeight`, sum lemmas, plus the linear-gain `ContractiveSublevel` lemma and the affine recursion via Gronwall. Imported by everything; this ends the `tvQuasiDist` workaround.
2. **`Analysis/BaseNorm`:** GPT spaces, DPI, duality, simplex instance, and `tvDist` as a corollary.
3. **`Analysis/Dissipativity`:** Willems, `CyclicNetwork`, small gain, DPI-as-dissipativity.
4. **`Analysis/Euclidean`:** on Mathlib types; projections, Welch, Bessel, capacity.
5. **`Analysis/FiniteProbability`:** distributions, kernels, TV, Dobrushin (including the tracking bound from Dynamics), KL, DV.
6. **`Analysis/BooleanFourier`:** Walsh, low-degree correlation, parity fiber split.
7. **`Analysis/Optimization`:** smooth descent, sector contraction, stochastic tracking, overshoot as the sharpness half.
8. **`Analysis/Markov`:** birth–death metastability and conductance, on one chain type.
9. **`Analysis/StochasticThermo`:** the flux-network entropy/activity bound.
10. **Move out:** `rmsNormalize`/`sphereNormInvariance`/`zeroHomogeneousScaleInvariant` to `Learning.ResidualAndNorm`, their only consumer. Ehrenfest and the spacetime window go to a clearly labelled illustrations file, or are dropped.

---

### 5. Genuinely strong results (the spine)

- **`baseSeminormDpi` together with `orderUnitBaseSeminormEqSSup`** (`Operational.lean:450, 564`): the general GPT contraction plus exact operational duality, with short proofs. It should become the parent of `tvDistDpi`.
- **`quadraticSmallGain` and `smallGainGtOneEscapes`** (1076, 1157): a real two-component small-gain theorem through the Core `Network`/`ViabilityCert` machinery, with a sharpness witness. The best Rank 0 to Rank 1 lift in the slice.
- **`welchFrameLowerBound`** (1610): the full first-order Welch bound with a clean frame-operator-trace proof, used downstream. The trailing positivity conjunct is decoration.
- **`klDivDpi`** (`Probability.lean:1142`): a non-trivial finite KL DPI via DV on finsets and joint/marginal reduction.
- **`tvDistPushKernelDobrushin`** (251) and the non-stationary tracking bound (conjunct 3 of `dobrushinContraction`).
- **`donskerVaradhanBound`, `donskerVaradhanAttained`, `dvObjectiveEqRiskSensitiveIff`:** the full finite Gibbs variational principle.
- **`smoothQuadraticUpperBound`/`smoothStepDescent`** (`Dynamics.lean:93, 195`): the descent lemma with zero-mean finite noise, proved properly from `HasFDerivAt` and the mean value theorem.
- **`rmsMultistepRecursion`** (1135): an honest multi-step stochastic tracking bound (using Jensen's inequality for the square root).
- **`metastableEscapeLowerBound`** (1439): closed-form hitting time, two-sided Arrhenius bounds and the log-limit, within the caveat in finding 17.
- **`parityZeroLinearCorrelation`'s distribution-level fiber split:** the model of what a P1 lift should look like.

---

### 6. Missing links and mother theorems

- **Affine contraction mother.**
  - Statement: for `V : S → ℝ` and a process `P`, if `V(s') ≤ ρ·V(s) + δ` with `0 ≤ ρ` and `ρR + δ ≤ R`, then `{V ≤ R}` is a `ViabilityCert` and lies in `Gfp`; and along any run, `V(sₜ) ≤ ρᵗ V(s₀) + δ(1−ρᵗ)/(1−ρ)`.
  - This is `ContractiveSublevel` over `realOrderedScale` plus `discrete_gronwall`.
  - Corollaries: `rmsTrackingBallInvariant` part 1, `twoTimescaleDecouplingBound` part 1, the multi-step Dobrushin bound, Dobrushin non-stationary tracking, `tvDistIterKernelBound`, `storageExpDecayRun`, and the geometric step inside `rmsTrackingBallInvariant` part 2.
- **Escape mother.**
  - Statement: if a reachable sequence has `V(sₜ) → ∞`, then no sublevel is a `ViabilityKernel`.
  - Corollaries: `smallGainGtOneEscapes`, `twoTimescaleDecouplingBound` part 2, and `overshootInstabilityWall` once restated as a `Process`.
- **TV distance from the base norm:** `tvDist = (simplexBaseNormSpace α).baseDist`, and `pushKernel K` is a `PositiveUnitMap`. Then `tvDistDpi` and `tvDistIsScaleDpi` are corollaries of `baseSeminormDpi`/`baseDistDpi`, and the two distance worlds become one.
- **Fiber-split readout mother:** `zeroTvReadoutSplitGeneral` should be the P1 flagship. Its proof should use Core's `fiberSplitRefutesClosedCert` and `notClosedOfFiberSplit` directly. `zeroTvFiberSplitFloor` and the coordinate part of `parityZeroLinearCorrelation` are its instances.
- **Low-degree fiber split:** for any observation that factors through Walsh coefficients of degree `< |S|`, the target `χ_S = 1` fiber-splits. Follows from `lowDegreeZeroCorrelation` plus `posParityDist`/`negParityDist` generalised to `S`. Subsumes conjuncts 2–5 of `parityZeroLinearCorrelation` and `degreeOneZeroFullParityCorrelation`.
- **Step-size dichotomy:** for `β/2‖w‖²`, GD contracts iff `η < 2/β`. Joins `contractRateLtOne` with `overshootInstabilityWall`.
- **One Markov type:** state `metastableEscapeLowerBound` for the birth–death chain built as a `FinKernel (Fin (N+1))`, and drop `FiniteChain` or define it as `FinKernel`.

---

### 7. Not read / limits

- I read all statements and definitions in the three files.
- Proofs I skimmed rather than checked line by line: the long algebraic blocks in `stochasticRmsLinearStep`, `sphereNormInvariance` (part 3) and the `posParityDist`/`negParityDist` sum proofs.
- I did not read the Rank 0 files beyond the definitions listed above.
- I did not verify Mathlib lemma names other than the ones found by `grep` in `formal/.lake/packages/mathlib`: `Orthonormal.sum_inner_products_le`, `IsSymmetricProjection`, `InformationTheory.klDiv`, `Measure.tilted`, `stdSimplex`, `dotProduct`, `discrete_gronwall_prod_general`, and the `FiniteAbelian/Orthogonality` file. The finrank bound in `LinearAlgebra/Dimension/Finite.lean` and the Fourier orthogonality lemma names are from memory.