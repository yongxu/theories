I read all five files in full (statements, defs and the proofs of every pillar-tagged and atlas-named theorem), plus the Core and Probability definitions they depend on. Nothing was edited, built or run; the only scripts were small Python token scans for imports and cross-references.

**Short answers to the extra questions**

- **QuantitativeLift is only partly a true generalisation.** The ε = 0 case is proved for the plain deterministic quotient, but it is never stated as an equivalence with the Rank 0 definitions (`GlobalActionQuotient`, `ModularSurgicalQuotient`, `ModularWriteIsolated`), and those are not referenced at all. The surgical case cannot recover Rank 0, because its kernel is not tied to `M.stepOf`. Fibre split and viability get no ε-version: the viability part is a new real-valued structure next to Core's Nat reserve/floor lemmas, with no link between them.
- **Synthesis holds the real theorems,** but on finite trees, not measure-theoretic. Ville is the true maximal inequality for finite alphabets and history-dependent kernels, stated uniformly in a finite horizon `T` (the infinite-horizon form is not stated). Wald–Chernoff is the genuine adaptive-KL lower bound on expected stopping time for horizon-truncated tests. Everything is hand-rolled; Mathlib's `MeasureTheory` martingales are not used. Only APS and belief synthesis use Mathlib (`OrderHom.gfp`). Nothing is synthesised from Probability and Dynamics: the Dynamics import is unused. The file is a third collection of four unrelated topics.
- **The three slices** are Lean models of the Wen engine's exact-arithmetic layers (F5 BigRat etc.). Their link to the engine is a comment.
  - F5 and F7 are reflection layers whose link to the real-valued theorems is proved (cast/enclosure lemmas). No checker is ever evaluated by `decide` in Lean.
  - F6 links to nothing in Rank 1.
  - "Quantum" is barely earned: one genuine lemma (local 2-Kraus channels leave the partial trace unchanged), the rest are concrete 2×2 and 4×4 evaluations. CHSH = 2√2 is computed, but the classical bound 2 is never proved, so "violation" is not established.
  - F5 and F6 could be one construction parametrised by a field with an embedding into ℝ or ℂ; F7 is a different kind (enclosure, not homomorphism).
- **`concreteEtaStarPhaseWitness`** is two unrelated numeric facts joined by ∧ (detail in finding 3). "Phase" is not earned: there is no family, no order parameter and no transition.

## 1. Per-module verdicts

**QuantitativeLift** (grades: strength C, structure D, elegance B−). The real content is three things: the T·ε total-variation bound for stochastic ε-quotients (`epsqPushforwardPushKernelTvLe` / `epsQuotientTStepTvBound`), the ε = 0 iff for Dirac kernels (`liftTwoDiracEpsZeroIffCommuting`), and the deterministic-copy naturality lemma. Around that sit:
- single-example witnesses (copy non-naturality, max-product);
- definitional "theorems" (Lift 1);
- a predictable-drift deflation of Ville (correct, simple);
- an algebraic identity sold as a "sharp breakdown radius";
- a Gram–Schmidt "viability cone" that duplicates Operational and Core;
- three grand-named conjunctions that join unrelated facts.

The file mixes six topics, and its central promise (lifts that give back Rank 0 at ε = 0) is only half kept.

**Synthesis** (grades: strength A−, structure C, elegance B). Four results are substantive and well stated: finite-tree Ville with sharpness, the Lundberg/gambler's-ruin crossing bound, the Wald–Chernoff adaptive lower bound via an exact adaptive KL chain rule and binary-KL data processing, and the APS self-generation ↔ PPE characterisation with a one-shot deviation principle. Partial-observation belief synthesis ↔ safe policy, with a finite algorithm, is also solid. Structure problems:
- four unrelated topics in one file;
- the Dynamics import is unused;
- three separate tree semantics (`treeExp`, `leafWeight`/`alarmProb`, `horizonReturn`);
- section 5 needs neither probability nor Mathlib beyond `OrderHom.gfp`, so it sits at the wrong rank.

**RationalStochasticSlice** (grades: strength B−, structure C, elegance B). It defines a rational copy of `FinDist` and kernels, with soundness lemmas showing the cast to ℝ commutes with push-forward, product and TV. It has decidable checkers whose soundness transfers to `IsEpsApproxQuotient` and `IsNonnegSupermartingale` by proof, plus Bayes inversion with exact prior reconstruction. Section 1 (mixtures, independence, the correlated coin) has nothing to do with rationals.

**QuantumExactSlice** (grades: strength D, structure D, elegance C). It hand-rolls ℚ(√2,i) as a 4-tuple, with an injective map to ℂ and only an `AddCommMonoid` instance, plus `QMat` operations. Apart from `commutantKrausPreservesLocalPartialTrace`, every result is a fixed small-matrix computation. It uses nothing from Operational, Probability or RationalStochasticSlice even though it imports all three.

**RationalIntervalSlice** (grades: strength B, structure C, elegance B). This is genuine verified interval arithmetic: outward dyadic rounding, +, −, ×, 1/x, and sound comparisons. It has rigorous exp and log enclosures built on Mathlib's `Real.exp_bound` and `Real.abs_log_sub_add_sum_range_le`, and a sound KL enclosure. Its tie to QuantitativeLift is only that it encloses the expression `exp x − 1`.

## 2. Findings, most serious first

1. **The ε = 0 recovery does not reach the Rank 0 definitions** (missing link / nominal connection) [read]
   - Where: `QuantitativeLift.lean:258` `IsEpsApproxSurgicalQuotient`, `:275` `epsZeroRecoversExactQuotient`, `:463` `liftTwoZeroEpsRecoversExactQuotient`.
   - What: the surgical ε-quotient takes `KDo : (Idx → Mech) → S → FinDist S` as a free argument, never tied to `M.stepOf`, and the Dirac case takes a free `step`.
   - Why it matters: `ModularSurgicalQuotient`, `ModularWriteIsolated`, `GlobalActionQuotient`, `PassiveClosed` and `doStep` (Core/SurgicalIntervention.lean) appear nowhere in the file. The "lossless collapse" therefore proves pointwise isolation for an arbitrary `step`, not Rank 0's notion for `M`. The deterministic recovery (`liftTwoDiracEpsZeroIffCommuting`) is the body of `GlobalActionQuotient` with the reduced map fixed in advance, and is not stated against it.
   - Fix:
     - Put `KDo := fun sys' s => diracDist (M.stepOf sys' s)` in the Dirac theorem and conclude `ModularWriteIsolated M sys CausalScope I`.
     - Add `(∃ KBar, IsEpsApproxQuotient q (δ∘next) KBar 0) ↔ GlobalActionQuotient next q`, given a section, via `realizedQuotientExistsIff`.
     - Add the surgical analogue against `surgicalQuotientExistsIff`.

2. **`epsQuotientVilleReserveBridge` is stapled** (stapled conjunction, name wider than the statement) [read]
   - Where: `QuantitativeLift.lean:1242`.
   - What: four conjuncts over disjoint data: (q, K, KBar), (K₀, MProc), (P₁, P₀) and (Φ, r, reserve…). The only shared item is the number η, and no conjunct uses another.
   - Telling detail: `driftExceedsSignalErasesDetectionPower` is called with the dummy `E := fun _ _ => 1` only to extract an iff about `exp`.
   - Fix: delete it, or state a real coupling (see mother theorem M2 in section 4).

3. **`concreteEtaStarPhaseWitness` (P2 obstruction) is a numeric toy presented as law** (toy as law, stapled, name wider) [read]
   - Where: `QuantitativeLift.lean:1481`.
   - What it says: with P₁ = δ_true and P₀ = a fair coin, maxKL = log 2, so e^{log 2} − 1 = 1. Then log(4/3) > 0 and log(4/5) ≤ 0. Separately, one `ViabilityConeState` (reserve 8, floor 2, residual 4) is inside the cone, improves after a birth step, and breaches after 2 noise steps.
   - Why it matters: the cone half shares nothing with η. The "phase" is evaluating a monotone function at two points.
   - Fix: drop the pillar tag, split into two examples, and move the phase claim to M2.

4. **`driftExceedsSignalErasesDetectionPower` is an identity plus monotonicity of `exp`** (name wider) [read]
   - Where: `QuantitativeLift.lean:720`.
   - What it proves: E[log(E/(1+η))] = E[log E] − log(1+η); μ ≤ log(1+η) ↔ e^μ − 1 ≤ η; then linarith.
   - Why it matters: the name says "erases detection power", but a nonpositive expected one-step log-growth is not shown to imply anything about detection (crossing probability or stopping time).
   - Fix: rename it (e.g. `deflatedLogGrowthEqSub`) and prove the detection consequence through `waldChernoffLowerBound` (M2).

5. **`liftTwoPreservesBoundariesAndVilleRadius` and the ⊭ wrappers** (stapled, re-packing) [read]
   - Where: `:1621` `liftTwoPreservesBoundariesAndVilleRadius`, `:1600` `epsQuotientNotEntailsNormative`, `:1584` `EpsQuotientLaw`, `:1562` `epsQuotientNeverCertifiesEternal`.
   - What:
     - The first theorem is a general statement that contains the closed constant `exp(maxActionKl etaWitnessP1 etaWitnessP0) − 1 = 1` as a conjunct.
     - `EpsQuotientLaw (d : Unit)` is a structure of fixed numeric facts with a dummy parameter. `paramIndepOfDynamics` makes any such Prop parameter-independent, so the 独⊭ theorem says nothing specific to ε-quotients.
     - `epsQuotientNeverCertifiesEternal` is about arbitrary traces `ℕ → ℝ`. `IsEpsApproxQuotient` does not appear in it.
   - Fix: state the two boundaries once, generically (they already exist in Core/Boundaries), and delete these per-module instances.

6. **Copy naturality: witness only, the characterisation is missing** (missed generality) [read]
   - Where: `:189` `stochCopyNotNaturalWitness` (P1 obstruction) and `:214` `detCopyNatural`.
   - What: one direction is general (Dirac ⇒ copy commutes); the other is a single fair-coin counterexample.
   - Fix: prove the actual theorem, `compKernel f copy = compKernel copy (f ⊗ f) ↔ ∀ x, ∃ y, f x = diracDist y`. On a finite type, w(y)² = w(y) gives this. Both current results become corollaries.

7. **Lift 1 is definitional and its name overstates it** (re-packing, name wider) [read]
   - Where: `:108` `liftOneConservativeEmbedding`, `:138` `liftOnePullbackNatural`, `:161` `liftTwoTvIsLiftOneEnrichment`.
   - What:
     - `liftOneConservativeEmbedding`: every map is non-expansive for the discrete metric. "Conservative" would mean Rank 0 results are recovered over `boolScale`, which is not shown.
     - `liftOnePullbackNatural`: its proof is `⟨leRefl, rfl, Iff.rfl⟩`.
     - `liftTwoTvIsLiftOneEnrichment`: its first conjunct is the Dirac case of its second.
   - Fix: keep one lemma, or prove real conservativity, i.e. an `IsScaleDPI` statement over `boolScale` that unfolds to a named Core statement.

8. **Parallel primitives: orthonormal frames and Gram–Schmidt** (duplicate theorem, missed Mathlib) [read]
   - Where: `:930` `orthonormalFrameCardLeDim` vs `Operational.lean:1861` `orthogonalRecordCapacityLeDim`.
   - What: the same statement (an orthonormal family in ℝ^d has at most d members) is proved twice, once via linear independence and once via the Welch bound.
   - Also: `FeatureFrame`, `IsOrthonormalFrame`, `frameProj` and `gramSchmidtResidual` re-create Mathlib's `Orthonormal`, `orthogonalProjection` and `gramSchmidt`, and Operational's own `OrthogonalProjection`.
   - Fix: keep one theorem and build frames on `EuclideanSpace ℝ (Fin d)` with Mathlib's `Orthonormal`.

9. **Parallel primitive: the viability cone** [read]
   - Where: `:978` `ViabilityConeState`, `:1049` `overExpansionBreaksViabilityCone`.
   - What: reserve, floor and burden over ℝ with a linear drain per step, i.e. the real-valued version of Core `Persistence.lean:936` `reserveMarginViableIff` and `:946` `lateMarginBreach`, re-proved from scratch.
   - Fix: state a generic ordered-field `lateMarginBreach` once and instantiate it for both.

10. **Unproved numeric claim in a module docstring, and docstrings pointing at things that do not exist** (docstring wider) [read]
    - `RationalStochasticSlice.lean:40` cites a Z-dephasing "residual violation `+0.022164`". No Lean statement proves it. The supposedly related witness, `QuantumExactSlice.lean:574` `petzDephase2Witness`, only shows that dephasing twice is not the identity on |+⟩.
    - `QuantumExactSlice.lean:318,329` refer to `WriteFootprint`, which is defined nowhere in `Dao`.
    - Fix: delete the number (or prove it), and delete the dangling references.

11. **CHSH "violation" is not proved** (name wider) [read]
    - Where: `QuantumExactSlice.lean:522` `bellChshExactTwoRootTwo` (P3 obstruction).
    - What: it proves Tr(Φ⁺·CHSH) = 2√2 and 2 < 2√2. The docstring says the result exceeds every local-hidden-variable bound, but the bound |S| ≤ 2 for ±1-valued local models is not stated. "Holonomy" in the section header is not earned either.
    - Fix: add the short classical lemma (for a,a′,b,b′ ∈ {±1}, |ab + ab′ + a′b − a′b′| ≤ 2, then average), and optionally the Tsirelson bound.

12. **The quantum slice is disconnected and hand-rolled** (wrong place, parallel primitive) [read]
    - What: `QRoot2I` has no `Ring` or `Field` instance (`:178`, AddCommMonoid only), so every product is a manual `qMat*` call. No proof uses `decide`; all are simp/norm_num/fin_cases, so exact arithmetic buys nothing that `Matrix (Fin 2) (Fin 2) ℂ` plus `Real.sqrt` and norm_num would not give.
    - Also: Operational already has `BaseNormSpace`, `PositiveUnitMap` and `baseSeminormDpi` (an operational state space). Density matrices and Kraus channels are never made an instance of it. The imports of Operational, Probability and RationalStochasticSlice are all unused.
    - Fix: use Mathlib `Matrix`/`kroneckerMap`/`conjTranspose`, and instantiate `BaseNormSpace` for density matrices so that `commutantKrausPreservesLocalPartialTrace` becomes a DPI instance.

13. **Pillar inflation on trivial or cast lemmas** (toy as law) [read]
    - `pauliXZNonCommuting` (P1), `nonCommutingLudersDisturbs` (P1), `commutantDrainBlindToLocalWitness` (P1, a single matrix computation).
    - `intervalOverlapNotSepWitness` (`RationalIntervalSlice.lean:290`, P1): it shows [0,1] and [1/2,3/2] overlap.
    - `ratEtaStarIntervalSound` (`:594`, P2): a two-line corollary.
    - `ratSupermartingaleCheckSound` (`RationalStochasticSlice.lean:489`, P2) and `ratBayesRecoverSound` (`:591`, P2): cast lemmas, with the TV part just DPI after a rewrite.
    - `corrJointNotIndependentProduct` (`:163`, P1): one 2×2 example.
    - Fix: remove these tags; pillars should mark general results.

14. **Synthesis is a mixed file at partly the wrong rank** [read]
    - Sections 1–3 (sequential statistics), 4 (repeated games) and 5 (partial-observation safety) share only `FinDist`.
    - `import Dao.Analysis.Dynamics` is unused.
    - Section 5 uses only `Set`, `OrderHom.gfp`, `Process` and `ViabilityKernel`. On Core's `Gfp` it could live at Rank 0 or in Learning.
    - Fix: split into three modules and drop the dead import.

15. **`@[refines …]` links are partly nominal** [read]
    - `memSelfGenIffPpe` (`:1875`, refines `gfpFixed`) is proved through Mathlib's `OrderHom.gfp`, not Core's `gfpFixed`. Only the side lemma `selfGenSetIffCoreGfp` touches Core's `Gfp`.
    - `winningBeliefIffSafePolicy` (`:2154`, refines `kernelIffGfp`) does not use `kernelIffGfp`; only `winningBeliefClosedLoopKernel` does.
    - Fix: move the tags to the bridge lemmas, or prove the theorems through Core's `Gfp` (see M3).

16. **Three tree semantics in Synthesis** (parallel primitives) [read]
    - `treeExp`/`treeProb` (`:55`), `leafWeight`/`alarmProb`/`expectedStop` (`:817`ff) and `horizonReturn` (`:1603`) are separately recursed expectation operators over `List`-indexed histories.
    - Fix: express `alarmProb` and `expectedStop` as `treeExp` under the stopped kernel `h ↦ if stop h then δ_h else P (act h)`.

17. **The slice checkers are never run and one witness goes the wrong way** [read]
    - `ratCorrCoinWitness` (`RationalStochasticSlice.lean:420`) proves the checker returns `false` by appealing to the real-valued theorem, not by computing. No `decide` evaluation of any checker exists in Lean, so the "computable F5 checker" claim is untested here.
    - Section 1 of that file (mixtures, independence) belongs in Probability.

18. **Missed generality in the T·ε bound** [read]
    - `epsQuotientTStepTvBound` (`:384`) fixes one action `a` for all T steps, although the same proof handles an action sequence `a : ℕ → Act`.
    - It also uses only non-expansiveness of the macro kernel (see M1).

19. **The Ville deflation never states its own ε = 0 case** [read]
    - Where: `:486` `IsDriftBiasedSupermartingale`, `:585`.
    - At η = 0 it is `IsNonnegSupermartingale` and `deflatedProcess = M`. One line, and it would make the "lift" literal.

20. **Projection walls instead of a structure** (elegance) [read]
    - `gatedBirthStrictlyImprovesHeadroom` (`:1166`) returns an 11-fold ∧, consumed as `hGate.2.2.2.2.2.2.2.2.2.1` (`:1529`).
    - Fix: return a structure, or split into named lemmas.

## 3. Strong results to keep as the spine

- **`Synthesis.waldChernoffLowerBound` (`:1267`) with `adaptiveKlChainRule` (`:1076`) and `binaryKlDpi` (`:1224`).** A correct adaptive, horizon-truncated Chernoff-type lower bound E[τ] ≥ kl(1−β̄, ᾱ)/max KL. The chain rule is exact and `passiveVsActiveSeparation` shows the bound is attained.
- **`Synthesis.anytimeVilleInequality` (`:321`) and `anytimeVilleSharpnessWitness`.** A clean stopped-wealth proof on history-dependent finite trees, with a sharpness example. `crossingLeExp` and `biasedWalkCrossingLeRatioPow` give the classical gambler's-ruin bound (p/(1−p))^k as a real corollary.
- **`Synthesis.memSelfGenIffPpe` (`:1875`).** The genuine APS theorem: strategy extraction from a post-fixed set, the converse via Bellman, a proper `Tendsto`-based infinite return, and a one-shot deviation principle.
- **`Synthesis.winningBeliefIffSafePolicy` (`:2154`) with `finiteExecSynthesis`.** The knowledge-subset construction for partial-observation safety games, both directions, plus a terminating finite algorithm.
- **`QuantitativeLift.epsqPushforwardPushKernelTvLe` / `epsQuotientTStepTvBound` (`:314`, `:384`).** The correct one-step defect-plus-non-expansiveness argument. Together with `liftTwoDiracEpsZeroIffCommuting` (`:409`) and `detCopyNatural` (`:214`), this is the true core of the lift.
- **`QuantumExactSlice.commutantKrausPreservesLocalPartialTrace` (`:372`).** The one general quantum statement (for all K₀, K₁ satisfying trace preservation, and all ρ).
- **`RationalIntervalSlice.ratExpPtSound`, `ratLogPtSound`, `ratKlIntervalSound` (`:367`, `:478`, `:616`).** Rigorous enclosures with argument reduction, correctly reusing Mathlib's remainder bounds.
- **`RationalStochasticSlice.ratEpsQuotientCheckSound` (`:449`).** It transfers a decidable rational check to the real T·ε theorem by proof.

## 4. Missing links and mother theorems

- **M1: ε-quotient × Dobrushin.** `Dynamics.lean:633` `dobrushinContraction` already has the uniform-in-time form ρ^t·d₀ + δ(1−ρ^t)/(1−ρ). Joining statement: if every row of the macro kernel has TV contraction ρ, then the T-step deviation is at most ε·(1−ρ^T)/(1−ρ). ρ = 1 gives today's T·ε, and ρ < 1 gives a uniform-in-time bound. This is the natural joint theorem between QuantitativeLift and Dynamics, and today there is none.
- **M2: a drift-deflated Wald–Chernoff bound, the real "η\* phase" theorem.** Under the alternative, the deflated likelihood-ratio e-process has per-step log-growth at most maxKL − log(1+η). So E[τ] ≥ kl(1−β̄, ᾱ)/(maxKL − log(1+η)) when η < η\*. When η ≥ η\*, no test whose alarm is gated by the deflated e-process and that meets the α-guarantee can keep its power bounded away from α. This would join `villeGatedBirthFalseTriggerBound`, `driftExceedsSignalErasesDetectionPower` and `waldChernoffLowerBound` into one statement in which η actually does work, and it replaces the stapled bridge and the numeric "phase witness".
- **M3: one controlled-safety gfp theorem.** For an arena with choices C(x), an admissibility condition Ok(x, c) and successor sets N(x, c): x ∈ gfp(W ↦ {x | ∃ c, Ok x c ∧ N(x,c) ⊆ W}) iff some history-dependent strategy keeps every play inside Ok. Three existing results are instances:
  - APS: x = value vector, c = (α, w), N = {w y}.
  - Belief synthesis: x = belief, c = action, N = the non-empty belief updates.
  - Core `kernelIffGfp`: C a singleton.

  Proving it once over Core's `Gfp` makes both `refines` tags real.
- **M4: a quantitative fibre split, the missing ε-lift of P1.** If tvDist(q_*μ₁, q_*μ₂) ≤ ε, then every q-measurable readout r satisfies |E_μ₁[r∘q] − E_μ₂[r∘q]| ≤ ε·‖r‖∞. So a target whose expectations differ by more than ε cannot be certified through q. At ε = 0 with Dirac laws this gives `FiberSplit` ⇒ `agreeRefutesClosedCert`. Today `zeroTvFiberSplitFloor` (Probability) is only a Bool×Bool instance.
- **M5: exact-scalar reflection.** Make `FinDist` and kernels (and the matrices) generic in a `LinearOrderedField K` with a ring hom into ℝ or ℂ. All the `rat*Sound` and `toComplex*` lemmas then become `map_sum`/`map_mul`, and F5 and F6 are two instances. F7 stays separate as interval enclosures over K.
- **M6: the F7 decision lemma.** Combine `ratKlIntervalSound` and `ratExpIntervalSound` with `driftExceedsSignalErasesDetectionPower`: if the upper end of the KL interval is below the lower end of the log(1+η) interval, the deflated growth is ≤ 0. This would make the η\* bracketing serve its stated purpose.
- **M7: Rank 0 margin, generalised.** One ordered-field `lateMarginBreach`, specialised to Core's Nat version and to `overExpansionBreaksViabilityCone`.

## 5. Not read

- Synthesis `:838–1020` (leaf-weight support and absolute-continuity helpers, `alarmProb` sum identities) and the inner steps of `horizonReturnLeOfUnilateralDev` (`:1752–1800`) were skimmed by statement only. I read the proofs of the theorems that consume them.
- `absHorizonReturnSubLeOfBellman` and `infiniteReturnOfBellman` were read at statement level, with only a partial look at the proofs.
- Everything else in the five files was read in full. In other files I only read what this slice depends on: `FiberSplit`, `quotRel`/`quotRelFunctionalIff` and `realizedQuotientExistsIff` (Core/Observation), Core/SurgicalIntervention up to `horizontalRwIsomorphismIff`, Core/Persistence (`Gfp`, `ViabilityKernel`, reserve/floor), Probability `zeroTvFiberSplitFloor`, Dynamics `dobrushinContraction`, and Operational `OrthogonalProjection` and `orthogonalRecordCapacityLeDim`.