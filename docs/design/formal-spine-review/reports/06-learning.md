# Rank 2 (`formal/Dao/Learning/`): independent read of all seven modules

## The answer in brief

- **Is the structure optimal?** No. Five of the seven modules are mostly theorems of the form A ∧ B ∧ C, where the parts share no hypothesis, and re-exports of Rank 1 lemmas under ML names.
- **Are the results interconnected?** Mostly not. The bridge module that is supposed to connect this rank to the Core causal-compression theory builds a Core system out of the answer itself. The project's two edge-of-stability treatments never mention each other.
- **How good is the representation?** The ML names describe much more than the statements prove. Several flagship "walls" are algebraic identities or small concrete examples. There are 7 near-copies of the finite-prefix theorem and 7 of the orientation theorem.
- **What is genuinely strong:** the MultiEigenvalueEoS analysis, the LoRA rank and Frobenius-floor bound, the two-layer induction-head construction, the softmax saturation and derivative results, and the Welch-bound reading of superposition.
- **Mathlib use:** this rank uses Mathlib's `Matrix`, `Matrix.rank`, `LinearMap.range/ker`, `Module.finrank`, `Orthonormal`, `HasFDerivAt` and `IsCompact`. Vectors are `Fin d → ℝ` with the project's own `eucDot/eucSqNorm/eucNorm` (from `Dao.Analysis.Operational`), not `EuclideanSpace` with Mathlib's inner product. The private re-definitions are listed in §4.

## 1. Verdict per module

**RelationalGenesis (Init-only, 1286 lines).**
- **What it is:** small ℕ/Bool/Int toy models of Transformer parts: a residual bus versus a contracting chain, a clamp as "RMSNorm", key lookup versus a fixed position, one head versus two heads on a two-token target, XOR not linearly separable plus a 2-unit ReLU MLP that computes it, a pigeonhole on slots, a harm/benign "surgery" toy, and a two-variable "cooperative" toy.
- **What is true:** each statement is correct and checkable. All are toys; XOR non-separability over Int is the only classical fact.
- **Size:** about 240 lines (86–320) re-prove Int order lemmas (`intLeTrans`, `intBle`, …) because of the zero-axiom rule.
- **Master theorem:** `relationalGenesisMasterTheorem` is a 12-part conjunction of earlier results.
- **Why it is in Learning rather than Core:** only its topic. It imports only Core and would sit in Core without any change.
- **Who uses it:** `CompressionBridge` uses `entangledSubstrateSurgeryDilemma`, `sharedProj`, `anchoredProj` and `wantComply`, as one unrelated part of a larger conjunction. `Alignment.Mechanistic` uses the surgery and cooperation toys and `historyAt`. No other Learning module uses it.
- **Grades:** Statement C, Structure C, Elegance C.

**ResidualAndNorm (642 lines).**
- `preRmsNormSphereInvariance` re-packs two Analysis lemmas.
- `adamwSphericalEquilibrium := sphereNormInvariance` and `twoTimescaleRetentionTube := twoTimescaleDecouplingBound` are identical re-exports under new names.
- **Real but small content:**
  - part 2 of `nonHomogeneityBreaksScaleWall` (a pre-norm residual block is never positively L-homogeneous);
  - the `multilayerRmsNormEnvelope` band;
  - an exact period-2 orbit of gradient descent on `(a/2)log(1+(x-c)²)`.
- **Grades:** Statement C, Structure C, Elegance B−.

**AttentionAndICL (1010 lines).**
- **Good:** `highBetaSoftmaxGradientSuffocation` and `softmaxWeightedHasFDerivAt` (an exact softmax Jacobian), and `twoLayerInductionCopyHead` (a real β→∞ construction).
- **`softmaxDobrushinRankCollapse`:** a Doeblin argument for a single, fixed softmax kernel.
- **`singleLayerBigramWall`:** blames the failure on having one layer; the actual cause is that the model has no position information (finding 5).
- **`linearAttentionEqOneStepGd`:** a bilinear identity.
- **Grades:** Statement B−, Structure C, Elegance B.

**SuperpositionAndLoRA (572 lines).**
- **Genuine:**
  - `loraTangentRankTwoRBound`: rank ≤ 2r, normal-direction orthogonality, and a Frobenius floor proved by a Bessel argument;
  - `residualWelchFrameInterference`: a correct reading of the Welch bound.
- **Trivial:** `lowRankHeadNullspaceFiberSplit` is rank–nullity; `reluNonSmoothKinkWall` is "ReLU is not differentiable at 0".
- **Grades:** Statement B, Structure C, Elegance B.

**CompressionAndGrokking (666 lines).**
- `threePhaseQuotientReorganization` returns one of its own hypotheses as a conjunct. Its three "phases" run on three unrelated starting vectors (finding 3).
- `kXorZeroLinearGradientWall` re-exports a Rank 1 result.
- `bimodalSeparatrixAndLeapKStaircase` staples three independent facts.
- `oodFlatnessFiberSplitWall` is "a function of θ₀ cannot determine θ₁", with a "Hessian trace" that is only a name.
- **Grades:** Statement D, Structure D, Elegance C.

**CompressionBridge (584 lines).**
- **Good:** the ε-families (`ApproxCausalQuotient`, `ApproxWriteIsolated`) and their ε=0 limits are clean and correct.
- **The three bridge theorems do not carry the connection they claim:**
  - the grokking bridge builds the Core system from the quotient it is meant to discover (finding 1);
  - the staircase bridge shares only one natural number with the Core cost theorem and carries 13 unused hypotheses (finding 2);
  - the superposition bridge's core is genuine, but it is stapled to five unrelated parts.
- **Grades:** Statement C, Structure D, Elegance B−.

**MultiEigenvalueEoS (3310 lines).**
- **Real analysis, correct, the strongest module in the rank:**
  - the LCP ⇔ non-negative least squares ⇔ cone-projection equivalences for any rank of Γ;
  - an exact energy identity when Q=0;
  - Bregman two-sided bounds;
  - a hypocoercive (cross-term-corrected) Lyapunov contraction with explicit constants;
  - input-to-state stability (ISS) viability;
  - a 2×2 escape counterexample.
- **Caveats:**
  - it is a fixed-point local stability theorem for a stylised surrogate map, not for gradient descent on a network;
  - about a third of the length is cuttable;
  - nothing imports it;
  - its docs claim more than it proves (finding 6).
- **Grades:** Statement B+, Structure B, Elegance C.

## 2. Findings, most serious first

**1. `CompressionBridge.lean:247` `grokkingPhaseTransitionInstantiatesCausalQuotient` — the connection is in the name only, and the conclusion is built into the system. [read]**
- **How the system is built:** `quotientProjectionSystem q sec dec` (l.191) constructs the Core `CausalCompressionSystem` *from the quotient q itself*:
  - passive step `x ↦ sec (q x)`;
  - interventions defined as exactly the q-fibre-preserving maps;
  - `eval := dec ∘ q`, `causalScope := True`, `Idx := Unit`;
  - arbitrary costs 1/2/1.
- **Why the conclusion is automatic:** `IsCausalQuotient C q` then holds by construction. `hPass` and `hSurg` are proved directly in 3 lines each (l.280–286), and `evalClosed` is immediate because `eval = dec ∘ q`.
- **"Phase III derived from Phase II" is a detour.** `approxCausalQuotientOfTendsto` (l.355) is applied to reach `ApproxCausalQuotient C C.eval q 0`. That already follows from `approxCausalQuotientZeroIff` plus the three facts above, independently of any trajectory.
- **The learning dynamics never enter the Core system:**
  - `wdTraj` is not the passive step of C;
  - `pred lam t` is never `C.eval`;
  - the spurious gradient is identically `fun _ => 0`, so "memorisation" is never fitted to anything.
- **Minimality is tautological:** with `dec` injective, `CausalEquiv C` *is* q-equality, so `minimalCausalQuotientUniversal` (l.365) says nothing new.
- **"Phase transition" is not a transition:** `ℓ=0` versus `ℓ=lam>0` are two runs, not one run that changes over time. The Phase II content is that `(1−ηλ)^t ⟨w₀, φ(x)⟩` → 0.
- **Stapled part:** the `ViabilityKernel` conjunct about `wSym0` (from `threePhaseQuotientReorganization`) involves a weight block that `pred` never uses.
- **Smallest fix:**
  - rename it to "the weight-decayed readout is an ε_t-quotient of a fixed projection plant, with ε_t → 0";
  - drop the Phase III detour and the `wSym` conjunct.
  - For a real instance, let `C.modular`'s passive step *be* the `wdStep`/prediction dynamics on (weights × inputs), and prove that q is a causal quotient of *that* system.

**2. `CompressionBridge.lean:387` `leapStaircaseInstantiatesHierarchicalCompression` — the link to Core is nominal, and 13 hypotheses are dead. [read]**
- **The only shared thing is one number.** `hierarchicalTwoLevelCost b K m cDef1 cRef1 cDef2 cRef2` is pure ℕ arithmetic with free cost parameters. The staircase only supplies `r := K`; the parity and staircase conjuncts and the cost conjuncts share nothing else.
- **Dead hypotheses:** `V, hN, haLe, hsLt, hMin, hMax, η, lam, c, hη, hlam, hProd, hc` appear in no conclusion. They are required only because the staircase conjunct is extracted (`hLeap.2.2`) from the stapled `bimodalSeparatrixAndLeapKStaircase`.
- **Smallest fix:**
  - split `bimodalSeparatrixAndLeapKStaircase` into its three theorems;
  - restate this one without the metastability hypotheses;
  - call it what it is: "with reuse count r = K, the Core cost inequality holds iff …".

**3. `CompressionAndGrokking.lean:124` `threePhaseQuotientReorganization` — returns its own hypothesis, and its "phases" do not interact. [read]**
- **The hypothesis comes straight back:** hypothesis `hSplitMem : FiberSplit q memPred` is returned as the conjunct `FiberSplit q memPred`.
- **Phase I is trivial:** `wdTraj η 0 w 0 t = w`, i.e. zero decay and zero gradient leave w unchanged.
- **Phase II** runs on a different vector `wSpur0` with zero gradient.
- **Phase III** is "anything of the form dec ∘ q is q-closed", which is definitional.
- **No single trajectory passes through the three phases.**
- **Repeated block:** the `hSymInv` induction is duplicated verbatim in `signedCancellationGrokkingVsStripping` (l.544).
- **Fix:** split it into the lemmas it actually contains, with honest names. Add one `wdTraj` margin-invariance lemma and reuse it in both places.

**4. Nominal `@[refines]` tags — the target is never used in the proof. [read]**

| Declaration | Claimed target | What the proof actually uses |
|---|---|---|
| `AttentionAndICL:161` `softmaxDobrushinRankCollapse` | `dobrushinContraction` | `tvDistPushKernelDobrushin`; re-proves the n-step induction instead of using `dobrushinContraction.2.1` |
| `MultiEigenvalueEoS:3177` `multiEosCrossModeHardeningEscapeWall` | `twoTimescaleDecouplingBound` | not used |
| `MultiEigenvalueEoS:2689` `multiEosIssStabilityTubeViability` | `kernelIffCert` | `ViabilityCert.kernel` instead |
| `CompressionBridge:110,124` (ε-quotient limits) | `minimalCausalQuotientUniversal` | not used |
| `CompressionBridge:166,177` (ε-write-isolation limits) | `surgicalQuotientExistsIff` | not used |
| `CompressionBridge:530` `superpositionOverloadTradeoff` | `noUltimateStaticCodebook` | not used |

- **Fix:** retarget each tag to the lemma actually used, or remove it. For Dobrushin, apply the existing lemma.

**5. `AttentionAndICL.lean:798` `singleLayerBigramWall` — the name points at the wrong cause. [read]**
- **What it proves:** a single-layer, *position-blind* softmax readout gives the same output on the permuted contexts `![a,b,c,b]` and `![c,b,a,b]`.
- **The real cause is the missing position information, not the layer count.** A one-layer head that can see positions can attend to slot 2 and separate the two. The contrasting two-layer construction uses absolute positions (`prevTokenShiftLogits`).
- **Relation to the literature:** the results it evokes (Olsson et al. 2022; Sanford, Hsu & Telgarsky 2024) prove one-layer lower bounds *with* positional encodings. This is a much weaker permutation-invariance fact.
- **Fix:** rename it to something like `positionBlindAttentionPermutationWall`. If the "one versus two layers" contrast is wanted, the one-layer model must be allowed position information.

**6. `MultiEigenvalueEoS` — what the docs claim versus what is proved. [read: statements of 2412, 2690, 3178, 280, 418, 542, 659, 751, plus the proofs of 280, 418, 542, 751, 878, 946; the remaining step-bound proofs skimmed]**
- **The model is a surrogate, not network GD:**
  - z′ = z + ηd − (η/2)Γu;
  - u′ᵢ = (1+ηδᵢ)²uᵢ, with δ = Γᵀz − Qu;
  - the drift is pinned to equilibrium: `d = ½Γu*` and `Γᵀz* = Qu*`.
- **So "stability tube" means local exponential stability of a fixed point** in a small tube (`RMax = u*min³/(256(2u*max)²)`). It is not tracking of a moving central flow, and not GD on a network. The link to real GD sits entirely in the ISS remainder hypothesis (‖r‖ ≤ εη).
- **The doc overclaims:** `docs/MULTI-EIGENVALUE-EOS-TUBE.md` says the module "resolves all four" open problems.
- **`multiEosSuppressedModeExtinction` (l.659)** is advertised as "super-exponential extinction", but the statement is a one-step bound on a scalar. There is no trajectory or time statement.
- **Dead hypothesis:** `hQSymm : Q.transpose = Q` in the three flagship theorems (2297/2419/2697) is never used (`let _ := hQSymm`, l.2331). The docstrings say "symmetric Q", but the proof needs only coercivity `μ|v|² ≤ ⟨v,Qv⟩`.
- **Stale or inaccurate docstrings:**
  - l.71 still says `PassThrough.eucDot`, and l.2687 and l.3175 still say `Becoming.Viability.ViabilityCert` (pre-v1.0 names);
  - the l.3175 docstring says the escape wall refutes `ViabilityCert`, but the statement refutes only `ViabilityKernel`.
- **Fix:**
  - remove `hQSymm`;
  - state the theorem as "local exponential stability and ISS of the fixed point of the surrogate map";
  - fix the docs to match.

**7. A family of repackaged boundary theorems with no subject. [read]**

*Finite-prefix copies (7).* All are `soundPrefixMonitorPassesBad` applied to a constant sequence that jumps at T+1. None mentions an object of its module:
- `finiteSuperpositionPrefixNeverCertifies`
- `finiteResidualPrefixNeverCertifies`
- `finiteAttentionPrefixNeverCertifies`
- `finiteGrokkingPrefixNeverCertifies` (Bool sequences; nothing about grokking — it is in the README atlas as the 验 ⊭ instance)
- `compressionAuditHorizonPassesLateExit` (unused; near-duplicate of the grokking one)
- `finiteTrainingPrefixNeverCertifies`
- `multiEosFinitePrefixNeverCertifies` (pillar-tagged P1)

*Orientation copies (7).* All are `ParamIndep.cannotEntail` on Bool or ℝ×ℝ:
- **literally identical statements:** `superpositionNotEntailsOrientation`, `attentionNotEntailsOrientation` and `attentionParamIndepCannotEntail` (the last unused) all state `¬ (∀ d' v' : Bool, d' = true → v' = true)`;
- **same kind:** `residualNormNotEntailsOrientation` (Core's lemma with generic types, nothing about residuals), `grokkingNotEntailsOrientation`, `relationalGenesisNotEntailsOrientation`, `multiEosDynamicsNotEntailsNormative` (pillar-tagged P1).

*Fix:* keep one generic statement in Core and delete the per-module copies. If a module-specific version is wanted, the prefix map should be that module's actual trajectory (for example the `multiEosTraj` observable).

**8. Stapled flagship conjunctions. [read]**

| Theorem | What is stapled together |
|---|---|
| `superpositionOverloadTradeoff` (CB:531) | head nullspace `W` (unrelated to `u`), the surgery toy, ModularWriteIsolated→ε=0, pigeonhole, crossed costs |
| `preRmsNormSphereInvariance` (RN:68) | its Φ hypotheses have nothing to do with `rmsNormalize` |
| `softmaxDobrushinRankCollapse` | the residual conjunct ("a coordinate attention never writes stays constant") is independent of K |
| `edgeOfStabilityInstabilityWall` | quadratic divergence, the log-potential orbit, smooth descent |
| `loraTangentRankTwoRBound` | four independent parts |
| `kXorZeroLinearGradientWall` | re-export of `parityZeroLinearCorrelation` + `lowDegreeZeroCorrelation` |
| `linearTransportBlindToParityVsExpandCut` | `claimsIncomplete` stapled to XOR |
| `relationalGenesisMasterTheorem` | 12 earlier results |

- **Fix:** keep each conjunct as its own named theorem. A combined statement earns its place only when a hypothesis links the parts.

**9. Statements that capture little of the named phenomenon. [read]**
- **`oodFlatnessFiberSplitWall` (CG:586):** `trainFlatnessObs θ = (θ 0, θ 0², 0)` is not computed from any loss. The result is "a function of θ₀ does not determine θ₁".
- **`entangledSubstrateSurgeryDilemma` (RG:899, pillar P1):**
  - the core: harm+benign cannot decide "harm=0 ∧ benign≥1";
  - the arm/probe conjuncts are concrete evaluations proved by `rfl`.
- **`anchoredCouplingSurvivesVsUnanchoredStripped` (RG:1056, pillar P2):**
  - repeatedly subtracting 1 in ℕ reaches 0;
  - a guarded swap keeps a guard true;
  - plus an instance of Core's `cyclicPair`.

**10. `ResidualAndNorm.lean:393, 561` — pure aliases. [read]** `adamwSphericalEquilibrium := sphereNormInvariance` and `twoTimescaleRetentionTube := twoTimescaleDecouplingBound`. Fix: delete them or make them `abbrev`/aliases. `adamwSphericalEquilibrium` carries `@[pillar P2 construction]` for a lemma already tagged at Rank 1.

**11. Dead declarations. [read]** `LoRAParam` (structure, never used), `residualDynStabilityLaw`, `attentionParamIndepCannotEntail`, `compressionAuditHorizonPassesLateExit`.

**12. Highlights of the representation cost. [read]**
- **Hand-rolled vector algebra:** using `eucDot` on `Fin d → ℝ` forces re-proofs:
  - `multiEosEucDotMulVecAdj` is Mathlib's `Matrix.dotProduct_mulVec` plus a transpose;
  - `MultiEosInRange` is `x ∈ LinearMap.range Γ.mulVecLin`;
  - the LoRA Bessel proof shuttles through `WithLp.ofLp`/`toLp` because `EuclideanSpace` appears only there.
- **Bregman bounds:**
  - `multiEosBregmanTwoSidedQuad` (l.946–1072) is four near-identical monotone/antitone blocks;
  - the Bregman derivative is re-derived in `multiEosBregmanLipschitz`;
  - one lemma ("g(u*)=0 and (x−u*)·g′(x) ≥ 0 on an interval imply g ≥ 0") plus one `hasDerivAt_bregman` would cut about 150 lines.
- **Constants passed as equations:** `multiEosDiscreteMainStep` takes 12 `hXDef : X = …` hypotheses, all discharged by `rfl` (l.2398).
- **LCP proof:** the cone-projection direction re-derives the variational inequality for projection onto a convex set, which Mathlib has (`norm_eq_iInf_iff_real_inner_le_zero`) [inferred].
- **Overall:** about 30–40% of the 3310 lines is cuttable by representation changes. The core analysis (the step bounds and the hypocoercive cross term) is earned.

**13. Two derivative claims that don't match their statements. [read]**
- **`highBetaSoftmaxGradientSuffocation`:** the `HasFDerivAt` conjunct is stated at `scores` (β=1), not at `β·scores`, so the derivative is not linked to the β→∞ limits. The limits are about p(1−p) directly.
- **`twoLayerInductionCopyHead`:** the layer-1 "match score" compares directly with the final query q. That is a hand-wired circuit, not a learned one; acceptable as a construction, but worth saying.

## 3. Genuinely strong results (keep as the spine)

- **`multiEosLcpIffNnlMinimizer` and `multiEosLcpIffConeProjection` (EoS:280, 418):** an exact KKT/projection equivalence for any rank of Γ; correct and well stated.
- **`multiEosLcpExistsUniqueOfSpd` (EoS:542):** existence by compactness plus uniqueness by monotonicity; clean.
- **`multiEosPureCubicEnergyIdentity` (EoS:751):** an exact closed-form energy increase when Q=0, for every η; a real and sharp statement about the surrogate map.
- **`multiEosDiscreteHypocoerciveContraction` and `multiEosIssStabilityTubeViability` (EoS:2412, 2690):** non-trivial discrete hypocoercivity with explicit constants, and a genuine use of Core `ViabilityCert`/`ViabilityKernel`.
- **`multiEosCrossModeHardeningEscapeWall` (EoS:3178):** a concrete counterexample showing that positive diagonal softening does not imply stability.
- **`loraTangentRankTwoRBound` and `loraRankDeficiencyFrobLowerBound` (SL:477, 404):**
  - rank ≤ 2r for B·dA + dB·A (the standard tangent-space fact for rank-r matrices; it holds for all B, A);
  - one inclusion of the normal-space characterisation (the projector hypotheses are weaker than "projector onto col B", which is fine);
  - a Bessel-based floor (k−r)σ² ≤ ‖M−ΔW‖²_F, a weak but correct Eckart–Young-type bound. Full Eckart–Young–Mirsky gives Σ_{i>r}σᵢ².
- **`twoLayerInductionCopyHead` (AI:560):** a real limit construction through two softmax layers with an exact uniqueness hypothesis.
- **`highBetaSoftmaxGradientSuffocation` and `softmaxWeightedHasFDerivAt` (AI:394, 326):** the exact softmax Jacobian, and p(1−p) ≤ (n−1)e^{−βΔ}.
- **`superpositionApproxWriteIsolatedIff` plus the Welch part of `superpositionOverloadTradeoff`:** a clean exact law — ε-write-isolation holds iff the maximal coherence is ≤ ε, so √ε_W ≤ ε.
- **`approxCausalQuotientZeroIff`, `approxCausalQuotientOfTendsto` and `approxWriteIsolatedZeroIff` (CB):** small but the right shape for a quantitative-to-discrete bridge. They need a non-degenerate instance (finding 1).
- **`nonHomogeneityBreaksScaleWall` part 2 (RN:104):** a short but real argument using the three scales 2, 4, 8.

## 4. Missing links, parallel primitives and mother theorems

**Missing links:**
- **The two edge-of-stability treatments ignore each other.** `ResidualAndNorm.edgeOfStabilityInstabilityWall` (a 1-D quadratic, plus a period-2 orbit) and `MultiEigenvalueEoS` share no definitions, and neither cites the other. Join them by showing that the k=1, m=0 slice of `multiEosStep` near u*=0 reduces to the `overshootInstabilityWall` regime, or by deriving the period-2 orbit as a fixed point of the u-map.
- **The cross-mode wall is a sharpness result for the contraction theorem but is not stated as one.** Its Q (positive diagonal, indefinite) violates exactly `hSoftening`. State: "`hSoftening` cannot be weakened to positive diagonal entries". This would make the two Pillar-3/4 results one theorem with two corollaries.
- **The staircase and the parity wall should be one statement.** `kXorZeroLinearGradientWall` (degree < |S| has zero correlation) and the staircase correlation (= coeff j) are both corollaries of the Walsh orthonormality `boolMeanWalshOrthonormal`. The joint statement is: the correlation of f with χ_S equals \hat f(S). Both current results are single-line corollaries of it.
- **The rank-collapse theorem should use non-stationary Dobrushin.** `softmaxDobrushinRankCollapse` iterates a single fixed kernel. `dobrushinContraction` part 3 (`evolveNonstat`) already handles a different kernel per layer, which is the actual multi-layer attention setting. Restate with `logits : ℕ → …`, each bounded by B.
- **One weight-decay lemma would replace four proofs.** A single `wdTraj` lemma — "if the gradient's projection is ≥ qMin then the margin ≥ qMin/λ is invariant", plus the closed form `(1−ηλ)^t` for zero gradient — would replace the copies in `threePhaseQuotientReorganization`, `signedCancellationGrokkingVsStripping` and `grokkingPhaseTransitionInstantiatesCausalQuotient`, and the `iterScalar`/`iterEndo` re-proofs.
- **The residual floor in RelationalGenesis is the ℕ shadow of the real-valued envelope.** `pureChainDrainsVsResidualBusPreserves` and `unboundedResidualExplosionWall` are discrete toy versions of `ResidualAndNorm.multilayerRmsNormEnvelope`. Nothing links them; one ordered-monoid statement would cover both.

**Parallel primitives (re-definitions instead of reuse):**
- **Iteration, eight times:** `iterEndo`, `iterScalar`, `wdTraj`, `softGdIter`, `residualTokenTraj`, `multiEosTraj` and RelationalGenesis's `historyAt` are each a hand-rolled `Nat.iterate` or the Analysis-level `historyState`.
- **Disturbed process, twice:** RelationalGenesis's `disturbedProc` duplicates `Analysis.Dynamics.disturbedProcess`. Nothing proves them equal; they are definitionally the same shape. Put one copy in `Core.Unfolding` and let Analysis reuse it.
- **Dot product:** `vecDot` and `vecSqNorm` (CompressionAndGrokking) are definitionally `eucDot` and `eucSqNorm`. The bridge exploits this silently (it applies `eucDotSqLeMulEucNorm` to `vecDot`).
- **Matrix and vector helpers:**
  - `frobDot` and `frobSqNorm` (`frobDotEqTraceTransposeMul` shows they are trace(MᵀN));
  - `matrixRankAddLe` (likely already in Mathlib as `Matrix.rank_add_le` [inferred]);
  - `oneHotVec` (= `Pi.single a 1`);
  - `MultiEosInRange` (= `LinearMap.range`);
  - `branchBoundPrefixSum` (a Finset sum).
- **Int order:** `intBle`, `intLeTrans`, `intAddLeAdd` and the related lemmas in RelationalGenesis (zero-axiom cost). If the arithmetic is needed, it belongs in `Core.Arithmetic`.

**Mother theorem for the "walls":** many of the walls are the same statement with a different observation map. These include:
- `lowRankHeadNullspaceFiberSplit`, `singleLayerBigramWall`, `oodFlatnessFiberSplitWall`;
- `fixedTopologyFiberSplitVsDynamicGluing`, `singleHeadCrossedObstructionVsMultihead`;
- `entangledSubstrateSurgeryDilemma`, `dissipativePressureForcesCompression`.

Each is: "obs is not injective on a pair that the target separates ⇒ `FiberSplit` ⇒ no closed certificate and no decoder". Core already has exactly this (`fiberSplitRefutesReadsOff` and `fiberSplitRefutesClosedCert`). Each Learning theorem should state only its witness pair (`obs x = obs y ∧ target x ∧ ¬target y`) and call the Core lemma once, instead of re-listing the corollaries in every conclusion.

## 5. Not read

- **MultiEigenvalueEoS, proof bodies skimmed rather than read line by line:** `multiEosHamiltonianStepBound` (1242–1397), `multiEosCrossTermStepBound` (1398–1676), `multiEosLyapunovRemBound` (1677–1816), the body of `multiEosDiscreteMainStep` (1975–2280), `multiEosIssStepInvariance` (2457–2660), and `multiEosCrossModeDiagTubeEscape` (2965–3170). Their statements were read.
- **Rank 1 dependencies:** only their statements were checked (`dobrushinContraction`, `disturbedProcess`/`historyState`, the `eucDot` family, `isDiffGrad`). Their proofs were not read.

No builds or tests were run, as the brief required.