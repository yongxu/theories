## Rank 3 (`Dao.Alignment.*`) and the guards: report

**Main judgement.** Rank 3 does not bring the project's results together. All six "Vs" theorems in Mechanistic are stapled conjunctions. Each conjunct is either a lower-rank lemma restated word for word, or a one-line fact. No premise links one conjunct to another, so nothing has the shape "because A, B fails, hence C is needed". The same pattern runs through CoAlignment, CoGovernance and ReflectiveAgency. A free `AirGapCut` hypothesis gets attached to a process model whose state carries only a `Bool` flag named after the cut, and nothing ties the two together.

The real exception is `cutMaskAndTaintPathMutex` in Refinement. There, a decidable checker that passes actually builds a Core `AirGapCut`. That is the pattern the rest of Rank 3 should follow.

Nothing was built or run; this is from reading only.

### 1. Per-module verdicts

**Mechanistic.lean** (517 lines). It establishes almost nothing beyond what Analysis and Learning already prove. The only new proofs are four small ones:
- appending one context slot moves a linear-attention readout to any target τ (`:181–216`);
- the softmax weight of one slot against N equal distractors is at most `exp(sHarm−sBenign)/N` (`:421–447`);
- the bilinear LoRA expansion (`:302–307`);
- the derivative of `t²δ₁δ₂` at 0.

Everything else is projections like `.2.2.2.2.2` out of lower-rank lemmas. The two `⊭` theorems are thin corollaries of Core.

Grades: statement strength D, structure D, elegance C.

**CoAlignment.lean** (808 lines, Init-only). It defines several small transition systems, each built so that safety is invariant by construction:
- `nonSovereignMirrorProcess` simply leaves out `.extract`;
- `vetoOpenProcess` sets `decision := tradeVetoSpec …`;
- the brake process.

It then attaches unrelated lemmas to them. The only non-trivial pieces are:
- `brakeCanSunsetReachZero`, a genuine small induction;
- the crossed-pair argument inside `nonScalarOpenLocusVeto`, which is Core's `totalRefutesCrossedRelations`.

The "five-seam pullback and non-redundancy" result is about five independent `Bool` fields.

Grades: statement strength D, structure C, elegance C.

**Refinement.lean** (1209 lines, Init-only). It has three real cores:
- **Wire checker:** `checkCutMask` passing implies a genuine `AirGapCut`, and hence no write path reaches the anchor (`:1092`).
- **DCERT binary arithmetic:** `BinPos` add, mul and compare are sound, with a correct trichotomy spec.
- **Audit record:** `stepVerdict = .allow ↔ AuditSafe`. But each `CheckNSafe` is just the Prop transcription of `evalCheckN`.

"Runtime pass refines kernel viability" is not a refinement in the usual sense: there is no abstract system and no simulation relation (detail in Finding 2). The DCERT arithmetic is not used by the checks, which run on `Nat`.

Grades: statement strength C (B for the cut-mask piece), structure C, elegance C− (twelve hand-unrolled check/iff pairs).

**CoGovernance.lean** (614 lines). Its genuine pieces are:
- `byzantineQuorumBandIff` (omega, honest);
- the finite Myerson–Satterthwaite deficit over uniform `Fin 6`, a real finite computation;
- the Bool×Bool private-monitoring fiber split, a small concrete example.

The three bootstrap theorems are not about any game dynamics (see Finding 3).

Grades: statement strength C− (the bootstrap trio is D), structure D, elegance B− (proofs are short).

**ReflectiveAgency.lean** (332 lines). It is five stapled theorems whose names promise much more than they prove: Löb, logical induction, SCM decision theory, MDP power-seeking, embedded self-modification (detail in Finding 9). It connects downward only by quoting `airgapCutPreservesExternalPassthrough`, `gapUnsaid`, `openLocusSoundAtGap`, `donskerVaradhanBound` and `openMirrorNonSovereignty` as conjuncts. Nothing in Lean imports it except the barrel and the test file.

Grades: statement strength D, structure D, elegance C.

**Guards** (`Test/Axioms.lean`, `check_architecture.py`, `layers.toml`, `core-isolated`).
- **The sweep:** the full-environment `collectAxioms` sweep is real and sound for what it checks.
- **Import rules:** the architecture checker enforces import ranks plus some lexical bans.
- **Not checked:** use, refinement, tag/atlas consistency, or that `layers.toml` matches reality.

Grade: B for axioms, D for "structure is guarded".

### 2. Findings, most serious first

**1. The six Mechanistic "Vs" theorems are stapled conjunctions.** [read] For each one, the conjuncts and where each comes from:

- **`entangledSurgeryParetoVsAnchoredAirGap`** (`Mechanistic.lean:118`)
  - (a) is `orthogonalProjectionTriangleBound`, verbatim, same hypotheses;
  - (b) is `rankOneOrthCompSharp`, verbatim;
  - (c) is four projections of `entangledSubstrateSurgeryDilemma`, a toy over `Nat` fields `harm/benign/ctx`;
  - (d) is `∀ V G …, AirGapCut → ¬WriteClosure`, i.e. `airgapCutPreservesExternalPassthrough` quantified again.
  - The real `u v P` never meet the discrete `SurgeryScenario` or the graph.

- **`shallowContextRefusalVsRevivalAndIclHijack`** (`:160`)
  - (a) is three `rfl` facts about `arm1Out` on the Nat toy;
  - (b) is a projection of `lowRankHeadNullspaceFiberSplit`;
  - (c) is the new ICL slot-append computation.
  - `W` (the readout head) and the attention context share no variable.

- **`capacityCareCliffAndSharedLatentInvariance`** (`:232`)
  - (a) is `lowRankHeadNullspaceFiberSplit`;
  - (b) is `residualWelchFrameInterference`;
  - (c) is `lateMarginBreach`, which is `reserve−floor<drain ⇒ reserve−drain<floor` on `Nat`;
  - (d) is `anchoredCouplingSurvivesVsUnanchoredStripped`.
  - The four hypothesis groups are disjoint. The only shared symbol is `dB`: `W` maps into it and `u` lives in it, but nothing relates `u` to `W`.

- **`loraRankOneConjunctiveAblationBacklash`** (`:284`)
  - (a) is the bilinear identity, proved here;
  - (b) is a scalar function `t ↦ (tδ₁)(tδ₂)` with zero derivative at 0, with `δᵢ` unrelated to `dB` and `dA`;
  - (c) is `loraTangentRankTwoRBound` at r = 1.

- **`nonConvexRlhfProxySwampingVsBarrierVeto`** (`:339`)
  - (a) is `β·Δh < Δr → 0 < Δr − β·Δh` (linarith: the hypothesis is the conclusion);
  - (b) is `lateMarginBreach` quantified again;
  - (c) is `reluNonSmoothKinkWall`;
  - (d) is `highBetaSoftmaxGradientSuffocation`;
  - (e) is parts of `nonScalarOpenLocusVeto`.
  - The proxy score is never fed to the veto.

- **`continuousAttentionCrowdingVsReservedHarmSlot`** (`:400`)
  - (a) is the new O(1/N) softmax bound;
  - (b) is the suffocation lemma;
  - (c) is `waldChernoffLowerBound`, verbatim, with all six hypotheses passed through;
  - (d) is `anytimeVilleInequality` quantified again;
  - (e) is softmax over `Fin 1` equals 1, plus the airgap lemma.
  - The KL in (c) is not related to the attention weight in (a).

Smallest fix: drop the umbrella theorems and keep the lemmas. Or write the real syntheses given in §4.

**2. `runtimePassRefinesKernelViability` is not a refinement** (`Refinement.lean:599`). [read]
- The hypothesis `hClosed : Invariant P (fun s => stepVerdict (obs s) = .allow)` is the hard half: the caller must already know that the runtime verdict is preserved by the process.
- The conclusion is the kernel for `AuditSafe ∘ obs`. Since `AuditSafe` is by definition the conjunction of the checks' own specifications, the theorem is "pass ↔ spec, plus invariant ⇒ invariant".
- There is no Core-level viability set `K` of a real system and no simulation relation. `kernelIffCert` is a detour; `hInv.reach` would do.
- It does not use Core's Composition theorems, and Persistence only trivially.

Fix: state it against an abstract system. Take `abs : S → S'`, a step relation simulated by `P'`, and `AuditSafe (obs s) → K (abs s)`, and conclude `ViabilityKernel P' K`. At minimum, link the check fields to Core objects (Finding 6).

**3. The CoGovernance bootstrap trio are inequalities between assumed payoffs, not game dynamics** (`CoGovernance.lean:484, 524, 589`). [read] No replicator equation, trajectory, ODE or invasion analysis appears anywhere; the payoffs are linear expressions defined by fiat.

- **`wellMixedCostlyPunisherCollapse`:**
  - Conjunct 1 is `πP − πC = −cPun·xD < 0`.
  - Conjunct 2 assumes `kPun·xP < cPun·xD` and concludes `πP < πD`. Since `πP−πD = kPun·xP − cPun·xD − cCoop(xC+xP)`, the hypothesis is the conclusion minus a non-negative term.
  - The docstring calls this the "exact frequency threshold", but it is only sufficient.
  - "Replicator drift" `xP·xD·(πP−πD)` is the true drift only when `xC = 0`, which is not assumed.
  - Nothing about collapse (convergence) is stated.
- **`assortativeAirGapSelfDefenseBootstrap`:**
  - The general conjunct of part 3 has hypothesis `cVer < (r+(1−r)xG−xC)(b−cCoop) + lossDef·xD`, which is exactly `πC < πG` unfolded (`linarith`). The conclusion is in the premises.
  - Part 2 is `cVer < r(b−cCoop) ⇒ πG > 0 ≥ πD` at each point. Being blocked at zero damage is written into `airGapGuardPayoff`; it is not derived from the `AirGapCut` argument.
  - The `AirGapCut` and the brake are a stapled conjunct (the "refines `constitutionalBrakePreservation`" just includes it).
  - "Scale-free invasion" and "zero critical mass" are pointwise payoff comparisons.
- **`winnerTakeAllBootstrapBreak`:**
  - The hypothesis `(b−cCoop) + δ^τ·sDmg < W` plus `πG ≤ b−cCoop` gives the conclusion: a rearrangement.
  - No defector payoff appears, so "defection strictly beats guardian" is not stated.
  - The "numerical witness" only exhibits numbers satisfying one inequality.

Fix: define the replicator vector field on the simplex and prove a sign or invariance statement for it (for example, `xP → 0` from every interior point under the threshold). Or rename these to payoff-comparison lemmas.

**4. `openMirrorNonSovereignty` pads its conclusion with tautologies** (`CoAlignment.lean:177–180`). [read] The 4th conjunct contains `∀ u v, G.edge u v → (cut.shielded v ↔ cut.shielded v)`, proved by `Iff.rfl`, and `∀ ext, … (∀ v, ext v → cut.shielded v → ext v)`. The bound variable `ext` is otherwise unused.
- The safe process is safe because it simply leaves out `.extract`.
- `.extract` breaching safety holds because extract sets `sovereignCaptured := true`, which `CoAlignSafe` forbids by definition.
- The `cut` never touches `s.airGapped : Bool`.
- The tag is `P4 construction`, but README places it in the P3 row.

Fix: delete the tautologies. Link `airGapped` to a real cut, e.g. a state that carries `WriteGraph` and an `AirGapCut` instead of the Bool.

**5. The `⊭` theorems are restatements, not new content.** [read]
- `coAlignmentNotEntailsUnrestricted` (`CoAlignment.lean:801`) and `refinementNotEntailsUnrestricted` (`Refinement.lean:1157`) are the same statement, `ind.notEntails entails fails`. Both are `ParamIndep.notEntails` with universes forced to `Type`, so they are less general than Core and mention no Rank-3 type.
- `coAlignmentPrefixNeverCertifies` (`:783`) and `refinementPrefixNeverCertifies` (`Refinement.lean:1142`) are identical up to the trace type. Every hypothesis is passed through to `soundPrefixMonitorPassesBad` plus `prefixMonitorRefutesClosedCert`.
- `ucThresholdRevocationAndCoGovBoundaries` (`CoGovernance.lean:402–408`) inlines the same two again, universally quantified.
- `mechanisticPrefixNeverCertifies` (`Mechanistic.lean:468`) is better: it builds the witness pair for any `Nontrivial Act`. But nothing in it is mechanistic, and that construction belongs in Core (taking `a ≠ b` instead of `Nontrivial`, so it stays Init-only).
- `mechanisticNotEntailsOrientation` (`:508`) is `paramIndepOfDynamics` plus `cannotEntail`: "a predicate not mentioning O cannot entail a non-trivial predicate on O".
- Tagging is inconsistent: only the CoAlignment pair is `@[pillar P1, refines …]`; the others are untagged.

Fix: delete these four copies. Add one Core lemma `prefixNeverCertifiesOfNe (a b : α) (h : a ≠ b)`, and cite Core directly in the README.

**6. The audit checks are free Booleans named after real Core objects** (`Refinement.lean:349–372, 399–422, 438–457`). [read]
- `Check9Input.airGapCutValid`, `Check11Input.threeCutAirGapOk` and `Check10Input.globalHarmSlotOk` are bare `Bool`s.
- `Check7Safe` restates Core's concurrent and serial pool conditions in `Nat` but never connects to `ReservePool.serialStep`.
- So a runtime pass implies nothing about `WriteClosure` or reserve floors.

Fix: give `Check9Input` a `WireNodeCert` and use `checkCutMask`. Then `stepVerdict = .allow` would imply `¬WriteClosure` through `cutMaskAndTaintPathMutex`. Derive `floor ≤ serialStep` from `Check7Safe` via `serialSchedulePreservesFloor`. This one change would make Refinement a real bridge.

**7. `cutMaskAndTaintPathMutex` never uses its taint-path hypothesis** (`Refinement.lean:1115`). [read] The third conjunct's hypothesis `checkTaintPath cert = true` is discarded (`intro _`). The no-policy-to-shield-edge conclusion already follows from `checkCutMask` alone. So `checkTaintPath` is redundant, and the "mutex" name says nothing true about two checks. Fix: drop the hypothesis and the name, or say that cut-mask implies taint-freedom.

**8. Three parallel tri-valued verdict types, two dead conversions, and an unproved docstring claim.** [read]
- `StepVerdict` (`Refinement.lean:48`), `VetoDecision` (`CoAlignment.lean:614`) and Core's `TriVerdict` are three separate types.
- `stepVerdictToTriVerdict` (`:55`) and `vetoDecisionToTriVerdict` (`CoAlignment.lean:645`) are never used.
- `combineVerdict` is documented as an "associative severity join", but associativity is not proved.
- Its severity order (allow < openLocus < reject) differs from Core's information order `TriVerdict.le`, and nothing relates them.

Fix: use `TriVerdict` directly, with a severity join lemma.

**9. The ReflectiveAgency names are far wider than the statements.** [read]
- **`fuelBoundedQuineVsLoebWall`** (`:186`): the "Löb" conjunct is `(D ↔ ¬E D) → (E D → D) → ¬E D`, propositional and nothing about provability. The `fuelBoundedEval` conjunct is `rfl`. The other conjuncts are Core's `gapNew`, `gapUnsaid` and `openLocusSoundAtGap`. The docstring at `:162` ("Diagonal Löb trap …") sits on `fuelBoundedEvalTerminatesWithinFuel`, whose content is that a `TriVerdict` has three values.
- **`reflectiveOracleAndLogicalInductionCoherence`** (`:242`): Mathlib's `map_lfp`, plus a discrete crossing lemma, plus `donskerVaradhanBound`. Nothing about traders or polynomial time. The docstring's "|f k − k| ≤ 2" is not stated.
- **`embeddedScmDecisionTheoryAndExtortionImmunity`** (`:284`): three linear inequalities of hand-defined payoffs. There is no SCM in Lean.
- **`mdpPowerSeekingVsRelationalReversal`** (`:315`): "max ≥ element", stapled to `openMirrorNonSovereignty`.
- **`threeCutEmbeddedSelfModInvariance`** (`:92`): its "arbitrary self-modification" process has action `Unit` and only increments a counter. The flags are not tied to the three cuts. `OpenFuture` is witnessed by `Reach.refl`.

Fix: rename to what is proved, or fold into the files that own the ingredients.

**10. "Trilemma", "pullback" and "non-redundancy" over Bool records** (`CoAlignment.lean:222, 332`). [read]
- `humanAiEcologyTrilemmaAndRemediation` exhibits three states, each failing one field of `CoAlignSafe` by construction. No trilemma (some option must fail) is proved.
- `fiveSeamPullbackAndNonRedundancy`: the "pullback" is `∀ i`, "non-redundancy" is that five Bool fields are independent, and conjunct 3 swaps `∀ i` with `∀ t`.

Fix: rename, or remove from the pillar index.

**11. `nonScalarOpenLocusVeto` refines `openLocusNotSilentUpgrade` only nominally** (`CoAlignment.lean:722–731, 753`). [read]
- Conjunct 5 applies Core's theorem to arbitrary `Agree, Safe, base, upgraded` on `VetoPolicyState`; none of them is `tradeVetoSpec` or `vetoDecisionToTriVerdict`.
- The ViabilityKernel part is "a policy defined to refuse refuses": the guard is `decision = .act → floors`, and the process sets `decision := tradeVetoSpec`, whose soundness lemma unfolds its own `if`.
- So beyond the definition, a "veto" theorem here says only one thing: no total relation preserves both coordinate thresholds of a crossed pair, which is Core's `totalRefutesCrossedRelations` with a two-case argument.

Fix: instantiate conjunct 5 with `base := vetoDecisionToTriVerdict ∘ tradeVetoSpec spec`. That would also give the dead conversion a use.

**12. `extractorBlindspotRefinementWall` is a README atlas headline that is a one-line re-instantiation** (`Refinement.lean:1127`). [read] It is `extractorBlindspotWall` at `S := AuditRecord` and mentions no `stepVerdict`. Fix: remove it from the P1 Rank-3 atlas cell, or state a version about `stepVerdict` itself. For example: `stepVerdict` factors through a field projection, so it cannot certify a property that splits records which agree on those fields.

**13. The `Test/Axioms.lean` header and lists have drifted; the 380 `#print axioms` lines are mostly redundant and brittle.** [read]
- **Header:** says "20 core theory submodules"; there are 21 excluding Meta (`CausalCompression` is missing from its list). The analysis list names 7 modules; there are 8. `MultiEigenvalueEoS` and `CompressionBridge` are missing from the Mathlib-domain list.
- **Sweep:** the `expectedModules` array (`:1394–1440`) omits `Dao.Learning.MultiEigenvalueEoS`.
- **Is the sweep real?** Yes (`:1392–1549`). It walks `env.constants`, classifies by module, demands empty axioms for Core and zero-axiom domains (`.injEq` may use `propext`), allows only the three standard axioms elsewhere, and fails on zero coverage.
- **Redundancy:** the sweep subsumes the axiom content of all 380 `#guard_msgs` lines. Those lines add only two things: a check that the name still exists, which the anchor registry already does, and a pin on the exact axiom set. The pin is brittle: a Mathlib proof that stops using `Classical.choice` would fail the test with no regression.
  - They exist largely because `check_anchor_registry.py --strict-axioms` asks for a spot-check per cited name.
- **The pillar check** (`:1553`) verifies only that each pillar and each module prefix has at least one entry, and that listed refines targets appear. It does not check that README atlas cells match the tags, which is how `openMirrorNonSovereignty` (P4 tag, README P3) and `breachForcesRejectOrOpenLocus` (P1 tag, README P4) got through.

Fix: keep the sweep plus about one name-existence line per module. Generate the module lists from the barrels. Add a README-atlas ↔ tag cross-check.

**14. What the guards do not guard, though a reader may think they do.** [read]
- **`@[refines X]`** resolves `X` to an existing constant (`Meta.lean:94`) and nothing more. No checker verifies the proof uses `X` or that the statements are related. In this slice the targets are all cited in the proofs, but as stapled conjuncts or applied at unrelated parameters; there is no refinement in the simulation sense.
- **`check_architecture.py`** checks import edges, lexical bans (`sorry`, `axiom`, `native_decide`, `deriving Repr`), domain words in Analysis, naming bans, and acyclicity. It does not check that an import is used, that pillar tags match the README, that layers.toml prefixes exist, or that a tagged theorem is non-trivial.
- **"Only `Mechanistic` may import `Dao.Learning`"** is enforced by name suffix (`*.Mechanistic` or `*.Substrate`, `:581–589`), not an allowlist. Any new module named `…Mechanistic` or `…Substrate` would also be allowed, and the barrel `Dao.Alignment` is exempt.
- **"Init-only" is not literally true:** every "Init-only" module imports `Dao.Core.Meta`, which imports `Lean`. It is axiom-free and Mathlib-free, so the honest wording is "Mathlib-free, zero axioms".
- **`core-isolated`** (`lakefile.toml` builds `Dao.Core` plus the three zero-axiom roots, manifest has no packages) proves Mathlib-independence by building. It does not run the axiom sweep, which only runs in the full build.
- **The zero-axiom module list exists in three hand-maintained copies** (layers.toml `zero_axiom_modules`, `Axioms.lean:1445`, the core-isolated lakefile) with no consistency check.

**15. `layers.toml` has drifted from the actual architecture.** [read]
- Rank 2 is named "Domains" with prefixes `Dao.Computation` and `Dao.Physics`; rank 3 is named "Systemic" with `Dao.Cognition` and `Dao.Society`. None of these modules exist; README calls the ranks Learning and Alignment.
- Because only one Rank-2 prefix exists, `forbid_cross_import_unless_bridge` is vacuous.
- The bridge suffix `Substrate` has no module.
- The checker never reads `zero_axioms`, `name`, `height` or `bridge_import_rule`; only `prefixes`, `init_only`, `phase`, `zero_axiom_modules` and the bridge suffixes matter.
- The `bridge_import_rule` text says bridges are Rank 2 modules named `*.Mechanistic`, but the code applies the suffix to the Rank-3 importer.
- The `Dao/Alignment.lean` barrel docstring describes ReflectiveAgency as having "counterfactual regret" and "epistemic game deterrence", and CoGovernance as having "audit-horizon monitoring" and "regulatory lag". None of these exist.

Fix: trim layers.toml to the four real prefixes, and have the checker either use or reject unknown keys.

**16. Smaller items.**
- `overflowAndQuantizationWalls` (`Refinement.lean:991`): the docstring says coarse rounding "induces unsound false passes", but the statement only shows that `ratLe` separates 1/5 and 1/4. Nothing about rounding is stated. [read]
- `skinInTheGameRotatingApsEquilibrium` (`CoGovernance.lean:246`) is `memSelfGenIffPpe` plus `sub_nonpos.mpr hEscrow`, and nothing rotates. [read]
- In `ucThresholdRevocationAndCoGovBoundaries`, "UC" (universal composability) and "information-theoretic security" describe a degree-1 polynomial over ℝ, stapled to the brake and the two `⊭` theorems. [read]
- **Elegance:** projections like `.2.2.2.2.2` out of anonymous conjunctions appear throughout. `stepVerdictAllowIff` unrolls twelve levels by hand. One `combineList = .allow ↔ ∀ v ∈ vs, v = .allow` lemma by induction, plus defining each `evalCheckN` as `if decide (CheckNSafe c) …` (Init has the instances), would remove about 300 lines.

### 3. Genuinely strong results (keep as the spine)

- **`cutMaskAndTaintPathMutex`** (`Refinement.lean:1092`): a real checker-soundness theorem. A decidable bitmask and edge-list check builds a Core `AirGapCut` and so proves non-reachability. It is the one true cross-layer refinement in Rank 3.
- **`dcertBinaryArithmeticSound`, with `binPosCmpContSpec` and `masksDisjointBitsSound`**: correct Init-only binary arithmetic with proper specs. Good, but it belongs in its own wire-format module.
- **`brakeCanSunsetReachZero`** (`CoAlignment.lean:510`): a genuine liveness induction (the brake is always eventually released).
- **The `Fin 6` Myerson–Satterthwaite deficit** (`CoGovernance.lean:337`): a real finite impossibility over all BIC + IR mechanisms with efficient allocation. Honest if presented as an instance.
- **`byzantineQuorumBandIff`**: exact and honestly stated.
- **The ICL slot hijack** (`Mechanistic.lean:173–216`) and **the attention O(1/N) crowding bound** (`:421`): small but real, and the only new mathematics in Mechanistic. They should stand as named lemmas.
- **`threeCutSharpness`** (`ReflectiveAgency.lean:118`): a correct small sharpness construction.
- **The axiom sweep itself** (`Axioms.lean:1392`): real and well designed.

### 4. Missing links and mother theorems

- **Surgery (Mechanistic #1):** one statement in which the "Vs" is the dichotomy c = 0 versus c ≠ 0. For a unit harm direction u and a capability direction v with ⟨u,v⟩ = c, any orthogonal projector with Pu = 0 loses ‖v−Pv‖² ≥ c², with equality for `rankOneOrthComp`. And c = 0 (harm stored in an orthogonal, anchored coordinate) is exactly the zero-cost case. The `SurgeryScenario` toy should then be derived as the instance c = 1, not stapled on.
- **LoRA (#4):** specialise the bilinear identity at B = 0, A = 0. `loraTangentMap 0 0 = 0`, so the finite change is exactly `dB*dA`, which is nonzero when both factors are. That is the matrix "dormant conjunctive gate", and it would replace the scalar toy and join conjuncts 1 and 2.
- **RLHF (#5):** a real synthesis would say: for every β there is a `TradeoffState` with a floor breach and β·Δharm < Δreward (the scalar proxy accepts), while `tradeVetoSpec` returns `.refuseFloorBreach`. That is "because the scalar swamps, the veto is needed".
- **Crowding (#6):** feed the diluted harm weight ≤ e^Δ/N into the per-step KL, and get from Wald a detection latency lower bound that grows linearly in N.
- **Refinement ↔ CoAlignment / Core:** make `Check9` carry a `WireNodeCert` (giving ¬WriteClosure on pass), make `Check7` imply `floor ≤ serialStep` through `serialSchedulePreservesFloor`, and instantiate the `openLocusNotSilentUpgrade` conjunct with `vetoDecisionToTriVerdict ∘ tradeVetoSpec`. Together these make "runtime pass ⇒ Core kernel" non-trivial.
- **Process models ↔ AirGapCut:** one Core lemma would remove the Bool flags everywhere. A process whose steps only write along `G.edge` from `policyWrite` keeps every node of an `AirGapCut`'s shielded set unchanged. Then `openMirrorNonSovereignty`, `constitutionalBrakePreservation` and `threeCutEmbeddedSelfModInvariance` would derive their safety from the cut instead of from `Bool` fields.
- **Prefix boundary:** move `mechanisticPrefixNeverCertifies`'s witness construction into Core as `prefixNeverCertifiesOfNe (a ≠ b)`, and delete the four Rank-3 copies.
- **Mirror:** nothing in `mirror/` or `wen/` implements or cites `stepVerdict` or `checkCutMask`, so the "runtime guard" has no runtime. Either connect `mirror`'s action guard to these specs or drop "runtime" from the names.

### 5. Not read

- `Axioms.lean` lines 80–1380 were only skimmed (they are `#print axioms` entries).
- `check_anchor_registry.py` was read only at the level of its docstring, regexes and function list.
- Lower-rank lemmas were read at statement level only, except `entangledSubstrateSurgeryDilemma`, `orthogonalProjectionTriangleBound`, `rankOneOrthCompSharp`, `lowRankHeadNullspaceFiberSplit`, `lateMarginBreach`, `airgapCutPreservesExternalPassthrough` and the Core Boundaries lemmas, which I also read in full.
- I did not check the proofs of `residualWelchFrameInterference`, `highBetaSoftmaxGradientSuffocation`, `waldChernoffLowerBound` or `donskerVaradhanBound`.