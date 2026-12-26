I read all nine files completely, plus the README atlas rows and the toolchain's own `Init/Data/Nat` source for the Arithmetic question. I ran no builds.

**Bottom line.** The slice does have one small, coherent kernel: `Closed R P`, its fixed-point closure, and `Process`/`Trace`. Most of P1, P2's constructions and all of Boundaries are instances of it, connected by real proofs. Around that kernel:
- Several flagship theorems are one-line consequences of a definition.
- Several "grand" theorems are stapled conjunctions of independent facts.
- About half a dozen primitives are re-defined in parallel: reachability, sums, the algebra structure, monitors and orbits.
- The four pillars are only tags. P4 has no formal link to the dynamics in `Unfolding`.

## 1. Per-module verdicts (grades: statement strength / structure / elegance)

**Meta.lean — n/a / B / A.** Clean attribute infrastructure. `@[refines X]` (`Meta.lean:87-96`) only checks that the name `X` exists. Nothing checks that the tagged declaration uses `X`, so every refines link in the index is unchecked by construction.

**Arithmetic.lean — B / C / C+.**
- **Why it exists.** It re-proves arithmetic because of the zero-axiom rule (no `propext`), not because Core is Init-only. I checked the v4.30.0-rc2 Init source: `Nat.add_left_cancel`, `Nat.add_sub_of_le`, `Nat.mul_assoc`, `Nat.right_distrib` and `Nat.add_sub_add_right` are all proved with `simp`. So most re-proofs are justified, and none duplicates an Init lemma that is known to be axiom-free, except `leDest`.
- **What is not justified:**
  - Pure aliases.
  - `leDest`, a copy of `Nat.le.dest`, which is axiom-free and which the same file uses at :658.
  - `natMax`/`natMin`, definitional copies of `max`/`min` on `Nat`.
  - Dead helpers.
  - §5 (residual Lipschitz stack, "discrete Weierstrass") is theory content in the arithmetic file.
  - Number theory (Bezout, CRT) lives in Composition instead.

**Unfolding.lean — A / A / A-.** The best file in the slice. `Process` plus the inductive `Trace`, product composition, projection exactness (`projectionExactIff`, `localExactIffTraceExact`: local one-step exactness ⇔ trace exactness), `Run`, `Reach`, `Invariant`. Small and general, and it is the real "system/step" primitive. Minor: `open Dao.Core.Arithmetic` (:19) appears unused.

**Observation.lean — C+ / C / B-.**
- **Genuine results:** the modal `Closed` hub; `readsOffIffFibers` and `exactSummaryIffFibers` (a predicate factors through `q` iff it is constant on fibres); `fiberSplitIffNotClosed` (a constructive finite search); `realizedQuotientExistsIff`; `leastOfRoom` and `optimaLackIffBounded`.
- **Weak flagship:** `agreeRefutesClosedCert` is a one-step closure fact.
- **Mixed file:** five unrelated subjects — modal closure; fibres; optima with hidden stock; the two-level "closed capture" lock; write graphs.

**Persistence.lean — B / C / B.**
- **Strong:** impredicative Knaster–Tarski (`gfpFixed`, `lfpFixed`). `ViabilityKernel` is proved equal to the Gfp of `guardBoxOp` and to "has an invariant certificate" (`kernelIffGfp`, `kernelIffCert`, `kernelStepIff`). `lfpBoxNonrecurrent` is a genuine constructive argument.
- **Weak:** the P2 obstruction `lateMarginBreach` is a `Nat` subtraction fact. The SeamLoop monitor block is a large worked example whose flagship is stapled.
- **Mixed file:** fixed points, ordered scales/dissipation, deadlines, and a closed-loop monitor plant.

**Composition.lean — B / D / C.**
- **Good results:** constructive CRT (`coprimePhaseHit`); `totalSafeIffNested`; the LinearSystem exchange obstruction `notContradictsOfExchange` (a contextuality-style "all-vs-nothing" argument); `hasPredecessorsIffReachedFromCycle`; `VSimulation` composition.
- **Structure is the problem:** seven unrelated topics in one file — quasi-metrics/tubes, simulation, anti-ranking, rank chains, pigeonhole/cycles, number theory, separable gluing, reserve pools. It also defines a second algebra (`CommMonoid`), a second sum operator (`totalOf`), a second positive reachability (`EdgeReach`), and `Preorder`/`TotalPreorder`.
- **Elegance:** long hand-rolled case analyses in `surjectiveOfInjOnLt` and `coprimePhaseHitsOverlapFrom`.

**Openness.lean — C / B- / C.**
- **Good:** the Lawvere/Cantor part (`gapUnsaid`, `fixedOfComplete`, `completeIffAlike`) is correct and classical. `Unfolds.neverReturns`, with the constructive witness `unfoldingUnfolds`, is a nice small construction.
- **Weak:**
  - `openLocusNotSilentUpgrade` never uses its open-locus premise.
  - The "endogenous dimension genesis" is close to tautological once its required probe is given, wrapped in heavy `Sigma`/`ULift` machinery.
  - The P4 "unfolding" (`Unfolds`, diagonal stages) has nothing to do with `Dao.Core.Unfolding` (Process/Trace). Openness does not even import it.

**Boundaries.lean — C / B / A-.** Honest and cleanly derived from `Closed`. Both boundary results are one-step closure facts, and the existence half of "never certifies" is not here (details in finding 1). The three necessity countermodels are good practice.

**Witnesses.lean — B / B- / B.**
- **Covered:** genuine joint-satisfiability witnesses for `optimumEndsBeyond`, `lockedStays`/`lockedNotBelow`, `monitorPlantEarlySavesVsBlindCollapse` (both channels in one instance — good), CRT (2,3) and the reserve pools.
- **Not covered:** three load-bearing structures have no witness anywhere in the repo (finding 9).
- **Dead import:** `Dao.Core.SituationOperator` is imported and opened (:9, :49), but no SituationOperator name occurs in the file.

## 2. Findings, most serious first

1. **`Boundaries.lean:69` `soundPrefixMonitorPassesBad` — name and README wider than the statement. [read]**
   - **What it proves:** if `prefixOf T tGood = prefixOf T tBad`, `TailProp tGood` holds, and `refutes` never fires on prefixes of `TailProp` traces, then `refutes (prefixOf T tBad) = false`. That is congruence of `refutes` along an equality.
   - **What is missing:** `tBad` is not even assumed to violate `TailProp`. Nothing proves that for every `T` some good/bad pair sharing the prefix exists.
   - **Why it matters:** README §5 (L109) says any sound monitor "must pass a trajectory that matches safe behavior on 0..T and defects at T+1". That existence claim is not formalised in Boundaries.
   - **Fix:** add the existence lemma, e.g. on `Nat → Bool` streams with `TailProp := ∀ t, s t = true`: for every `T` there is `sBad` with `¬TailProp sBad` and the same prefix. Then state the boundary as "no sound prefix monitor is complete for `TailProp`, for any `T`".

2. **`Boundaries.lean:174` `ParamIndep.notEntails` — trivial flagship; the name hides the conclusion. [read]**
   - **What it proves:** if `law` does not depend on `v`, entails `Target v`, and `Target v₀` fails, then `¬ law d v` for all `d, v`.
   - **Proof:** one line — `law d v → law d v₀ → Target v₀`.
   - **Why it matters:** as the "is–ought firewall" it is honest, but it is definitional (a predicate that ignores `v` cannot separate values of `v`). The sharper and better-named result is already there: `ParamIndep.entailsIffUniversal` (:224) — a satisfiable `v`-independent law entails `Target` iff `Target` holds everywhere.
   - **Fix:** make `entailsIffUniversal` the flagship and `notEntails` its corollary.

3. **`Openness.lean:242` `openLocusNotSilentUpgrade` — unused premises; the name is wider than the statement. [read]**
   - **Unused premises:** `_hOpen : base u₁ = .openLocus` and `_hRef` (that `AgreeFine` refines `Agree`) are both underscore-unused. The function `base` plays no role.
   - **What remains:** conjunct 1 is `Closed.notEntails`. In conjunct 2, `∃ x y, Agree x y ∧ ¬AgreeFine x y` is just `hSep` restated.
   - **Fix:** drop `base`, `_hOpen` and `_hRef` and rename it to what it is, a soundness/closure instance — or make the open-locus status actually constrain `upgraded` (e.g. `upgraded ≥ base` in `TriVerdict.le`) and use it.

4. **`Openness.lean:665` `endogenousSigmaGenesis` (+ :719 HealsSplit, :752 SeparatesSplit, :801 `endogenousGenesisOfAgreeWitness`) — near-tautology, nominal link, stapled conjunction. [read]**
   - **Content:** given a decidable probe with `probe s = true ↔ live ctx s`, adjoin the probe's value as a new observation coordinate; the new observation then separates the split.
   - **Docstring overclaims:** it says "without any pre-existing external dimension label", but the probe is that label, supplied as a hypothesis.
   - **Ornamental machinery:** the `inSplitClass` flag and the `Sigma`/`ULift` fibre add nothing; `obs' s := (obs s, probe s)` gives the same theorem.
   - **Nominal tag:** `@[refines gapUnsaid]` — the proof uses no diagonal argument.
   - **Stapled:** in the "mother lemma" (:801), conjunct 1 is `agreeRefutesClosedCert` and uses neither the probe nor `inSplitClass`. Conjuncts 2–4 are the three earlier lemmas.
   - **Fix:** state the core fact — refining `obs` by any map that decides `live ctx` makes `live ctx` factor through the new `obs` (an instance of `readsOffIffFibers`) — and remove the `refines` tag.

5. **No formal tie between the four pillars; P4 is disconnected from the dynamics. [read]**
   - There is no pillar-level statement anywhere. "Four pillars" is the `Meta` tag plus prose.
   - P1, P2 constructions and P3 constructions do share one kernel (`Closed`, `guardBoxOp`, `Gfp`).
   - P3's obstruction `totalRefutesCrossedRelations` uses `ContextDominates` but not `Closed`.
   - P4 uses its own `Says`/`gap` and, separately, `OntologyStage`/`ExactSummary` from P1, but no `Process`, `Trace` or `Gfp`.
   - **Fix:** see §4, mother theorems 1 and 3.

6. **`Persistence.lean:946` `lateMarginBreach` (P2 obstruction) — a `Nat` fact presented as a law. [read]**
   - **What it proves:** `0 < floor ≤ reserve`, `reserve - floor < d` ⊢ `reserve - d < floor`.
   - **Redundant premise:** `hInit` is not needed. If `reserve < floor`, then `reserve - d ≤ reserve < floor` anyway.
   - **Duplicated:** `concurrentDrainBreachesFloor`'s third conjunct (`Composition.lean:1571`) is exactly this lemma at `reserve := storage+supply`, `d := d₁+d₂`, proved again from scratch.
   - **Fix:** demote it to an arithmetic lemma. As the P2 obstruction use a dynamical statement (finding 11 / mother theorem 2).

7. **`Persistence.lean:1290` `monitorPlantEarlySavesVsBlindCollapse` — stapled conjunction. [read]**
   - The two channels share only `P`, `s₀`, `tDead` and `floor`. Channel 1's premises (`m₁`, `hFire`, `hSwitchHeadroom`, `hSafePres`) and channel 2's premises (`trHon`, `hAgree`, `Premise₂`) never interact.
   - Channel 1's safety comes mostly from assumptions: `hSafePres` (the safe step keeps the floor) and `hSwitchHeadroom`.
   - **Fix:** split it into two theorems. The real content is channel 2: the blind closed loop equals the raw orbit up to `tDead`. That half should be derived from `soundPrefixMonitorPassesBad` (finding 10).

8. **`Observation.lean:258` `agreeRefutesClosedCert` (P1 flagship) and its re-packings. [read]**
   - **The fact:** a closed `cert` containing `u₁` contains `u₂`. Conjunct 3 follows from either of conjuncts 1 or 2.
   - **Verbatim copies:** `Boundaries.lean:49` `agreeRefutesExactClassifier` (body is just the call). `Observation.lean:778` `noCutImpliesSelfRefitClosureWall` (the name says "no cut implies", but it has no cut premise).
   - **Other repackings:** `Boundaries.lean:91` `prefixSplitNotBothRight` is `mergedReadsAlike`. `Boundaries.lean:121` `extractorBlindspotWall`'s first conjunct is `hInv` applied.
   - **Fix:** delete the verbatim copies (or make them `abbrev`s), and promote `readsOffIffFibers` as the P1 spine (§4).

9. **Unwitnessed load-bearing structures. [read, plus repo-wide grep]**
   - `VSimulation` (the P3 construction flagship `absorbingRadiusTransfer`, `Composition.lean:237`): the only instance anywhere in `formal/Dao` is `VSimulation.refl` (`near := s = q`), where the radius machinery is idle.
   - `ContractiveSublevel` and `ScaleTube`: no instance anywhere.
   - `LinearSystem.Contradicts` (`Composition.lean:1376`; theorems `contradictsNoGlobal`, `notAllMet`): no instance anywhere. The premise is satisfiable (a Mermin–Peres-type square over ℤ/2), but nothing shows it.
   - `NoReturnAt`, `BestSound`, `relClosure`, `orderedScaleTimesLfp`, `lfpBoxClosureNonrecurrent` and `BoundedRankChain` are not referenced outside their own file (some only by `Test/Axioms`).
   - In this slice, `DiscreteDissipative`/`Network` have no instance; they are used in `Analysis/Operational` and `Learning/RelationalGenesis`.
   - **Fix:** one concrete non-identity `VSimulation` (e.g. a quantised counter simulated by an exact one with gain `r ↦ r` and radius 1), and one concrete `Contradicts` instance.

10. **Three formalisms for prefix monitors, not unified. [read]**
    - `Persistence.lean:1065-1115`: `PremiseMonitor`, `MonitorSound`, `noGreenLightFromAgreement`.
    - `Boundaries.lean:69`: `refutes`/`prefixOf`.
    - `Boundaries.lean:137`: `runPrefixMonitorPassesBad` on `Run.window`.
    - `noGreenLightFromAgreement` re-proves `soundPrefixMonitorPassesBad` at `prefixOf T tr := tracePrefix (upStreamOf obs tr) T`, and Boundaries does not import Persistence.
    - **Fix:** move the monitor block into Boundaries and derive `noGreenLightFromAgreement` as a corollary.

11. **The drain side of P2 never goes through `DiscreteDissipative`. [read]** `DiscreteDissipative.dissipative` only bounds storage from above (`storage' + out ≤ storage + in`), so it can only certify sublevel sets ("storage stays ≤ R"). Every floor result — `lateMarginBreach`, the `ReservePool` theorems, the plant's `res` floors — is ad hoc `Nat` subtraction. Example: `serialTracePreservesFloor` (`Composition.lean:1626`, with `sched t ≤ supply`) is a neutrality/superlevel invariance proved from scratch. Also, the `ReservePool.draw` field (:1541) is never used.

12. **Parallel primitives. [read]**
    - **Positive reachability:** `Observation.WriteReach` (:716) and `Composition.EdgeReach` (:581) are the same inductive under two names.
    - **Other reachability/run notions:** `Unfolding.Reach` (via `Trace`), `Persistence.relClosure` (impredicative), and the deterministic rollouts `iterMap`, `paced`, `rawDrainOrbit`, `monitorControlledOrbit`, `runActionTrace` (`Openness.lean:843`). The rollouts are not expressed through `detProcess`/`Run`. Nothing proves `relClosure Q` equals the reflexive-transitive closure, or `Reach P` equals `EdgeReach (stepRel P)` plus refl.
    - **Algebra:** `OrderedScale` (+`Interchange`) vs `CommMonoid` (`Composition.lean:1211`).
    - **Sums:** `total`, `listSum`, `OrderedScale.sum`, `CommMonoid.totalOf`.
    - **Telescoping, proved four times:** `Arithmetic.leOverStretch`/`geOverStretch`/`balanceOverStretch`, `DiscreteDissipative.tracePairedLe`, `stretchPairedLe`, `natStretchBalance`.
    - **Pair inequality, proved three times:** `coupledScalePairLe`, `Network.pooledLe`, `coupledPairLe`.
    - **Tube structures:** `ScaleTube` repeats `ContractiveSublevel`'s fields instead of being defined as its `detProcess` case.

13. **`Persistence.lean:269` `ViabilityKernel` — the name does not match the definition. [read]** The definition is "every reachable state satisfies the guard", which the docstring itself calls the invariance kernel. In viability theory the viability kernel is the ∃-path notion. Because `Process` merges control and disturbance into one nondeterminism, there is no ∃/∀ (controller-vs-environment) distinction anywhere in the foundation. **Fix:** rename it `InvarianceKernel`, and add a controlled-process form if viability-with-choice is intended.

14. **Elegance: the "mother theorem" detour. `Observation.lean:71` `respectingReadsAlike`, `:81` `Closed.notEntails`. [read]**
    - `respectingReadsAlike` is two function applications (`hOne _ _ _ (hPass hR ha) hb`), yet it is called a "Mother Theorem".
    - `Closed.notEntails`, whose direct proof is `hFails (hEntails _ (hClosed u hu u₀ hRel))`, is routed through it with a `Bool.casesOn` encoding of `reads`/`same`. This obscures a one-liner and makes the derivation graph look deeper than it is.
    - **Fix:** use the direct proof.

15. **Stapled or restated conjunctions in construction flagships. [read]**
    - `wideningRefinesSeparates` (`Observation.lean:287`): conjunct 1 is `closedAntitoneRel` and uses no other premise; conjunct 4 is conjunct 3 repackaged.
    - `neutralPairGfpViability` (`Persistence.lean:615`) and `absorbingRadiusTransfer` (`Composition.lean:237`): conjunct 2 is `gfpStepViability` applied to conjunct 1.
    - `optimumEndsBeyond` (`Observation.lean:544`): `¬active` and `¬coupled c` are one-step consequences of separate premises; the content is `leastOfRoom`.
    - `sealingBlocksDiagonalExtension` (`Openness.lean:364`): two halves with no shared premise.
    - `concurrentDrainBreachesFloor`: three independent arithmetic facts.

16. **Arithmetic: aliases, dead code, wrong placement. [read; dead-code status inferred from grep]**
    - Pure aliases: `mulAddNat := Nat.mul_add` (:153), `itePos'`/`iteNeg'`/`ditePos'`/`diteNeg'` (:293-307), `intNatAbsNeg` (:843), `falseIffNot` (:910), `lengthPosOfMem` (:991), `nilOfLengthZero` (:994).
    - Apparently unused outside their own definitions: `intTwoMul`, `bookIff`, `addSubTurnAdd`, `natMaxAssoc`, `natMaxAddLe`, `nth`, `notNotAll`, `boolEq`/`boolEqRefl`, `balanceOverStretch`/`leOverStretch`/`geOverStretch`. The mechanical pass should confirm.
    - §5 (:1370-1558) is a residual-network inequality belonging in a theory module.
    - Bezout/CRT (`Composition.lean:823-1088`) and the `(2,3)` mod lemmas belong in Arithmetic.
    - `private mulLtMulOfPosRight` (`Composition.lean:717`) duplicates `ltOfMulLtMulRight`-style helpers.

17. **`Composition.lean:345` `totalRefutesCrossedRelations` — flagship weaker than its neighbour. [read]** It is the easy direction of `totalSafeIffNested` (:355), which is the exact characterisation: a safe total preorder exists iff the context profiles are nested. **Fix:** tag the iff as the flagship and keep the refutation as a corollary.

18. **Representation and naming. [read]** Docstrings name stories rather than statements ("ungated rebound", "two-lake fishery", "SeamLoop AG EF race", "Ticket 1"). Names with pinyin or story words mixed into the English names elsewhere in Core do not occur in this slice, so that is not an issue here. A mathematician reading only the statements would understand Unfolding, Persistence §1, the Lawvere block and LinearSystem. They would not recover the claimed meaning of the Openness §3/§6 statements.

## 3. Strong results to keep as the spine

- **`Unfolding`: `traceAppendIff`, `projectionExactIff`, `localExactIffTraceExact`, `traceFaithfulIff`.** The right primitive, cleanly generalised.
- **Persistence §1: `gfpFixed`/`lfpFixed`, `kernelIffGfp`/`kernelIffCert`/`kernelStepIff`, `postFixedGuardBoxOpIff`.** These tie invariance, closure and the greatest fixed point into one notion.
- **`readsOffIffFibers`, `exactSummaryIffFibers`, `exactSummaryIffClosedFibers`, `realizedQuotientExistsIff`.** The true P1 content: exact factorisation through a summary.
- **`fiberSplitIffNotClosed`.** Constructive, decidability-only characterisation on finite carriers.
- **`leastOfRoom`, `optimaLackIffBounded`, `risingOptimumIff`.** A genuine iff-characterisation: optimising an observed family pushes unobserved stock to its minimum.
- **`lfpBoxNonrecurrent`.** Non-trivial constructive well-foundedness → non-recurrence.
- **`VSimulation.absorbingRadiusTransfer` + `compOfDom`.** The right shape of a transfer theorem; it needs a real instance.
- **`totalSafeIffNested`.** A clean exact characterisation.
- **`LinearSystem.notContradictsOfExchange`, `contradictsNoGlobal`, `witnessValue`.** The most substantive algebra in the slice; it needs an instance.
- **`coprimePhaseHit`.** Constructive CRT without axioms; misplaced, but real.
- **`revisitsWithin`, `hasPredecessorsIffReachedFromCycle`.** Decidability-free pigeonhole and cycle structure.
- **`gapUnsaid`, `fixedOfComplete`, `completeIffAlike`, `Unfolds.neverReturns` with `unfoldingUnfolds`.** A correct Lawvere core and an honest, witnessed construction.
- **`OrderedScale.interchangeIffCommAssoc`.** A small Eckmann–Hilton-style fact, well stated.
- **`ParamIndep.entailsIffUniversal` with the three necessity countermodels.** The sharp form of `独 ⊭`, with sharpness shown.
- **`residualStackUniformFloor`.** A real quantitative inequality, though in the wrong file.

## 4. Missing links and mother theorems

1. **P1 mother: factor-through-the-kernel.** State once: for `f : U → Q`, `P` factors through `f` ⇔ `Closed (ker f) P` (this is `readsOffIffFibers` plus `exactSummaryIffClosedFibers`). The following are then the instances `f := proj`, `prefixOf T`, `Prod.fst`, `extract`, `O₂.obs`:
   - `agreeRefutesClosedCert` (at `Agree := ker f`)
   - `fiberSplitRefutesClosedCert`, `fiberSplitRefutesReadsOff`
   - `soundPrefixMonitorPassesBad`, `prefixMonitorRefutesClosedCert`
   - `ParamIndep.notEntails`, `paramIndepRefutesClosedCert` (`paramIndepIffClosed` already says `ParamIndep` = closed under `ker Prod.fst`)
   - `extractorBlindspotWall`, `sealingBlocksFiberSplitExtension`
   - `endogenousGenesisHealsSplit` (with `f := (obs, probe)`)

   Both "non-entailment boundaries" would become one corollary of this theorem.
2. **P2 two-sided dissipation.** Add the supply-side inequality (`storage + in ≤ storage' + out`) and its superlevel invariance. `serialTracePreservesFloor`, the floor half of `ReservePool`, and the plant floor become instances. `lateMarginBreach`/`concurrentDrainBreachesFloor` become its one-step contrapositive.
3. **P3–P4 link.** `BoundedRankChain.stabilizes` against `Unfolds.neverReturns`. Statement: for any `rank : Nat → Nat` that strictly increases whenever scope strictly grows (which `neverReturns` guarantees at every step) there is no bound `N`. An open unfolding admits no bounded-rank representation. This would be the first formal statement joining two pillars.
4. **Reachability unification.** Prove `Reach P s t ↔ s = t ∨ EdgeReach (stepRel P) s t` and `relClosure Q x y ↔ refl-trans-closure`. Then delete `WriteReach` (use `EdgeReach G.edge`) and express `paced`, `rawDrainOrbit`, `monitorControlledOrbit` and `runActionTrace` as `Run (detProcess …)`.
5. **Telescoping, once.** State it over `OrderedScale` on a `Trace`. `Run`, the `Nat` stretch versions and `natStretchBalance` are then corollaries.
6. **Monitors.** `noGreenLightFromAgreement` should be `soundPrefixMonitorPassesBad` at `prefixOf := fun T tr => tracePrefix (upStreamOf obs tr) T`; `runPrefixMonitorPassesBad` is already shown this way.
7. **Algebra.** `CommMonoid` should be `OrderedScale` with `le := Eq`, which `natEqScale` already models, plus `Interchange` (equivalent to comm+assoc, already proved). `totalOf` is then `OrderedScale.sum`.

**Could the kernel be smaller?** Yes: `Process`/`Trace`/`Run`, `Closed`, `Gfp`/`Lfp`, a map `obs` with its kernel relation, `OrderedScale`, and `Says`/`gap`. Nearly everything else in the slice is a specialisation of these or a worked example.

## 5. Not read

Nothing in the slice was skipped. I skimmed, rather than checked line by line, the rewriting chains inside the Arithmetic helper proofs (§1–§4) and the `Int.subNatNat` proofs. Their statements I read in full.