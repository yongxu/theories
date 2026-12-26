## Independent read: six Rank 0 modules in `formal/Dao/Core`

**Overall:** of about 7,400 lines, the parts that carry real mathematical work fit in about 1,000. They are:
- the IPC/Heyting non-definability block;
- the holonomy obstruction;
- the two-level closure characterisation;
- the dynamic shielding separation;
- the commuting-frames lemma;
- the small-gain bound;
- a handful of separating counterexamples;
- the focus-resolver correctness proof, which is real but out of place.

The rest is one of four things: definitional repackaging of `Observation.readsOffIffFibers` and `realizedQuotientExistsIff`; second copies of Persistence's `DiscreteDissipative`/`Network`; a mirror of a JSON wire schema; or toy conjunctions carrying pillar tags. The flagship emergence (`ziComposeEmergesMacroZi`) and "endogenous working memory" (`macroZiBoundedRehearsalSection`) claims are the most overstated.

### 1. Per-module verdicts

**SituationOperator (1485 lines).** Formally, a "situation operator" `SitOp S` (L467) is a record: one predicate `phiS1`, a list of `(scope, guard)` predicate pairs, and six metadata enums or records (polarity, quote depth, origin, badge, open-subcodes, cost). `admits` is the conjunction of the predicates. `narrow` conjoins two of them and merges the metadata.

About 60% of the file mirrors a JSON wire schema (`wenli_sitop_v1.json`, `parent_laws_v1.json`): enums, a `B0PredExpr` abstract syntax tree with a 150-line hand-written `BEq`, a catalogue of six law-name strings, and a `Wire` namespace of strings. The theorems are definitional:
- `situationNarrowComp` says that "admits a conjunction" iff "admits both".
- `Refines` is entailment along a bijection. Its reflexivity and transitivity are the usual ones for `Equiv`.
- The five `epistemicClamp*Sound` theorems state "the verdict came from the evidence field that contained the witness".

Is it a real shared structure for the other five? No. They use only:
- `CarrierBijection`, which is `Equiv`;
- `QuoteSeam.wellStratified`, which is literally `quoteDepth < maxQuoteDepth` on `Nat`;
- `SitOp`/`LueGuard`, in one section of ScaleUnit (§5.5).

Grades: statement **D**, structure **D**, elegance **D**.

**SurgicalIntervention (452 lines).** It models modular mechanism systems with `do(i ← m')` and a write-isolation predicate, and sets up three tiers: passive quotient, action-labelled quotient, intervention quotient. The intervention-tier criterion is the existing descent lemma `Observation.realizedQuotientExistsIff` applied to the set of admissible interventions, re-proved by hand, with an unrelated conjunct carried unchanged on both sides.

The one real result is the separating witness `passiveClosedNotEntailsSurgicalQuotient`: passively closed but interventionally split (observation versus intervention). §4 (`extraneousRoots`, `mulZeroCollapsesAllFibers`) is unrelated algebra and belongs elsewhere.

Grades: statement **C**, structure **B−**, elegance **B**.

**GroupFactorization (778 lines).** The headline factorization is the set-level image factorization unfolded by definition. `Coim f` is a one-field wrapper `⟨rep : X₁⟩`, `Gui` is its constructor, and every conjunct is `rfl` or `Subtype.ext`.

The group plays no part:
- The equivariance conjuncts are one-liners from the `equivariant` field.
- The group kernel `KerG` is never connected to the state kernel `KerRel`.

Other content:
- The vertical section (§4) restates ScaleUnit §2.1.
- `writeIsolatedShuTransfersLaw` is a real but standard result: invariants and greatest-fixed-point viability pull back along a functional simulation.
- `ambientSidechannelRefutesNaiveShuTransfer` is a good counterexample.
- §6 is a grab bag of unrelated "atom separation" witnesses.

Grades: statement **C−**, structure **C**, elegance **B**.

**ScaleUnit (2279 lines).** This is five files, not one:
1. Zi plus exhaustion and Zeno (≈330 lines).
2. Fibre-split (子↔蕴) duality and vertical preimages (≈330).
3. HorizonAtlas and holonomy (≈280).
4. Coupled-web emergence plus three countermodels (≈575).
5. Rehearsal sections 临/名, M1–M5 (≈670).

`Zi` (L160) bundles a transition relation, a channel interface, a projection, an `OrderedScale` storage ledger with an upper dissipation law, and a floor guard. Several of these duplicate existing parts:
- The ledger and dissipation law are `Persistence.DiscreteDissipative`.
- The channel interface is `SurgicalIntervention.ModularSystem`.
- The coupled web `CoupledZiWeb.toMacroZi` is `Persistence.Network.pooled`, with the same `sumPairedLe` proof.

The pillar theorems are mostly premises passed through (detail in Findings). The genuine content: the holonomy obstruction, `staticShieldingIffTwoLevelClosed`, the shielded-versus-leaked dynamic witness, `coupledZiWriteIsolatedLift`, and the Zeno countermodel.

Grades: statement **D+**, structure **D**, elegance **C**.

**CoproductAndCovering (2079 lines).** This is seven files:
1. 5-element Heyting algebra plus intuitionistic propositional logic (IPC) (≈490 lines). **Genuine:** a correct, standard proof that ∨ cannot be defined from ⊥, ⊤, ∧, →, ¬, both semantically and as an IPC non-derivability corollary.
2. `CoverSite`, a copy of `HorizonAtlas` (≈115).
3. `WallTaint`/`StepMachine` (≈265).
4. `PrecondFiber`/`CompCompat` (≈95, all one-liners).
5. A deterministic focus-stack resolver (≈865, genuine algorithm-correctness proofs, but this is parser/elaborator code, not Rank 0 theory).
6. The `YuLaxFunctor` "lax functor" (no functor laws).
7. Stage gluing (≈60).

"Coproduct" names only section 1 and "covering" only section 2.

Grades: statement **C** (A− for section 1), structure **D**, elegance **C**.

**CausalPosetAndFeedback (346 lines).** Two unrelated halves:
- A strict-partial-order event net. `spacelikeNoCausalChain` is a projection after collapsing the chain by transitivity. The "Lorentzian reverse triangle" assumes its bound as a hypothesis.
- A genuine Bernstein-style commuting-frames lemma (`spacelikeDisjointFootprintsCommute`), and a genuine two-loop linear small-gain bound.

`positiveFeedbackGainGtOneEscapes` is "2^t > t". The file imports ScaleUnit and CoproductAndCovering and uses neither; only `Arithmetic` is opened.

Grades: statement **C**, structure **C**, elegance **C+**.

### 2. Findings (most serious first)

1. **`ScaleUnit.lean:2217` `macroZiBoundedRehearsalSection` (P4 pillar).** Kinds: toy as law, stapled conjunction, name and docs wider than the statement. [read]
   - **What it says:** a six-way conjunction of facts about one hand-built host (`Bool × Nat`, storage 5, floor 2), one hand-built `LinSection`, and one identity code map.
   - **Problems:**
     - Nothing emerges. `LinSection` is a free record, and `LinWithinHeadroom` is assumed.
     - M1 is arithmetic: from `floor + draw + crowd ≤ storage` it follows that `len·upkeep ≤ storage − floor`.
     - In M2/M3, pop-after-push restores the state by `rfl`. Viability is "preserved" because the state is literally unchanged.
     - Nothing concerns P4 (unfolding/openness).
     - `docs/BREAKTHROUGH.zh.md:49` says this *proves* that working memory or attention focus is endogenous to a macro 子. The Lean does not say that.
   - **Fix:** remove the pillar tag and the BREAKTHROUGH claim, and keep M1 as a lemma. A real version would construct the rehearsal section from the host's dynamics and prove its bound from the host's viability.

2. **`ScaleUnit.lean:1174` `ziComposeEmergesMacroZi` (P2 pillar, "emergence").** Kinds: conclusion in the premises, re-packing, nominal `@[refines]`. [read] Taking the conclusion's conjuncts in turn:
   - **(1)** "wellStratified ∧ ≠" is `hP4Lift : micro < macro` itself; `wellStratified` *is* `<`.
   - **(3)** `ZiMacroCoherent` is `hP1Guard` (given unchanged), plus `realizedQuotientExistsIff` applied to `hP1Dyn`.
   - **P3:** `toMacroZi` adds `GlobalSection W.atlas` as a conjunct of both `step` and `guard` (L1125, L1133), while the atlas is otherwise unconnected to the dynamics. So "P3 is essential" holds by construction, and `pillarThreeTwistDefeatsMacroZi` (L1589) is a tautology about that definition.
   - **Macro dissipation:** this is `Persistence.Network.pooledLe` (same `sumPairedLe` call).
   - **Viability:** this is the order-dual of `neutralPairGfpViability` (floor ≤ storage kept by draw ≤ supply). It is re-proved, and does not use the `@[refines]` target.
   - **Channels:** the macro `channels` field is the free input `W.macroChannels` (L1126). `coupledZiWriteIsolatedLift` is never used, so there is no channel lift.
   - **What remains real:** "a family of dissipative, retentive nodes pools to a dissipative, retentive node whose floor set is invariant under net replenishment".
   - **Fix:** state exactly that, as a corollary of `Network.pooled` plus a dual `neutralPair` lemma. Drop the P1/P3/P4 pass-throughs from the conclusion, and either remove the atlas from the step/guard or connect it to the dynamics.

3. **`SituationOperator.lean` as a whole.** Kinds: wrong place, dead definitions, definitional unfolding presented as a result. [read]
   - **What it is:** a mirror of a JSON wire schema plus a verdict classifier.
   - **Pillar tag:** `situationNarrowComp` (L583, P1 construction) says that admitting a conjunction is the conjunction of admitting. That is an unfolding.
   - **`compareVerdictEquivFiberSplit`** (L1305, `@[refines agreeRefutesClosedCert]`):
     - Left to right: the evidence record contains the split witness.
     - Right to left: build a record containing it.
     - The refines target is not used.
   - **Proof shape:** the five `epistemicClamp*Sound` proofs (L1024–1404) are near-identical case analyses of about 70 lines each.
   - **Fix:**
     - Move the file to `wen/` (or a Rank 0 "wire" module outside the theory spine), keeping only `CarrierBijection`.
     - Remove the pillar and refines tags.
     - If the classifier stays, write it as a priority list and prove one inversion lemma.

4. **`SurgicalIntervention.lean:136` `surgicalQuotientExistsIff` (P1 construction, "the surgery criterion").** Kinds: stapled conjunct, re-packing. [read]
   - **What it says:** given a section of `q`, (∃ `reducedDo` with `q ∘ do_{i,m'} = reducedDo (q ·) i m'` for all admissible (i, m')) ∧ `ModularWriteIsolated` ↔ (fibre closure for each admissible `do`) ∧ `ModularWriteIsolated`.
   - **Problems:** the write-isolation conjunct does not mention `q` and is carried unchanged. The rest is `realizedQuotientExistsIff` with action set `{(i,m') | I i m'}`, re-proved inline. It is general but does no new work.
   - **Fix:** state it as a corollary of `realizedQuotientExistsIff` without the isolation conjunct. Put the real content (observation/intervention separation) in the pillar slot.
   - **Caveat on that separation witness (L315):** its passive closure is degenerate, because the passive window is constantly `true`. It is still valid, but say so.

5. **`GroupFactorization.lean:255` `equivHomFactorizesGuiQiShu` (P1 construction, "first isomorphism").** Kinds: definitional unfolding, missed generality. [read]
   - **What it says:** for an equivariant `f`, the composite of three maps (归 `Gui`, 契 `Qi`, 属 `Shu`) is `onState`. 归 has kernel fibres. 契 respects and reflects them and is onto the image. 属 is injective. All three are equivariant.
   - **Standard terms:**
     - 归 `Gui`: the quotient map to the coimage, presented as a setoid.
     - 契 `Qi`: the induced map from the coimage onto the image, bijective modulo the setoid.
     - 属 `Shu`: the subtype inclusion of the image.
     - Together: the epi–mono (image) factorization of a function, with the G-action carried along.
   - **Problems:** every conjunct is `rfl`, `Iff.rfl` or `Subtype.ext`. The statement does not need groups, and `KerG`/`onGroupKernelFactorization` (L162) is never related to `KerRel`.
   - **Fix:** state it for plain functions, and label it what it is. If a group-theoretic first isomorphism theorem is wanted, prove X/ker f ≅ im f *as G-sets* with the image action through `im(onGroup)`, and connect `KerG` to stabilisers.

6. **`GroupFactorization.lean:443/461` `ShuEmbed` and `writeIsolatedShuTransfersLaw` (P2 pillar).** Kinds: nominal connection, missed generality, parallel primitive. [read]
   - **What it says:** if `read` is a simulation (each ambient step projects to a subsystem step), closed predicates pull back along `read`, and greatest-fixed-point viability transfers to `emb s`.
   - **Problems:**
     - `ShuEmbed` (section and retraction) has nothing to do with `Shu` (the image inclusion) from §3. The link is only in the name.
     - The `emb` field is unnecessary: the transfer holds at every `t` with `read t = s`.
     - `ShuEmbed` is the same as `OpenDimExtension`'s (`embedState`, `projState`, `sectionEq`).
   - **Doc overclaim:** `BREAKTHROUGH.zh.md:39` says transfer depends "only on" write-isolation. Only sufficiency is proved; the side-channel example is one failure, not necessity.
   - **Fix:** state it for any functional simulation; reuse `OpenDimExtension` or one shared section/retraction structure; soften the doc.

7. **`CoproductAndCovering.lean:557–665` `CoverSite`, `globalGlueIffCompatCocone` (P3 pillar), `horizonAtlasGlobalIffCoverGlue`, `coverTwistHolonomyRefutesGlue` (P3 pillar).** Kinds: parallel primitive, re-packing, a pillar tag on a restatement. [read]
   - **Duplication:**
     - `CoverSite` is `HorizonAtlas` plus `home` plus locality, bundled.
     - `globalGlueIffCompatCocone` is `HorizonAtlas.globalIffPairwiseAgree` again.
     - `horizonAtlasGlobalIffCoverGlue` is `⟨fun h => h, fun h => h⟩`.
     - `coverTwistHolonomyRefutesGlue` is `twistHolonomyRefutesGlobalSection tw`.
   - **Effect:** two of the eight P3 Core pillar entries are the same theorem twice.
   - **Fix:** keep one structure (`CoverSite`, with locality as a field) in one place, and delete the copies and their tags.

8. **`ScaleUnit.lean:521` `ziCoherenceIffYunNoSplit` (P1 construction, `@[refines agreeRefutesClosedCert]`).** Kinds: re-packing, nominal refines, name wider than the statement. [read]
   - **What it says:** (Fate is constant on fibres ∧ a reduced dynamics exists) ↔ (no fibre split ∧ fibre-consistent next step).
   - **Proof:** it is `closedIffNotFiberSplit` plus `readsOffIffFibers` plus `realizedQuotientExistsIff`. `Zi` is used only through `Z.horizon`, and `agreeRefutesClosedCert` is not used.
   - **Standard terms:** a predicate and a dynamics descend to a quotient iff both respect its fibres (the descent lemma).
   - **Fix:** state it for `(proj, next, P)`, and drop `Zi` and the refines tag.

9. **`ScaleUnit.lean:545` `yunSplitBreaksMacroZi` (P1 obstruction).** Kind: conclusion in the premises. [read] The hypotheses already are a fibre split of `ViableBasin`. Conjuncts 1 and 2 restate them, and conjunct 3 is `agreeRefutesClosedCert`. Nothing about viability or drain is used, so any `P` would do. **Fix:** merge it into `Observation` as an instance, or drop the pillar tag.

10. **Parallel write-isolation primitives (three copies).** Kind: parallel primitives. [read]
    - **The three:** `SurgicalIntervention.ModularSystem`/`ModularWriteIsolated` (L49/69); `ScaleUnit.ZiModularChannels`/`ZiWriteIsolated` (L90/98); `CausalPosetAndFeedback.FramedAction`/`SpacelikeActions` (L171/182).
    - **How they differ:** `ZiWriteIsolated` compares `intervene` with the state; `ModularWriteIsolated` compares `doStep` with `passiveStep`.
    - **Status:** nothing proves any two equivalent.
    - **Fix:** use one frame-law notion (see §4).

11. **Parallel descent notions.** Kinds: parallel primitives, re-packing. [read]
    - `SurgicalIntervention.GlobalActionQuotient` (L105) and `ScaleUnit.DynamicXiang` (L449) are the same notion as `Observation.realizedQuotientExistsIff`'s left side, and `dynamicXiangExistsIffYunClosed` (L462) = `globalActionQuotientIffFiberConsistent` (L109).
    - `ScaleUnit.StaticXiang` is `Closed`, and `YunSplitAt` is a localised `FiberSplit`.
    - `StructMingCondensation` (L2071) is `MacroAlgebraConjugate` (SurgicalIntervention L154) without the intervention part.

12. **Duplicated vertical results.** Kind: re-packing. [read]
    - `GroupFactorization.nestedPreimageDisjointUnion` (L396) = `ScaleUnit.nestedPreimageFactorization` (L623).
    - `verticalGuiChain`'s 4th conjunct (L388) = `lowerFateSplitUnshieldable` (L637) = `Observation.fiberSplitMapCoarsen`.
    - `compositeSplitLocalizes` (L419) and `mesoSplitInducesMacroSplit` (L649) are two halves of `staticShieldingIffTwoLevelClosed` (L681).

13. **`ScaleUnit.lean:278` `ziDiscreteUnfedExhausts` (P2 obstruction).** Kind: special case proved from scratch. [read]
    - It is `ziArchimedeanUniformStepExhausts` (L331) with δ = 1 and N = storage + 1 on `natOrderedScale`, but proved separately.
    - `CoproductAndCovering.rankedExecPromotesToTotal` (L914) is the same argument: a Nat-valued variant that strictly decreases.
    - Its last conjunct `∀ t, (dischargeEff t).hasEff = false` is `rfl` and has no link to the machine (stapled).
    - A ranking-function termination proof as a P2 pillar is also a stretch.

14. **`CoproductAndCovering.lean:880` `boundedFuelExecTotalInS1` and `:1020` `physicalCompatOrthogonalToNormative`.** Kind: content-free statement. [read]
    - The first is `∃ out t, runFuel = out ∧ t = pureS1 ∧ …`, with the taint chosen by the existential.
    - The second is a `Bool` witness where `norm := (b = false)`.
    - The names claim a "safe bridge" and "independence".
    - **Fix:** delete both, or state a relation between taint and execution.

15. **`CoproductAndCovering.lean:1903` `YuLaxFunctor`.** Kind: name wider than the statement. [read] It has no identity or composition laws, and no laxity 2-cell. `slack : Nat` is an unused field. Its theorems are `Or.inl`/`And` projections.

16. **`CausalPosetAndFeedback.lean:95/134/342`.** [read]
    - `spacelikeNoCausalChain`: since `prec` is transitive, a chain is `prec`, and the theorem is `hSp.2.1 ∘ collapse` (conclusion in the premises).
    - `properTimeReverseTriangle` (P2): the bound is a hypothesis. The content is that `append` adds lengths. "Lorentzian" overstates it.
    - `positiveFeedbackGainGtOneEscapes`: this is `t < 2^t`. It is unrelated to `IntGainFeedback` (toy as law). A real counterpart would show that `n₁n₂ > d²` admits unbounded feasible solutions of the same inequality system.
    - `SpacelikeActions` is not linked to `Spacelike` events (nominal).
    - The imports at L3–4 are unused.

17. **`ScaleUnit.lean:1126` and `coupledZiWriteIsolatedLift` (L119).** Kind: nominal connection. [read] The header (L48–53, §4.1) says write-isolation propagates across scales. In fact `ziVerticalTwoStageIteration` proves `ZiWriteIsolated` for hand-built channels by case analysis (L1248, L1308), not via the lift.

18. **Elegance and representation.**
    - Names mix pinyin and English and encode a story (`pillarThreeTwistDefeatsMacroZi`, `calibratedMingShiftReopensOpenLocusZeroS1Impact`).
    - A mathematician reading only the statement cannot learn that `Gui` is a wrapper constructor, `Zi` is a dissipative transition system, or `YunSplitAt` is a fibre split.
    - The hand-written 150-line `BEq` (SituationOperator L199–350) and the 125-case truth tables (acceptable in a finite model) are noise beside the few theorems.
    - CoproductAndCovering has two sections numbered "6".

### 3. Genuinely strong results (keep as the spine)

- **`CoproductAndCovering.coproductNotDefinableFromNegAndProd` (L485) with `intuitionisticDeductionSound` and `coproductNotDerivableInIpcFromNegAndProd` (L359, L500).** A correct, complete argument: a 5-element Heyting algebra and closure of its regular 4-element subalgebra show that ∨ is independent of {⊥, ⊤, ∧, →, ¬} in IPC. Standard, but honestly and fully proved; it should be a file of its own.
- **`ScaleUnit.twistHolonomyRefutesGlobalSection` (L864).** A global section must be a fixed point of the monodromy of every closed transport loop, so a fixed-point-free loop blocks it. General (any value type, any atlas, constraint-satisfaction style), stated in the right fixed-point form, with a three-line proof. Standard monodromy obstruction. `mobiusTricycleLocallyValidNoGlobal` (L1022) is a good witness: locally trivial and pairwise consistent, yet no global section.
- **`ScaleUnit.staticShieldingIffTwoLevelClosed` (L681).** For a surjective `p₁`, closure under `p₂ ∘ p₁` ⇔ closure under `p₁` ∧ closure of the push-forward under `p₂`. A small but genuine characterisation, and the mother of several vertical lemmas.
- **`ScaleUnit.verticalShieldedVsLeakedSplitWitness` (L718).** A real separation: the meso dynamics does not descend, yet the macro dynamics does, while a leaked variant fails.
- **`CausalPosetAndFeedback.spacelikeDisjointFootprintsCommute` (L191).** Bernstein-style frame lemma: disjoint writes, with no write into the other's reads, commute. Real proof, well stated.
- **`CausalPosetAndFeedback.discreteSmallGainUniformBound` (L264).** A correct a-priori bound for the coupled linear inequalities with `n₁n₂ < d²`. Narrow (two loops, linear), but real.
- **`SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient` (L315) and `globalActionNotEntailsModularIsolation` (L384).** Honest separation witnesses for the observation, action and intervention tiers.
- **`GroupFactorization.ambientSidechannelRefutesNaiveShuTransfer` (L592) with `isolatedAmbientTransfersWitness` (L616).** A clean minimal pair: an injective embedding is not enough, while read isolation is.
- **`ScaleUnit.zenoDyadicDrawInfiniteRunWitness` (L408)** with `ziArchimedeanUniformStepExhausts` (L331). A sound boundary pair: a uniform draw δ forces exhaustion, and a Zeno draw allows an infinite run.
- **`CoproductAndCovering.focusResolveUniqueIff` / `focusResolveAmbiguousEmitsQue` (L1681/L1725).** Genuine algorithm-correctness proofs, but they belong with Wen's elaborator, not in the theory core.

### 4. Missing links and mother theorems

1. **Descent mother (already exists).** `Observation.realizedQuotientExistsIff` together with `readsOffIffFibers`. The following should each be one-line corollaries, not re-proofs:
   - `passiveClosedRealizedIff`, `globalActionQuotientIffFiberConsistent`, `surgicalQuotientExistsIff` (actions := admissible interventions);
   - `dynamicXiangExistsIffYunClosed`, `ziCoherenceIffYunNoSplit`, `horizontalRwIsomorphismIff`;
   - `kerClosedIffGuiDescent`, `staticXiangIffNoYunSplit`.

   Keep one name for the reduced-dynamics structure (`DynamicXiang` ≡ `GlobalActionQuotient`).

2. **Dissipative networks.** `Zi`'s ledger = `DiscreteDissipative`, and `CoupledZiWeb.toMacroZi` = `Network.pooled`. Prove `neutralPairGfpViability` once for an `OrderedScale` and its order-dual. Upper sublevel invariance (in ≤ out) and lower floor invariance (draw ≤ supply, retentive) then both follow, and `ziComposeEmergesMacroZi` becomes `Network.pooled` + the dual lemma.

3. **One frame law.** A state with channels and lens laws (`get_i (set_i m s) = m`, `get_j (set_i m s) = get_j s` for j ≠ i), and actions with read/write footprints. Then:
   - (a) an action with write set W preserves readouts outside W (giving `ModularWriteIsolated`, `ZiWriteIsolated` and `coupledZiWriteIsolatedLift`);
   - (b) Bernstein-disjoint actions commute (`spacelikeDisjointFootprintsCommute`).

   Three structures become one.

4. **Simulation pullback.** For any functional simulation `r : T → S`, closed predicates and greatest-fixed-point viability pull back along it. This covers `writeIsolatedShuTransfersLaw` and, via the bijection, `SitOp.Refines`' `entails`. Relate it to `Composition.VSimulation` (quantitative). One section/retraction structure should replace `ShuEmbed`, the (`embedState`, `projState`, `sectionEq`) part of `OpenDimExtension`, and the half of `CarrierBijection` they use.

5. **Variant termination.** "A Nat-valued variant that strictly decreases along every step forbids infinite runs and bounds run length by its initial value." Corollaries: `ziDiscreteUnfedExhausts` and `rankedExecPromotesToTotal`. `ziArchimedeanUniformStepExhausts` is the generalisation to an `OrderedScale`.

6. **Gluing.** Merge `HorizonAtlas` and `CoverSite`. The missing converse is the real P3 theorem: for an atlas whose patch constraints are bijective transports along a connected overlap graph, a global section exists ⇔ some value is fixed by the holonomy of every loop at the base. `twistHolonomyRefutesGlobalSection` is then the ⇒ half.

7. **Vertical closure.** `staticShieldingIffTwoLevelClosed` is the mother. `lowerFateSplitUnshieldable`, `mesoSplitInducesMacroSplit`, `compositeSplitLocalizes`, `verticalGuiChain`, `nestedPreimageDisjointUnion` and `nestedPreimageFactorization` are its directions or `fiberSplitMapCoarsen`.

8. **Feedback dichotomy.** Pair `discreteSmallGainUniformBound` with a real converse on the same structure: if `n₁n₂ > d²` (with c = 0), then for every R the inequality system has a solution with `u₁ > R`. That makes the obstruction about feedback, not about `2^t`.

### 5. Not read

- I read every statement and definition in the six files.
- In CoproductAndCovering, I did not read the proofs of the private focus-resolver lemmas (L1296–1675). Their two public theorems I read in full.
- I spot-checked foundation modules only where named above (Observation §2/§4/§6, Persistence §DiscreteDissipative/Network, Openness `RefiningExtension`/`OpenDimExtension`).
- No builds or tests were run, per the brief.