**Report: the docs checked against the Lean in `formal/Dao`**

The four-pillar story is mostly held together by the prose, not by the Lean. No Lean statement derives the four laws, the 14 atoms or the three layers. The only theorem that takes all four pillars as premises, `ziComposeEmergesMacroZi`, builds two of them into its definitions. The real unity in the Lean is narrower and still worth having. Many results are instances of one closure-and-fiber argument (P1). Both firewalls (验 ⊭ and 独 ⊭) are formally special cases of that same closure. There are also two small but real "lift" bridges.

Of 370 `#L` anchors across the docs, 366 point at the right declaration. Several descriptions say more than the statements; the worst cases are listed in section 2.

## 1. Question 1: each told notion and what carries it in the Lean

Classes: (a) a definition or theorem that really has the content; (b) a tag, table or prose with no formal object; (c) a formal object much smaller than the telling.

| Told notion | Formal carrier | Class | Reason |
|---|---|---|---|
| Four pillars 观盲·存耗·合阻·展开 as one mother structure (KERNEL.zh:28, BREAKTHROUGH.zh:35, README §3) | `PillarId` attribute, Dao/Core/Meta.lean:16; the pillar index guarded in Dao/Core.lean:38 | b | Pillars are a tag. No definition or theorem has "pillar" as a mathematical object. |
| A statement tying the four pillars into one structure | `ziComposeEmergesMacroZi`, Dao/Core/ScaleUnit.lean:1174 (premises `hP1Dyn`, `hP2Net`, `hP3Glue`, `hP4Lift`) | c | This is the only theorem taking P1–P4 premises together. P4 is `microStratum < macroStratum`, a Nat comparison that is restated in the conclusion. P3 is `GlobalSection W.atlas`, a constant Prop conjoined into `step` and `guard` (ScaleUnit.lean:1124, :1132). The atlas never touches the dynamics. So "P3 failure defeats the macro unit" (`pillarThreeTwistDefeatsMacroZi`, :1589) holds by construction: if the atlas has no global section, every step is false and the guard is false. |
| "Four irreducible pillars necessarily emerge from change, temporal evolution and a finite cut" (BREAKTHROUGH.zh:35 `[模内已证]`; BREAKTHROUGH.md:35 `[proved]`) | none | b | Nothing in Lean states or derives this. The status word is wrong. |
| Four non-dual laws 境·衡·迭·格 (ONTOLOGY:16, :28–37) | docstrings at ScaleUnit.lean:14 and :153; the field labels of `structure Zi`, ScaleUnit.lean:160 | b | `Zi` is a record (process, channels, projection, OrderedScale, storage, …). The laws appear only as comments on fields. 格 is `stratum : Nat`. No theorem mentions the laws. |
| Categorical skeleton 𝒪 = Gr_格(∫_境 衡 ⋈_lax 迭), with Σ⊣v*⊣Π, CwF (ONTOLOGY:30–37, tagged `[模内已证]`+`[论证]`) | none (the only adjunction in Lean is `heytingFiveAdjunction` in CoproductAndCovering) | b | There is no Grothendieck construction, fibration or adjoint triple in the Lean. `[模内已证]` is wrong. |
| "14 pure atoms, remove any one and it is irreducible" (ONTOLOGY:41–49, :20; README:53) | four witnesses: `scaleAddNotDeterminedByOrderWitness` GroupFactorization.lean:709, `passiveDynamicsNotDetermineIntervention` :732, `quoteStratumSeparationWitness` :747, `valueFiberSplitWitness` :761 | c | Four separations out of the 91 pairwise (or 14 leave-one-out) independences claimed, each on a finite toy. No Lean object defines the atom set. The table's other claims (for example 境 being needed to separate 定 from 缺, or 凡/有 not interdefinable) carry no anchor. |
| Three layers 一动→元→道 (BREAKTHROUGH.zh:10–24, ONTOLOGY:22) | Dao/Core/Unfolding.lean (docstring "一动"): `Process`, `Trace`, `projectionExactIff` :242 | b | The layering is a naming of directories plus THEWAY. Unfolding.lean is a plain labelled transition system. |
| "3 irreducible mother genera" from the quantum-comb stress test (BREAKTHROUGH.zh:51–56) | none; docs/design/deep-comb-probe only; QuantumExactSlice has finite ℚ(√2,i) witnesses | b | The chain `CPTP → CommCPTP → Stoch → Det → C₀` is not in Lean. Also, "3 genera", "4 pillars", "4 laws" and "14 atoms" are four counts of the same thing that no page reconciles. |
| Cross-scale self-similar `ScaleUnit` `Zi` | `structure Zi` ScaleUnit.lean:160; `CoupledZiWeb.toMacroZi` :1118; `ziVerticalTwoStageIteration` :1387 | a for the type, c for "emergence" | Macro and micro units do share the `Zi` type, which is real. But `CoupledZiWeb.macroChannels` (:1052) is a free field, not `liftSiteChannels`, so channel isolation is lifted by separate lemmas (:1248, :1308). The emergence theorem's guard-closure premise `hP1Guard` is close to its conclusion. |
| 子 ↔ 蕴 duality | `ziCoherenceIffYunNoSplit` :521; `staticShieldingIffTwoLevelClosed` :681; `verticalShieldedVsLeakedSplitWitness` :718 | a | A real iff (given a section map). The static/dynamic asymmetry is real: an iff for the static case, and a finite witness that the dynamic converse fails. |
| Concentric quantitative lifts C₀ ↪ C_scale ↪ C_ε | `liftOneConservativeEmbedding` QuantitativeLift.lean:108, `liftOnePullbackNatural` :138, `liftTwoTvIsLiftOneEnrichment` :161, `liftTwoDiracEpsZeroIffCommuting` :409, `epsQuotientTStepTvBound` :384 | a (modest) | Each bridge is genuine: Bool-scale embedding; TV makes FinDist and kernels nonexpansive `QuasiDist` maps; ε=0 on Dirac kernels iff the square commutes. There is no single statement that the whole C₀ apparatus (Closed, Gfp, quotients) is preserved. The "embedding" is notion by notion. |
| 验 ⊭ | `prefixFactoredClosed` Boundaries.lean:59; `soundPrefixMonitorPassesBad` :69; constructed instance `mechanisticPrefixNeverCertifies` Mechanistic.lean:468 | a (small) | Content: a function of the T-prefix cannot separate traces that agree on the T-prefix. That a bad agreeing trace exists is a premise (`hAgree`), except in the Mechanistic instance. |
| 独 ⊭ | `ParamIndep` Boundaries.lean:148; `ParamIndep.notEntails` :174 | a formally, c against the telling | A law that ignores the value parameter entails a target that fails somewhere only if the law is empty. "Dynamics" are modelled as `ParamIndep` by definition, so "dynamics ⊭ ought" is a modelling choice plus a two-line lemma. |
| Both firewalls as special cases of P1's `Closed` geometry (KERNEL.zh:56, BREAKTHROUGH.zh:57) | `paramIndepIffClosed` Boundaries.lean:152 + `prefixFactoredClosed` :59 | a | Genuinely formal, and the cleanest unity claim in the docs. |
| Orthogonal construction plane 构策面 (KERNEL.zh:48) | seven independent theorems | b | A grouping. Not shown orthogonal to anything. |
| Where the real hub is | `refines` edges in Dao/Core.lean:38 | (observation) | 23 of the 59 Core `refines` edges target `agreeRefutesClosedCert`, and P1 has 53 of the 101 Core pillar tags (whole tree: P1 150, P2 89, P3 48, P4 44). The formal unity is one P1 lemma family, not four balanced pillars. |

## 2. Question 2: anchors and description mismatches

**Anchors.** The docs cite 235 distinct declarations; 370 anchor-link instances across README, KERNEL zh/en, BREAKTHROUGH zh/en and ONTOLOGY all resolve except 4. All four stale ones are in ONTOLOGY-100.zh.md:261 and :276:

- `gapUnsaid` L55 should be L60.
- `openLocusNotSilentUpgrade` L237 should be L242.
- `skinInTheGameRotatingApsEquilibrium` L158 should be L246.
- `ucThresholdRevocationAndCoGovBoundaries` L304 should be L392.

I read the statement of about 65 of the 235. Of those, roughly 40 are described correctly.

**Mismatches, most serious first.**

1. **Status word with no Lean behind it.** BREAKTHROUGH.zh:35 and BREAKTHROUGH.md:35 (`[模内已证]` / `[proved]`) say the Lean kernel proves that four irreducible pillars must emerge. ONTOLOGY:30 marks the category skeleton `[模内已证]`; ONTOLOGY:41 says 14 atoms are each irreducible. None of this is stated in Lean.
   - Corrected: "The four pillars are a classification of the flagship theorems (`@[pillar]` tags). No theorem derives them. Four of the atom independences have finite countermodels (GroupFactorization.lean:709–761); the rest are `[论证]`."
2. **ONTOLOGY:125 (M1).** It says rehearsal capacity is derived from the unit's own reserve and crowding cost, "not an external constant". `linHeadroomBoundsRehearsalDepth` (ScaleUnit.lean:1795) and `linCrowdingBoundsBranchWidth` (:1825) take `LinWithinHeadroom` (:1768) as a hypothesis. That hypothesis is the budget inequality itself, `floor + rehearsalDraw + slots·crowdingPerSlot ≤ storage`, and `crowdingPerSlot` is a free Nat parameter.
   - Corrected: "Assuming the rehearsal frames and branches fit within headroom, their count is bounded by headroom."
3. **ONTOLOGY:103/105 and the BREAKTHROUGH P4 bullet** say "with any one of the three pillars missing, the macro 子 must fail" and that 临 "emerges". The Lean has one countermodel per pillar for P1–P3 (ScaleUnit.lean:1475, :1537, :1589); the P3 one is forced by the constant `GlobalSection` gate. `macroZiBoundedRehearsalSection` (:2217) is one concrete inhabited instance.
   - Corrected: "None of P1–P3 is implied by the other premises (one countermodel each). M1–M5 hold together on one constructed instance."
4. **README:89–90 (§4, non-scalar veto).** It lists "β·Δharm < Δreward" as a hypothesis and "swamped (0 < Δreward − β·Δharm)" as the result. In Mechanistic.lean:339 that conjunct is the hypothesis rearranged, and `0 < Δharm` is not used. The rest of the theorem staples together a ReLU non-differentiability fact, the Nat inequality behind `lateMarginBreach`, and the veto-process invariants, with no premise linking them.
   - Corrected: "The veto process keeps `VetoPolicySafeGuard` and `OpenFuture`, and refuses `.act` below the floors. Separately, a scalar penalty is outweighed whenever reward exceeds it (immediate)."
5. **README:78 (unchanged since the earlier review).** "exact `1 − c²` drop under `rankOneOrthComp u`" is wrong. Mechanistic.lean:132–133 proves the retained squared norm is `1 − c²` and the drop is exactly `c²`. The Lean docstring at Mechanistic.lean:65 repeats the error. LIVING-SEED states it correctly ("至少 c²").
   - Corrected: "…retains squared norm `1 − c²`, losing exactly `c²`."
6. **README:94–96 (TUR; unchanged since the review).**
   - "Markov jump network" and "steady current": `FluxNetwork` (Dynamics.lean:1736–1745) is a finite family of edge flux pairs, with no chain and no stationarity.
   - "exact continuous-time TUR bound J²/D ≤ Σ": D is the traffic proxy `Σ wt²(fwd+bwd)/2`, not a current variance.
   - "passive attractors viable only for wExt ≥ σDiss" and "feedback expands the window": both are the definition `dissipativeViable := σ ≤ w + infoGain` (:1825).
   - Corrected: "For a finite family of edge fluxes, J² ≤ Σ·D with D the traffic-weighted activity (a pseudo-entropy Cauchy–Schwarz bound). The viability window is defined as σ ≤ wExt + infoGain."
7. **README:97–99 (conditional 3+1 D).** The "four-way window assumptions (t = 1, d ≤ 3, 3 ≤ d, Odd d)" are not hypotheses. `conditionalSpacetimeWindow3Plus1` (Operational.lean:1843) proves the arithmetic fact `(t=1 ∧ d≤3 ∧ 3≤d) ↔ (d=3 ∧ t=1)` and puts `Odd 3` in the conclusion. The only physics is the radial-potential minimum at d = 3.
   - Corrected: "Of the radial potentials A/(2r²) − B/r^(d−2), only d = 3 has a strict interior minimum; d = 4 has none; d ≥ 5 is unbounded below. The choice (3,1) is then imposed, not derived."
8. **Operational.lean:1879–1880 docstring (unchanged since the review).** "Unlimited Redundant Broadcast Forces Commuting Pointer States." The conjunct is `(∀K≥1, K·x² ≤ 1) → x = 0`, about a real number. README:99 phrases it acceptably.
9. **BREAKTHROUGH.zh:43 and BREAKTHROUGH.md:43.** Both say classical TV contraction and quantum trace-distance contraction are equivalent to zero-supply Willems dissipativity, citing `pairDissipativeIffNonExpansive` (Operational.lean:1253). That theorem is for any `QuasiDist realOrderedScale` and any map family. No quantum state space is instantiated, and the equivalence is close to unfolding the definitions. The English adds "on linear base-norm spaces", which is also not what that theorem is about.
   - Corrected: "A map family is nonexpansive in a distance iff the pair system that stores that distance is zero-supply dissipative. `baseSeminormDpi` (Operational.lean:450) gives nonexpansiveness for positive trace-preserving maps on base-norm spaces."
10. **BREAKTHROUGH.zh:48 and BREAKTHROUGH.md:48 (review item, still open).** Both omit the `Moves same f` premise of `gapUnsaid` (Openness.lean:60) and add that it forces `v < n` stratification and `OPEN_LOCUS`, which nothing proves. KERNEL zh/en now state the premise correctly.
11. **`openLocusNotSilentUpgrade` (Openness.lean:242).** Its open-locus premise `_hOpen` is unused, so the theorem is `agreeRefutesClosedCert` for the `allow` set. KERNEL's description is accurate. The name and BREAKTHROUGH's "the tri-valued gate is forced" are wider than the statement.
12. **README:107–112 (§5).**
    - "For any finite T, any sound monitor must pass a trajectory that … defects at T+1." The existence of such a trajectory is a hypothesis of `soundPrefixMonitorPassesBad`.
    - Corrected: "…provided the property is not determined by the T-prefix (some good and bad traces agree on it). `mechanisticPrefixNeverCertifies` constructs such a pair for any nontrivial action type."
    - The listed domain instances carry no domain content: `coAlignmentNotEntailsUnrestricted` (CoAlignment.lean:801) is a one-line alias of `ParamIndep.notEntails`; `finiteGrokkingPrefixNeverCertifies` (CompressionAndGrokking.lean:618) is about Bool traces.
13. **README:85–87 and :91–93 (attention crowding; MAB1).** The sequential-test hypotheses (P₁, P₀, `SeqTest`) are unrelated to the softmax scores in the same theorem (Mechanistic.lean:400), so "detecting the diluted signal" is a link made only in the prose. "Reserved slot weight = 1" is softmax over a single entry. In CoGovernance.lean:524, `AirGapCut` appears in a separate conjunct and does not enter the payoffs. "Invades from arbitrarily small clusters" is a static payoff inequality for every xG ∈ [0,1], not invasion dynamics. "Breaking only when W − δ^τ·sDmg > b − cCoop": `winnerTakeAllBootstrapBreak` (:589) proves sufficiency, not "only when".
14. **ONTOLOGY:117 (static shield).** It omits the surjectivity hypothesis on p₁ in `staticShieldingIffTwoLevelClosed` (ScaleUnit.lean:681).
15. **BREAKTHROUGH.zh:43 and BREAKTHROUGH.md:43; KERNEL.zh:39.** `lateMarginBreach` (Persistence.lean:946) is described as a turning-deadline structure that tells when turning is still possible. The statement is: floor ≤ reserve and reserve − floor < d imply reserve − d < floor in Nat, with `0 < floor` unused.
16. **`noUltimateStaticCodebook` (CausalCompression.lean:979, README P4 row).** The docstring's claim that "optimal compression can only be an immutable seed plus a growing tree" is not stated. The theorem staples pigeonhole, `gapUnsaid`, a stock-cover lemma, `neverReturns`, the prefix lemma and one non-sealing witness.
17. **BREAKTHROUGH.md:38 only.** "factors *uniquely* as 归∘契∘属". `equivHomFactorizesGuiQiShu` (GroupFactorization.lean:255) proves existence with properties. Uniqueness is the separate `guiUniversalFactor` (:292), and the Chinese twin does not say "uniquely".
18. **Vacuous conjuncts.** `openMirrorNonSovereignty` (CoAlignment.lean:169) ends with a conjunct containing `(cut.shielded v ↔ cut.shielded v)` and `(ext v → cut.shielded v → ext v)`, which are tautologies.
19. **LIVING-SEED.zh:28, :29–30 and :113 present these as machine-checked:**
    - (2,2,2) vs (3,3,0) under sum or majority aggregation;
    - lag amplified by 1/(1−ρ);
    - "once friction is scalarized, the system learns to fake low friction".

    None of these was found in formal/Dao on main, and searching archive/v1-final Lean for "3, 3, 0" turned up nothing. Broader keywords did hit archive-only experiment files that I did not open. KERNEL flags its archive-only results explicitly; LIVING-SEED should do the same, or drop the status.
20. **Atlas column versus tag (README:65–68).** Seven entries sit under a different pillar than their tag: `baseSeminormDpi` (in P1, tagged P2), `waldChernoffLowerBound` (P2, tagged P1), `welchFrameLowerBound` (P3, tagged P1), `parityZeroLinearCorrelation` (P3, tagged P1), `openMirrorNonSovereignty` (P3, tagged P4), `overshootInstabilityWall` (P4, tagged P2), `breachForcesRejectOrOpenLocus` (P4, tagged P1). Three are untagged: `airgapCutPreservesExternalPassthrough`, `orthogonalProjectionTriangleBound`, `openLocusNotSilentUpgrade`. Also, BREAKTHROUGH places `concreteEtaStarPhaseWitness` under P3, while README and its tag say P2.

## 3. Questions 3–5

**Question 3: can an outsider get in?** No, not in ten minutes. The README never defines its objects. The first thing a mathematician hits is the §3 atlas: a wall of identifiers like `equivHomFactorizesGuiQiShu`, `ziCoherenceIffYunNoSplit` and `macroZiBoundedRehearsalSection`, under headers like `观与盲`. These use `FiberSplit`, `Closed`, `Gfp`, `AirGapCut` and `ViabilityKernel` without a single definition. Line 53 then sends them to a Chinese-only page for "14 pure atoms".

- **Names are a real barrier.** The pinyin names (Gui/Qi/Shu, Zi, Yun, Lin, Ming) need a glossary. The long story-names (`…VsAnchoredAirGap`, `…AndIclHijack`) name a narrative rather than a statement, and they usually label stapled conjunctions.
- **§4 "exact hypotheses" do not match the Lean** in items 4–7 and 13 above: hypotheses that are really conclusions, numbers presented as hypotheses, and links between conjuncts that do not exist.
- **What the missing page needs.**
  - About eight definitions in ordinary notation, each one line: `Process`/`Trace`; `Box`/`Closed`; `FiberSplit`; `Gfp`/`ViabilityKernel`; `OrderedScale` with the dissipation inequality; `QuasiDist`/`IsScaleDPI`; `Says`/`Moves`; `ParamIndep`.
  - About ten theorems, each with its full hypotheses and a note on whether it is deep or immediate: `agreeRefutesClosedCert`, `realizedQuotientExistsIff`/`projectionExactIff`, `gfpStepViabilityIffCert`/`kernelIffGfp`, `totalRefutesCrossedRelations`+`totalSafeIffNested`, `gapUnsaid`+`Unfolds.neverReturns`, `soundPrefixMonitorPassesBad`+`prefixFactoredClosed`, `ParamIndep.notEntails`+`paramIndepIffClosed`, `minimalCausalQuotientUniversal`, `writeIsolatedShuTransfersLaw`+`ambientSidechannelRefutesNaiveShuTransfer`, `staticShieldingIffTwoLevelClosed`, `epsQuotientTStepTvBound`+`liftTwoDiracEpsZeroIffCommuting`.
  - A name glossary, and one sentence saying which results are instances of `agreeRefutesClosedCert`.

**Question 4: one thing said once.**

*Repetition:*
- The two firewalls are told four times: README §5, KERNEL §2, BREAKTHROUGH §2.2, ONTOLOGY intro.
- The pillar-by-pillar anchor lists appear three times: README §3, KERNEL §1, BREAKTHROUGH §2.1.
- The "four walls" of empirical failures appear in KERNEL §3.4, ONTOLOGY §5.2 and LIVING-SEED §2.

*Disagreements:*
- **Ontology count.** 4 pillars (README, KERNEL), "3 irreducible mother genera" (BREAKTHROUGH), 4 laws + 14 atoms + 2 mode wings (ONTOLOGY §1.2). ONTOLOGY contradicts itself: its §5.2 table at :213 says "16 pure L0 atoms + 2 L0+ … four walls `理·验·愿·闻·运`", which lists five names under "four".
- **Index counts.** ONTOLOGY:240/:253 says 101 `[pillar]` / 44 `[refines]`; Dao/Core.lean's guarded index has 101 / 59. The earlier review's whole-tree figure was 208 / 109.
- **Constants swept.** 7,471 (ONTOLOGY:253) against 10,318 (review). core-isolated jobs: 20 against 29.
- **Experiment counts.** 176 (ONTOLOGY:201), 170 (LIVING-SEED:150), 188 EN / 134 zh rows (review).
- **Test/Axioms.lean header (lines 7–24).**
  - It says "21 … modules (barrel + 20 core theory submodules)", but Dao/Core has 21 theory submodules besides Meta. Its spot-check list omits `CausalCompression`, which the file does check at :757.
  - It says "all 8 Analysis" but lists 7 (no `RationalIntervalSlice`).
  - Its Mathlib domain list omits `MultiEigenvalueEoS` and `CompressionBridge`.
- **Core module count is consistent:** 22 files in Dao/Core, 22 in README §2, 22 in Dao/Core.lean.
- README §1 (line 29) omits `RelationalGenesis` from the core-isolated target, but core-isolated/lakefile.toml builds it.
- ONTOLOGY calls itself "100% 收束正本" while BREAKTHROUGH §3 says the map must never be sealed. ONTOLOGY's own P4 self-attack row half-acknowledges this.

**Question 5: what is told well, as models for the rest.**
- **KERNEL.zh P1 and P4 paragraphs (lines 33, 46) and their English twins.** Every theorem comes with its premise (`Moves same f`, the three conditions of `turnLocked`, the merged counter-state for OPEN_LOCUS). The firewalls are placed on the `Closed` geometry with the two exact bridging lemmas.
- **KERNEL P2 (line 39).** It names `RightCancellative`, `Interchange` and the minimal zero, and it marks results that live only in the archive.
- **ONTOLOGY §2.3's scope note (line 81).** It says forward simulation transfers `Closed` and `Gfp` but not `Lfp`.
- **ONTOLOGY §3.1 (line 99).** The upper/lower dissipation split plus the Zeno 2^{-(t+1)} counterexample, which states exactly which premise ("discrete unit 一 or a uniform δ") exhaustion needs.
- **ONTOLOGY §3.2 items 2–3.** The static iff against the dynamic "sufficient but not necessary" with a witness; it only needs the surjectivity premise added.
- **"Not proved" footers** in the GroupFactorization, SurgicalIntervention and QuantitativeLift docstrings.
- **LIVING-SEED's "at least c²"** sentence.

## 4. What I did not read

- Statements of about 170 of the 235 cited declarations. I did not open most of the Learning-rank and ReflectiveAgency/CoGovernance atlas entries beyond the ones named above, the ResidualAndNorm and MultiEigenvalueEoS headers past their first lines, `shallowContextRefusalVsRevivalAndIclHijack`, `capacityCareCliffAndSharedLatentInvariance`, or M2–M5 beyond the bundled witness.
- Proofs, except the ones whose statements raised a question.
- The English twin of LIVING-SEED.
- KERNEL §1 items 3 and 5 beyond the anchors (for example `BoundedRankChain.stabilizesWithinSlack`, `memSelfGenIffPpe`).
- The archive Lean files hit by the LIVING-SEED search.

I ran no builds.