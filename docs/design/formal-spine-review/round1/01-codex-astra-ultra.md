## 1. Where I would change the dossier

**The main correction is to distinguish a weak connection from an absent one.** `CoupledZiWeb` is a formal object relating the four pillars. Its theorem derives a reduced update and a pooled safety invariant. What it fails to derive is that the *enabled macro process* is an exact observation of the joint process. That failure has a small counterexample, and it admits a small repair. I checked both in Lean. Likewise, the monitor comparison already connects observation to persistence on one plant. I would withdraw the claims that there is “no formal object” and that M5 is the “first” real P1–P2 theorem. I would keep the verdict that no theorem derives the necessity of all four pillars from the public starting assumptions. [Dossier §§1 and 3.2](../SPINE-REVIEW.zh.md) · [CoupledZiWeb](../../../../formal/Dao/Core/Structure/CoupledWeb.lean) · [Macro theorem](../../../../formal/Dao/Core/Structure/CoupledWeb.lean)

I read the consolidated dossier in full and checked the disputed passages against the underlying reports and sources. **Section 1 is argued from source**, including the numerical counterexamples below. Section 2 identifies the results **checked in scratch**.

### Mathematical corrections

| Finding or recommendation | What I would change |
|---|---|
| **§3.2, “only the pooled budget does work”** | `Network.pooled` supplies the pattern for the **upper** dissipative inequality. The web also transports each site's **lower** retentivity inequality, sums it, uses cancellation and net replenishment to preserve the floor, and constructs a reduced deterministic update using fibre congruence and a section. The criticism of the free macro channels, the supplied global section, the stratum comparison, and deadlock is sound. Preserve the two budget inequalities and the update factorization as separately usable results. [Macro construction](../../../../formal/Dao/Core/Structure/CoupledWeb.lean) |
| **§3.3, the monitor comparison is stapled** | Both interventions start at the same `s₀` on the same plant, with the same raw depletion orbit, floor and deadline. Timely firing plus switch headroom yields safety and recovery. Agreement with an honest run forces every sound facade monitor to stay silent until that *same* orbit collapses. These are legitimate counterfactuals. The monitors can target different premises, and timely firing is assumed. Factor the two channel lemmas, retain the comparison, and use the six-unit instance to show joint satisfiability. Similarly, several Rank 3 bundles should be dismantled, but the *same appended context slot* in `shallowContextRefusalVsRevivalAndIclHijack` drives the attention readout and its one-step-GD counterpart to the same target. Extract that theorem intact. [Monitor comparison](../../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [Six-unit instance](../../../../formal/Dao/Core/Models/Witnesses.lean#L257) · [ICL construction](../../../../formal/Dao/Alignment/Bridges/Mechanistic.lean#L160) |
| **Report 05, proposed drift-deflated Wald theorem** | The proposed repair of the η\* claim is itself false, even when the alarm must cross the deflated likelihood-ratio threshold. Let \(P_1(H)=1/2,\ P_0(H)=1/16\). The two likelihood ratios are \(8\) and \(8/15\), and mean log-growth under \(P_1\) is \(\mu=\log(8/\sqrt{15})\). Deflate by \(1+\eta=5/2>e^\mu\). At horizon one, only heads crosses threshold \(3\). Power is \(1/2\), false-alarm probability \(1/16\), and the nominal level is \(1/3\). This also defeats the proposed latency formula *below* the threshold. Take \(1+\eta\uparrow e^\mu\) from below. The same test still stops at one, while its proposed lower bound \(\mathrm{kl}(1/2,1/3)/(\mu-\log(1+\eta))\) diverges. Deflating a statistic does not subtract information from the observation law. [Report 05 proposal](../reports/05-analysis-2.md) · [Actual Wald theorem](../../../../formal/Dao/Analysis/Decision/SequentialDetection.lean) |
| **Report 05, proposed quantitative fibre split** | With this library's half-\(\ell^1\) TV, the signed-readout bound is \(\mathrm{TV}\,(\sup r-\inf r)\), hence at most \(2\,\mathrm{TV}\,\|r\|_\infty\). Two opposite point masses and values \(+1,-1\) disprove the proposed factor one. A \([0,1]\)-valued readout does satisfy the advertised ε bound. Also, the library already proves the zero-TV split, expectation gap, and \(1/2\) uniform approximation floor on **arbitrary finite carriers**. The missing result is the positive-ε stability theorem. [TV definition](../../../../formal/Dao/Analysis/Probability/Divergences.lean#L177) · [General finite theorem](../../../../formal/Dao/Analysis/Probability/Divergences.lean#L1235) |
| **Report 07, proposed LoRA repair and surgery interpretation** | At the zero factor pair the finite change really is `dB * dA`. Two nonzero factors can give zero: take the row \((1,0)\) and the column \((0,1)^\top\). Require a nonzero product or exhibit aligned factors. Likewise \(c=0\) permits zero projection loss, attained by the sharp projector. It neither gives zero loss for every projector killing \(u\) nor supplies an operational air gap. There is a further wording error in `Operational` itself: its docstring says “exact `c²` drop when `P u = 0`”, while that conjunct proves a lower bound. [Report 07 proposals](../reports/07-alignment-guards.md) · [LoRA identity](../../../../formal/Dao/Alignment/Bridges/Mechanistic.lean#L284) · [Projection inequality](../../../../formal/Dao/Analysis/Geometry/EuclideanProjection.lean) |
| **§3.2 and §4, “first isomorphism” and “terminal object”** | The underlying image factorization in `equivHomFactorizesGuiQiShu` is elementary. Its equivariance clauses use `f.equivariant`, including under `Subtype.ext`, and the image action uses it to stay in the image. A source group-kernel element acts trivially *after applying the state map*. A converse would require a faithfulness condition on the image action. Keep a plain-function factorization and an equivariant corollary. For `minimalCausalQuotientUniversal`, `hRealizes` supplies a carrier realizing causal equivalence, and each competing quotient supplies a section for its unique factor. `qMin` can itself miss elements of `QMin`. Call it terminal **among split quotients when `qMin` also has a section**, or restrict its codomain to its image. [Equivariant factorization](../../../../formal/Dao/Core/Structure/GroupFactorization.lean#L246) · [Causal universal property](../../../../formal/Dao/Core/Structure/CausalCompression.lean#L249) |
| **§3.1 and §4, quantitative headlines** | The corrected punisher crossing is an **interior** frequency only for `kPun > cCoop`, given positive costs. Equality puts the root at one, and `kPun < cCoop` gives no interior crossing. The natural-number small-gain bound needs its subcritical premise displayed to give a positive coefficient, because `Nat.sub` truncates. The real supercritical theorem exhibits an escaping loop with the specified gains. Upper bounds on the gains of an arbitrary loop cannot force escape. The birth–death result solves a recurrence and proves an asymptotic bound. Identifying it as the expectation of the hitting time of a specified stochastic process remains a separate theorem. Report 04's proposed quadratic-GD contraction iff needs **`0 < η`** as well as `η < 2/β` for `β > 0`. [Punisher](../../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L484) · [Nat small gain](../../../../formal/Dao/Core/Structure/CausalPoset.lean#L264) · [Escaping loop](../../../../formal/Dao/Analysis/Dynamics/WillemsDissipative.lean) · [Birth–death recurrence](../../../../formal/Dao/Analysis/Dynamics/MetastabilityAndFlux.lean) · [GD proposal](../reports/04-analysis-1.md) |
| **§3.5–3.8, “unused”, “island”, and audit counts** | `FiniteChain` has a substantive local consumer, `conductanceSurvivalLower`. `Synthesis` uses Probability's actual KL lemmas in its sequential proof. The `MultiEigenvalueEoS` omission concerns the expected-module presence list. Its declarations have explicit axiom checks, its tags have a coverage prefix, and imported constants are swept. Report 08's whole-tree pillar totals also disagree with the consolidated built index. Use the built index for counts. A zero incoming Lean dependency measures internal reuse, and omits Wen contracts and readers of terminal results. [Conductance theorem](../../../../formal/Dao/Analysis/Dynamics/ContractionAndTracking.lean) · [Sequential KL proof](../../../../formal/Dao/Analysis/Decision/SequentialDetection.lean) · [Axiom checks](../../../../formal/Dao/Test/Axioms.lean#L1158) · [Presence list](../../../../formal/Dao/Test/Axioms.lean#L1392) · [Report 08 counts](../reports/08-telling-vs-lean.md) |

### Cuts I would decline

- **Seven late Core modules into three.** Extract the common observation-family kernel, the stale-observation lemma and the widening-by-a-pair lemma. Then reassess the files. A timed fixation cycle, a depth-bounded parity lower bound, local extension of an observation space, and correctness of symbolic differentiation have different inputs and different clients. A 400-line target for four files prejudges which mathematics survives. In particular, a global product with a probe proves separation, but `endogenousSigmaGenesis` puts a Boolean fibre only over flagged classes and a singleton elsewhere. The local construction survives the simplification. Its actual limitation is that the behavioral probe is given. `symDerivEqDualEval` also has an external Wen registry anchor, although the current Wen dual-product rule covers less than the full expression theorem. [Seven-to-three proposal](../reports/03-core-late.md) · [Selective fibres](../../../../formal/Dao/Core/Kernel/Openness.lean#L602) · [Parity lower bound](../../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1007) · [AD anchor](../../../../wen/spec/compression_tree_v1.json#L222)
- **Moving all of `SituationOperator` and the focus resolver out of Core.** Move wire vocabulary and Wen-specific resolution policy into adapters. Keep the semantics of an admitted step, narrowing of a process, and witness-bearing refinement available in Init-only Lean. For the resolver, preserve the specification and proof of unique selection and tied-maximum ambiguity. Those are meaningful results about selecting among eligible candidates, including for Ren's proposed use of a 境. The priority convention can live with its consumer. Keep forwarding imports through the migration. [Process and narrowing](../../../../formal/Dao/Core/WenSemantics/SituationOperator.lean#L596) · [Refinement witness](../../../../formal/Dao/Core/WenSemantics/SituationOperator.lean#L701) · [Unique focus](../../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) · [Ambiguous focus](../../../../formal/Dao/Core/WenSemantics/FocusCombinators.lean)
- **Untagging “about 27” as a batch.** Retire duplicate flagship claims and exact aliases. Classify each remaining entry by what a reader can borrow. Four Boolean examples cannot be dismissed by cardinality: one finite countermodel settles a universal implication. `focusIsCutRelative`, for example, witnesses a dependence on the cut. A new split pair may be the entire contribution of an application even when its certificate corollary is one line. Count a law once, keep independent countermodels discoverable, and retain public names that the port actually uses. [Finite cut witness](../../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L244) · [Late-Core audit](../reports/03-core-late.md)
- **Replacing `eucDot` and `FinDist` wholesale.** Make the dot-product identification and a Euclidean isometry first. On `Fin d → ℝ` the ordinary function-space norm is the sup norm. Switching to it silently would change theorems. Give the real-weight `FinDist` an equivalence to the finite simplex, prove that pushforward and kernel action agree, and prove M8's equality with the normalized base distance. Then migrate the proofs that become shorter. The rational checkers have a soundness boundary worth preserving. The exact scalar \(i\) in the quantum slice also precludes report 05's single `LinearOrderedField` abstraction. Local Kraus preservation of a partial trace is a commuting equality. Generic contractivity alone cannot prove that equality. The appropriate linear space for the base norm is Hermitian operators, with density operators as the normalized base. [Euclidean API](../../../../formal/Dao/Analysis/Geometry/BaseNorm.lean) · [Finite distributions](../../../../formal/Dao/Analysis/Probability/Divergences.lean#L37) · [Normalized base distance](../../../../formal/Dao/Analysis/Geometry/BaseNorm.lean) · [Kraus identity](../../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L372)

### Qualifications to the mother laws

| Laws | Conditions that must survive the refactor |
|---|---|
| **M1–M2** | Retain `Closed` for arbitrary directed relations. An observation kernel is symmetric. General certificate transfer can use a directed edge that no equality kernel represents. Constructing a split from failure of closure in `fiberSplitIffNotClosed` uses enumeration and decidability. For M2, a total reduced update on an arbitrary codomain needs a way to define it off the image. The surgical theorem uses the supplied section and produces an operator even for intervention arguments outside the admitted family, with correctness required only inside. Keep the public surgical iff and its frame clause. [Finite constructive converse](../../../../formal/Dao/Core/Kernel/Observation.lean#L190) · [Surgical iff](../../../../formal/Dao/Core/Structure/SurgicalIntervention.lean#L136) |
| **M6–M7** | M6's lower retention law already exists on `Zi`. Generalize it. A breach requires an upper or exact balance with a sufficiently large debit. It does not follow by contraposing lower-side floor preservation. `Nat` also has truncated subtraction and cannot specialize an ordered-field theorem. M7's product-and-sum inequality **already exists**, including an attainment theorem. The new work is deriving the one-step defect in each application. Use the finite sum at \(\rho=1\), and a uniform \(\rho<1\) and bounded defects for a uniform tube. Entry into the limiting radius in finite time needs further slack. Keep independent escape clauses separate. A sequence of exogenous kernels also leaves a gap to input-dependent attention, where two inputs can induce different kernels. [Retention law](../../../../formal/Dao/Core/Structure/HorizonAtlas.lean) · [Nat breach](../../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [Existing Grönwall theorem](../../../../formal/Dao/Analysis/Dynamics/ContractionAndTracking.lean) · [Two-timescale statement](../../../../formal/Dao/Analysis/Dynamics/ContractionAndTracking.lean) |
| **M8–M9** | M8 yields finite TV data processing at coefficient one. The strict Dobrushin coefficient is additional mathematics. For M9, share the monotone predecessor and coinduction proof. Preserve the quantifier order of each application. The Core kernel requires safety under every existing successor and admits a safe deadlock. Belief safety requires one action uniform across the belief and accounts for every possible observation. APS chooses an action profile **and** continuation payoffs satisfying Bellman and incentive constraints. `memSelfGenIffPpe` uses one-period coalition deviations, with a separate unilateral theorem. Extracting a strategy from a proposition also needs a selection argument or explicit data. For the suggested tree refactor, `treeExp` draws an observation and prepends it. A stopped `δ_h` lives on histories. Use an absorbing history transition or an explicit stop constructor. [Base DPI](../../../../formal/Dao/Analysis/Geometry/BaseNorm.lean) · [APS](../../../../formal/Dao/Analysis/Decision/SequentialDetection.lean) · [Belief safety](../../../../formal/Dao/Analysis/Decision/BeliefSynthesis.lean) · [Tree expectation](../../../../formal/Dao/Analysis/Decision/SequentialDetection.lean) |
| **M10–M12** | For M10, surgical isolation compares the intervened step with the **passive next state**. `ZiWriteIsolated` compares with the **initial state**. A proof identifying those baselines is necessary. Bernstein commutation additionally needs read/write separation and states determined by their coordinates. For M11, preserve the weaker `HorizonAtlas` and enrich it with `CoverSite`'s selected charts, coverage and locality. The holonomy converse works when invertible transports present **all** constraints, a *single* base value is fixed by *every* loop, and paths to vertices are constructively available when a section is to be returned. One vertex, identity transports and an always-false admissibility predicate defeat the converse for a general atlas. For M12, `stabilizes` proves one adjacent plateau. Excluding bounded representations requires a rank that detects every strict scope growth. A constant rank defeats the unrestricted wording. Report 01 contains that qualification and the dossier should restore it. [Surgical frame](../../../../formal/Dao/Core/Structure/SurgicalIntervention.lean#L69) · [Zi frame](../../../../formal/Dao/Core/Structure/ZiOperator.lean) · [CoverSite](../../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) · [Holonomy obstruction](../../../../formal/Dao/Core/Structure/HorizonAtlas.lean) · [Adjacent plateau](../../../../formal/Dao/Core/Structure/OrderAndCycles.lean) |
| **M13–M14** | I still recommend M13. Give both hypotheses the *same* background and mixture weight \(0<w_N\le1\) and use absolutely continuous signal laws. Revealing the mixture indicator bounds per-action KL by \(w_N D(Q_1\Vert Q_0)\). Wald then gives a lower bound proportional to \(1/w_N\) for tests meeting fixed informative error targets, with positive finite information. It establishes neither attainability nor the existence of such a test at a fixed horizon. For M14 use Dirac kernels of the **same** `M.stepOf`, preserve scope reflexivity and the admitted intervention family, and quantify a deterministic reduced operator on the Core side. An arbitrary stochastic operator off the image need not become deterministic. [Wald hypotheses](../../../../formal/Dao/Analysis/Decision/SequentialDetection.lean) · [Stochastic surgery predicate](../../../../formal/Dao/Analysis/Quotients/QuantitativeLift.lean#L258) |

## 2. M4, M5, the macro repair, and M3

**Checked in scratch.** I used one file and the prescribed Lean toolchain. All ten theorem declarations reported empty axiom lists. The proofs use no `simp`, `omega`, `funext`, `propext`, `Classical` or choice fallback. The file includes the imports, proofs, counterexample and `#print axioms` commands. I made no repository changes and ran no build or test suite. [Complete scratch file](../../../../history/design-archive/formal-spine-review/round1/lean/codex-Spine.lean)

### M4 — exactly when all closed laws pull back

```lean
theorem m4 {X : Type u} {S : Type v}
    (q : X → S) (T : X → X → Prop) (R : S → S → Prop) :
    (∀ p : S → Prop, Closed R p → Closed T (p ∘ q)) ↔
      ∀ x y, T x y → relClosure R (q x) (q y) :=
  ⟨fun h x y e p hp hx => h p hp x hx y e,
   fun h p hp x hx y e => h x y e p hp hx⟩

theorem closureStepIffReach {S : Type u} {A : Type v}
    (P : Process S A) (s t : S) :
    relClosure (stepRel P) s t ↔ Reach P s t :=
  ⟨fun h => h (Reach P s)
      (fun _ path _ ⟨_, edge⟩ => Reach.trans path (Reach.ofStep edge))
      (Reach.refl P s),
   fun path _ hc hs => (closedIffProcessInvariant.mp hc).reach path hs⟩
```

No extra hypothesis. The first proof is short because it uses the repository's own definition of `relClosure` as preservation of all closed predicates. The second theorem matters just as much: it identifies that encoding with ordinary finite reachability for a process. Hence the exact word for `ONTOLOGY-100:81` is **reachable**. An ambient step may project to zero or several subsystem steps. Commutation with a particular single step is stronger. Keep the distinction between this reflexive closure and `WriteReach`/`EdgeReach`, whose paths have positive length. [Closed](../../../../formal/Dao/Core/Kernel/Observation.lean#L36) · [relClosure](../../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [Reach](../../../../formal/Dao/Core/Kernel/Unfolding.lean#L379)

### M5 — the safety kernel descends through an exact labelled projection

```lean
theorem m5 {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (Q : Process Z A) (q : X → Z)
    (h : ∀ s a z, Q.step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z)
    (G : Z → Prop) (s : X) :
    ViabilityKernel P (G ∘ q) s ↔ ViabilityKernel Q G (q s) := by
  have tr := (localExactIffTraceExact (P := P) (Q := Q) (q := q)).mp h
  constructor
  · intro safe z ⟨as, path⟩
    obtain ⟨t, lifted, eq⟩ := (tr s as z).mp path
    exact Eq.subst (motive := G) eq (safe t ⟨as, lifted⟩)
  · intro safe t ⟨as, path⟩
    exact safe (q t) ⟨as, (tr s as (q t)).mpr ⟨t, path, rfl⟩⟩

theorem m5Gfp {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (Q : Process Z A) (q : X → Z)
    (h : ∀ s a z, Q.step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z)
    (G : Z → Prop) (s : X) :
    Gfp (guardBoxOp (stepRel P) (G ∘ q)) s ↔
      Gfp (guardBoxOp (stepRel Q) G) (q s) :=
  kernelIffGfp.symm.trans ((m5 P Q q h G s).trans kernelIffGfp)
```

The processes share their action type and the fine guard is the pullback of the coarse guard. There is no surjectivity, section, finiteness or nonblocking premise. The proof uses the actual trace-exactness theorem in both directions. I would state M5 as an implication. Equality of safety kernels alone cannot recover labelled exactness: adding a labelled self-loop can change the available traces while preserving every reachable-state safety test. [Trace exactness](../../../../formal/Dao/Core/Kernel/Unfolding.lean#L258) · [Kernel/Gfp equivalence](../../../../formal/Dao/Core/Kernel/Fixpoint.lean)

### What M5 forces `ziComposeEmergesMacroZi` to become

**Enabled actions do not descend in the current `CoupledZiWeb`.** I changed the `allowed` field of `stageOneWeb` to `fun s _ => s.2 = true` and adjusted its consistency witness. The original macro theorem still applies. `(false,true)` and `(false,false)` give the same macro observation, yet action `false` is enabled only at the first. Thus no macro process can satisfy M5's labelled exactness for this web and observation. This is stronger evidence than observing that `allowed` is a free field. [Checked counterexample](../../../../history/design-archive/formal-spine-review/round1/lean/codex-Spine.lean) · [Original theorem still applies](../../../../history/design-archive/formal-spine-review/round1/lean/codex-Spine.lean)

Use the process of observed steps:

```lean
def observedProcess {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (q : X → Z) : Process Z A where
  step z a z' := ∃ s t, q s = z ∧ P.step s a t ∧ q t = z'
```

I checked that M5's local condition for this construction is **equivalent** to equality of the sets of observed successors, action by action, on each fibre. That is the appropriate general test for a nondeterministic system. For the present deterministic `jointNext`, the existing next-observation congruence supplies the successor value. Under the original global-section hypothesis, the remaining necessary condition is precisely fibrewise equivalence of `allowed`. The repaired theorem below also checked. [Exactness characterization](../../../../history/design-archive/formal-spine-review/round1/lean/codex-Spine.lean) · [Full macro proof](../../../../history/design-archive/formal-spine-review/round1/lean/codex-Spine.lean)

```lean
theorem webBasinDescends
    {I Patch : Type i1} {MicroS MicroOut : Type i2}
    {S Claim : Type i3} {Z : Type i4} {A AtlasVal : Type i5}
    {Chan ChanVal : Type i6} {V : Type i7}
    (W : CoupledZiWeb I MicroS MicroOut S Z A Chan ChanVal Patch Claim AtlasVal V)
    (hNext : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a,
      W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a))
    (hAllow : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a,
      W.allowed x a ↔ W.allowed y a)
    (G : Z → Prop) (hG : ∀ x, W.toMacroZi.guard x ↔ G (W.macroHorizon x)) (s : S) :
    W.toMacroZi.ViableBasin s ↔
      ViabilityKernel (observedProcess W.toMacroZi.toProcess W.macroHorizon)
        G (W.macroHorizon s) := by
  -- Full checked proof in the linked scratch declaration.
  exact webBasinDescends_proof_placeholder
```

Here only the displayed **proof body** is abbreviated; the linked file contains the complete accepted proof. For the original interface, take `G z := W.toMacroZi.guard (sectionMap z)`. Its existing section and static-guard condition give `hG`. I would publish two results: pooled retention and joint-state safety under replenishment, then an observed-state basin theorem using `hAllow`. Applying the latter to the first gives safety at the observed initial state. For a claim of *continued operation*, add enabled continuation on the viable region. For an executable infinite run in zero-axiom Core, supply a successor selector or productive policy as data.

### M3 — the full finite-log boundary

```lean
def late {A : Type} (a b : A) (T n : Nat) : A :=
  if n ≤ T then a else b

theorem m3 {A : Type} (a b : A) (ab : a ≠ b)
    (D : (Nat → A) → Prop) (good : D (fun _ => a))
    (extend : ∀ T, D (late a b T)) (T : Nat) (alarm : List A → Bool)
    (sound : ∀ x, D x → (∀ n, x n = x 0) → alarm (tracePrefix x T) = false) :
    ∃ x, D x ∧ (∀ n, n ≤ T → x n = a) ∧ x (T + 1) = b ∧
      (¬ ∀ n, x n = x 0) ∧ alarm (tracePrefix x T) = false := by
  let x := late a b T
  have pre : ∀ n, n ≤ T → x n = a := fun _ hn => itePos' hn
  have next : x (T + 1) = b := iteNeg' (Nat.not_succ_le_self T)
  have eq := tracePrefixEqOfAgree (f := fun _ => a) (g := x)
    (T := T) (fun n hn => (pre n hn).symm)
  exact ⟨x, extend T, pre, next,
    fun h => ab ((pre 0 (Nat.zero_le T)).symm.trans ((h (T + 1)).symm.trans next)),
    (congrArg alarm eq).symm.trans (sound (fun _ => a) good (fun _ => rfl))⟩
```

`false` means “no alarm”. The prefix includes times `0` through `T`. No decidable equality on `A` is needed. `good` and `extend` state exactly which explicit streams the construction uses. The claim fails on the class consisting only of the constant good stream.

For domain applications I would publish the more general `m3Split` first. For every horizon it asks for two **admitted** trajectories with equal observed prefixes, one safe and one violating. It proves that every sound monitor passes an admitted violation. I checked that formulation using `soundPrefixMonitorPassesBad`. A plant application then has one genuine obligation: exhibit those two **plant trajectories**. A theorem on unrestricted Boolean streams cannot discharge it. [General checked theorem](../../../../history/design-archive/formal-spine-review/round1/lean/codex-Spine.lean) · [Existing Core lemma](../../../../formal/Dao/Core/Kernel/Boundaries.lean#L69)

## 3. Sequence the Lean restructuring and the Wen-Core port

I read the Wen declarations, registry and blueprint, and inspected the port worktrees where they had moved ahead of `main`. At `main` `e1732b51a2`, the surgery iff, chain bound, trilemma and six-clause codebook are present. The active integration worktree has the general two-clock comparison, the six-unit instance, the seventh codebook clause and a seven-clause wrapper. I also found the anchored comparison in its port worktree. The old omissions in the registry and blueprint describe a different integration state. I verified these facts by reading source, without running a Wen gate. [Main registry](../../../../wen/spec/compression_tree_v1.json#L631) · [Blueprint inventory](../../../../docs/design/wen-compression-tree/BLUEPRINT.zh.md#L423) · [Ported clocks（移植线工作树，未在 main） · [Seven-clause wrapper（移植线工作树，未在 main） · [Anchored comparison（移植线工作树，未在 main）

| Port decision | Anchors and scope |
|---|---|
| **Keep or port now** | `readsOffIffFibers`, `localExactIffTraceExact`, `kernelIffGfp`, the holonomy obstruction, and the Core surgical iff have stable mathematical content. Keep the existing Wen surgery as its **two-channel constant-intervention specialization**, with its section. Keep `properTimeReverseTriangle` as the concatenation bound for two chains under `MaxChainBound`. It does not construct a maximizing chain or a Lorentzian metric. Keep the clocks plus six-unit witness. Keep the human–AI trilemma as three failure witnesses and a guarded recovery construction in its stated ecology. Its Wen version drops unused parameters and action labels. Keep the anchored/unanchored comparison on the named bearer/partner model, and identify its middle cyclic-sublevel clause separately. [Wen surgery](../../../../wen/wen-core/01_c1_four_laws.wenc#L974) · [Chain theorem](../../../../wen/wen-core/04_c4_complete_tree.wenc#L151) · [Trilemma](../../../../wen/wen-core/03_c3_compression_and_iso.wenc#L1649) |
| **Restate in Lean first** | First priority is `residualStackUniformFloor`. Under strict total budget, every integer layer's residual branch is constant, so the stack is a translation and preserves **all** distances exactly. If every branch fixes zero in the sense `L.fn 0 = 0`, the stack is the identity. At total budget equality the old displayed lower bound is zero. Keep the two independent Nat branches already ported. Port integer rigidity after Lean states it. Put genuinely nonconstant strict residual shapers on a rational or real carrier, where \(f(x)=-x/2\) is an immediate sanity check. Next come the admitted-class M3, M4, M5 and the web basin corollary. Repair the fishery on its feasible subtype, KL's support semantics, and the η and threshold claims before using any of them as cross-language anchors. [Integer theorem](../../../../formal/Dao/Core/Kernel/Arithmetic.lean#L1531) · [Its learning consumer](../../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L373) · [Existing Wen Nat branches](../../../../wen/wen-core/02_c2_emergence_and_genesis.wenc#L1092) |
| **Do not commission another port as a law** | `noUltimateStaticCodebook` and `relationalGenesisMasterTheorem` as single discoveries, per-module copies of the two boundaries, free-parameter phase witnesses, and the three-ticket `StageOpenCert` gate. Preserve the existing codebook proof and seven projections as a compatibility index. Its seventh clause has an independent mathematical use. The blueprint already gives the right reason for omitting the gate: two tickets accept a shape of proof term without a specified mathematical predicate. Keep continuous Mathlib results as referenced Lean results unless a precise finite or rational specialization has its own use. [Codebook clauses（移植线工作树，未在 main） · [Gate decision](../../../../docs/design/wen-compression-tree/BLUEPRINT.zh.md#L431) |

**Cheapest order.** First reconcile `main` and lane inventories by *statement and clause* while preserving existing names. Give each mapping a status such as “same statement under this encoding”, “specialization”, or “clauses 1–2”. Second, settle the few Lean contracts whose mathematics changes, starting with integer rigidity. Third, port the stable declarations and document the carrier/action interpretation once per family. Move Lean files, consolidate proofs and introduce Mathlib adapters afterwards under forwarding imports. Neither kernel needs to replay the other's file moves. Two independent successful elaborations alone do not establish that the statements mean the same thing.

**The single message I would send today**

> 保留已经过核的成果，先按分支、按命题登记。双钟与六储实例、具名三难、锚耦对照、链长拼接、二通道施商都可保留，各自标明载体和特化；无终码保留七个分句与兼容入口。请解除对旧 `residualStackUniformFloor` 的等待：现有两条 Nat 分支可继续用，整数分支等 Lean 先立“严格预算下整叠是平移，逐层零锚时为恒等”。下一批共同锚点用带容许轨迹类的 M3、闭律迁移 M4、精确投影下的存续核 M5；不必等 Lean 搬文件。

## 4. What to set up for 证 → 懂 → 说

For the Lean spine, I would make **a checked application of a law in a named situation** the unit that an explanation can cite. The distinction matters. `m3` is a law about a family of situations. “This plant admits a violating continuation invisible through today” is an application with a substantial premise. That premise is exactly where a reader can challenge the claim and where the next proof or observation belongs.

Each **public, borrowable law** should ship with the following. Private helpers can stay ordinary Lean.

1. **A stable declaration and a faithful sentence.** Generate the qualified name, signature and source link from Lean. Write one human sentence that keeps the carrier, quantifiers, admissible trajectories or actions, conclusion, and direction of implication. Say whether “can continue” means some action, every enabled action, a uniform policy, or a chosen infinite run.
2. **One checked recognition of its premises.** Give a short named theorem that applies the law to a concrete or independently defined model. Expose the map, guards, time horizon, action interpretation and the lemmas that discharge the nontrivial hypotheses. For `sixUnitSeamLoopPlant` the particularly informative details are reserve 6, floor 1, first firing at time 1, switching by time 2, and raw depletion at time 3. A reader can reconstruct the two observations and check exactly where they cease to be interchangeable. [Six-unit application](../../../../formal/Dao/Core/Models/Witnesses.lean#L250)
3. **A boundary with an honest status.** Distinguish “removing this premise breaks this proof”, “the conclusion is false without it, here is a countermodel”, and “unresolved”. Store a countermodel when one is known. The gated two-site web is the model case: it keeps the old flagship's hypotheses, changes one field, and defeats the proposed labelled quotient. For claims about reality, keep evidence that a premise holds outside Lean separately attributable.
4. **A record of what travels to another situation.** A reader should be able to recover the theorem application, the substitutions, and the remaining obligations. For the fishery, changing the carrier to `source + store = 3` changes which states can witness a split. For the macro web, changing only action admissibility leaves next-state congruence intact but breaks exact projection. Those are better tests of understanding than reproducing the original proof script.

**Replace `@[refines]` as a claim of mathematical evidence.** Use an ordinary Lean application for specialization, a commuting diagram or simulation for transport, an iff for equivalence, a parameterized theorem for an ε-limit, and an inhabited model or countermodel for a witness. Generate an index in which each such edge points to its verifying declaration and names its direction. Keep actual proof dependency as a separately generated relation. Make `@[pillar]` an editorial search facet, alongside “general law”, “specialization”, “witness”, “countermodel”, and “proposed analogy”. A theme is worth indexing without being promoted to an implication.

I disagree with treating understanding as unique inversion of a sentence. Many situations support the same sentence, and a theorem deliberately forgets details. A good reconstruction returns the relevant structure, the possible interpretations, and the premise that would distinguish them. I would also keep “most worth saying” outside the proof kernel until a purpose and comparison criterion have been supplied. A passage about preventing imminent loss and a passage about identifying the coarsest exact observation can select different true laws in the same situation. Lean can check either application and can check a ranking *given* a criterion. Building one universal `Law` record, demanding a necessity proof for every sufficient hypothesis, or turning empirical applicability and salience into Boolean proof fields would make those distinctions harder to recover. [Parameter-independence boundary](../../../../formal/Dao/Core/Kernel/Boundaries.lean#L224)

**Three decisions only Ren can make**

1. **What public thesis should the spine own?** My recommendation is to publish the four pillars as a conditional atlas with explicit connections and countermodels, and give their proposed necessity the status of a research question.
2. **What earns the word 存续 for a 子?** Safety under existing transitions, guaranteed available continuation, and recoverability under a policy have different mathematics. My recommendation is to keep all three predicates and reserve claims of continued life for a model that names who can choose the continuation.
3. **Whose purpose determines what is worth saying?** My recommendation is to make the audience, question, and any commitment to 生 explicit in the situation of use. Then the system can explain why it selected one applicable law and what change of purpose would select another.

