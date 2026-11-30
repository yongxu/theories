# Six joins in the Lean (board row KJ, 29 November 2026)

Six places where the map said a thing twice, or said a law without the law it rests on, were made into joins in the core package `Becoming`:

1. **A cyclic network is one dissipative component.** Per-node paired inequalities sum to the same inequality for the pool, so a network is itself a `DiscreteDissipative` component and the kernel's single-component laws apply to it.
2. **The viability kernel's one-step law is the kernel's greatest fixed point, and listed iteration computes it.** `Viability.kernel_step_iff` is now `Kernel.Modal.gfp_fixed`; `Iteration.iter_iff_gfp` identifies listed iteration of a monotone step with `Gfp`.
3. **The twin definitions are the kernel's.** Four `Viability` structures and the `Diagonal` unfolding block are the kernel's own constants under their old names.
4. **An N-level vertical law.** A chain of lax simulations of any depth has its accumulated boundary and excursion slack in closed form, in per-link data, and one kernel transfer through the chain.
5. **Coupled lax composition is closed.** The product of two open lax simulations over one substrate is again one, so the binary small-gain theorem is one closing law applied once, and N parts over one substrate close under one summed condition.
6. **The lock as a plant.** A selection whose rule is read from its share, closed over the reserve it draws on, carries a contract under two tests at one course, leaves its kernel by a stated step while the late reading favours and the reserve is not yet low, and has no contract without its reserve inside.

Joins 1 to 3 were built in one lane (the kernel lane), 4 to 6 in one lane each (tower, coupled, lock). The material this note rests on sits beside it, copied byte for byte: the six frozen briefs (`BRIEF-*.txt`), the design data with its two attacks per item and the freeze decisions ([design-data.json.txt](design-data.json.txt)), the build reports, the readers' findings and the fixes ([build-data.json.txt](build-data.json.txt)), the registration report ([register-data.json.txt](register-data.json.txt)) and what is owed outside the Lean ([OWED-NON-LEAN-EDITS.txt](OWED-NON-LEAN-EDITS.txt)).

## How the joins were made

- **Designed.** Each item was designed against the sources: what it advances, its definitions and statements, which old theorems become calls, an instance, the modules it reruns, its axiom risks, and the tests by which it would gain nothing. Each design ended in a verdict (build now, or build reduced).
- **Attacked twice.** Two attacks read each design against the definitions, one for what it gains, one for whether it is provable as worded. All twelve recommended building with changes. None was compiled.
- **Frozen.** Each brief records the decision, the changes taken from the attacks, the acceptance facts and the attacks not accepted, with reasons. All six were frozen as reduced builds.
- **Built and read.** Each lane built its brief in an overlay tree with the scratch builder (every axiom report empty). A second reader then read the built Lean against the brief and the definitions and recomputed the instances by hand and by read-only simulation. Each correction was then applied, or declined with a reason (`fix` in the build data). The six new modules were registered in the root module and the checker (`CORE` 459, closure 480).
- **Checked.** One core run on the joint tree with row RA's parallel round: [`becoming-verification.json`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json), status `passed`, utc `20261129T114252.395821Z`, 482 modules, every declaration's axiom report empty. The print of the uses between proofs ([`proof-uses/`](../../../../../../theories/becoming/results/atlas/proof-uses/)) is regenerated from that run. The two edited periphery files (`WillemsDissipative`, `PartialObsSynthesis`) elaborate with the checker's Lean and Mathlib pin, with the standard three axioms; their package receipts are not part of the core run.

**Withdrawn at design, and why.**

- The rewiring of `Flow.BalancesOn.over` onto the network law (join 1): a relocation. The same recursion already stands in L1 (`total_add`, `total_le`); no L1 theorem would have used a step, a storage or neutrality. The count of theorems resting on it went with it.
- `Network.sublevel_closed` and `Network.sublevel_viability` (join 1): one-line relabelings of `neutral_pair_invariant` and `neutral_pair_gfp_viability`.
- The reroute of `Viability.kernel_iff_certificate` (join 2): it deleted nothing. `Certificate.kernel` and `kernel_certificate` stay on the grammar's largest-closed-region law.
- `natGainTube` and its two theorems (join 3): at its radius the gain is `0` on the whole band and the step constant, and its contrast named no tube.
- The `Frame` tier of the twins (join 3): held for a run that already reruns `Frame`.
- `lax_kernel_of_chain_bounds` (join 4), and any claim that `tower_kernel_transfer` is a case of the chain law.
- `OpenSubLaxSim.hide` (join 5): no non-void two-substrate instance was frozen, and the claim that it supplies `MasterSpine`'s `simA` was dropped.
- A two-sided "kept exactly when" for the lock (join 6): a band around the majority crossing remains, where the outcome is not a function of the window test. The `poolTurns` gate was inert and went; `alike_kernel_iff` used disjoint premises in its two directions and went.

## (1) A cyclic network is one dissipative component

```text
Result(s): no migrated record yet; canonical source Becoming/Kernel/DissipativeOpen.lean
Delta: Network.pooled (by OrderedScale.sum_paired_le, over any ordered scale with Interchange)
  makes a list of nodes, each with a paired inequality s' + supply <= s + draw, one
  DiscreteDissipative component. coupledPair's dissipativity is its two-node case
  (coupledPair_le); weightedCoupledPair is coupledPair at rescaled nodes; three hand-written
  interchange proofs go. Stock.trace_balance and trace_falls are cases of
  DiscreteDissipative.trace_paired_le (through Balanced.toKernel, FallsBy.toKernel). In the
  periphery, OperationalSpace.Willems.realScale is a kernel OrderedScale and five of Willems'
  real laws are kernel calls. Instance: ring_network_witness, a three-node ring with weights
  1, 2, 4. Amounts.network_sublevel_closed applies Network.neutral_of_links and
  neutral_pair_invariant at every Amounts carrier.
Supplied premises: Interchange of the scale; the per-node paired inequality; Network.ofFamily
  takes one universe for every node type.
Evidence: core receipt 20261129T114252.395821Z (Kernel/DissipativeOpen, Stock), empty axiom
  reports; WillemsDissipative elaborates with the checker's Lean and Mathlib pin, axioms the
  standard three; its package receipt is outside the core run.
Boundary: no statement shows a network of pooled networks (the docstring's "networks nest" was
  withdrawn). Two kernel trace recursions coexist (storage_trace_le by cancellation,
  trace_paired_le by interchange); neither is a case of the other. Amounts.network_sublevel_closed
  has no caller and no instance at a concrete carrier, and the Amounts bridges' only caller is
  that theorem. Willems.realScale against OperationalSpace.realOrderedScale is a twin left open.
Integration: no record changed in this lane; the kernel page's sentences on what calls what
  are owed.
```

**What the reader found.** The core joins are real (`kernel_step_iff`, `coupledPair`, the two `Stock` trace laws, `weighted_cyclic` calling the pair theorem); no hypothesis states its own conclusion. "Networks nest" said more than any statement, and the `Amounts` bridges had no caller; the first was withdrawn and the second given one theorem, which itself has no caller. The cyclic brief's frozen line on `toKernelScale` was superseded by join 3's deletion of it, by sequence rather than by violation.

## (2) The viability kernel as a greatest fixed point

```text
Result(s): kept-at-the-length-of-a-list (held_iff_iter); market-protected-continuation names
  kernel_step_iff; no record changed in this lane
Delta: Viability.kernel_iff_gfp is new; Viability.kernel_step_iff is kernel_iff_gfp with
  Kernel.Modal.gfp_fixed, its trace split deleted (it has ten periphery callers);
  ScaleTube.certifies_kernel goes through kernel_iff_gfp. Iteration.iter_iff_gfp (CommonResponse):
  listed iteration of a monotone step whose values lie in the start computes Kernel.Modal.Gfp of
  that step; its reason is iter_largest, no Gfp theorem is used. held_iff_iter is
  gfp_guardBoxOp_iff_within_closure composed with iter_iff_gfp. In the periphery,
  PartialObs.winningBelief_iff_predicateIteration is a call of iter_iff_gfp through the new
  mem_winningBelief_iff_gfp.
Supplied premises: a monotone step; values within the listed start.
Evidence: core receipt 20261129T114252.395821Z (Viability, CommonResponse), empty axiom reports;
  PartialObsSynthesis elaborates with the checker's Lean and Mathlib pin (one proof line changed,
  axioms the standard three); its package receipt is outside the core run.
Boundary: iter_iff_gfp has no instance or contrast of its own in the core; its instances
  (GuardHorizon G1 to G4) are row RA's. «所闭之承最大» (CommonResponse) has no proof-term caller
  afterwards, and the certificate fact is still proved twice.
Integration: none in this lane; the atlas "how" texts of held_iff_iter and kernel_iff_iter
  (composition, not mutual containment) and a home for iter_iff_gfp are owed.
```

**What the reader found.** `held_iff_iter` is transitivity through `Gfp`, not a wrapper. The law lands with one in-core use and no instance; a counterexample on its start premise (`inside`) exists only in a throwaway driver, not as landed evidence.

## (3) The twin definitions are the kernel's

```text
Result(s): none (hygiene, not a new claim)
Delta: Viability.OrderedScale, natOrderedScale, QuasiDist and ScaleTube are abbrevs of the
  kernel's structures; Viability.iterMap is Kernel.Enriched.iterMap; Diagonal.Unfolds, Moves,
  gap and unfolding are the kernel's. Five declarations are deleted (toKernelScale,
  toKernelQuasiDist, iterMap_eq_kernel_iterMap, toKernelScaleTube, Viability.ScaleTube.tubeSet).
  Seven second proofs are gone (three iterMap laws, four of the unfolding block), and
  dpi_scale_iter's two transports.
Supplied premises: none new.
Evidence: core receipt 20261129T114252.395821Z (Viability, Diagonal), empty axiom reports.
Boundary: no theorem is more general and no downstream proof gains a kernel reason it lacked.
  Twins left: Undecided.upto_length (row RA's file), the Frame tier and EvaluativeIndependence,
  SlackDist against QuasiDist (their fields agree only by unfolding), and the two real scales of
  OperationalSpace. ScaleTube.toViabilityInvariant, toViabilityCertificate and certifies_kernel
  keep their source text but now elaborate with Kernel.Enriched.ScaleTube.tubeSet.
Integration: none; the kernel page's sentences are owed.
```

**What the reader found.** "Eight second proofs" was wrong once `upto_length` was dropped: seven alias proofs went, and the transports separately. "Statement unchanged" holds for three theorems only by their source text, since they elaborate with a different constant.

## (4) An N-level vertical law with stated accumulated slack

```text
Result(s): lax-multi-scale-viability (changed)
Delta: LaxSim.chain composes links sim_step n from level n + 1 to level n along refinements
  rho n, each finer link with an absorbing radius Delta_step n (Becoming/LaxChain.lean).
  chain_eps: the composed boundary slack is the coarsest link's plus, for each finer link k + 1,
  Delta_step k pushed through mu_0 o ... o mu_k; chain_eta: the composed excursion slack is the
  coarsest link's plus, for each finer link k + 1, beta_{k+1}(Delta_step k) + eta_{k+1} pushed
  through the same moduli; the gains are the coarsest link's. lax_kernel_of_chain_certificate:
  a level-0 certificate and one radius D absorbing the accumulated boundary slack under the
  coarsest gain give the kernel at level n + 1, hypotheses in per-link data only.
  towerFlowSimPack_eps (= 0) and towerFlowSimPack_eta (the sum of the per-level uptake bounds)
  read the closed forms off the stock tower. Instance (Becoming/LaxChainWitness.lean): a
  push-and-damp tower with excursion slack a n at every link n and boundary slack a n at every
  finer link n >= 1 (nonzero when the pushes are); the base link's boundary slack is 0, and its
  push sits in its gain (r + a 0 + 1) / 2. Level n + 1 from the set point stays within the
  certified margin for every radius meeting the absorption premise (kernel_of_absorbs), and
  within (a 0 + 2E) + (a 0 + 2E) at every depth and push profile (kernel_sum); with every push 1 at set point 40, guard 10 is kept and guard 4
  is not (ones_kernel, ones_reaches). Contrast, the third level's push raised to 4: every accepted
  radius gives margin at least 22 (raised_accepted_margin); no radius meets the premise for
  guard 10 (raised_no_radius); the fine process leaves guard 10 at step 31 (raised_leaves).
Supplied premises: per-link lax simulations; adjacent epochs compatible; Lipschitz projections
  with monotone moduli; an absorbing radius for each finer link; a level-0 certificate.
Evidence: core receipt 20261129T114252.395821Z (Tower, MultiScaleTowerBridge, LaxChain,
  LaxChainWitness), empty axiom reports.
Boundary: sufficient, not necessary; not attained (certified 10 against 5 reached).
  tower_kernel_transfer (depth-free margin) and WitnessTwoScale.viability_kernel (additive fine
  link) are not cases. Contractive links only. towerFlowSimPack and WitnessChain.tower have
  identity moduli; the second round's doubling chain (below) has moduli d -> 2d on two links.
  No old theorem became a call; the definitions towerSim, TowerSimPack and Tower.reads did.
Integration: lax-multi-scale-viability gains the chain law, its instance and contrast, and
  the two stock-tower read-offs; the chain's output (a LaxSim along readsAlong rho (n + 1))
  meets lax_kernel_of_certificate's input.
```

**What the reader found.** The law is real: `chain_eps` and `chain_eta` are inductions over every depth, and the witness passes the law's own premise expressions unchanged, so its numbers are about the law. Corrections taken: the docstring's "nonzero slack at every link" said more than the definitions (the base link's boundary slack is `0`), and was reworded as above; "at least 22 for every accepted radius" followed from two theorems and is now one (`raised_accepted_margin`), with the failure of the law's own condition stated (`raised_no_radius`); an index slip in the module docstring was fixed; the identity moduli were stated as a limit instead of adding an instance with a non-identity modulus. With the third push at 2 or 3 the certified margins are 14 and 18 and the deviations reached 7 and 9, so guard 10 holds where the law cannot certify it (a simulation, not Lean). A single direct link would certify 6 against the chain's 10 (an argument, not built).

**Second round: moduli other than the identity.** Two links that read a one-phase damping process doubled (`WitnessChain.doubleLink`: gain `(r + 1) / 2`, boundary slack `1`, excursion slack `0`, one step per step) are put below the tower, so the chain `WitnessChain.doubleTower` has moduli `d ↦ 2 d` on links 0 and 1, the identity above, and strides 1, 1, 2, 2, 2. The block of each doubling link is one call of a new lemma `WitnessTwoScale.damp_block` (a reading that commutes with one damp step up to 1 gives a block within `(r + 1) / 2 + 1`) with `WitnessTwoScale.damp_double_close` (`distNat (2 * damp m x) (damp (2 m) (2 x)) ≤ 1` for every `m` and `x`); the boundary block of the old `WitnessTwoScale.sim₂` is now the same call with the halving reading, so `damp_block` sits below both. `double_kernel_of_absorbs` is one call of `lax_kernel_of_chain_certificate` for every push profile, set point, depth and family of monotone moduli for which the projections are Lipschitz. At pushes 4, set point 20 and depth 4: the composed boundary slack is 53 and the excursion slack 100, read through `chain_eps` and `chain_eta` (`fours_eps`, `fours_eta`); every absorbing radius is at least 106 (`fours_least`); the doubled-twice reading of level 3 started at 20 stays within 206 of 80 (`fours_kernel`). With every composed modulus taken as the identity the same sums are 15 and 26 (`fours_eps_id`, `fours_eta_id`), the radius 30 is accepted (`fours_absorbs_id`, `fours_least_id`) and rejected by the doubling moduli (`fours_not_absorbs_30`), and the margin would be 56; after 15 steps the value is 38 and the reading `152` is 72 from 80 (`fours_leaves_id`). So the law with the identity as modulus and that radius would certify a guard a reachable state leaves, and the identity is not a modulus of the chain's projections (`identity_not_modulus`). The tower's own kernel read through the same doubling gives 160 (`fours_direct`), below the chain's certificate 206; that comparison is of two theorems, and no single declaration states it. Evidence: one scratch build of `MultiScaleViability`, `LaxChain` and `LaxChainWitness`, empty axiom reports; the core run is the round's.

## (5) Closure of coupled lax composition

```text
Result(s): polynomial-dynamic-interfaces-and-coupled-laxity (changed)
Delta: closed_laxSim and closed_lax_kernel are one closing law for a single open component over
  a substrate across strict strides (macro certificate, absorption alpha Delta + eps <= Delta,
  margin at beta Delta + eta). OpenSubLaxSim.compose makes the product of two open lax
  simulations over one substrate again one (draw moduli add; gains and eps take the max), with
  no absorption, certificate or contract assumed. coupled_closed_laxSim and
  coupled_closed_lax_kernel are the closing law applied to simA.compose simB; nine helpers
  (iterStepGain and four lemmas, jointOneStepGain_mono, le_jointOneStepGain, closedTrace_proj,
  coupled_excursion_bound) are retired. Becoming/OpenLaxComposition.lean: composeListSim (the fold
  of compose), composeList_closed_absorb and composeList_closed_lax_kernel (N parts over one
  substrate under one condition: max of the substrate gain at the summed draw moduli and the
  part gains, plus the max slack, at most Delta); OpenSubLaxSim.SlackLe and
  closed_lax_kernel_of_slackLe (a part replaced before the run by one with pointwise smaller
  moduli keeps the kernel under the original certificate, radius and absorption);
  ThreePartWitness.
Supplied premises: SubstrateLaxSim and OpenSubLaxSim moduli; a macro certificate; parts indexed
  by one type with common state types; for replacement, the same macro process, macro draw and
  metric.
Evidence: core receipt 20261129T114252.395821Z (PolyComposition, OpenLaxComposition), empty
  axiom reports.
Boundary: the three-part instance shows the N-part law applies, not that it is needed: a direct
  interval box x in [194,198], u_i in [97,100] is inductive (exhaustive enumeration outside Lean)
  and gives floor 194 against 188 from the law; floor_not_inductive_under_caps concerns only the
  contracts' box u <= 121. pair_lax_kernel's absorption is tight (7 + 1 <= 8 at Delta = 8). Every
  instance has block stride 1. Depth is built in the second round (Becoming/
  SealedLaxComposition.lean): a cluster with its own hidden substrate, sealed by hide, is an
  open component of an outer substrate (OpenSubLaxSim.hide), closed at depth 2
  (hide_closed_lax_kernel, through closed_lax_kernel_with); one sampling schedule for every
  level, no environment draw on hidden sites, no theorem over depth, stride 1 in its instance,
  where the theorem applies and is not needed (floors 199 and 182 by enumeration outside Lean,
  against 189 and 174). The sealed contract InterfaceContract.hide carries the inner invariant
  and caps only; with a never-warning inner contract hideContract's premises force zero hidden
  caps (hide_silent_warn_forces_zero), so the hidden floor comes from the margin.
  coupled_closed_laxSim keeps its declared type while its Epoch fields are now nested and its
  beta is in iterMap form.
Integration: polynomial-dynamic-interfaces-and-coupled-laxity's law on coupled closing is
  rewritten and gains the N-part, replacement and witness laws; compose's output meets
  closed_lax_kernel's input.
```

**What the reader found.** The core join is real: the binary theorem is compose-then-close, not a wrapper, and the closing law has three callers. Corrections taken: `third_part_contrast`'s third clause was called "the accumulated condition" though it fixes the slack at `1` and drops the part-gain term; it is now worded as the substrate-gain term with slack `1`, and `three_equal_parts_absorb_fails` states that the list law's two hypotheses cannot hold together for the built simulations (`partsSim 96`) of three parts of kind `(4, true)` at any radius `Δ ≤ 10` and any stride; the form for any simulations of those parts is not built. `coupledBlockGain` was named by the record and the docstring but used by no statement; an `rfl` example now checks it against `coupled_closed_laxSim`'s `α`, `ε` and `β`. The interval box was found by the reader and confirmed by enumeration; its Lean proof is not built. The design's simulation figure, that the triple's condition with the parts' own moduli holds at `Δ = 20` around `(176; 87)`, a floor of 156, is a simulation and not Lean.

## (6) The lock as a plant

```text
Result(s): closed-capture and the records naming lock_outlives_loss (no record changed in this
  lane); canonical sources Becoming/LockedReserve.lean, LockedReserveCases.lean,
  SpineLockedReserve.lean
Delta: a selection whose rule is read from its share, closed by OpenComposition's own hide over
  the one reserve it draws on. The lock's own course drains the reserve (course_drains, through
  ClosedCapture.beyond_carried); the share does not fall with no plant premise (course_share).
  Kept: where the reserve is below the warning level at step T and the late reading disfavours
  at step T + 1, the component carries an InterfaceContract admitting every outer observation
  and alarm (reserveContract, reserve_kernel), with no premise on draws or drains. Leaves: where
  the late reading still favours while the reserve is not yet low, the start is outside the
  kernel (crossed_drains, crossed_leaves). The bare component without its reserve inside has no
  contract admitting every input (no_contract_of_crossing). Composed beside any contract
  (compose_reserve_kernel); the pooled and shaped readings with numbers (LockedReserveCases); the
  three-pillar spine with this as a fourth pillar (spine_with_reserve_viable), warnMonitor still
  assumed. lock_outlives_loss and Thinned.read_late_kept are now calls of rule-conditional
  _while laws; locked_not_below calls turn_locked_above.
Supplied premises: RuleCapture's lock premises in both directions; the two tests at one course;
  the latch (once read, the loss stays read) is a premise of the model; obs_detects where
  composed.
Evidence: core receipt 20261129T114252.395821Z (RuleCapture, ClosedCapture, LockedReserve,
  LockedReserveCases, SpineLockedReserve), empty axiom reports.
Boundary: a sufficient condition and an obstruction, not an equivalence; between the two tests
  nothing is stated. The drain is the component's own reserve. low is used at step T only.
  turn_locked_above is an extraction of locked_not_below's closure reused by four proofs, not a
  fold into a more general law. Each _while law has one instance where Accrues fails
  (Beyond.closedFavoured_locked, Thinned.lateFavoured_kept). master_alignment_spine_viable is
  unchanged and no hypothesis of it is discharged.
Integration: none in this lane; the records' sentences on the lock are owed.
```

**What the reader found.** Nothing is void, and the numbers match an independent simulation. The kept half carried the drain premises without using them; they were removed, which makes the sufficiency law strictly more general and leaves the drain where it does its work, in the obstruction. The `_while` generalizations had no instance where the direction premise matters; two were added in which `Accrues` fails. `crossed_leaves`'s docstring claimed more than the statement (its proof uses the all-silent history; the input-uniform claim is `crossed_drains` under silence before `m`), and the "strictly favours" of the module docstring belongs to the instances only.

## Second round (Ren's word "fix the rest too", 29 November 2026)

Same method as the first round: four Lean lanes went through design, two attacks, freeze, build, an independent read and fixes; the briefs are `BRIEF-r2-*.txt`, the data [r2-design-data.json.txt](r2-design-data.json.txt) and [r2-build-data.json.txt](r2-build-data.json.txt). One core run on the joint tree covers them all, with row RA's five folds: status `passed`, utc `20261129T151032.225585Z`, 483 closure modules, 462 core, every axiom report empty.

- **(a) Composition in depth (join 5).** `Becoming.SealedLaxComposition` (57 declarations, 24 theorems):
  - A cluster with its own hidden substrate, sealed by `OpenComponent.hide`, is one open lax component of an outer substrate (`OpenSubLaxSim.hide`).
  - It is closed at depth 2 by `hide_closed_lax_kernel`, a call of `closed_lax_kernel_with`, which is the closing theorem with any floor predicate. `closed_lax_kernel` is now a call of it, and its statement is unchanged.
  - The sealed contract `InterfaceContract.hide` carries only the inner invariant and caps. With a never-warning inner contract, `hideContract`'s own premises force every hidden cap to 0 (`hide_silent_warn_forces_zero`), so the hidden floor comes from the margin.
  - Instance `SealedPairWitness`: the outer site stays at 189 or above and the hidden site at 174 or above, under every disturbance.
  - Contrast: raising the hidden phase weight that the macro does not see, to 30, makes the accumulated condition fail at every radius up to 17. A reachable state then has the hidden site at 167 while the outer site is at 201.
  - An enumeration outside Lean finds tighter floors (199 and 182), so the theorem applies here and is not needed.
  - Limits: every level shares one sampling schedule, there are no environment draws on hidden sites, and there is no theorem over depth. The instance has stride 1.
- **(b) Moduli other than the identity (join 4).**
  - `WitnessChain.doubleTower` puts two doubling links below the tower, with moduli `d ↦ 2 d` on links 0 and 1. At pushes 4 and depth 4 the accumulated slack is 53 and 100, against 15 and 26 with identity moduli.
  - `identity_not_modulus`: with the identity as modulus, a reachable state leaves the certified margin 56.
  - The block of each doubling link is a call of the new lemma `WitnessTwoScale.damp_block`.
  - The chain's certificate (206, `fours_kernel`) is above the 160 the tower's own kernel gives (`fours_direct`). No single declaration states that comparison.
- **(c) The last twins (join 3), as hygiene, not a join.**
  - `Frame.ContextEq`, `ContextDominates`, `ExactSummary` and `ParamIndependent`, and `EvaluativeIndependence.Independent`, are now the kernel's `Kernel.Modal` constants under their old names.
  - The three real ordered scales are now one, `OperationalSpace.realOrderedScale` in the new `OperationalSpace/RealScale.lean`: `Willems.realScale` and `StochasticDissipativity.realOrderedScale` are abbreviations of it, and `Base`'s literal is gone. Its two right-cancellation proofs are one.
  - No theorem became more general.
- **(d) Names brought to their statements.**
  - The barrier-crossing pillar is now the module `ExponentialBarrierCrossing` with the namespace `BarrierCrossing`, and its `kramers_*` theorems are `crossing_le_exp*`.
  - `GenuineConcernEmergenceLaw` and `GenuineScaleConcernLaw` are now `ConcernKeptNonSealingEntitiesGrow` and `ScaleConcernKeptNonSealingEntitiesGrow`.
  - `master_spine_multiscale_transfer` is now `prodProcess_kernel_reserveSafe_transformsViably_of_laxSim`.
  - The continuous-phase theorems now say threshold, not phase transition. Two love-field bridge items that were tuples of upstream results left the declaration lists.
  - The Tsirelson and convexity docstrings now say what is proved.
  - The other `*Law` predicates went to row NP, with the overlap agreed between the two rows.
- **(e) Authorship labels.** Removed from the comments of the 147 live Lean sources: the core, every periphery package and the shared encounter. The six checks and tests that required the label were changed to match. The spec packages keep their labels: their checker requires them, and they are not live sources.
- **(f) The test ledger.**
  - `LR-DISPATCH-1` moved from passed to no-prediction.
  - 14 rows were added for the eight labs the ledger left out. One AI reader drafted them, and two more checked them against the lab folders. Those readers moved the scale lab to Failed and open-ontology and concern-emergence to No prediction, because their freeze files landed with their results, and corrected twelve glosses.
  - The runtime README no longer calls the adapter sealed and says what changed after the seal.
  - The love-field and cognitive-flow pages and records now say they replay the Lean witnesses. The scale lab's record now carries its README's correction.

**Checked, second round.**
- One core run passed on the joint tree.
- All 26 package receipts and the shared-encounter receipt were refreshed. Four of them were rerun with their tamper suites, which round 1 had left out.
- One re-point pass and a render left 630 records with no drift.
- `check_foundation_freeze.py --strict-post-surgery` and 599 focused research tests pass.
- After a Lake build in the worktree, these Lean suites run and pass: the rule-nine suite and the `OperationalSpace`, universal-kernel, constructive-synthesis and generative-viability tamper suites.
- The full gate was not run; it is the coordinator's.

## Third round (Ren's word "Yes, and explore", 30 November 2026)

[His words.](../../../../../../sources/15-codex-theory-conversations/2026-11-30-operational-space-count-thirteen-and-explore.md) The three open items of join 5 went through the same method: design, two attacks, freeze, build, an independent read and fixes. Two of the three cannot be had as posed on the present definitions. For those two the round proves why, and builds the strongest step that holds. The data is in [r3-build-data.json.txt](r3-build-data.json.txt). The record changes, which need the core run's receipt, are drafted in [r3-record-drafts.md](r3-record-drafts.md).

- **(a) One theorem over every depth of sealing.** Built, in [`SealedLaxComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SealedLaxComposition.lean).
  - `SealTree` is an inductive predicate in `Prop` over finite trees of products (`pair`, i.e. `OpenSubLaxSim.compose`) and sealings (`seal`, i.e. `OpenSubLaxSim.hide`). Each constructor computes the accumulated gain bound and one excursion condition per seal.
  - `SealTree.gain_le` is an induction over the tree whose seal step is `hide_gain_le`. `sealTree_closed_lax_kernel` closes any such tree beside an outer substrate by one call of `closed_lax_kernel_with`.
  - `hide_closed_absorb` and `hide_closed_lax_kernel` keep their statements byte for byte. Each is now one call of the tree theorems at the tree `pair (seal (leaf simC)) (leaf simD)`, so depth 2 is a case by proof term.
  - Instance `NestedCellsWitness`: a chain of `n + 1` cells, each sealed with its own hidden substrate. `nest_lax_kernel` holds for every `n`: every level stays at or above 162 under every disturbance, at one radius (Δ = ρ = 39, stride 1). Computation outside Lean gives the least level 193 at 1 to 4 cells, so here too the theorem applies and is not needed.
  - Contrast: if every cell also leaks a constant 10 onto every kept site above it, the absorption fails at 5 cells for every Δ ≤ 51 (`leak_absorb_fails`), and a reachable state has the outer site at 160 (`leak_leaves`). A reader found that one cell leaking 50 gives the same outer course. So the contrast shows a weight the macro omits, summed through the seals. It does not show something that depth alone does.
  - What the theorem does not do: gains and ε combine by max, and draw moduli add only within a level. A level passes inner draws outward only through each seal's supplied kept modulus. In the instance that modulus is constant in depth by the instance's own lemma (`nestKeep_lip`), not by the tree. With the inner draw modulus in its place, nothing absorbs below Δ = 400 for n = 1 to 9 (computed outside Lean). One sampling schedule still serves every level. The per-seal excursion conditions are proved and not exercised, because the instance has stride 1.
- **(b) A coupled instance at block stride 2 or more: an obstruction.** In the new module [`StridedLaxComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/StridedLaxComposition.lean), 11 theorems.
  - `SubstrateLaxSim.step_excursion` quantifies the macro draw. Taking the macro draw equal to the fine one bounds the substrate's own one-step move under every draw. So with a stride bound `Mstride ≥ 2`, whatever `σ`, every closing's margin contains one drawn substrate step from the start, under any draw (`SubstrateLaxSim.drawn_step_le_of_excursion`). Four calls give this for the margins of `closed_lax_kernel_with` (and so `closed_lax_kernel` and `coupled_closed_lax_kernel`), `composeList_closed_lax_kernel`, and both levels of `hide_closed_lax_kernel`.
  - Over a substrate whose step rises in what is left, the fully drawn step is the least step (`full_draw_step_le_of_rises`). For `G240` that step is 120 (`StrideBoundWitness.g240_step_ge`).
  - Contrast: the three-part composite that `three_part_lax_kernel` keeps at 188 at stride 1 has no certified floor above 120 at any stride bound of 2 or more, whatever the simulations, certificate, radii and start (`three_part_floor_le_of_stride_bound`).
  - No coupled instance at stride 2 or more is built. A fix would change a definition: measure the substrate's excursion against a macro path within the block, rather than against every draw. That is a later item.
- **(c) An instance where no small interval box closes: withdrawn as posed.** In [`MultiScaleViability.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MultiScaleViability.lean) and [`OpenLaxComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenLaxComposition.lean).
  - At unit stride, the set the lax theorem certifies is itself closed under the fine step. `LaxSim.certifiedSet` is the union, over the macro certificate's points, of the slack balls of radius Δ in the reading. `certifiedSet_invariant` proves it is invariant, from `sim_block` at a one-letter word and the absorption. `unit_stride_certificate` makes it a fine `Viability.Certificate`.
  - With coordinate readings and max metrics, that set is a union of |K| boxes cut by the epochs. So at stride 1 a search over such sets always does at least as well as the theorem. And against every closed set, no instance makes the theorem needed at any stride, because the reachable set is closed and gives the true floor.
  - `ThreePartWitness.three_part_fine_certificate`: the certified set of radius 10 around `tripleFix` is a fine certificate with substrate floor 188 that contains the start.
  - A proposed instance (`PhaseLockWitness`, 157 against a product of boxes at 147) was dropped before the build: a union of two boxes closes at 162. "Needed" stays open at stride 2 or more, where (b) applies first, and for families over a parameter, where no one box need serve every member.

**Checked, third round.**
- One scratch build of the four changed modules and their seven direct importers, on the installed tree: exit 0, 42 steps ran, no warnings, every axiom report empty (`SealedLaxComposition` 144 declarations, `StridedLaxComposition` 11, `MultiScaleViability` 86, `OpenLaxComposition` 53).
- Each lane's own scratch build was rerun by its reader. Every number above that the Lean does not prove was computed outside Lean, and is marked so here and in the docstrings.
- Not run, and left to the batch per board rule 10: the root `Becoming.lean` with the new import, the core run, the package receipts, `proof_uses.py`, the records' re-point and the render.

## What remains open

- An instance and a contrast of `Iteration.iter_iff_gfp` in the core (join 2, with row RA).
- In coupled composition (join 5): a sampling schedule per level, which needs an open-boundary block coarsening that does not exist yet; environment draws on hidden sites; a kept modulus computed by the tree rather than supplied by the instance; a definition of the substrate excursion within a block, which (b) shows any coupled instance at stride 2 or more needs; and "needed" for a family over a parameter.
- The names deferred by the second round's (d), which belong to row NP or a later item: `open_careFieldGate_coalition_phase_transition`, `greedy_multi_entity_concern_barrier`, `hard_one_way_downstream_not_entails_wall`, `assortment_phase_flip_witness`, `bistable_hysteresis_irreversibility`, `CoupledThreeLayerCoreLaw`, `ConcernPhaseRegimeBundleLaw`, `GenuineLoveFieldLaw`, `constructive_synthesis_master_theorem`, `l3_introspection_disturbance_vs_commuting_widening`, `love_field_cross_layer_periodic_table`.
- Outside the Lean: package receipts on the Mathlib side, the records and atlas entries of joins 1, 2, 3 and 6, the kernel page's sentences on what calls what, and the render.

## Lean and records

- Lean: [`LaxChain.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/LaxChain.lean), [`LaxChainWitness.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/LaxChainWitness.lean), [`MultiScaleTowerBridge.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MultiScaleTowerBridge.lean), [`OpenLaxComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenLaxComposition.lean), [`SealedLaxComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SealedLaxComposition.lean), [`OpenComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenComposition.lean), [`PolyComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PolyComposition.lean), [`LockedReserve.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/LockedReserve.lean), [`Kernel/DissipativeOpen.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean), [`Viability.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Viability.lean), [`CommonResponse.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CommonResponse.lean).
- Third round, Lean: [`StridedLaxComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/StridedLaxComposition.lean), [`SealedLaxComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SealedLaxComposition.lean), [`MultiScaleViability.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MultiScaleViability.lean), [`OpenLaxComposition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenLaxComposition.lean).
- Records changed: [lax-multi-scale-viability](../../../../../../theories/becoming/results/records/lax-multi-scale-viability.json), [polynomial-dynamic-interfaces-and-coupled-laxity](../../../../../../theories/becoming/results/records/polynomial-dynamic-interfaces-and-coupled-laxity.json).
- Records named, not changed: [kept-at-the-length-of-a-list](../../../../../../theories/becoming/results/records/kept-at-the-length-of-a-list.json), [closed-capture](../../../../../../theories/becoming/results/records/closed-capture.json).
