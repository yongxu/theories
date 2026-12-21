# Formal Mathematical Kernel

<a id="formal-mathematical-kernel-minimal-dual-core--constructive-synthesis"></a>
<a id="1-minimal-dual-core-architecture"></a>

[中文](KERNEL.zh.md) · [Home](../README.md) · [Panorama](README.md) · **Formal Kernel** · [Formal Spine Map](../formal/README.md) · [Auto Module Index](../formal/INDEX.md) · [Alignment Ledger](LOOP.md) · [History](../history/README.md) · [Tests](../empirical/TESTS.md)

> Follow one pool through the proofs. What does its level tell you? Which missing case could overturn the answer? What would someone else need to check before using it? See the [module and axiom index](../formal/INDEX.md) and [build instructions](../formal/README.md). At each link, check who sees what, at what time, and over which cases the theorem quantifies.

---

<a id="ch1-one-unit"></a>
## 1. Start with one unit

The gauge says the water level is falling. Will the pool run dry?

In [this pool](../formal/Dao/Core/Models/LosableUnit.lean), high and low alternate. Both read “steady.” Two other states read “waning.” From `ebb`, the pool may return to low or drain completely. From `lull`, the only step returns to high. A dry pool reads “empty” and has no next step.

Three ingredients make a [`Triple`](../formal/Dao/Core/Kernel/Unit.lean).

- The **process** `P.step s a t` says that taking action `a` at state `s` can lead to `t`. An action may have several outcomes.
- The **window** `q s` gives the current reading. The process on readings, `outer`, allows a step whenever some pair of underlying states realizes it.
- The **guard** `G s` says what to preserve. Here the pool must contain water. Continuing also requires `CanStep P s`, at least one available step. Their conjunction is `liveGuard`.

The `body` is the largest region inside this live guard that is closed under every possible step and every switch to a state with the same reading. A `ZiCore` supplies a seed with proof of membership in that body. The pool's body contains exactly high and low. The pool stays wet forever from `lull`, yet `lull` shares its reading with `ebb`, which can drain. This keeps `lull` outside the body.

**Can you replay everything the gauge permits?** For **every** underlying start, finite action list and final reading, the display must permit that trace exactly when the pool can reach that reading from that start using the same actions. By [`projectionExactIff`](../formal/Dao/Core/Kernel/Unfolding.lean), this amounts to two conditions. Every step projects, and every displayed step lifts from **each** representative of its starting reading. The construction of `outer` gives projection. The lifting condition is `FiberLift` by [`liftIffExactStep`](../formal/Dao/Core/Kernel/Unit.lean), called `AsWhole` on a triple. From `lull` both processes permit a step to “steady”. Only the display permits a step to “empty”. For two given runs, [`runsRelated`](../formal/Dao/Core/Kernel/Unfolding.lean) derives correspondence at each time from related starts, aligned actions and preservation in one step.

**Do you need every trace to recover the body?** Suppose `G s ↔ g (q s)`. Let `K` contain the readings from which every finite outer trace ends where `g` holds and a next step is available. [`Triple.outerExactIff`](../formal/Dao/Core/Kernel/Unit.lean) gives the exact test.

> The body is the preimage of `K` precisely when every state behind every reading accepted by `K` can actually take a step.

Going from the body to the display needs only the forward implication for the guard, by `bodyToOuter`. In the other direction, the preimage of `K` already stays closed under steps and changes of representative. Each underlying state there needs at least one possible step. Actions and destinations can differ. The original `bodyIffOuter` gets it from `AsWhole`.

The pool fails `AsWhole` but passes this test. Now replace `lull → high` by `ebb → lull`. The reading “waning” hides even the ability to take a step. Yet `K` already rejected “waning” because the pool can drain. The steady cycle remains, and all five states are still connected if we ignore edge direction. See [`exactDespiteHiddenStop`](../formal/Dao/Core/Models/LosableUnit.lean). A self-loop and a dead state under one **accepted** reading break the equivalence in [`observedLiveNotJointLive`](../formal/Dao/Core/Kernel/JointKernel.lean).

---

<a id="ch2-closure-principle"></a>
<a id="quotient-blindness"></a>
## 2. What the reading merges

[`Closed R P`](../formal/Dao/Core/Kernel/Observation.lean) requires `R x y` and `P x` to imply `P y`. When `R` means equal readings, we can swap the two states. Return to the original pool and ask whether it stays wet along every path from here. It stays wet from `lull` and can drain from `ebb`. This pair witnesses a `FiberSplit`, ruling out any sound and complete answer from the current reading alone. A general directed relation gives only the forward implication.

- **Add a signal.** For a Boolean question on listed cases, [`FiniteReading.solve`](../formal/Dao/Core/Kernel/FiniteReading.lean) returns a pair with the same reading and opposite answers, or a correct lookup that abstains on unseen readings. `extraIff` identifies exactly which pairs any sufficient message must separate. Try [adding a case the author missed](design/REASON-IN-USE.zh.md#try).
- **Predict another step.** Given a deterministic update `next` and a section choosing one representative per reading, a reduced update exists exactly when equal readings remain equal under the same action. See [`realizedQuotientExistsIff`](../formal/Dao/Core/Kernel/Observation.lean). When both updates ignore another component, `unreadCourse` uses equal initial shares and rules and a common reading schedule to preserve agreement of shares and rules.
- **Ask what success costs.** In [`leastOfRoom`](../formal/Dao/Core/Kernel/Observation.lean), improving one counted coordinate without lowering any other counted coordinate must rank higher. The `Room` premise says such a feasible improvement exists whenever a remaining coordinate could be lower in some feasible outcome. Then every unbeaten outcome minimizes each remaining coordinate. Persistence of lock-in in `lockedStays` requires an existing lock, a preorder on rules, `Raises`, `ReadsShare` and upward closure of the favored rules.
- **Finite logs (验 ⊭).** Fix a class of trajectories and a time. If two admitted trajectories share a prefix but disagree on safety, an alarm with no false positives misses the unsafe one. Under double-negation stability of safety, [`exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean) says an exact prefix certificate exists precisely when there is no such split. The certificate has type `Q → Prop`. An executable alarm requires a further construction.

A stream prefix includes both reading zero and reading `T`. The two directions `streamPrefixEqOfAgree` and `agreeOfStreamPrefix` relate pointwise agreement to prefix equality. The [monitor with deadlines](../formal/Dao/Core/Dissipation/Deadlines.lean) applies `soundAlarmPassesMate` at each horizon through `T`. As long as the readings match a run satisfying the premise, the monitor must stay silent. In `noGreenLightFromAgreement` its verdict is “undecided.”

<a id="param-indep-not-entails"></a>

**Dynamics and values (独 ⊭).** Hold the dynamics `d` fixed and vary an evaluative parameter `v`. If a law holds here and survives that change, yet another parameter violates the target, the law cannot entail the target. If the target also depends on `d`, its counterexample must use the same `d`. See [`paramIndepIffClosed` and `ParamIndep.notEntailsDep`](../formal/Dao/Core/Kernel/Boundaries.lean).

---

<a id="ch3-genesis-persistence"></a>
<a id="dissipative-open"></a>
## 3. From one step to the future

You can prove that the pool will stay wet without listing every tomorrow. Find a region containing the start, show that every state in it has water, then show that every possible step stays in it. The high–low cycle supplies such a certificate.

[`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) expresses this argument with fixed points. `Box R K x` says that every `R`-successor of `x` lies in `K`. For a monotone operator `F`, `Gfp F` contains a point if some `K ⊆ F K` contains it. `Lfp F` contains it if every `K` with `F K ⊆ K` does. The state space can be infinite.

- Take `F K x = G x ∧ Box R K x`, where `R` forgets the action label of a step. By `gfpStepViability` and `kernelIffGfp` we obtain `ViabilityKernel P G`. Every finite trace, including the empty trace, ends inside `G`. A dead state can meet this condition. To require progress, include it in the guard as in Chapter 1.
- If `g T` lies in `Lfp (Box R)`, [`lfpBoxNonrecurrent`](../formal/Dao/Core/Kernel/Fixpoint.lean) rules out a particular recurrence. It cannot be that for every `N ≥ T`, the term `g N` is related by `R` to some later term. The result even rules out putting double negation around each such existence claim. To use this for consumption, decide what counts as a decrease, as in [Chapter 6](#ch6-larger-units).

**What was checked?** The [driver](../formal/Dao/Test/Axioms.lean) runs a [shared audit](../formal/Dao/Test/Audit.lean) by module of origin. The strict tiers specified by the [policy](../formal/layers.toml) require an empty axiom set, including for generated `.injEq` declarations. The [isolated build](../formal/core-isolated/lakefile.toml) separately checks independence from Mathlib. The [second-kernel receipts](../empirical/mirror/nanoda-receipts-v1/README.md) cover the listed modules and snapshots only. A human reader still needs to check that the formal statement asks the intended question.

---

<a id="ch4-one-operator"></a>
## 4. One operator, several questions

Given a relation `R` and an allowed region `T`, [`BestSound R T`](../formal/Dao/Core/Kernel/Fixpoint.lean) is the largest region inside `T` closed under `R`. Below, `step` drops the action label and `Ker q` relates states with equal readings.

| Relation to preserve | Required region | Result |
|---|---|---|
| `step` | Guard `G` | [`ViabilityKernel P G`](../formal/Dao/Core/Kernel/Fixpoint.lean) |
| `Ker q` | `ViabilityKernel P G` | [`KnowsAlways P q G`](../formal/Dao/Core/Kernel/JointKernel.lean) |
| `step` | `KnowsAlways P q G` | Continued knowledge of safety at each reachable state |
| `step ∪ Ker q` | `G` | [`JointKernel P q G`](../formal/Dao/Core/Kernel/JointKernel.lean) |
| `step ∪ Ker q` | `G ∧ CanStep P` | [`Triple.body`](../formal/Dao/Core/Kernel/Unit.lean) |
| Apply the same input to both states using a deterministic update | Agreement on all specified questions now | [`Continuation.Same`](../formal/Dao/Core/Kernel/Continuation.lean) |

The last row treats a pair of states as a single point. By `sameIffBestSound`, agreement after every finite continuation amounts to maintaining current agreement under synchronous steps. In [vote handoff](../formal/Dao/Alignment/Governance/VoteHandoff.lean), a first vote from A or B leaves the tally below two. Add B's vote to both histories. One reaches the threshold and the other receives a duplicate.

---

<a id="ch5-knowing-keeping-acting"></a>
## 5. Knowing, keeping and acting

Fix a process, a window and a guard. In [`fourLevels`](../formal/Dao/Core/Kernel/JointKernel.lean), each row implies the preceding one.

| Question at the start | Region |
|---|---|
| Does the guard hold forever from here? | `ViabilityKernel P G` |
| Can the current reading establish that? | `KnowsAlways P q G` |
| At every reachable state, can its current reading still establish that? | `ViabilityKernel P (KnowsAlways P q G)` |
| Does the guard survive arbitrary interleavings of steps and switches to states with equal readings? | `JointKernel P q G` |

The converse can fail at each boundary. [`sixSeparates`](../formal/Dao/Core/Kernel/JointKernel.lean) witnesses all three failures in a single finite model. In the [original pool, `poolLevels`](../formal/Dao/Core/Models/LosableUnit.lean) uses `liveGuard`, requiring both water and the ability to take another step. Here `lull` belongs to the first row and falls outside the second. The last three rows coincide. `ReachLift` holds exactly when the viability kernel is closed under equal readings for **every** guard on readings, as shown by `reachLiftIffReadableKernelsClosed`. For a fixed guard, `jointKernelExactIff` asks only about that guard's own kernel.

**A path exists. Who can choose it?** [`Can`](../formal/Dao/Core/Kernel/Guarantee.lean) requires choosing one enabled action whose every possible outcome meets the target. `transfersIff` characterizes transfer of all greatest fixed point guarantees in the specified positive language. In a [counterexample with matching paths in both directions](../formal/Dao/Core/Communication/CrossModelResourceControl.lean), success and a trap become outcomes of the same action. Finding a witness per path leaves the choice before the outcome unresolved. When knowledge limits the choice, check what can be selected on equal readings. See [handoff](../formal/Dao/Core/Kernel/Handoff.lean) and [common reading](../formal/Dao/Core/Kernel/CommonReading.lean).

**Does the reading suffice to choose?** Close one of three doors in each case. Any pair of cases leaves a common door open, yet no door works across all three. Pick one row ruling out each menu entry. Together they form an obstruction. On a finite table, with decidable acceptance and signal equality, a signal permits a choice exactly when it distinguishes two rows in every such obstruction. Check the entire table when replacing a reading. When appending a message, only obstructions with the same original reading remain to be split. See [`repairIff` and `sharp`](../formal/Dao/Core/Kernel/FiniteResponse.lean) and [a working client](../formal/Dao/Test/ResponseClient.lean).

**When is there still time?** The [fishery](../formal/Dao/Core/Models/LandedCatch.lean) has a breeding pair left after the second haul. Closing the season costs one more fish. To keep the pair the boat must stop by the end of the first haul. In another process, recheck the [timing of intervention and depletion](../formal/Dao/Core/Dissipation/Deadlines.lean).

---

<a id="ch6-larger-units"></a>
## 6. Which guarantees survive composition?

**What if someone changes a mechanism?** Specify which interventions are allowed. Given a section of the observation map, [`surgicalQuotientExistsIff`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) requires agreement on fibers under those interventions and isolation of writes. [`minimalCausalQuotientUniversal`](../formal/Dao/Core/Structure/CausalCompression.lean) starts from a map realizing exactly the causal equivalence and a proof of write isolation. Changing the permitted interventions or the outcomes under study calls for checking that map again.

**How do matching paths extend?** In [cross-model transfer](../formal/Dao/Core/Communication/CrossModelTransfer.lean), fix a starting state on the other side. Maintain one fact at each step. A state reachable from that start corresponds to the present state. [`Invariant.reach`](../formal/Dao/Core/Kernel/Unfolding.lean) carries this fact along the entire path. The [restricted and timed versions](../formal/Dao/Core/Communication/CrossModelResourceControl.lean) must preserve the domain and charge time to the very action that matched the step. For [approximate simulation](../formal/Dao/Core/Dissipation/QuasiMetric.lean), `VSimulation.compAdd` requires pointwise nonnegative gains on both legs. Transferring viability also needs initial states within the radius, a gain that keeps them inside it and a guard that transfers within it.

**Each pair can agree. Can everyone agree at once?** In [`mobiusTricycleLocallyValidNoGlobal`](../formal/Dao/Core/Structure/HorizonAtlas.lean), each pair admits compatible local choices. Going around the loop would require a fixed point of the return map, which has none. [`ziComposeEmergesMacroZi`](../formal/Dao/Core/Structure/CoupledWeb.lean) takes a global section as a premise. It also requires a section of the macro observation, dynamics and guard respecting equal readings, total draw covered by supply on every allowed step, a strict increase in stratum and sufficient initial storage. Together these give macro coherence and viability at the start. By [`totalSafeIffNested`](../formal/Dao/Core/Structure/OrderAndCycles.lean), a total preorder of states in which moving up preserves survival in every previously viable context exists exactly when their sets of viable contexts are pairwise nested.

**If the reserve falls every step, when does it hit zero?** Halving it each time can leave a positive balance forever. [`orderedScaleTimesLfp`](../formal/Dao/Core/Dissipation/OrderedScale.lean) bounds a different behavior. If zero is a lower bound and some finite multiple of `ε` exceeds what the initial budget can cover, steps consuming at least `ε` cannot recur indefinitely while reserves never increase. This gives no date of exhaustion. With a shared reserve, two withdrawals can each preserve the floor in isolation and breach it together. See [`concurrentDrainBreachesFloor`](../formal/Dao/Core/Dissipation/ReservePool.lean). A serial alternative still has to meet the conditions of `serialSchedulePreservesFloor`.

**Can a successor ask a question outside the original vocabulary?** Use the same set `A` to index both questions and inputs. In a table `ψ : A → A → Prop`, row `a` answers question `a`. Give the new question the answer `¬ ψ x x` on input `x`. If row `a` already answered it, substituting `a` would give `ψ a a ↔ ¬ ψ a a`, a contradiction. This is [`claimsGap`](../formal/Dao/Core/Kernel/Openness.lean). The general result `gapUnsaid` allows any operation without a fixed point in place of negation. If each stage preserves earlier expressions and adds the previous gap, `Unfolds.neverReturns` precludes returning to the old range. The construction leaves open which real case the reader overlooked.

---

<a id="ch7-independent-inputs"></a>
<a id="2-dual-core-module-reference"></a>
## 7. What still needs independent support?

The gauge might still read “steady” after the people drawing water have changed. Who may draw how much, whose loss counts and who can call a halt? [Our stated commitments](../THEWAY.md) guide those choices. Check specific rights and actual costs with the people affected. Which histories are possible in practice is a question for [observations, counterexamples and retractions](../empirical/TESTS.md). Three further layers offer results with their own premises.

**Analysis.** In [belief synthesis](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean), an initial set of possible states is winning exactly when a policy depending on observation history keeps the guard and enables a next step on all compatible histories. `winningBeliefJointKernelBridge` connects it to the joint kernel. To compute actions, `finiteExecSynthesis` also requires finite types, the relevant decision procedures, an exhaustive list of actions and a fallback. [`anytimeVilleInequality`](../formal/Dao/Analysis/Decision/SequentialDetection.lean) supplies a bound for each fixed finite horizon. In [divergences](../formal/Dao/Analysis/Probability/Divergences.lean), `tvDistDpi` follows via base norm contraction on the simplex. `klDivDpi` requires `AbsCont p q`, while `donskerVaradhanBound` needs `AbsCont q π` and positive `β`.

**Learning.** From [discrete relation formation](../formal/Dao/Learning/Discrete/RelationalGenesis.lean) to [limits on neural representations](../formal/Dao/Learning/Neural/CompressionAndGrokking.lean), each result depends on a specific update law. [`EoSHypocoerciveTube`](../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) studies a surrogate map. Applying its results to training requires an account of the correspondence. Trace an existing cross-layer use in [`Mechanistic`](../formal/Dao/Alignment/Bridges/Mechanistic.lean).

**Alignment.** In the [earlier brake model](../formal/Dao/Alignment/Theory/BrakeReview.lean), a positive threshold prevents revocation by vote after activation. A path to release by expiry coexists with a run that keeps the brake active forever. In the [separate governance executor](../formal/Dao/Alignment/Governance/VoteHandoff.lean), the session and the voting seats matter. In [generational handoff](design/q14-q15-genesis-and-followability.zh.md#handoff-order), a public record can reveal the mode while hiding whether revision is due.

At runtime, [`runtimePassRefinesKernelViability`](../formal/Dao/Alignment/Runtime/AuditGuard.lean) assumes initial approval and its preservation under each step. The safety predicate obtained is `AuditSafe ∘ obs`. [`verifiedVerdictWasm_zero_imports`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean) says the emitted bytes decode to a list of section IDs without the import section `2`. A [consumer of those bytes](../formal/Dao/Test.lean) also requires a round trip and a successful zero-float scan. The [quarantined evidence bridge](../formal/Dao/Alignment/OssCommitSplitBridge.lean) stays in `DaoQuarantined`.

Back at the pool, have you seen a step missing from this graph? Add it. Which proof still applies, which verdict has failed and who can still intervene? You can also [try the two door signs and add a case someone else can replay](design/REASON-IN-USE.zh.md#try).

---

<a id="appendix-pillars"></a>
## Appendix — Finding theorems by pillar

The four pillars (`P1`–`P4`) index the theorems. The [early review](design/formal-spine-review/SPINE-REVIEW.zh.md) explains why we dropped the claim that all dynamics decompose into four orthogonal parts.

| Pillar | Retrieval Question | Core Entry Modules |
|---|---|---|
| **`P1` Observation & Blindness** | When do summaries blind certificates, finite logs, or stances? | [`Observation`](../formal/Dao/Core/Kernel/Observation.lean) · [`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`SurgicalIntervention`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) |
| **`P2` Persistence & Drain** | What survives unfolding (`Gfp`), budgets, and deadlines? | [`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) · [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) · [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) |
| **`P3` Gluing & Obstruction** | When do locally safe parts collide or fail to glue globally? | [`OrderAndCycles`](../formal/Dao/Core/Structure/OrderAndCycles.lean) · [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) · [`CoupledWeb`](../formal/Dao/Core/Structure/CoupledWeb.lean) · [`ReservePool`](../formal/Dao/Core/Dissipation/ReservePool.lean) |
| **`P4` Unfolding & Openness** | When does a diagonal question fall outside an encoding? | [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) · [`CausalCompression`](../formal/Dao/Core/Structure/CausalCompression.lean) · [`CoAlignment`](../formal/Dao/Alignment/Theory/CoAlignment.lean) |

### Terminology

`Triple` / `ZiCore` (observed unit / 「子」) · `Closed` (relation-closed predicate) · `FiberSplit` (indistinguishable pair with opposite property) · `BestSound` (greatest closed sound region) · `ViabilityKernel` (greatest safe invariant) · `KnowsAlways` (currently known always safe) · `JointKernel` (jointly viable and readable kernel) · `验 ⊭` (a split prefix cannot certify safety exactly) · `独 ⊭` (when conflicting values fit the same dynamics, those dynamics alone cannot decide between them).
