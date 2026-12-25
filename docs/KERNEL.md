# Formal Mathematical Kernel

<a id="formal-mathematical-kernel-minimal-dual-core--constructive-synthesis"></a>
<a id="1-minimal-dual-core-architecture"></a>

[中文](KERNEL.zh.md) · [Home](../README.md) · [Panorama](README.md) · **Formal Kernel** · [Formal Spine Map](../formal/README.md) · [Auto Module Index](../formal/INDEX.md) · [Alignment Ledger](LOOP.md) · [History](../history/README.md) · [Tests](../empirical/TESTS.md)

> This is a self-contained, 10-chapter mathematical monograph along a Lean 4–verified **conditional** formal spine: starting from a single pool's water gauge, it moves through fixed points, the one operator and what a choice adds to it, the question of where a thing that holds here came from, the maps that carry its regions back from one system to another, belief filtering and deadlines, cross-scale recursive closure, multi-agent gluing obstructions, the exact–approximate–stochastic morphism tower, and open revision as conservative extension, then finishes with alignment instantiations, classical mathematical counterparts, and honest boundaries. It is **not** a theory of everything and does **not** claim to solve real-world alignment; every theorem holds only under explicitly stated premises whose fit to reality must be checked independently (`验 ⊭`, `独 ⊭`). See the [module and axiom index](../formal/INDEX.md) and [build instructions](../formal/README.md).

---

<a id="ch1-one-unit"></a>
## 1. From One Unit

The gauge says the water level is falling. Will the pool run dry?

In [this pool](../formal/Dao/Core/Models/LosableUnit.lean), high and low alternate, and both read "steady." Two other states read "waning." From `ebb`, the pool may return to low or drain completely. From `lull`, the only step returns to high. A dry pool reads "empty" and has no next step.

Three ingredients make a [`Triple`](../formal/Dao/Core/Kernel/Unit.lean):

- The **process** `P.step s a t` says that taking action `a` at state `s` can lead to `t`. An action may have several outcomes.
- The **window** `q s` gives the current reading. The display process `outer` allows one reading to step to another whenever some pair of underlying states realizes it.
- The **guard** `G s` says what to preserve. Here the pool must contain water. Continuing also requires `CanStep P s`, at least one available step. Their conjunction is `liveGuard`.

The `body` is the largest region inside this live guard that stays closed under every possible step and every switch to a state with the same reading. A `ZiCore` supplies a seed together with a proof that it lies in `body`. The pool's body contains exactly high and low. From `lull` the pool stays wet forever, yet `lull` shares its reading with `ebb`, which can drain—keeping `lull` outside the body.

**Can you replay everything the gauge permits?** Require that for **every** underlying start, finite action list, and final reading, the display permits that trace precisely when the pool can reach that reading from that start under the same actions. By [`projectionExactIff`](../formal/Dao/Core/Kernel/Unfolding.lean), this reduces to two conditions: every step projects, and every displayed step lifts from **each** representative of its starting reading. The construction of `outer` supplies projection; the lifting condition is `FiberLift` in [`liftIffExactStep`](../formal/Dao/Core/Kernel/Unit.lean), called `AsWhole` on a triple. From `lull`, both processes permit a step to "steady," while only the display permits a step to "empty." For two given courses, [`relatedUntil`](../formal/Dao/Core/Kernel/Unfolding.lean) keeps them related up to a last step, given related starts, steps that keep the relation, and actions that match wherever the courses have been related so far. The relation may change with the step.

**Do you need every trace to recover the body?** Suppose `G s ↔ g (q s)`. Let `K` contain the readings from which every finite outer trace ends where `g` holds and a next step is available. [`Triple.outerExactIff`](../formal/Dao/Core/Kernel/Unit.lean) gives the exact test:

> The body is the preimage of `K` precisely when every state behind every reading accepted by `K` can actually take a step.

Going from body to display needs only the forward implication for the guard (`bodyToOuter`). Conversely, the preimage of `K` is already closed under steps and changes of representative; each underlying state there merely needs at least one available step (actions and destinations may differ). The legacy entry `bodyIffOuter` derives this from the stronger `AsWhole`.

The original pool fails `AsWhole` yet passes `outerExactIff`. Now replace `lull → high` by `ebb → lull`: "waning" now hides even the ability to take a step, yet `K` already rejected "waning" because the pool can drain. The steady cycle survives, and all five states remain connected ignoring edge direction ([`exactDespiteHiddenStop`](../formal/Dao/Core/Models/LosableUnit.lean)). By contrast, a self-loop and a dead state sharing an **accepted** reading break the equivalence ([`observedLiveNotJointLive`](../formal/Dao/Core/Kernel/JointKernel.lean)).

---

<a id="ch2-closure-principle"></a>
<a id="quotient-blindness"></a>
## 2. What Readings Merge

[`Closed R P`](../formal/Dao/Core/Kernel/Observation.lean) requires `R x y` and `P x` to imply `P y`. When `R` means equal readings, the relation is symmetric. Ask of the pool whether it stays wet along every future path: it does from `lull` and can drain from `ebb`, yet both share a reading. This pair witnesses a `FiberSplit`, ruling out any sound and complete answer from the current reading alone. A directed relation imposes only the one-way constraint.

- **Add a signal.** For a Boolean question on listed rows, [`FiniteReading.solve`](../formal/Dao/Core/Kernel/FiniteReading.lean) returns either a same-reading opposite-answer pair or an exact lookup that abstains on unseen readings. `extraIff` identifies exactly which pairs any extra message must separate. Try [adding a row the author missed](design/REASON-IN-USE.zh.md#try).
- **Predict another step.** Given a deterministic update `next` and a section picking one representative per reading, a quotient update on readings exists precisely when equal readings remain equal under the same action ([`realizedQuotientExistsIff`](../formal/Dao/Core/Kernel/Observation.lean)). When both updates ignore another component, `unreadCourse` further needs equal initial shares, rules, and reading schedule to preserve agreement of shares and rules.
- **Ask what success costs.** In [`leastOfRoom`](../formal/Dao/Core/Kernel/Observation.lean), raising one counted coordinate without lowering any other ranks higher. If any remaining coordinate could be lower in some feasible outcome and thereby creates such an improvement (`Room`), every unbeaten feasible outcome minimizes each remaining coordinate. Persistence of lock-in (`lockedStays`) additionally needs an existing lock, a preorder on rules, `Raises`, `ReadsShare`, and upward closure of favored rules.
- **Finite logs (`验 ⊭`).** Fix an admitted class of trajectories and a time. If two admitted trajectories share a prefix yet disagree on safety, an alarm with zero false positives misses the unsafe one. Under double-negation stability of safety, [`exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean) says an exact prefix certificate exists precisely when no such split occurs (`splitPassesBad`). The certificate has type `Q → Prop`; an executable alarm requires a further construction.

A stream prefix runs inclusively from index `0` through `T`. [`streamPrefixEqOfAgree` / `agreeOfStreamPrefix`](../formal/Dao/Core/Kernel/FiniteLog.lean) link pointwise agreement to prefix equality. A [monitor with deadlines](../formal/Dao/Core/Dissipation/Deadlines.lean) applies `soundAlarmPassesMate` at every horizon through `T`: as long as the readings match a premise-satisfying run, it must remain silent, and [`noGreenLightFromAgreement`](../formal/Dao/Core/Dissipation/Deadlines.lean) labels that silence "undecided."

<a id="information"></a>

**How much can equal readings still differ?** [Finite information gaps](../formal/Dao/Analysis/Decision/InformationGap.lean) connect exact agreement to probability: fix a prior, and generate message and target conditionally independently given the source. All positive-probability sources under a message yield the same target distribution iff the message preserves all mutual information about the target, iff no two-action payoff choice loses optimal reward. Asking over finite continuations with deterministic messages and full support recovers `ExactSummary`; dropping full support leaves zero-probability sources relevant to exact agreement. [Future evidence](../formal/Dao/Analysis/Decision/FutureEvidence.lean) places the choice before the next draw: fixing two hypotheses, the full log, and a handoff rule, the expected log-evidence lost by a successor splits into experiment-selection loss and handoff loss—indistinguishable from terminal marginals alone (see [`sameDelivery` and its counterexample](design/INFORMATION-AND-TIME.zh.md#integration)).

**The same tests, applied to texts.** The passage above asks when two situations need not be told apart. [`alikeIffReplaceable`](../formal/Dao/Core/Kernel/Expression.lean#L70) asks when two texts need not be. Giving the same answers from every starting situation, whatever text follows, is exactly the same as being replaceable inside every longer text. If following the definitions always ends in roots, readers who take a text one sign after another, keep the same definitions and agree on the roots agree on every text ([`sharedVocabulary`](../formal/Dao/Core/Structure/Vocabulary.lean#L136)). With probabilities, if the listener has ruled out nothing that can happen, the average surprise is exactly the sum of what the world leaves undecided, what the message left out and what the listener misread ([`threeParts`](../formal/Dao/Analysis/Decision/ListenerLoss.lean#L83)). [What Is Intelligence, §2](papers/what-is-intelligence-and-why-neural-networks-work/paper-en.md#one-account) says how these fit together into an account of understanding, compression, language and intelligence.

<a id="param-indep-not-entails"></a>

**Dynamics and values (`独 ⊭`).** Hold the dynamics `d` fixed and vary an evaluative parameter `v`. If a law holds here and survives that variation, yet another parameter violates the target, the law cannot entail the target. When the target also depends on `d`, the counterexample must use the same `d`. See [`paramIndepIffClosed` and `ParamIndep.notEntailsDep`](../formal/Dao/Core/Kernel/Boundaries.lean).

---

<a id="ch3-genesis-persistence"></a>
<a id="dissipative-open"></a>
## 3. From One Step to Forever

To prove the pool stays wet, you need not list every tomorrow. Find a region containing the start, verify every state inside has water, and verify every possible step remains inside. The high–low cycle is such a certificate.

[`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) states this with fixed points. `Box R K x` says every `R`-successor of `x` lies in `K`. For a monotone operator `F`, `Gfp F` collects points inside some `K ⊆ F K`, and `Lfp F` collects points inside every `K` with `F K ⊆ K`, with no finiteness assumption.

- Setting `F K x = G x ∧ Box R K x` (where `R` forgets action labels), `gfpStepViability` and `kernelIffGfp` yield `ViabilityKernel P G`: every finite trace, including the empty trace, ends inside `G`. Dead states may satisfy it; to require progress, fold `CanStep` into the guard as in Chapter 1.
- If `g T` lies in `Lfp (Box R)`, [`lfpBoxNonrecurrent`](../formal/Dao/Core/Kernel/Fixpoint.lean) rules out recurrence where for every `N ≥ T`, `g N` reaches some later term along `R` (even under double negation of each existence claim). Applying this to consumption requires specifying what counts as a decrease ([Chapter 6](#ch6-larger-units)).

**One closure operator: `BestSound`.** Given a relation `R` to preserve and an allowed region `T`, [`BestSound R T`](../formal/Dao/Core/Kernel/Fixpoint.lean) is the largest region inside `T` closed under `R`. Six central objects are instances. The four that concern one unit are a single theorem, `oneOperator`, in [Chapter 4](#ch4-one-operator):

| Relation preserved | Allowed region | Result |
|---|---|---|
| `step` (forgetting action labels) | Guard `G` | [`ViabilityKernel P G`](../formal/Dao/Core/Kernel/Fixpoint.lean) |
| `Ker q` (equal readings) | `ViabilityKernel P G` | [`KnowsAlways P q G`](../formal/Dao/Core/Kernel/JointKernel.lean) |
| `step` | `KnowsAlways P q G` | Continued knowledge of safety after every step |
| `step ∪ Ker q` | `G` | [`JointKernel P q G`](../formal/Dao/Core/Kernel/JointKernel.lean) |
| `step ∪ Ker q` | `G ∧ CanStep P` | [`Triple.body`](../formal/Dao/Core/Kernel/Unit.lean) |
| Synchronous step on a state pair under the same input | Current agreement on specified questions | [`Continuation.Same`](../formal/Dao/Core/Kernel/Continuation.lean) |

The last row treats a pair of states as one point: `sameIffBestSound` reduces agreement after every finite continuation to maintaining current agreement under synchronous steps. In [vote handoff](../formal/Dao/Alignment/Governance/VoteHandoff.lean), receiving one vote from A or B leaves the tally below two; adding B's vote reaches the threshold in one history and duplicates a vote in the other.

**Axiom and isolation checks.** The [driver](../formal/Dao/Test/Axioms.lean) calls the [shared audit](../formal/Dao/Test/Audit.lean) by module of origin. The strict tiers in [layers.toml](../formal/layers.toml) require an empty axiom set `#[]`, with no exemption for generated `.injEq` declarations. The [isolated build](../formal/core-isolated/lakefile.toml) separately verifies zero Mathlib dependency. Second-kernel `nanoda_bin` receipts — [v1](../empirical/mirror/nanoda-receipts-v1/README.md) (`10/10`, `41,449` checked decls), [v2](../empirical/mirror/nanoda-receipts-v2/README.md) (`15/15`, `8,771` decls, `perm=[]`; `24` unique Dao modules across v1+v2), [v3](../empirical/mirror/nanoda-receipts-v3/README.md) (on 24 December 2026 all `90` `spine` modules had a current one, `72` strict zero-axiom and `18` Mathlib, each bound to everything it imports; an edit puts out of date the receipt of the module and of those that import it, most modules outside the `spine` have none, and the [index](../formal/INDEX.md#summary) counts only the verified ones that are still current), and the separate [Wen/`GeneralCorpus` fourth-kernel receipt](../wen/bridges/general/nanoda_fourth_kernel_receipt.json) (<!-- auto:fourth_receipt_decls -->16,993<!-- /auto:fourth_receipt_decls --> checked decls over <!-- auto:fourth_receipt_targets -->4<!-- /auto:fourth_receipt_targets --> targets, targets whose source file is still the one it checked: <!-- auto:fourth_receipt_current -->4<!-- /auto:fourth_receipt_current -->; `GeneralCorpus` is checked in `wencone_theorem_roots` mode, which covers part of its owned decls) — verify proof-object soundness only for the listed modules and snapshots; human readers still must verify that the formal statement asks the intended question.

---

<a id="ch4-one-operator"></a>
## 4. One Operator

A unit is a process, a window, and a guard. Four of the questions one can ask of it are one question: **within the guard, what is the largest region closed under a given relation?** [`oneOperator`](../formal/Dao/Core/Kernel/OneOperator.lean) states them as a single theorem.

- Take "one step": where does the guard last? This gives `ViabilityKernel`.
- Take "same reading", inside that region: where can a reader tell that it lasts? This gives `KnowsAlways`.
- Take both: where does the guard last through any mix of steps and swaps between states that look the same? This gives `JointKernel`. It asks more than being able to tell at every later step ([Chapter 5](#ch5-knowing-keeping-acting)).
- Take both, among the states that can still step: this gives the `body` of the unit.

The four differ in general. In the pool of [Chapter 1](#ch1-one-unit), `lull` never runs dry, yet it reads like `ebb`, which can. Someone watching the gauge cannot tell, so lasting is not knowing. `sixSeparates` separates knowing from `JointKernel`. A state that keeps the guard and cannot step may lie in `JointKernel`, and never in the `body`.

<a id="with-a-choice"></a>
**What if someone chooses?** Nobody chooses in those four questions: the guard must hold whatever action is taken. Now let someone who sees only the present reading pick the action, and let the world pick the outcome. [`CanKeep`](../formal/Dao/Core/Kernel/OneOperator.lean) is the largest region where the reading is always enough to choose safely. At each reading met in the region, the guard must hold at every state with that reading, and one and the same action must be available at all of them, with every outcome staying in the region. "Always" therefore covers whatever any look-alike might do next, not only the path actually taken. This is again a greatest fixed point, with "there is an action" added to each step.

Merge all actions into one and nothing is left to choose. [`bodyIffNoChoice`](../formal/Dao/Core/Kernel/OneOperator.lean) proves that `CanKeep` is then exactly the `body`. The body is the same question asked where there is no choice.

Four small examples show where the notions come apart:

| Example | What it shows |
|---|---|
| `choiceMatters` | One action keeps the guard and the other loses it. A chooser can keep it from a state outside the `body` |
| `seeingMatters` | Two places each have a safe action, but opposite ones. Someone who cannot tell the places apart cannot tell which one is safe |
| `keptWithoutKnowing` | In the first of those places, someone who always repeats the right action does keep the guard. The reading still does not show that it is right, so the place is outside `CanKeep` |
| `safeWithoutChoice` | Every move is safe, yet two states with the same reading share no available action. Both are in the `body`, and neither is in `CanKeep`: no single action can be relied on |

The last example is why passing from the `body` to a choice needs a premise: for each reading that occurs in the body, one and the same action must be available at every state with that reading. That premise is exact (`bodyInCanKeepIff`).

**What this operator does not say.** The process, the window, the guard and the actions are given; it does not explain how a way of seeing, a thing to keep or a way to act came to be. Nor does it say that the guard is lost outside `CanKeep`; `keptWithoutKnowing` is a case where it is not. The chooser here has no memory and acts on the present reading alone. Someone who remembers never does worse and may do better: when a sign comes first and the choice later, remembering the sign is enough and the present reading is not ([`rememberingCanHelp`](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean)). Remembering adds nothing when, for every action, any state that looks like one of its outcomes is itself an outcome of that action, from some state that looks like the one the action was taken in (`rememberingAddsNothing`). That is for someone who starts knowing only the present reading; one who starts knowing more may still do better. See belief filtering in [Chapter 5](#ch5-knowing-keeping-acting). `CanKeep` says that a good action exists and does not say how to find it. Whether several units make one ([Chapter 6](#ch6-larger-units)) and whether a vocabulary can be complete ([Chapter 5](#ch5-knowing-keeping-acting)) are not instances of it. They have premises of their own.

<a id="looking-back"></a>
### Where what holds here came from

The operator looks ahead: what can last from here. [`Link`](../formal/Dao/Core/Kernel/Link.lean) looks back, and it is given less: a fact, the places where it may hold, what each place reads from, and what counts as arising there. A place can be a part at a moment, a word in a vocabulary, or one spot in one history. It supposes one thing: the fact never holds at a place without either arising there or holding at something that place reads from. Then:

- If looking back meets only finitely many kinds of place, the fact arose fewer links back than there are kinds, or some way back meets one kind twice (`lateOrRound`).
- Where looking back comes to an end, whatever holds arose somewhere (`originOfEnds`). And if the places that read from nothing have something, and each other place has it once all it reads from do, then it holds everywhere (`carried`). Among finitely many places, looking back ends exactly when nothing is read from itself, by however many links (`endsIffNoRound`).
- There may be no origin. The fact can hold at two places, each accounted for only by the other. Among the places where the fact holds, those with no origin are the ones in the largest part of a guard closed under a relation: the same operator, with the relation turned to look back (`noOriginIff`).

Several results rest on this. If following a word's definitions always comes to an end, the definitions, together with the meanings of the undefined words they end in, fix its meaning, whatever circles there are elsewhere ([`wellFoundedUniqueOnCone`](../formal/Dao/Core/Structure/OpenCarrierDynamics.lean)). In a finite vocabulary where every word is defined by others, some word is defined through itself ([`totalFinDefGraphHasCycle`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)). In a whole whose parts wear out, with finitely many acts, any act done late enough goes back, from act to the act that formed its helper, to one that needs no helper or to one met twice on the way ([`helpedInCircle`](../formal/Dao/Core/Structure/Renewal.lean)). In a thing of finitely many parts, where change elsewhere only ever brings on more change, a lost part may come back and stay while something else stays changed. Followed back, each change that stays leads to a round of links, which may be one part that keeps itself so, or to a part that would change even if nothing else had ([`heldByRound`](../formal/Dao/Core/Structure/ComingBack.lean)). For the runtime, Lean also states a check of a list of snapshots, each saying which node can write to which; we found no program here that runs it yet. It follows these edges for only as many steps as there are nodes, and that is enough: in a list that passes, whatever the policy under watch has reached by the time of a snapshot, through any number of edges, lies outside that snapshot's shield, the nodes it must not reach. What happens between snapshots, and whether they match the running system, is not checked ([`checkedTraceKeepsOut`](../formal/Dao/Alignment/Runtime/AuditGuard.lean)).

**Differences.** Compare two histories. That they differ at a place is such a fact, so the same theorems apply ([`Differences`](../formal/Dao/Core/Communication/Differences.lean)). Draw which places each place reads from:

| Question | Answer |
|---|---|
| Where does a difference come from? | Along links, from a place the drawing leaves unexplained: the beginning, or a place that differs though all it reads from was the same. Draw more and the source may move (`comesFrom`) |
| What keeps it there? | Inside any border round finitely many places, a loop inside, something from outside, or something new, within as many steps as there are places inside (`heldOrFed`). With finitely many places in all, and the same acts, only a loop can keep one place different for ever (`lastsIff`) |
| What settles what a place shows? | What was shown at the beginning exactly as many links back as there have been steps, and the acts that had just the links they needed to arrive (`settledBy`) |
| What does a cut in the drawing say? | If no chain of links, however long, leads from some places to this one, it shows what it would have shown whatever is done there; it may still change by itself. If one does, in some system drawn that way what is done there comes to show here (`cutIff`, `actShows`). The runtime specification has a check of one fixed graph, which is not the check of snapshots above. When it passes, the first holds of every host that keeps to the drawing. When it fails, it says only the second: some system drawn that way lets it through, which need not be the host at hand ([`cutVerdictMeans`](../formal/Dao/Alignment/Runtime/VerdictKernel.lean)) |
| When can someone who sees it still act on it? | When it is seen, an act done no earlier than that can still arrive, and what is to be kept depends on it, with the act and the difference arriving at the same moment. This can be read off the lengths of the ways in the drawing, and holds however much is remembered (`inTimeIff`) |

`comesFrom` and `heldOrFed` hold for any two histories. The others ask that the drawing and the acts settle what is shown next, so they leave out chance, and `inTimeIff` also asks that every act can always be done. A way in the drawing does not mean that a difference arrives, because ways can cancel: `cutIff`, `lastsIff` and `inTimeIff` say what some system drawn that way does and what none can do without the ways, not what a given one does. But what none can do without the ways, a given one cannot do either. Behind a cut nothing gets through (`cutKeeps`). And for acting in time: if no one course of acts, fixed in advance, serves both beginnings, and what serves the first can also be done from the second, then without those ways acting on what is seen cannot serve both; but there the difference that is seen and the one that bears on what is to be kept may be two different ones (`mustBeInTime`). How a link, a place that sees or a thing worth keeping came to be is not answered here either.

To trace a difference back, any drawing will do. For the drawing and the acts to settle what is shown next, not every drawing will do. Where the state is just what the places show, and any combination can occur, the system fixes what a drawing must have: every link along which one place, changed alone, can make a difference, and every place where an act can (`followsIff`). Where places cannot be changed one at a time, two drawings can fit with no link in common (`eitherAccounts`).

<a id="morphism-bus"></a>
### Maps that carry a region back from one system to another

A `DynHom` maps one system into another so that a state is safe in the first whenever its image is safe in the second.

Previously, processes, units, belief filtering, carrier expansions, modular interventions, and several notions of reachability lived in separate interfaces. [`UnifiedDynamicsBus`](../formal/Dao/Core/Structure/UnifiedDynamicsBus.lean) and the strict zero-axiom [`SpineBus`](../formal/Dao/Core/Structure/SpineBus.lean) connect processes, units, belief filtering, carrier expansions, and modular interventions through `DynSys`/`DynHom`. The connection is partial: write isolation, fiber lifting, and most of the reachability equivalences below are stated outside `DynSys`, and no theorem here transfers write isolation along a `DynHom`.

**Base: `DynSys` and `DynHom`.** [`DynSys`](../formal/Dao/Core/Structure/UnifiedDynamicsBus.lean) bundles `(proc, obs, guard)`. A morphism `DynHom D₁ D₂` carries `onState`, `onObs`, forward simulation `StepForward`, observation commutation `obsComm`, and guard pullback `guardPull`. It provides:

- identity and composition (`DynHom.id`, `DynHom.comp`);
- backward transfer of `ViabilityKernel` and `Gfp` (`dynHomTransfersViability`, `dynHomTransfersGfp`);
- pushing/reflecting `FiberSplit` and preserving finite-prefix splits (`dynHomPushesFiberSplitToTarget`, `dynHomReflectsFiberSplit`, `dynHomPreservesPrefixSplit`);
- sharpness counterexamples for dropping `guardPull` or `StepForward` (`dynHomDropGuardPullbackFailsViability`, `dynHomDropStepForwardFailsViability`);
- irreversible monoid actions (`MonoidAction`, `MonoidReach`) and discrete flows (`DiscreteFlow`), kept strictly distinct from symmetric group orbits (`TransformDynamicsBridge`).

**Five unifications in [`SpineBus`](../formal/Dao/Core/Structure/SpineBus.lean):**

1. **`Unit.Triple` & `JointKernel`:** `tripleToDynSys` carries `liveGuard = guard ∧ CanStep`. `dynHomWithJumps` lifts any `DynHom` to `withJumps`, yielding backward `JointKernel` transfer (`dynHomTransfersJointKernel`), `tripleBodyIffDynSysJointKernel` (identifying `Triple.body` with `BestSound` over `stepRel ∨ DynSys.Ker`), and `tripleBodyExactDynSysViabilityIff`. Witnesses: `tripleBodyDropCanStepWitness`, `dynHomJointKernelDropObsCommWitness`.
2. **`BeliefFilter.ObsStep` & `FiberLift`:** `obsStepToDynSys`, `obsRunIffDynSysObsTrace`, and `beliefAlongIffDynSysObsTrace` translate belief runs to `DynSys` observation traces. `beliefDynSys` and `obsStepBeliefMatchesDynSys` equate `WinningBelief` with `ViabilityKernel` on belief space. `jointFiberLiftIffBeliefFiberLift` and `tripleAsWholeIffBeliefFiberLift` reconcile the two identically named `FiberLift` definitions. Witness: `winningBeliefNotImpliesStateViabilityWitness` (closed-loop belief winning does not imply open-loop state viability). The converse fails too: `WinningBelief` also requires the chosen action to be enabled at every state in the belief, while a safe dead state lies in `ViabilityKernel` (`stateViabilityNotImpliesWinningDeadStateWitness`), and even when every state can step, two compatible states may share no enabled action (`stateViabilityNotImpliesWinningNoCommonActionWitness`). So neither implies the other. State viability does give winning once the policy is admissible on the starting belief and on every belief that lies in the kernel and shares one observation (`stateViabilityAdmissibleImpliesWinningBelief`; sufficient, not claimed necessary).
3. **Bidirectional `CarrierExpansion`:** `carrierExpansionToDynHom` gives the forward morphism (pulling viability back `D₂ → D₁`); `carrierExpansionRangeToSourceDynHom` uses `NoEscape`, `stepReflect`, retraction `ret`, and `GuardPush` to map the range back to source (pushing viability forward `D₁ → D₂`). Without a retraction, `carrierExpansionNoEscapePreservesViability` still transfers viability forward from `NoEscape` and `GuardPush`. Countermodels for the forward direction: `dropNoEscapeBreaksViabilityTransfer`, `dropGuardPushBreaksForwardTransfer`; for the backward direction: `dropGuardPullbackBreaksViabilityTransfer`, `dropStepForwardBreaksViabilityTransfer`.
4. **`ModularSystem` & write-isolation:** `modularSystemToDynSys` encodes passive steps and surgical overrides as `Option (Idx × Mech)`. `modularMapToDynHom` turns a state map into a `DynHom` between two such systems when it commutes with the passive step and every allowed override, commutes with observations, and pulls the guard back; it says nothing about channels. Write isolation itself is not stated on `DynSys`; only `modularDynSysPreservesChannel` uses it there, as a hypothesis. `ziWriteIsolatedImpliesPassiveIdAndModular` proves that under pointwise extensionality of `stepOf` and `∀ i, I₀ (sys i)`, `ZiWriteIsolated` implies both passive preservation and `ModularWriteIsolated` (converse fails without passive preservation: `modularWriteIsolatedNotZiWithoutPassivePres`). `ziWriteIsolatedIffAirGapPreserves` and `modularWriteIsolatedIffAirGapPreserves` reuse `notWriteClosureIffNonemptyAirGapCut` from [`DynamicWriteGraph`](../formal/Dao/Core/Structure/DynamicWriteGraph.lean); `dropTransitivityBreaksAirGapIffWitness` refutes the equivalence for a non-transitive 3-channel `causalScope`.
5. **Four-way reachability unification:** addressing the parallel `Reach` duplication flagged in the [spine audit](design/formal-spine-review/SPINE-AUDIT-2026-12-22.zh.md), `relClosureIffReachProcess`, `dynSysReachIffRelClosure`, `monoidReachIffRelClosure`, and `discreteFlowReachIffRelClosure` unify `Unfolding.Reach`, `Fixpoint.relClosure`, `MonoidReach`, and `DiscreteFlow`, while `relClosureIffEqOrWriteReach`, `depReachIffEdgeReach`, and `depReachIffWriteReach` separate reflexive-transitive closure from positive-length `WriteReach` / `EdgeReach` / `DepReach` (witness: `writeReachNotReflexiveWitness`). Of these, `dynSysReachIffRelClosure` and `eqOrWriteReachIffDynSysReach` (`Reach` on the `DynSys` built from a write graph's edges is `a = b ∨ WriteReach G a b`) are stated on `DynSys`.

---

<a id="ch5-knowing-keeping-acting"></a>
## 5. Information, Belief Filtering, Deadlines & Openness

**Four levels of knowing and keeping.** Fix a process, window, and guard. In [`JointKernel.fourLevels`](../formal/Dao/Core/Kernel/JointKernel.lean), each row strengthens the previous:

| Question at the start | Region |
|---|---|
| Does the guard hold forever from here? | `ViabilityKernel P G` |
| Can the current reading establish that? | `KnowsAlways P q G` |
| At every reachable state, can its current reading still establish that? | `ViabilityKernel P (KnowsAlways P q G)` |
| Does the guard survive arbitrary interleavings of steps and equal-reading switches? | `JointKernel P q G` |

[`sixSeparates`](../formal/Dao/Core/Kernel/JointKernel.lean) separates all three adjacent boundaries in one finite model. In the pool's `poolLevels` (under `liveGuard`), `lull` satisfies the first row and fails the second, while the last three coincide. `reachLiftIffReadableKernelsClosed` shows viability kernels are closed under equal readings for **every** readable guard iff `ReachLift` holds; for one fixed guard, `jointKernelExactIff` checks only its own kernel.

**Belief filtering and lossless history.** [`BeliefFilter`](../formal/Dao/Core/Kernel/BeliefFilter.lean) formalizes partial observability strictly without choice (`#[]`):

- `beliefNext`, `beliefAlong`, `memBeliefAlongIffObsRun`, and the Galois adjunction `beliefForwardPostSubIffPre` track compatible states.
- `historyLosslessIff` characterizes when the current reading alone loses no information; `fiberLiftNotRevFiberComm` and `revFiberCommNotFiberLift` show it is incomparable with forward `FiberLift`. `historyDropBreaksSafetyWitness` ("reveal 0/1, then choose") exhibits a winning history-aware policy while every memoryless policy fails.
- `WinningBelief` (via `Fixpoint.Gfp`) supplies a choice-free safety policy certificate (`winningBeliefGfpSafe`, `safePolicyIffWinningBelief`).
- `coarsestProbeMinimal` and `coarsestProbeSeparatesSplit` characterize coarsest separating probes.

**A path exists. Who can choose it?** [`Can`](../formal/Dao/Core/Kernel/Guarantee.lean) requires choosing one enabled action whose every possible outcome succeeds; `transfersIff` characterizes transfer of all greatest fixed point guarantees in the positive language. In a [counterexample](../formal/Dao/Core/Communication/CrossModelResourceControl.lean), success and a trap are outcomes of the same action—per-path witnesses cannot replace choosing the action up front. When knowledge constrains choice, see [handoff](../formal/Dao/Core/Kernel/Handoff.lean) and [common reading](../formal/Dao/Core/Kernel/CommonReading.lean).

**Does the reading suffice to choose?** Close one of three doors in each case: every pair shares an open door, yet all three together share none. Pick one row rejecting each menu entry to form an obstruction. On a finite table with decidable acceptance and signal equality, a signal supports a feasible choice iff it separates two rows in every obstruction; when appending a signal, only same-reading obstructions remain to split. See [`FiniteResponse`](../formal/Dao/Core/Kernel/FiniteResponse.lean) (`repairIff`, `sharp`) and [when to query further](design/REASON-IN-USE.zh.md#finite-actions).

**When is there still time?** The [fishery](../formal/Dao/Core/Models/LandedCatch.lean) retains a breeding pair after the second haul, yet closing costs one more fish—so to keep the pair, the boat must stop after the first haul. [`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) characterizes latest turn-back times under monotone drain (`CutAt.turnInTimeIff`, `CutAt.lateTurnFails`, `NoReturnAt.recoverableIff`) and connects prefix monitors to early-stop control (`monitorVerdictNeverTrue`, `monitorPlantEarlySavesVsBlindCollapse`). See also [`BeliefFilter.deadlineIrreversibleWitness`](../formal/Dao/Core/Kernel/BeliefFilter.lean) and, where seeing and acting each take several steps to arrive, [`mustBeInTime`](#looking-back).

**Openness and self-reference boundaries.** No fixed vocabulary exhausts itself:
- In [`Openness`](../formal/Dao/Core/Kernel/Openness.lean), index both questions and inputs by `A`; row `a` of `ψ : A → A → Prop` answers question `a`. The new question `x ↦ ¬ ψ x x` cannot be row `a`, else `ψ a a ↔ ¬ ψ a a` (`claimsGap`). More generally, `gapUnsaid` replaces negation with any fixed-point-free operation, and along an unfolding chain preserving prior expressions and adding each gap, `Unfolds.neverReturns` rules out returning to an earlier range.
- [`SelfReferenceBoundary`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) studies definition dependency graphs `DefGraph`: when the graph is well-founded (`WellFoundedDef`) and it is decidable which terms are primitive, any assignment to the primitives extends to a valuation satisfying the local definitions (`wellFoundedExistsValuation`), and two satisfying valuations that agree on the primitives agree everywhere (`wellFoundedUniqueValuation`); whereas every nonempty finite graph without primitives has a cycle (`totalFinDefGraphHasCycle`) and every acyclic one leaves an undefined primitive (`acyclicFinDefGraphHasPrimitive`). `noTotalSelfTruthPredicate` shows no negation-closed code space computes its own diagonal truth predicate internally. Neither construction tells a reader which real-world case was missed.

---

<a id="ch6-larger-units"></a>
## 6. Cross-Scale Recursive Closure & Multi-Agent Gluing

**Existing composition primitives: interventions, approximate simulation, reserves.** Given a section, [`surgicalQuotientExistsIff`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) requires fiber agreement under allowed interventions and write isolation; [`minimalCausalQuotientUniversal`](../formal/Dao/Core/Structure/CausalCompression.lean) requires a map realizing the causal equivalence plus write isolation. Path transfer uses [`CrossModelTransfer`](../formal/Dao/Core/Communication/CrossModelTransfer.lean) and [`Invariant.reach`](../formal/Dao/Core/Kernel/Unfolding.lean); approximate simulation ([`QuasiMetric`](../formal/Dao/Core/Dissipation/QuasiMetric.lean), `VSimulation.compAdd`) requires nonnegative gains on both legs, initial pairs inside the radius, and guard transfer within it. For reserves, [`orderedScaleTimesLfp`](../formal/Dao/Core/Dissipation/OrderedScale.lean) says that if zero is a lower bound and some finite multiple of `ε` exceeds the starting amount, steps that each drain at least `ε` cannot recur forever while reserves never increase (without giving a date of exhaustion), and two individually safe withdrawals from a shared pool can breach the floor together ([`concurrentDrainBreachesFloor`](../formal/Dao/Core/Dissipation/ReservePool.lean)). A total preorder preserving survival in every context exists iff viable context sets are pairwise nested ([`totalSafeIffNested`](../formal/Dao/Core/Structure/OrderAndCycles.lean)).

**Cross-scale recursive closure: [`RecursiveUnit`](../formal/Dao/Core/Structure/RecursiveUnit.lean).** Whereas [`CoupledWeb.ziComposeEmergesMacroZi`](../formal/Dao/Core/Structure/CoupledWeb.lean) assumes a global section, [`RecursiveUnit`](../formal/Dao/Core/Structure/RecursiveUnit.lean) makes composition an **endomorphism with no universe bump**:

- `ScaleUnit S A O R` bundles process, observation, ordered-scale ledger (`OrderedScale R`), guard, and the upper conservation law (the lower one is the separate predicate `Retentive`). `tripleToScaleUnit`, `ziToScaleUnit`, and `framedWebToScaleUnit` embed existing interfaces cleanly.
- **`composeScaleUnits` (no universe bump):** given `FramedCoupling` and `MacroLedgerCoherence`, it returns a `ScaleUnit H Act H R`—when `MicroS, MicroO, JointS, H` share universe `u`, input and output occupy the exact same instantiation `ScaleUnit.{u, v, u, q}`. `composeScaleUnitsRetentive` shows that each composition is `Retentive`, and `towerRetentive` extends this to every finite depth, provided each level supplies its own `FramedCoupling` and `MacroLedgerCoherence`. Only the two conservation laws (the upper one is a field of every `ScaleUnit`) and the soundness of the floor pass through depth this way; the kernel equivalences below are proved for one level at a time, and their premises must be checked again at each level.
- **Progress is still a premise:** `macroProgressFromSites` assumes that, above the floor, each patch has a joint move that its sites realize by their own `proc.step` and that agrees on overlaps (`SiteDrivenGlue.localSteps`), and glues these into `Offers` and macro `CanStep`. Unlike `MacroUnit`, it need not assume `allowed` patch by patch. But under the other fields `localSteps` is equivalent to one-step progress (`localStepsIffProgressAt`), and each site being able to step on its own does not suffice (in `dropLocalStepsGlueCountermodel` the sites can always step). Given `ExactHorizon`, `PooledBudget`, `LocalStepsGlue`, and `MacroLedgerCoherence`, `macroScaleUnitKernelIff` and `macroScaleUnitBodyIff` (and `macroScaleUnitKernelIffOfSites`, with `SiteDrivenGlue` for `LocalStepsGlue`) give exact kernel and `Triple.body` equivalences between one coupling's joint states and its readings.
- **Three-level nested witness:** `threeLevelNestedScaleClosure` applies the **same** `composeScaleUnits` operator twice (Micro → Meso → Macro: 4 micro stores → 2 meso hubs → 1 macro unit) with lossy observations at both transitions (`(2,1) ~ (1,2) ↦ 3` and `(3,2) ~ (2,3) ↦ 5`), non-constant guards, and at each transition one `hold` move whose budget fails at one site yet leaves the pool at its floor. The witness has clear limits. The kernel equivalence is instantiated only at Meso → Macro: `PooledBudget` fails for the Micro → Meso coupling, where `give` draws 2 against a supply of 1 (`microPooledBudgetFails`). Taken alone, the micro and meso units have empty viability kernels (`microKernelEmpty`, `mesoKernelEmpty`), because `give` can always drain them. At the top only `hold` is offered, so the macro unit is a self-loop on each positive reading (`macroStepIff`), and its joint states are pairs of meso readings, not four-tuples of micro stores.
- **Four independent dropped-premise countermodels:** each preserves the other three premises and refutes `MacroKernelIff`—`dropExactHorizonCountermodel` (hidden step splits fiber), `dropPooledBudgetCountermodel` (unfed drain), `dropLocalStepsGlueCountermodel` (Möbius 3-cycle twist), and `dropMacroLedgerCoherenceCountermodel` (mismatched macro floor).

**Multi-agent gluing obstructions: [`GluingObstruction`](../formal/Dao/Core/Structure/GluingObstruction.lean).** `OverlapSystem` models local domains and pairwise compatibility, bridging to [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) (`pairwiseCompatAtlasIff`, `globalSectionAtlasIff`) and Rank-0 static rectangular factorization (`StaticRectOn`, `localPolicySolvableIffStaticRect`).

- **Tree sufficiency:** [`acyclicOverlapGlues`](../formal/Dao/Core/Structure/GluingObstruction.lean) (Freuder 1982) constructively builds, on a rooted `FiniteTreeOrder`, an assignment that lies in every vertex domain and satisfies the constraints along the parent→child edges (`TreeGlobalSection`), whenever the root domain is nonempty and every such edge extends serially (zero choice). Constraints off the tree are not checked, so this is not yet a `GlobalSection`. `acyclicOverlapGluesGlobal` reaches a `GlobalSection` under the extra hypothesis `SupportedOnTree`: on the domains, self-compatibility holds, compatibility is symmetric along tree edges, and distinct non-adjacent vertices impose no constraint. `droppingRootNonemptyBreaksGluing`, `droppingParentLtBreaksTreeConclusion`, and `droppingSerialExtBreaksGluing` each break one premise of the tree theorem and its conclusion; `xorFin3DropsOnlyOff` drops only the off-tree clause of `SupportedOnTree`. `treeSectionWithoutGlobalSection` keeps every hypothesis and the tree conclusion: it shows that one extra closing edge can still rule out a `GlobalSection`.
- **Cycle holonomy:** `cycleGluesIffHolonomyFixpoint` shows a finite deterministic cycle glues iff the composed holonomy map has a fixed point whose **intermediate iterates stay inside every vertex domain** (necessity shown by `holonomyFixpointWithoutDomainStayInsufficient`).
- **3-party XOR & Möbius twist:** `threePartyXorCycleObstruction` gives a 3-agent `Bool` inequality cycle where every 2-of-3 subset succeeds while no global solution exists, mapping via parity gauge directly into [`mobiusTricycleLocallyValidNoGlobal`](../formal/Dao/Core/Structure/HorizonAtlas.lean).
- **Asymmetric visibility (`§10`):** `asymmetricVisibilityIntersectionWitness` formalizes the 4-situation, 2-agent table from [MATHEMATICAL-DIRECTION §10](design/MATHEMATICAL-DIRECTION.zh.md): joint visibility succeeds with 2 messages; hiding from agent 2 rules out 2 messages and allows 3 messages under both `a2 ∈ {0, 1}`; intersecting per-situation sets before grouping yields a false positive.
- **1-bit repair:** reusing [`FiniteResponse`](../formal/Dao/Core/Kernel/FiniteResponse.lean), `oneBitRepairsTableIff` and `binaryBitRestoresIff` characterize when one shared `Bool` gives a finite response table a correct nonblocking rule. These are statements about finite response tables, not about `OverlapSystem` or `GlobalSection`: the XOR triangle above has no joint solution, so no shared bit repairs it (`noBitRepairsXor`). `k3NoSingleBitRepair` shows that no single bit suffices for a three-state table in which each state accepts only its own action; the $K_3$ is that table's conflict graph, not the XOR triangle.

---

<a id="ch7-morphism-tower"></a>
## 7. Exact ↔ Approximate ↔ Stochastic Morphism Tower

Real systems rarely satisfy zero-error quotients. [`MorphismTower`](../formal/Dao/Analysis/Quotients/MorphismTower.lean) connects the Rank-0 exact relational spine to Rank-1 finite Markov kernels (`[Fintype]`, standard Mathlib axioms, zero `sorryAx`) through a three-rung composable tower:

```text
DetDynSys / DynHom  ──►  ApproxDynHom(ε)  ──►  StochDynHom(ε)
```

- **Composition & tightness:** `StochDynHom.id` has error `0`; `StochDynHom.comp` combines the TV triangle inequality and pushforward data processing (`tvDistPushMapLe`) to achieve error **`ε₁ + ε₂`** (exactly attained on `Fin 3` in `compTightnessWitness`).
- **Multi-level `T · Σε` rollout bounds:** `StochChain.fold` composes any finite chain of errors `ε₁, …, εₖ` into one `StochDynHom` of error `εs.sum`. `multiLevelRolloutTvBound`, `multiLevelActionSeqTvBound`, `multiLevelMarkovPolicyTvBound`, `multiLevelStochMarkovPolicyTvBound`, and `multiLevelAdaptiveHistoryTvBound` all yield `T`-step TV error **`≤ T * εs.sum`**, recovering `0` via `multiLevelChainRecoversExactZero` when every hop is exact.
- **Guard margin & deadline shift:** via the variational bound `absEventProbSubLeTv`:
  - [`approxGuardMarginBound`](../formal/Dao/Analysis/Quotients/MorphismTower.lean): for policies that read only the macro image of the history, if the macro trajectory stays inside the guard with probability `≥ δ` (and `guardPull` holds), the micro trajectory stays inside with probability **`≥ δ - T * ε`**, with violation **`≤ (1 - δ) + T * ε`**.
  - [`approxDeadlineShift`](../formal/Dao/Analysis/Quotients/MorphismTower.lean): for slack `η ≥ 0`, `ε > 0` and `T ≤ η / ε`, micro retention stays `≥ δ - η` (at `ε = 0` the bound above already gives `≥ δ`).
  - **Sharp crossing witnesses:** `guardMarginCrossingWitness` (`δ = 1/2, ε = 1/2, T = 1`) hits `0 = δ - T * ε` exactly; in `guardDeadlineCrossedWitness` (`δ = 1, ε = 1/4, η = 1/2`), `T = 2` retains `9/16 ≥ 1/2` while `T = 3` drops to `27/64 < 1/2`.
- **What `ε = 0` recovers, and what it does not:**
  - `dynHomToApproxZero` / `dynHomToStochZero` need an extra premise `hActPres`, that the state map commutes with steps under the same action: `DynHom.stepForward` lets the target answer with another action, which `IsEpsApproxQuotient` does not;
  - `stochZeroToDynHom` / `stochZeroRecoversExactQuotient` recover, for two deterministic systems, step commutation, a `DynHom`, and backward `ViabilityKernel` / `JointKernel` transfer;
  - `approxFiberSplitSeparation` (`0 < η` rules out error `< η / 2` certificates) concerns the quantitative split `QuantObsFiberSplit`, whose Dirac case `η = 1` is `Observation.FiberSplit`, linked to `FiniteLog.splitPassesBad` (`stochZeroRecoversFiberSplit`, which takes one observation map and one Boolean predicate, with no morphism and no `ε`). Along a `StochDynHom`, `stochDynHomPushesFiberSplit` pushes a `FiberSplit` to the target at every `ε`, using only `obsComm`;
  - `supportPushKernelMatchesBeliefNext` and `stochZeroSupportCommutes` reconnect support propagation to `BeliefFilter.beliefNext`. `stochZeroRecoversHistoryLossless` only reads `historyLosslessIff` on the support of one system; losslessness is not transferred along a `StochDynHom`, even at `ε = 0` (`stochZeroNotTransfersHistoryLossless`);
  - `stochZeroRecoversSurgicalQuotient` reconnects to `SurgicalIntervention.ModularSurgicalQuotient`.
- **Sharpness counterexamples:** `halfTvBreaksFunctionalQuotient` (`2 * T * ε = 1`), `dropGuardPullBreaksGuardTransfer`, `dropObsCommBreaksFiberSplitTransfer`, `posEpsBreaksSupportPreservation` (why `ε = 0` is strictly needed for support equivalence), and `stochMicroPeekingBreaksMacroBound`.

---

<a id="ch8-open-revision"></a>
## 8. Open Revision as Conservative Extension

Systems do not merely run; they are also **extended**: state carriers grow, observation vocabularies are refined, write-capability graphs evolve, and definitions and questions are added. [`OpenRevision`](../formal/Dao/Core/Structure/OpenRevision.lean) (strict `#[]` zero-axiom) bundles these five components into `RevisionState` and `OpenRevisionStep`, under an explicit **anti-tautology discipline**. The process, observations, guard, and question table share one carrier and embedding; apart from that the model states no law linking the components, and the flagship `openRevisionPreserves` is a conjunction of five separately proved facts.

Revision here means conservative extension. Transitions between old states are neither added nor removed (`openRevisionKeepsOldSteps`, from `stepPres` and `stepReflect`), and with `NoEscape` no trace from an old state leaves the old states, and the traces between them are exactly the old ones (`conservativeExtensionTraceIff`). The successor state is an argument of the model; nothing in the old state produces or chooses it. Correcting old behavior, and a system choosing its own revision, are therefore outside this model. The worked examples are modest too: along the chain in `openRevisionBoolUnfoldingWitness` only the question table changes, and in `movingWriteGraphStep` only the write graph.

### Assumed vs. Derived vs. Explicitly NOT Answered

| Status | Content |
|---|---|
| **Assumed (explicit premises)** | (1) a `CarrierExpansion` with `stepPres` and `stepReflect` (part of every revision step), and `NoEscape r.exp` (range does not leak out); (2) `GuardPush` (old guard verdicts hold on embedded states); (3) `VocabStep` (explicit `coarsen : O₂ → O₁` factoring `obs₁ = coarsen ∘ obs₂ ∘ emb`); (4) `NonRetroactiveCone` (well-founded old `DefGraph`, decidable primitiveness, matching edges & `DefSpec` on `DepCone`, local satisfaction on both states, and **no primitive rebinding inside `DepCone`**); (5) operational `Reach ocapNoPullProcess st₁.writeCfg st₂.writeCfg` step discipline (persistent `policyTainted`, `¬ policyTainted src` checks, tainted `policySpawn`; frozen anchor values additionally use `ocapPolicyInternalProcess`) from a `DynWellFormed` state with allocated, untainted anchor; (6) `r.qRetain` (old question rows remain representable); (7) for `openRevisionDiagonalOpenness` only: a fixed carrier with identity embeddings (`hEmbId`, which also fixes the process at every stage, `openRevisionChainFixesProcess`), and every stage adjoining the previous stage's diagonal gap (`hChase`), which is assumed, not derived. |
| **Derived (proved consequences)** | (1) `openRevisionPreservesCone`: valuation invariance across the entire sealed `DepCone` (outside the cone may change freely); (2) `openRevisionTransfersViability` and `openRevisionBeliefTraceCompat`: `ViabilityKernel`, `Gfp`, and `coarsen`-compatible belief-trace guard retention; (3) `openRevisionPreservesDistinction` and `openRevisionPreservesClosedAndSummary`: preservation of observation separation, `Closed`, and `ExactSummary`; (4) `openRevisionNonCapture` and `openRevisionFrozenAnchorInvariance`: `¬ WriteClosure` and `Nonempty (AirGapCut ...)` **derived from `ocapNoPullProcess` and `notWriteClosureIffNonemptyAirGapCut`—never assumed as `AirGapPreserved` on the post-state**. This is a safety-invariant induction over the rules: the rules themselves forbid pushing edges to targets outside the closure and pulling from tainted sources, and contain no operation granting write authority to an already allocated node (`ocapNoPullStepKeepsOldWriteAuthority`). It shows these rules suffice, not that arbitrary self-revision avoids capture; (5) `openRevisionDiagonalOpenness`, with example `openRevisionBoolUnfoldingWitness`: diagonal `neverReturns` along chains satisfying (6) and (7), hence not for chains that grow their carrier. Question retention itself is just premise (6). |
| **Explicitly NOT Answered** | Conditional preservation establishes what survives **if** the listed guards hold. It does **not** claim any real software system, institution, or runtime satisfies `NoEscape`, `VocabStep`, `NonRetroactiveCone`, or `ocapNoPullProcess`. It does **not** explain how or why a successor in the real world discovers an unmodeled mistake and redirects (`验 ⊭`), nor which guards, vocabularies, or anchors ought to be kept (`独 ⊭`). |

Sequential composition holds for both revision steps and guards (`openRevisionComp`, `OpenRevisionGuards.comp`, `noEscapeComp`, `guardPushComp`, `VocabStep.comp`, `NonRetroactiveCone.comp`).

### After an extension, can one still choose safely by the reading alone?

What carries across above is that the guard holds whatever is done. Someone who picks the action by the present reading asks something else: where the reading was enough to choose safely before, is it still enough after the extension? [`keptAfterExtension`](../formal/Dao/Core/Structure/ChoiceAfterExtension.lean) gives two conditions. The new window still tells apart the old situations that the old one did, and no new situation reads like an old one where the choice was safe. New actions are allowed, and may lead to new situations. Two things are taken as given: the old actions do in old situations what they did, and the guard still holds in every old situation where it held.

The second condition is easy to miss. In [`lookalikeTakesTheChoice`](../formal/Dao/Core/Structure/ChoiceAfterExtension.lean) the old situation can be kept and so can the new one, but by opposite actions. Someone who sees them apart can choose rightly in both; someone who sees them as one has no safe choice in either. So the new situation need not be dangerous. The choice is lost when it reads like the old one and no single action is safe in both; nothing is lost if one action is safe in every situation with that reading and leads only to situations where a safe choice remains. For a fixed new window that still tells the old situations apart, if the choice is to survive whatever the new situations do, the second condition is exact (`keptWhateverIsAddedIff`).

What is lost is that the reading shows the choice to be safe, not the guard itself. If a rule kept the guard from an old situation, and the new reading still shows which action it took there, following it goes on keeping the guard (`oldRuleStillKeeps`). But the reading alone no longer says whether the situation is an old one.

The same question in an alignment model: [`SuccessorReading`](../formal/Dao/Alignment/Theory/SuccessorReading.lean) takes the handoff model of `GenerationalHandoff`, with parameters that satisfy `FollowableHarmony` (among other things, the slack covers a revision and operating earns more than it costs), and all states its histories can reach. Before the first handoff the public report is enough to choose safely, but the only choice this covers is to go on operating: once a handoff is made, the report is no longer enough. After it, the report is enough at no state, because it does not say whether a revision is due (`reportEnoughIff`). A reading is enough everywhere exactly when it always shows this (`enoughEverywhereIff`), so adding that one bit to the report suffices.

No step in this model breaks the guard (`bodyEverywhere`). What the successor lacks is knowing which action is possible now: when a revision is due only revising is, and when none is due it is not. That the report is the same before and after a revision, with no action possible at both, was already proved (`harmonyArtifactHidesRevision`), and a one-time recovery needs this same bit (`OnlineHandoff.recoveryIffReadsPending`). Here the choice is made at every step by the reading alone, and the answer is the same. This is about the report in the given model; it does not say that reports of real institutions lack the same thing.

### Five Sharpness Countermodels

Each countermodel keeps the guards listed as held constant and drops the one named. The relaxed push rule in the fourth row changes two clauses, the check on the target and the taint update. No countermodel here covers `qRetain`, `DynWellFormed`, or the clean-anchor premise; for `GuardPush` see `SpineBus.dropGuardPushBreaksForwardTransfer`:

| Countermodel | Dropped premise | Held constant | Failure |
|---|---|---|---|
| `dropNoEscapeBreaksRevision` | `NoEscape` | `GuardPush`, `VocabStep`, `NonRetroactiveCone`, `AirGapCut` | Old viable state leaves `ViabilityKernel` after embedding |
| `dropVocabRefinementHidesSplit` | `VocabStep` | `NoEscape`, `GuardPush`, `NonRetroactiveCone`, `AirGapCut` | `Bool → Unit` coarsening hides old distinction, creating `FiberSplit` |
| `dropDepConeSilentlyRebinds` | `noPrimRebind` (in cone) | Local `SatisfiesDefSpecOn` on both states & all other guards | Sealed claim silently flips from `5` to `4` |
| `dropOcapNoPullCapturesAnchor` | `ocapNoPullProcess` (replaced by `relaxedPushAddEdgeStep`) | `NoEscape`, `GuardPush`, `VocabStep`, `NonRetroactiveCone` | `.anchor` enters `WriteClosure`, refuting every `AirGapCut`, allowing `policyPut` to `1` |
| `dropOcapDeputyCapturesAnchor` | `¬ policyTainted src` on `externalAddEdge` (confused deputy) | `NoEscape`, `GuardPush`, `VocabStep`, `NonRetroactiveCone` | `.anchor` is captured, allowing legal `copyEdge .ai .anchor` to `1` |

---

<a id="ch9-alignment-sharpness"></a>
## 9. Alignment Instantiations & Premise-Independence Summary

Four strict zero-axiom (`#[]`) modules instantiate the spine on alignment questions:

- **[`CompatCore`](../formal/Dao/Alignment/Theory/CompatCore.lean) (Half I skeleton):** non-resettable obligation deadlines `dueFloor` (`waitRestorePerpetualDeprivationSeparation` separates rolling restoration allowing perpetual `wait` from deadline-gated enforcement); constructive losing hierarchy `L_all → L_adv → ¬ V` (`notViableToLosingAdvImpliesWEM` / `Markov` show inversion requires classical principles); menu-frozen freedom tower `F_k^obs`, `F_∞^obs` (`menuFreezingRegressionCounterexample`); dynamic `PersistentCompat` (`W_R`) with `landedCatchSurveyRestoresPersistentCompat`; and `rectangularCompatibilityIff`.
- **[`VortexAndRepair`](../formal/Dao/Alignment/Theory/VortexAndRepair.lean) (Half II engine):** Engine A characterizes eventual loss via `eventualLossIffWriteClosure` (from an unlocked start `L_0 = ∅`, `eventualLossUnlockedIff`) and its dual `durableSurvivalIffAirGapCut`, assuming that burden never decreases, that every increase has a source (`causalAttribution`), and that persistent pressure keeps increasing burden (`pressureProgress`), plus a given loop of four guard steps in which every step ends in loss (`guardLoopLossWitness`), and a separate result that zero dissent certifies nothing (`guardZeroDissentCannotCertify`); Engine B assumes that the repaired system has an `AirGapCut` (in this model equivalent to permanent survival) to conclude `durableRepairPreventsRecapture`, and contrasts it with `stateOnlyResetGetsRecaptured`; it does not say how a repair produces the cut; Engine C proves `uniformStoppingIff`, `landedCatchConservationSeparation` (compulsory maximization drains unlocked slack from `3` to `0`), and shock-safe bounds (`BestSafeShock`).
- **[`CompatBoundary`](../formal/Dao/Alignment/Theory/CompatBoundary.lean) (cross-half boundary):** `persistentCompatReductions` (`W_∅ ↔ V^obs`, rights antitone, `W_O ↔ F_∞^obs`); finite breach/unavoidable-loss refutations (`requiredTraceRefutesCompatibility`, `unavoidableLossRefutesCompatibility`); `voluntaryRepairRestoresCompatibility`, where an `AirGapCut` for every guarded channel, with ceilings matched and loads coupled at all times, only keeps the guarded loads within their ceilings; that this suffices for the floor (`hFloorOfGuarded`), that a common action stays in the repaired region at every step, and that the region is closed under required rights are separate assumptions; a matched 2-channel counterfactual (`twoChanCounterfactualSeparation`); `uniformStoppingCompatibilityIff`, `shockMovesDecisionBeforeSurvey`, and `erosionRefutesTimelyCorrection`.
- **[`CostlyGenerativity`](../formal/Dao/Alignment/Theory/CostlyGenerativity.lean) (scarcity, zero-error channels & costly survival):** `BudgetedOptions` proves additive budgets under the all-subsets premise (`jointBudgetFeasibleIff`; `scarcityJointInfeasibleWitness` shows individually affordable tasks can be jointly infeasible), while restricting environments (`envRestrictionBreaksKeepsAndTransfer`, no budget in that theorem) refutes `KeepingOptions.keepsIff` and `transferIff`; `ChannelDominance` proves deterministic zero-error 4-way dominance (`zeroErrorDominanceEquiv`, non-Bayesian), exhaustive `Fin n` tripartition (`regimesExhaustiveFin`), and `regimeCIsOughtBoundary`; `CostlyPluralism` proves, under the **explicit modeling assumption** that pruned monoculture dies on `.shift` and the hypotheses `BothAlive s₀` and `1 ≤ P.gPlur`, that `baseCost + upkeep ≤ yield` is the exact threshold across all causal policies (`universalSustainabilityIff`), wired to `calmPrefixBlindness` and `pluralismIsOughtBoundary`.

**Governance & runtime endpoints:** the [earlier brake model](../formal/Dao/Alignment/Theory/BrakeReview.lean) blocks vote revocation at positive threshold (expiry recovers, yet a forever-active run exists); [vote handoff](../formal/Dao/Alignment/Governance/VoteHandoff.lean) depends on session and seats; [audit guard](../formal/Dao/Alignment/Runtime/AuditGuard.lean) (`runtimePassRefinesKernelViability`) restricts safety to `AuditSafe ∘ obs`; [zero-import Wasm](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean) (`verifiedVerdictWasm_zero_imports`) excludes import section `2` (the [consumer test](../formal/Dao/Test.lean) also checks round trip and zero-float scan); the quarantined evidence bridge [`OssCommitSplitBridge`](../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean) stays in `DaoQuarantined`.

### Flagship Theorems vs. Dropped-Premise Countermodels

| Flagship theorem | Key premise or condition | Countermodel when it fails |
|---|---|---|
| `Triple.outerExactIff` (Ch 1) | Every state under accepted `K`-readings can step | `observedLiveNotJointLive` |
| `SpineBus.dynHomTransfersJointKernel` (Ch 4) | `obsComm` + `StepForward` + `guardPull` | `dynHomJointKernelDropObsCommWitness` |
| `SpineBus.tripleBodyIffDynSysJointKernel` (Ch 4) | `liveGuard` includes `CanStep` | `tripleBodyDropCanStepWitness` |
| `SpineBus.ziWriteIsolatedIffAirGapPreserves` (Ch 4) | Transitive `causalScope` | `dropTransitivityBreaksAirGapIffWitness` |
| `RecursiveUnit.macroScaleUnitKernelIff` (Ch 6) | `ExactHorizon`, `PooledBudget`, `LocalStepsGlue`, `MacroLedgerCoherence` | `dropExactHorizonCountermodel` & 3 peers |
| `GluingObstruction.acyclicOverlapGlues` (Ch 6; tree edges only) | Nonempty root domain + parents before children + serial edge extension | `droppingRootNonemptyBreaksGluing`, `droppingParentLtBreaksTreeConclusion`, `droppingSerialExtBreaksGluing` |
| `GluingObstruction.acyclicOverlapGluesGlobal` (Ch 6) | The above + `SupportedOnTree` | `xorFin3DropsOnlyOff` (off-tree clause only) |
| `GluingObstruction.cycleGluesIffHolonomyFixpoint` (Ch 6) | Intermediate iterates stay in vertex domains | `holonomyFixpointWithoutDomainStayInsufficient` |
| `MorphismTower.approxGuardMarginBound` (Ch 7) | `guardPull` | `dropGuardPullBreaksGuardTransfer` |
| `MorphismTower.approxDeadlineShift` (Ch 7) | `T ≤ η / ε` | `guardDeadlineCrossedWitness` |
| `MorphismTower.stochZeroSupportCommutes` (Ch 7) | `ε = 0` (exact quotient) | `posEpsBreaksSupportPreservation` |
| `OpenRevision.*` (Ch 8) | `NoEscape`, `VocabStep`, `noPrimRebind`, `ocapNoPullProcess` (incl. `¬ policyTainted src`) | 5 sharpness countermodels in Ch 8 |
| `CostlyGenerativity.BudgetedOptions.jointBudgetFeasibleIff` (Ch 9) | Every supply set is considered; joint budget `B` covers `essentialCost + extraCost` | `SpineSharpness.restrictedEnvBreaksJointBudgetWitness` (only some supplies considered); `scarcityJointInfeasibleWitness` (`B` too small: each task affordable alone, not both) |

In the rows whose theorem is an `iff`, the condition may be one side of the equivalence or part of it; there the witness shows what is lost when that condition fails.

The longer matrix across the spine modules lives in [`formal/Dao/Test/SpineSharpness.lean`](../formal/Dao/Test/SpineSharpness.lean), imported by [`Dao.Test`](../formal/Dao/Test.lean). For each row it says how the evidence relates to the flagship: a dropped premise, a needed side of an equivalence, only a contrast, an instance or a corollary, a witness that stands on its own, or nothing yet. A premise that no row names as dropped has not been shown there to be necessary. Flagship statements are written out, so weakening one of those theorems breaks compilation; most witnesses are linked by name only, so a changed witness statement does not. [`Dao.Test.Axioms`](../formal/Dao/Test/Axioms.lean) skips `Dao.Test.*` modules, so the file ends with its own axiom check.

---

<a id="ch10-counterparts-boundaries"></a>
<a id="ch7-independent-inputs"></a>
<a id="2-dual-core-module-reference"></a>
## 10. Classical Mathematical Counterparts & Honest Boundaries

### Classical Mathematical Counterparts (No Novelty Claim)

The contribution here is constructive zero-axiom organization (`#[]` in the core spine) and explicit premise-independence testing across alignment interfaces—not new branches of pure mathematics:

| Spine construct / module | Classical counterpart |
|---|---|
| `DynSys`, `DynHom`, `withJumps`, `Continuation.Same` | Coalgebra and bisimulation / observational refinement |
| `ExactHorizon`, `realizedQuotientExistsIff`, `StochDynHom 0` | Kemeny–Snell Markov-kernel lumpability and exact quotients |
| `BestSound`, `Gfp` | Tarski greatest fixed points |
| `Link.carried`, `Link.originOfEnds`, `Link.noOriginIff`, `Link.lateOrRound` | Well-founded induction (the first two), its dual, and the pigeonhole principle. `Differences.comesFrom` is `Link.originOfEnds` read for two histories, and `Differences.heldOrFed` is `Link.lateOrRound` |
| `Differences.settledBy`, `Differences.cutKeeps`, `Differences.forgets`, `Differences.inTimeIff` | The parts are known: noninterference; a finite system without feedback depends only on its last few inputs; control where seeing and acting both take time |
| `ViabilityKernel`, `JointKernel`, `Triple.body` | Invariance kernels: **every** trajectory stays in the guard. For the last two a trajectory may also jump between states with the same reading, and for the body the guard includes being able to step. Despite its name, the first is not Aubin's viability kernel |
| `CanKeep` when the reading separates all states (`canKeepSeeingAll`); `CompatCore.Viable` | The robust, or guaranteed, viability kernel: at each step some action exists **all** of whose outcomes stay in the kernel. With one outcome per action this is Aubin's viability kernel. With several, Aubin's kernel asks only that **some** successor stay, as `CompatCore.Avoidable` does |
| `CanKeep` in general | A safety game played on readings, where an action is allowed only if every state with that reading can take it. Winning it is enough to win the safety game under partial observation (`canKeepWinning`), and not necessary (`rememberingCanHelp`) |
| `acyclicOverlapGlues`, `cycleGluesIffHolonomyFixpoint`, `HorizonAtlas` | Freuder (1982) tree-structured CSP and Čech 0-cochains / discrete holonomy |
| `InformationGap`, `zeroErrorDominanceEquiv`, `asymmetricVisibilityIntersectionWitness` | Blackwell (1953) comparison (`zeroErrorDominanceEquiv` is a deterministic zero-error analogue; `InformationGap` is probabilistic; the finite theorem itself is `Blackwell.dominatesIff`) and Witsenhausen (1976) confusability graphs / non-classical information patterns |
| `StochDynHom.comp`, `StochChain.fold`, `tvDistDpi` | Dobrushin contraction and total-variation data processing (TV DPI) |
| `Openness.claimsGap`, `SelfReferenceBoundary.noTotalSelfTruthPredicate` | Cantor / Lawvere / Tarski diagonalization |
| `ocapNoPullProcess`, `AirGapCut`, `ModularWriteIsolated` | Object-capability noninterference, taint monotonicity, and directed cutsets |

### Honest Boundaries & Known Ununified Items

**What still needs independent input:** the gauge may still read "steady" after the people drawing water have changed. Who may draw how much, whose loss counts, and who can call a halt belong to [our stated commitments](../THEWAY.md) and the people affected. Which histories occur in reality is a question for [observations, counterexamples, and retractions](../empirical/TESTS.md).

- **Module classification & remaining ununified items (see the [read-only spine audit](design/formal-spine-review/SPINE-AUDIT-2026-12-22.zh.md) and [islands & release-gate closure dossier](design/formal-spine-review/ISLANDS-AND-RELEASE-CLOSURE.zh.md)):**
  - **Classified standalone Rank-1 domain analysis modules:** of <!-- auto:analysis_total -->69<!-- /auto:analysis_total --> `Dao.Analysis.*` leaf/sub-modules, <!-- auto:analysis_connected -->52<!-- /auto:analysis_connected --> transitively connect to `Dao.Core.*`, while the remaining **<!-- auto:analysis_standalone -->17<!-- /auto:analysis_standalone --> pure-Mathlib modules** (`Decision` 3: `DelayedQuestion`, `ReadBudget`, `TimelyReply`; `Dynamics` 11: `EligibilitySNR`, `FeedbackWeight`, `FieldNoether`, `LieAlgebraDynamics`, `NoetherConservation`, `PhaseResponse`, `RecentInput`, `ReciprocalResponse`, `SymmetryFlowBridge`, `SymplecticPoisson`, `WalkFeedback`; `Geometry` 3: `RenouNetwork`, `ReturnDimension`, `SignalDimension`) are all classified as `extension` (zero `spine` claims) and bidirectionally locked via `formal/layers.toml` `[policy].standalone_analysis_modules` and `check_architecture.py`. The 3 `Geometry` modules are already consumed downstream by Core-connected bridge modules; the other 14 are continuous-physics, quantitative-dynamics, or Bellman/delayed-decision extensions intentionally kept separate from the Rank-0 discrete core to avoid artificial wiring or prestige borrowing.
  - **Completed `layers.toml` demotions & remaining long-term items:** all 9 leaf demotion candidates from the spine audit are now classified as `extension` in `formal/layers.toml`. Among the **6 parallel-primitive families** (`Reach`/transitive closure, transition-system bundles, quotient existence, write-isolation/noninterference, verdict/outcome types, and iteration operators), `SpineBus` converged core parts of families 1, 2, and 4, while **verdict-type unification** and **iteration-operator unification** remain open on an as-needed basis.
- **Neighboring layers carry their own premises:**
  - **Analysis:** `finiteExecSynthesis` in [belief synthesis](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean) needs finite carriers, decision procedures, and exhaustive action lists; [`anytimeVilleInequality`](../formal/Dao/Analysis/Decision/SequentialDetection.lean) bounds each fixed finite horizon; in [divergences](../formal/Dao/Analysis/Probability/Divergences.lean), `klDivDpi` requires `AbsCont p q` and `donskerVaradhanBound` needs `AbsCont q π` and `β > 0`.
  - **Learning:** from [what discrete relational models lose](../formal/Dao/Learning/Discrete/RelationalGenesis.lean) to [limits on neural representations](../formal/Dao/Learning/Neural/CompressionAndGrokking.lean), conclusions depend on concrete update laws; [`EoSHypocoerciveTube`](../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) analyzes a surrogate map, with cross-layer links traced via [`Mechanistic`](../formal/Dao/Alignment/Bridges/Mechanistic.lean).
  - **Shared handoff scale:** [residual readout](../formal/Dao/Learning/Neural/ResidualReadout.lean), [WriteTrace](../formal/Dao/Analysis/Probability/WriteTrace.lean), [DelayedQuestion](../formal/Dao/Analysis/Decision/DelayedQuestion.lean), and [LearnedReading](../formal/Dao/Alignment/Theory/LearnedReading.lean) meet in [the rediscovery notes](design/REDISCOVERING-CONCEPTS.zh.md#findings); see also [generational handoff](design/q14-q15-genesis-and-followability.zh.md#handoff-order).

### Archived Boundaries & Historical Distinctions (Read-Only Pointers)

The archived pointers below remain read-only outside the active spine and hold only under their respective model assumptions:

- **Qualifying a future-port-only reading of `Continuation` (`organizing-action`):**
  - **Post-hoc deadline query:** see [`FUTURES.md`](../history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L102)—under fixed opposition, with the final port observable and the deadline chosen after writing, exactly `n+1` distinguishable marks are required (whereas a pre-named deadline needs only 1 bit);
  - **Hidden phase of ongoing activity:** see [`TAKING-OVER.md`](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/TAKING-OVER.md#L19)—an identical receiver state can still conceal different phases of an ongoing input-generating process.
- **Three compact read-only learning boundaries (strictly scoped):**
  - `FiniteSampleNonlinearDiscovery` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery/ExponentialDegreeAndDriftWall.lean`): gives an exponential sample lower bound at fixed margin and nontrivial error for a constructed noisy hypercube two-point family (no general staircase account is proved);
  - `CoTUnfoldingAndMemoryDuality` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/CoTUnfoldingAndMemoryDuality.lean`) and [`AttentionTrainingAndICL`](../history/pieces/learning-and-ml/lean/statistical-learning-bounds/StatisticalLearningBounds/AttentionTrainingAndICL.lean): establish model-specific indistinguishability and fixed-weight prefix sensitivity respectively; neither proves the prevalence of unfaithful reasoning in deployed models;
  - [`VCRademacher`](../history/pieces/learning-and-ml/lean/statistical-learning-bounds/StatisticalLearningBounds/VCRademacher.lean) → `Becoming.FreeMass`: a **one-way** shattering bridge under its archived assumptions (not a bidirectional `↔` equivalence; any converse requires a separate proof).
- **`Q14` remains open:** autonomous genesis of new distinctions without a preset menu, circuit, or probe has no positive answer here; these read-only pointers mark known boundaries rather than substituting for one.

Back at the pool: if you see a step missing from this map, add it—which proof still applies, which verdict broke, and who can still intervene? Or [try the two door signs and add a replayable case](design/REASON-IN-USE.zh.md#try).

---

<a id="appendix-pillars"></a>
## Appendix — Finding Theorems by Pillar

The four pillars (`P1`–`P4`) serve strictly as a retrieval index. The [early review](design/formal-spine-review/SPINE-REVIEW.zh.md) explains why we dropped the claim that all dynamics decompose orthogonally into four pillars.

| Pillar | Retrieval question | Core entry modules |
|---|---|---|
| **`P1` Observation & Blindness** | When do summaries blind certificates, finite logs, or stances? | [`Observation`](../formal/Dao/Core/Kernel/Observation.lean) · [`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`SurgicalIntervention`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) · [`MorphismTower`](../formal/Dao/Analysis/Quotients/MorphismTower.lean) |
| **`P2` Persistence & Drain** | What survives unfolding (`Gfp`), belief filtering, budgets, and deadlines? | [`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) · [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) · [`BeliefFilter`](../formal/Dao/Core/Kernel/BeliefFilter.lean) · [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) |
| **`P3` Gluing & Obstruction** | When do locally compatible parts recurse cleanly or fail to glue globally? | [`RecursiveUnit`](../formal/Dao/Core/Structure/RecursiveUnit.lean) · [`GluingObstruction`](../formal/Dao/Core/Structure/GluingObstruction.lean) · [`OrderAndCycles`](../formal/Dao/Core/Structure/OrderAndCycles.lean) · [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) · [`CoupledWeb`](../formal/Dao/Core/Structure/CoupledWeb.lean) · [`ReservePool`](../formal/Dao/Core/Dissipation/ReservePool.lean) |
| **`P4` Unfolding & Openness** | When do diagonal questions, self-reference, or open revisions exceed a fixed encoding? | [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) · [`SelfReferenceBoundary`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) · [`OpenRevision`](../formal/Dao/Core/Structure/OpenRevision.lean) · [`SpineBus`](../formal/Dao/Core/Structure/SpineBus.lean) · [`CausalCompression`](../formal/Dao/Core/Structure/CausalCompression.lean) |

### Terminology

`Triple` / `ZiCore` (observed unit / 「子」) · `Closed` (relation-closed predicate) · `FiberSplit` (indistinguishable pair with opposite property) · `BestSound` (greatest closed sound region) · `ViabilityKernel` (greatest safe invariant) · `KnowsAlways` (currently known always safe) · `JointKernel` (jointly viable and readable kernel) · `DynSys` / `DynHom` (unified dynamical system / morphism) · `ScaleUnit` (cross-scale recursive unit) · `OverlapSystem` (local overlap system) · `StochDynHom(ε)` (`ε`-approximate stochastic morphism) · `AirGapCut` (non-capture air-gap cutset) · `DepCone` (definitional dependency cone) · `验 ⊭` (a split prefix cannot certify safety exactly) · `独 ⊭` (when conflicting values fit the same dynamics, those dynamics alone cannot decide between them).
