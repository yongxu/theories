# Mapping 道理 · Research frontier

AI-written by Codex, 29 November 2026.

The mathematical aim is a Lean 4 proof. For each open question, identify the statement we want, the hypotheses it needs, and the declarations that already prove part of it. The shared-encounter study now proves that, on its finite plant, retaining an acquired calibration makes a uniform terminal decision possible, and erasing the successor’s access to it defeats that guarantee on the same runs. The next mathematical question is how a system can discover which measurement to make from its own visible history.

## Where to find existing results

| Question | What is available | Source |
|---|---|---|
| Which distinctions can affect a decision? | Test whether all states with the same observation admit a common action. Two observations can jointly determine a feasible action even when neither suffices on its own. | [Kernel I and II](../theories/becoming/KERNEL.md), [common responses](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CommonResponse.lean), [shared encounter](../experiments/shared-encounter/README.md) |
| Can a system detect a lock while it still has time to act? | The detection result relates probe timing to capture. Finite partial-observation synthesis characterizes when an observation-based policy can stay safe and keep an action enabled. A deadline for reaching a particular goal adds a separate obligation. | [Detection before capture](../theories/becoming/results/records/endogenous-detection-before-capture-lock.md), [partial-observation synthesis](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesis.lean) |
| What survives a change of scale or a handoff? | Track A proves conditional handoff guarantees. A SQLite experiment tests authority and deadlines across a process change with a successor policy supplied in advance. | [Open ontology and scale](../theories/becoming/results/records/open-ontology-and-scale-condensation.md), [continuation after handoff](../experiments/continuation-after-handoff/RESULTS.md) |
| How can a new concern enter a decision? | Track B separates changes in available information, benefits returned to the agent, and the weight assigned to downstream effects. Counting irreversible losses is an explicit ethical commitment. | [Concern emergence](../theories/becoming/results/records/concern-emergence-and-open-ontology-phases.md), [experimental cases and counterexamples](../experiments/concern-emergence-lab/RESULTS.md), [生生](../THEWAY.md) |
| Can another discipline or tradition use the same distinction? | The crosswalk records proposed correspondences and disagreements. An application requires evidence for its premises. Independent use can be tested on an unfamiliar case. | [Crosswalk](../theories/becoming/results/atlas/CROSSWALK.md), [empirical tests](../TESTS.md), [independent-reader materials](../theories/becoming/review/README.md) |

## Research order and dependencies

Branch status below was checked against local `main` at `4bdbdc1e6`. The [workboard](BECOMING-WORKBOARD.md#now) records current ownership and merge order. A *candidate* is available to claim.

| Work | Status and dependency | Next step |
|---|---|---|
| Integrate the Lean work already in progress | Tracks A and B, the systemic fixes, and Track C's linear readout, stable decoding and calibrated probes are on the baseline. The open-future work (`9d59571d2`) and the coordinated handoff and continuous-quantity results (`1376a6dca`) are ancestors of `e49a66cb8` on `feat/lean-elegant-completion-20261129`. | The existing owners integrate the shared history once and verify the declarations and their source-bound receipts on `main`. The original plan is available via `git show 1376a6dca:_process/LEAN-ELEGANT-L2-RECON.md`. |
| Matched handoff with one terminal command | **Verified on branch** at `ca0906230`. The shared-encounter study proves the retained, unretained and erased cases, and gives a counterexample for a hidden decoder change. [Study and proof provenance](#verified-finite-handoff) | Reuse this instance. The study owner carries it through integration. Mark it verified on main when the declaration and its source-bound receipt land together. |
| Derive discovery and handoff on the same run | Candidate. Track A supplies stage transitions. Track B exhibits a relabelled sensor that passes an abstract handoff condition. The verified handoff gives the terminal step once a usable calibration has been acquired. The open obligation is to derive the acquisition from the available observations. [Relabelling counterexample](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/Core.lean) | Start with runs indistinguishable to the old sensor. Compare a new measurement that separates cases requiring different actions with a copy of the old reading. Derive the probe from the available history, charge for probing and switching, and prove the safety condition across the change. If the controller needs the new coordinate as an input, state that hypothesis. |
| Test whether a learner can recognize the distinction in time | Empirical Track C is deferred to another machine. Existing mathematical inputs include [linear readout and tracking](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTracking.lean) and [calibrated probes](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetection.lean). | Before testing, fix the predictions for three equal-budget policies that keep the representation fixed, always expand it, or expand on independent evidence. On held-out cases measure false alarms, time to effective intervention, and action outcomes. Narrow the engineering claim if it misses the deadline or fails to improve on the simple controls. |
| Test whether readers can correct an application independently | Cross-tradition readings are recorded. Independent use remains open. | At the reader-testing stage, ask readers to identify a premise or counterexample in an unfamiliar case in their own language. Record which distinctions they make unaided and which require a prompt. Return disagreements to the crosswalk and value choices to the ethical discussion. |

## Handoff under partial observation

### Proved criterion for one terminal decision

Fix a predecessor policy $\pi$. Let $R_\pi$ be its reachable run prefixes at the handoff. A record map $J$ gives the successor all information it can observe at that point. Write $O_{\pi,J}=J(R_\pi)$ for the set of reachable records and $U$ for the set of successor command tokens. Define $G_M(\rho,u)$ to mean that the decoder on run $\rho$ accepts $u$, the resulting action fits the remaining budget, at least one outcome is enabled, and every allowed outcome preserves safety and reaches the goal by the deadline.

A uniform successor policy exists exactly when each reachable record admits a single command that works on its entire observation fiber, given the choice hypothesis in the Lean declaration. Here $W_M$ abbreviates the left-hand side.

$$
\underbrace{\exists \sigma:O_{\pi,J}\to U,\quad
  \forall \rho\in R_\pi,\ G_M(\rho,\sigma(J(\rho)))}_{W_M(\pi,J)}
\quad\Longleftrightarrow\quad
\forall r\in O_{\pi,J},\ \exists u\in U,\ \forall \rho\in R_\pi,\quad
  J(\rho)=r\ \Rightarrow\ G_M(\rho,u).
$$

In the Lean statement below, take the state type $S$ to be the reachable prefixes $R_\pi$ and the observation type $O$ to be their image $J(R_\pi)$. The observation sends each prefix to its record together with the witness that the record was reached.

The forward implication uses $\sigma(r)$ as its witness. The reverse implication uses `Viability.ChoiceOver` to choose one witness per record. A finite instance can instead construct its policy by enumerating all commands when the test for a command to work on a whole fiber is decidable. [Lean declaration and proof](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GuardHorizon.lean)

```lean
import Becoming.GuardHorizon

open Becoming

example {S O U : Type} (I : S → O) (G : S → U → Prop)
    (pick : Viability.ChoiceOver O U) :
    GuardHorizon.UniformPolicy I G ↔ GuardHorizon.FiberFeasible I G :=
  GuardHorizon.uniform_policy_iff_fiber_feasible pick I G
```

### Verified finite handoff

**Verified on branch** at `ca0906230` (`codex/coordination-nine-20261129`). The shared-encounter study proves `Becoming.MatchedHandoff.matched_handoff` on a deterministic finite plant. For each admissible start, both predecessors compute the same correct first report from a setting and its feedback. They reach tick 1 with reserve 7. They differ in whether they leave the calibration accessible. Either Boolean terminal command has the same physical outcome in both arms for a given start and decoder. It arrives at tick 2 with reserve 3, above the floor of 2. [Shared-encounter study](../experiments/shared-encounter/README.md)

Let $\pi_0$ omit the calibration and $\pi_1$ retain it. Under the fixed decoder, $I$ exposes the fresh terminal reading and any retained calibration. $E$ removes just that calibration from the observation. The theorem proves

$$
\neg W_M(\pi_0,I)
\quad\land\quad W_M(\pi_1,I)
\quad\land\quad \neg W_M(\pi_1,E\circ I).
$$

The first-stage readings yield a bit identifying the persistent mechanism $\theta$. With the retained bit, one policy produces the correct command for every fresh reading $b$, namely $b\oplus\theta$. After erasure, two runs have observation $(\mathsf{false},\mathsf{none})$ and require opposite commands. Erasure leaves the calibrated runs, stored sample, actuator, budget and deadline fixed. The separate theorem `Becoming.MatchedHandoff.silent_decoder_flip_refutes` keeps the calibration visible and permits two decoder conventions at the same start. The same record then requires opposite command tokens.

**Prior results.** `Becoming.TwoRoundGrid.shared_iff_separates` proves that a supplied message permits a shared response exactly when it distinguishes the two rows within every column. Its deadline examples show why delivery time matters. `Becoming.SharedEncounter.mutual_encounter_creates_both_capacities` already constructs the one-probe policies from clean paired readings. The matched theorem reuses that constructive witness and `GuardHorizon.fiber_of_uniform` for the inaccessible-record cases. Its contribution is the comparison at equal physical opportunity and the erasure on the same calibrated runs. [TwoRoundGrid](../experiments/wenli-reading-transfer/TwoRoundGrid.lean) · [SharedEncounter](../experiments/shared-encounter/lean/Becoming/SharedEncounter.lean)

**Proof and receipt.** At `ca0906230`, the source is `experiments/shared-encounter/lean/Becoming/MatchedHandoff.lean` and the retained receipt is `experiments/shared-encounter/matched-handoff-verification.json`. It identifies both declarations by name, binds the Lean sources by SHA-256, and records an empty axiom audit under `leanprover/lean4:v4.30.0-rc2`. Either artifact is readable before integration with `git show ca0906230:<path>`.

### Open questions about discovery, histories and transfer

**Endogenous discovery.** The finite construction specifies the paired readings and their calibration rule. A stronger statement would derive the choice of a useful measurement from the system’s visible history, pay its cost, and show that it separates states requiring different actions. A duplicate of an old reading provides a control. Existing results about actions and observations, lost information and records passed between agents can be reused here. [ReadingLoop](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReadingLoop.lean) · [SharedCodes](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SharedCodes.lean) · [ResponseLearning](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ResponseLearning.lean)

**Derive the records from the dynamics.** At time $t$, let $z_t=(m_t,x_t)$ with $x_t\in X_{m_t}$. The stage $m_t$ determines the state type, observation map, command decoder and record-access rules. If $h_t$ is the visible history including the current observation, a step satisfies

$$
o_t=O_{m_t}(x_t),\qquad u_t=\pi(h_t),\qquad
(z_t,u_t,e_t,z_{t+1})\in T .
$$

Here $e_t$ is feedback produced by executing the command. The relation $T$ determines admissible next stages and states, including changes to the interface itself. Derive $I(\rho)$ from the records accessible at $\tau$ and the successor's current observation. A stage label or decoder change can guide a decision only if the successor can infer it from that information.

**History-dependent success.** The verified handoff permits one terminal command. For a successor that can probe before acting, quantify over a policy on visible histories. Equal visible prefixes must induce the same command. New observations may then distinguish the continuations. Prove that the policy always has an enabled command before termination, respects the probe budget, and reaches the goal safely by the deadline on every allowed continuation.

**Applied transfer remains open.** An experiment can test whether an actual learner implements the permitted policy. Match budgets, training time and external conditions across independent calibration, observation access alone, public reporting and equal-cost unrelated practice. Remove assistance and measure on-time completion and violations on novel cases. Independent success after withdrawal counts against the proposed loss of ability. Equal performance after unrelated practice weakens the attribution to calibration. Record outcomes in the [test ledger](../TESTS.md).

## Maintaining the frontier

1. **Locate the claim.** Check `git log -1 --oneline main`, `git worktree list` and the [open claims](BECOMING-WORKBOARD.md#open-claims). Use `git merge-base --is-ancestor <commit> main` to check integration and `make research-find QUERY=<term>` to locate prior declarations. If the hypotheses and conclusion already match, link the existing result.
2. **Claim one proof obligation.** On the board, name the owner, worktree and scope. In the study note, write down the statement, declarations to reuse, a possible counterexample, and where the proof and verification receipt will be recorded. [Result workflow](RESULT-WORKFLOW.md#before-starting-or-continuing-a-study)
3. **Record what changed.** Mark each statement as *proposed*, *verified on branch*, or *verified on main*. For a verified statement, cite the declaration, hypotheses, commit, source and matching receipt. For a counterexample, identify which hypotheses hold and which conclusion fails. Update the remaining obligation here and the result in the [results register](../RESULTS.md).
4. **Choose the next question by dependency.** Give priority to a proof that removes a named hypothesis or connects two mechanisms on the same run. For an empirical question, choose a test on which competing explanations predict different outcomes. Record when an existing theorem covers a candidate or when a counterexample forces a narrower statement. The [direction page](DIRECTION.md) sets the priorities.
