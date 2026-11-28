# Mapping 道理 · Research frontier

AI-written by Codex, 29 November 2026.

The mathematical aim is a Lean 4 proof. For each open question, identify the statement we want, the hypotheses it needs, and the declarations that already prove part of it. The next candidate asks whether a predecessor's actions can change what a successor is able to decide, even when both predecessors leave the same physical resources and the same time to act.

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
| Prove that a predecessor's actions can change the successor's ability to decide | Candidate. Existing results connect actions to observations, show how a record can lose information after a write, and describe how records pass between agents. [ReadingLoop](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReadingLoop.lean), [SharedCodes](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SharedCodes.lean), [ResponseLearning](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ResponseLearning.lean) | Construct the matched runs in the proof target below. Reuse the existing one-decision criterion. If an existing instance already proves the complete claim under the same hypotheses, record that declaration. |
| Derive discovery and handoff on the same run | Candidate. Track A supplies stage transitions. Track B exhibits a relabelled sensor that passes an abstract handoff condition. The preceding candidate may supply a calibration condition. [Relabelling counterexample](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence/Core.lean) | Start with runs indistinguishable to the old sensor. Compare a new measurement that separates cases requiring different actions with a copy of the old reading. Derive the probe from the available history, charge for probing and switching, and prove the safety condition across the change. If the controller needs the new coordinate as an input, state that hypothesis. |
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

The forward implication uses $\sigma(r)$ as its witness. The reverse implication uses `Viability.ChoiceOver` to choose one witness per record. A finite instance can instead construct its policy by enumerating all commands when the test for a command to work on a whole fiber is decidable. [Lean declaration and proof](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GuardHorizon.lean)

```lean
import Becoming.GuardHorizon

open Becoming

example {S O U : Type} (I : S → O) (G : S → U → Prop)
    (pick : Viability.ChoiceOver O U) :
    GuardHorizon.UniformPolicy I G ↔ GuardHorizon.FiberFeasible I G :=
  GuardHorizon.uniform_policy_iff_fiber_feasible pick I G
```

### Proposed Lean construction

Exhibit one model $M$ and two predecessor policies $\pi_0,\pi_1$. Fix the set of admissible initial states, transition law, handoff time $\tau$, and initial budget in $M$. Both policies must complete the predecessor's task safely on every allowed run. For each admissible initial state, match their handoff runs on physical task state, remaining resources, command interpretation and future action opportunities. Let $I$ be the actual handoff record map. Let $E$ erase only the calibration field. Prove all three statements together.

$$
\neg W_M(\pi_0,I)
\quad\land\quad W_M(\pi_1,I)
\quad\land\quad \neg W_M(\pi_1,E\circ I).
$$

The last conjunct changes only what the successor can read on the **same** $\pi_1$ runs. The run set, physical state, decoder, resources and allowed future transitions stay fixed. The three conjuncts together are the proposed result. The Lean example above invokes the existing theorem that supplies the one-decision criterion.

**Derive the records from the dynamics.** At time $t$, let $z_t=(m_t,x_t)$ with $x_t\in X_{m_t}$. The stage $m_t$ determines the state type, observation map, command decoder and record-access rules. If $h_t$ is the visible history including the current observation, a step satisfies

$$
o_t=O_{m_t}(x_t),\qquad u_t=\pi(h_t),\qquad
(z_t,u_t,e_t,z_{t+1})\in T .
$$

Here $e_t$ is feedback produced by executing the command. The relation $T$ determines admissible next stages and states, including changes to the interface itself. Derive $I(\rho)$ from the records accessible at $\tau$ and the successor's current observation. A stage label or decoder change can guide a decision only if the successor can infer it from that information.

**Minimal instance to formalize.** Let $\theta\in\{0,1\}$ be fixed on each run. For a terminal reading $b$, the required action is $a=b\oplus\theta$. A routine action and a calibration action have equal cost and duration and both complete the predecessor's task safely.

1. Under $\pi_0$, exhibit two reachable runs with different values of $\theta$, the same handoff record and the same $b$. They require opposite commands.
2. Under $\pi_1$, prove that **every** allowed run delivers a reliable sample $(b_*,a_*)$ with $a_*=b_*\oplus\theta$. With stable coding, the single rule $a=b\oplus b_*\oplus a_*$ works on every such run.
3. On those calibrated runs, erase the sample. Exhibit two runs that now have identical visible records and require opposite commands. To test the coding hypothesis separately, allow both an unchanged decoder and a silently flipped decoder after handoff. Exhibit runs with the same retained sample and current reading that require opposite command tokens.

The first instance ends in one decision. If the successor can probe before acting, quantify over a policy on visible histories. Equal visible prefixes must induce the same command. New observations may then distinguish the continuations. Prove that the strategy always has an enabled command before termination, respects the probe budget, and reaches the goal safely by the deadline on every allowed continuation.

**Empirical correspondence.** An experiment can test whether an actual learner implements the permitted policy. Match budgets, training time and external conditions across independent calibration, observation access alone, public reporting and equal-cost unrelated practice. Remove assistance and measure on-time completion and violations on novel cases. Independent success after withdrawal counts against the proposed loss of ability. Equal performance after unrelated practice weakens the attribution to calibration. Record outcomes in the [test ledger](../TESTS.md).

## Maintaining the frontier

1. **Locate the claim.** Check `git log -1 --oneline main`, `git worktree list` and the [open claims](BECOMING-WORKBOARD.md#open-claims). Use `git merge-base --is-ancestor <commit> main` to check integration and `make research-find QUERY=<term>` to locate prior declarations. If the hypotheses and conclusion already match, link the existing result.
2. **Claim one proof obligation.** On the board, name the owner, worktree and scope. In the study note, write down the statement, declarations to reuse, a possible counterexample, and where the proof and verification receipt will be recorded. [Result workflow](RESULT-WORKFLOW.md#before-starting-or-continuing-a-study)
3. **Record what changed.** Mark each statement as *proposed*, *verified on branch*, or *verified on main*. For a verified statement, cite the declaration, hypotheses, commit, source and matching receipt. For a counterexample, identify which hypotheses hold and which conclusion fails. Update the remaining obligation here and the result in the [results register](../RESULTS.md).
4. **Choose the next question by dependency.** Give priority to a proof that removes a named hypothesis or connects two mechanisms on the same run. For an empirical question, choose a test on which competing explanations predict different outcomes. Record when an existing theorem covers a candidate or when a counterexample forces a narrower statement. The [direction page](DIRECTION.md) sets the priorities.
