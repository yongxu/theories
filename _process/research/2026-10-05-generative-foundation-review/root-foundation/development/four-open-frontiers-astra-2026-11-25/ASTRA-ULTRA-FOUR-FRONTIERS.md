# Astra Ultra Research Report: Four Open Frontiers

- **Model & Effort:** OpenAI Codex `gpt-6.2-astra` (`cx -m astra -e ultra --fresh --sandboxed`, read-only)
- **Date:** 25 November 2026
- **Session ID:** `01a2134a-153b-7210-ae0f-a742dcd2c481` (`741s`, `1883.0k tokens`, `50 cmds`)
- **Cx Log:** `/Users/ren/.cache/cx/runs/20261125-221911-52804`
- **Inspected Commits:** `main` at `b1b1f2ba0` and sibling `core-gaps-integration` at `142e60b8f` (read-only)
- **Brief:** [BRIEF-FOUR-FRONTIERS-ULTRA.md](BRIEF-FOUR-FRONTIERS-ULTRA.md)
- **Verification note:** Verbatim model output preserved below; core Lean symbol/path citations were independently verified by Antigravity against `b1b1f2ba0` and `142e60b8f`. Exploratory in-memory calculations reported by Astra Ultra (anonymous OS pipes, 5-state queue enumeration, 34,560 4-template mask enumeration) are Astra Ultra's own exploratory checks and remain to be packaged as prospective local tests.

---

# Four open frontiers of the Theory of Becoming

**I would attempt P2 first: recover shared physical sites from ordinary resource operations, derive which joint jobs the two pools can actually perform, and use that result to admit or reject a simultaneous change.** It has a concrete destination in the existing Lean, an independent local test, and a failure that can be induced by changing one physical connection after certification. It also gives P1 an example where discovering a difference changes which remedy is available.

I inspected `main` at `b1b1f2ba0` and `core-gaps-integration` at `142e60b8f`, including `29c507501`, `07bba2d86`, and `f6ec1b7d8`. They diverge at `9143d4048`. The SQLite closed-loop study is on `main`. The later discovery and learner results are on the sibling. The main receipt reports 444 closure modules and 22,334 theorems. The sibling receipt reports 444 and 22,388. Both distinguish authored zero-axiom results from generated helpers. Of the 18 isolated peripheries, 16 use Mathlib and two use Lean 4.29.1 without Mathlib. Track 2’s `MasterSpine` surgery and compression of existing proofs are part of the baseline here. [Main ledger][ledger] · [Sibling receipt and scope][sibmethod]

This is an AI-written, read-only research report. I checked source statements and recorded receipts. I did not rebuild Lean, change files, or run a paid experiment. The four proposed theorems below are **paper candidates**. I identify separately the small in-memory checks performed for this report and the prospective experiments that remain to be run.

## P1. Endogenous discovery before capture or no-return

### 1. Exact obstruction

On `main`, `endogenous_emergence_sufficiency` gives a genuine example. A loop receiving ordinary task returns encounters a discrepancy, perturbs its action, revises its live order, and preserves its reserve in the specified world. Its matched exogenous world responds differently to the perturbation. `silent_cliff_universal_lockstep` gives the opposite limit. Every observation-only loop follows its plateau counterpart while its observations agree. Collapse requires the further condition that the plateau policy keeps extracting. A policy that brakes routinely can escape without having discovered anything. `SeamLoop.recognition_backedge_witness` already connects recognition, switching cost, and continued survival on one plant. [Emergence and silent cliff][emergence] · [Same-plant recognition and actuation][seam]

Track 4 sharpens the boundary. With lawful equality tests and identity response, `watch_quiet_iff_fits` characterizes quiet prefixes by the existence of a stationary return map on the supplied contact keys. `watch_earliest` compares against controllers that reproduce the task on **every** such intact world and whose own detector stays silent there. The healthy twin gives the same returns under every intervention despite having constant physical stock. `remedy_not_identified` gives two individually rescuable worlds with incompatible remedies. `capture_locks_registration` lets the alarm fire while the gate suppresses the intended action. These are three distinct obstructions to identification, remedy choice, and execution. [Sibling watch and comparison class][watch] · [Twin, remedies, and capture][twin]

The failed application matters. The eight-slot benchmark computes `truth` from stock and request, then allows the affected requester to branch on `reply == truth`. Its full repair after an alarm used 21 queries and achieved mean post-shift accuracy `0.9601`. Remove that correctness feedback and an apparently natural substitute fails: Track 4’s requester-slot watch alarmed in **40/40 intact trials**, although **1,600/1,600 replies were correct**. Intact tasks can produce changing returns. Also, the repository already computes bounded inquiry policies or excludes every policy through the given depth. A finite hypothesis set and a decision tree alone would duplicate existing work. [Benchmark implementation][eightcode] · [Benchmark results][eightres] · [Sibling failed recognition][watchpaper] · [Existing executable inquiry search][inquiry]

### 2. Candidate formalization

**Tier A.** Compute the **least initial headroom** needed to go from an ordinary task discrepancy to an executable remedy on the same run.

Use a finite physical transition table \(q\xrightarrow{a,o,c}q'\). Here \(a\) is the issued action, \(o\) the public task receipt, and \(c\in\mathbb N\) the physical debit. If a gate silently substitutes an action, its effect belongs in the transition. The loop learns what was executed only if the receipt actually says so. Restrict this first theorem to nonnegative debits against a fixed positive floor. Supply a finite intact task model with internal phases, a baseline task policy, and a finite library of continuing remedies. The same initialized controller and model class run in every candidate world.

The controller follows its task until the first history \(h\) for which no intact state remains consistent. At that history retain, for each possible physical state \(q\), the **largest debit already incurred on a path ending in that state**, \(d_h(q)\). For a probe \(a\) and attainable receipt \(o\), update by
\[
d_{h,a,o}(q')=\max_{q\xrightarrow{a,o,c}q'}\bigl(d_h(q)+c\bigr),
\]
over reachable predecessors. An absent state contributes nothing. Let \(b_r(q)\) be the worst additional debit of executing remedy \(r\) from \(q\), including switchover. Compute it on the remedy–plant graph. A required action that cannot execute or a reachable positive-debit cycle costs infinity. Otherwise cycle deletion reduces the calculation to finite paths.

For at most \(k\) further probes, set
\[
\begin{aligned}
V_0(d)&=\min_r\max_{q\ \mathrm{possible}}\{d(q)+b_r(q)\},\\
V_{k+1}(d)&=\min\!\left(V_0(d),\
 \min_{a\ \mathrm{uniformly\ executable}}\max_{o\ \mathrm{attainable}}V_k(d_{a,o})\right).
\end{aligned}
\]

**Target theorem.** At a reachable first contradiction, \(V_k(d_h)\le H\) iff one receipt-based strategy with at most \(k\) probes followed by a library remedy keeps every compatible run above the floor, from initial headroom \(H\). Induction constructs the attaining policy. In the reverse direction, for each losing policy an admissible physical continuation defeats it. For the whole baseline-plus-repair loop, also take the supremum of debit over **all quiet prefixes**, including runs that never alarm. A reachable positive-debit cycle that can stay quiet defeats every finite global headroom guarantee.

The new result is the exact cost of joining detection to safe inquiry and execution. The existing `exploration_margin_sandwich_viable` takes an identifying plan and its premises. Here, correlating **past and future cost through the hidden physical state** can make a formerly uncertifiable repair affordable. [Existing exploration–margin theorem][active]

### 3. Sharpness and tier boundary

Take two worlds with the same first-contradiction transcript. Their prior debits are respectively \(2,0\). The only diagnostic costs respectively \(0,2\), returns distinct receipts, and reveals which of two opposite remedies succeeds. The correct remedy costs zero thereafter. Exact required headroom is **2**. Adding the worst prefix cost to the worst diagnostic cost gives **4**. An in-memory enumeration of both immediate remedies and all four contingent remedy maps found exactly one winning policy at headroom 2 and none at 1.

Remove the discriminating receipt and opposite remedies remain incompatible. Delay the receipt until after gate closure and correct diagnosis cannot rescue the run. Omit a possible successor or its debit and the lower bound becomes unsound. Allow replenishment without representing it in the state and this debit calculation ceases to be exact. **Tier B** would be appropriate for noisy receipt laws and probabilistic guarantees. **Tier D / Rule 2** contains the claim that the receipt is genuinely available, that the family covers the plant, and that the chosen floor represents what matters in the application.

### 4. Adversarial gates F1–F4

- **F1 — Information.** Replay identical issued-action/receipt prefixes under renamed hidden states. The initialized controller must take identical actions. Inspect its compiled tables for plant-specific labels, floor values, and hidden execution acknowledgements.
- **F2 — Mechanism.** Require a case with two necessary, incompatible remedies, positive useful work on intact runs, and observed divergence of the executed actions after the diagnostic. An unconditional brake fails this gate.
- **F3 — Added theorem.** Compare with exhaustive bounded-policy search. Require the \(2\)-versus-\(4\) separation and a matching lower bound. A wrapper returning an existing winning policy fails.
- **F4 — Full trajectory.** Charge probes, delayed actuation, and quiet prefixes. Check the floor at every tick. Keep intact false alarms, timely alarms followed by blocked actions, and losses before the first possible contradiction as separate outcomes.

### 5. Local falsifier

Use two local service queues with variable healthy service phases, hidden lane remapping, and occasional loss of admission to one lane. Give the controller issued requests and native completion receipts. Keep backlog, actual routing, physical debit, and gate state in a separate evaluator. Freeze the intact automaton and cost table before held-out burst schedules. Compare the synthesized policy with the first-return watch, periodic diagnostics, and a conservative brake at matched completed work.

A predicted-winning run that crosses the floor defeats the implementation or its claimed plant correspondence. A genuinely winning policy below the calculated threshold, on the enumerated model and within the same strategy class, defeats the calculation itself. The SQLite precedent shows why both checks matter: `0/40` breaches coexisted with a failed worst-peak prediction because an ordinary `45,320`-byte burst exceeded the assumed `32,000`-byte rate. [Closed-loop results][closed] · [Earlier burst and latency evidence][crack]

## P2. Co-evolving interfaces and discovery of `Site` and `cap`

### 1. Exact obstruction

`OpenComposition.compose_close_interchange` and `PolyComposition.serialReconfig_kernel` already support composition under routing, joint margin, and reconfiguration premises. `TransformsAcrossEpochs` explicitly takes a capability carrier, a reading `cap` on forms, and a preservation relation. **A capability reading is different from a numerical draw ceiling.** The former says what a formation can do. The latter limits what it may take. Recovering only a draw ceiling leaves half the problem open. [Open composition][opencomp] · [Serialized reconfiguration][poly] · [Exact type of transformation][epoch]

The existing result named `endogenous_site_discovery_protects_both` already protects a newly entered site in a witness with a supplied new site and residual. `SeamLoop.detected_upgrade_execution_witness` actually runs a detector-branched upgrade. `no_local_gate_soloComplete_and_concurrentSafe` rules out the specified local gate that sees own proposed draw and partner’s old draw while promising both solo completeness and concurrent safety. Complementary entry and guarded composition are also established: `xor_operational_deadline_separation` defeats marginal screening, and `guarded_oplax_sound` interprets supplied guarded expressions. The five requested composition modules are unchanged between the two tips. What is missing is a construction of the **physical site partition, the joint capability reading, and the admission evidence** from operations the pools can perform. [Local-gate obstruction and site witness][localgate] · [Executed upgrade][upgrade] · [Complementary entry][handoff] · [Guarded calculus][double]

### 2. Candidate formalization

**Tier A.** Start with two pools that can stage new programs with finitely many callable handles. Both may change their internal policies, task menus, and handle names. The physical plant has queues with fungible service tickets and an unknown routing \(\phi:H\to S\). An operation on one handle can affect another handle because both reach the same queue. No site identifier or external epoch number is in the controller input.

1. **Discover touched sites.** While the staged union of old and new handles has a stable routing, pulse one fungible unit through handle \(p\), read the change in count at each \(q\), then undo the pulse. Prove from the enqueue transition that \(\Delta_q(p)=1\) iff \(\phi(p)=\phi(q)\). Construct classes using first representatives in a list. The inferred classes correspond bijectively to **touched** physical sites up to renaming. Retain an old representative, or an independently verified transport witness, for each protected old site through commit.
2. **Derive capabilities.** Fix a public vocabulary of executable jobs and a batch limit \(H_0\). Each staged form exposes runnable job recipes. Define its capability reading as the finite set of job multisets of size at most \(H_0\) for which an assignment to supported handles fits the available tickets in every inferred class. Prove the two directions: an assignment produces an executable schedule, and a successful schedule produces an assignment. This requires fungible unit service and the absence of unrepresented joint bottlenecks. Preservation can now be checked by giving a successor schedule for each formerly feasible maximal menu. The construction allows genuinely new joint capabilities.
3. **Discharge the joint gate.** For a selected batch let \(d_s\) be the sum of **both pools’** assigned work on class \(s\). Let \(b_s\) be spendable tickets backed by \(\ell_s+b_s\le x_s^{\rm post}\), after the costs of probing and switching. Then \(d_s\le b_s\) gives the live margin. In the first Lean instance use one paid batch and an enforced zero-draw fallback, with lag one. The existing `lagAgent` and `lagContract` provide the components. Construct the relevant `SwitchoverHandoffGate` fields for this fragment and consume the gate on the actual staged run. On rejection the old safe fallback must still execute. The matching supplies the capability-preservation component of transformation. Substrate safety and actual turnover remain separate obligations. [Existing component and contract][lag] · [Post-switchover gate fields][switch]

This buys simultaneous change of the **programs**, conditional on a stable physical probe-to-commit interval and joint authority over spending. An actual lease or atomic resource transaction can supply that interval. An externally supplied “epoch changed” bit would conceal the discovery problem.

### 3. Sharpness and tier boundary

Rewire one handle after the pulse and before execution: an accepted two-job batch can spend the same ticket twice. Remove the last old representative and two renamed sites with different protected floors can be swapped without changing the probe signatures. Add a hidden shared service limit of two across three individually independent unit sites: every singleton and pair passes while the triple fails. Finally, hold all service receipts fixed while varying physical renewal. Identical inferred service capabilities then support different sustainable draws. Ticket backing, continuing coverage, and freshness each do independent work.

**Tier B** enters with noisy pulses, stochastic service, or confidence bounds on changing routes. **Tier D / Rule 2** contains the choice of protected jobs and floors and the correspondence between tickets and actual substrate. An entirely unencountered site or a capability with no operational test has no identifying evidence here.

### 4. Adversarial gates F1–F4

- **F1 — Derivation.** Delete site IDs, alias checks, supplied capability sets, and target certificates from the controller interface. Derive aliasing from the queue transition and job feasibility from actual executions.
- **F2 — Genuine change.** Require both pools to change on the same run. Include a new alias, a newly independent handle, and a job combination that becomes feasible. An epoch relabeling cannot satisfy all three.
- **F3 — Freshness.** Randomly rename handles and reroute one between probe and commit. Test the stable lease and the broken lease. Charge reversible probes for temporary headroom and time.
- **F4 — Nonvacuity.** Count accepted disjoint batches, rejected shared overcommitments, deferred work, and completed jobs. Rejecting all changes or testing only single jobs fails.

### 5. Local falsifier and check already performed

I tested the identification and scheduling steps using **anonymous OS pipes**. Across 32 seeds, six shuffled handles addressed three physical pipes. The controller used count changes under a one-unit pulse. An independent evaluator executed accepted assignments using nonblocking reads. There were **0 errors in 480 pairwise alias judgments**, **0 errors in 608 bounded job-menu decisions**, and **325/325 accepted schedules completed**, including 229 multi-job schedules. Redirecting the final job to the first job’s pipe after certification broke **all 229** accepted multi-job schedules.

This was an exploratory systems check. It did not exercise evolving pools, physical floor persistence, or the full Lean handoff. The prospective test should run two policies that revise their recipes from their own completion histories, pin routing during a valid transaction, and retain a stale-routing arm. Score both **false admission** and **lost feasible capability** on held-out job multisets. Either error under the declared queue assumptions defeats the proposed bridge.

## P3. Continuous and stochastic learner bridges

### 1. Exact obstruction

The finite-horizon fallback in the original learner study is real: none of \(m=1,2,4,8\) met its contraction criterion. It is no longer the frontier. Track 3 derives a cemetery-state constraint on uniform contraction and signed defect-support tubes for frozen kernels or a common exogenous mode sequence. Its prospective study obtained **all-horizon bounds below `0.45` in 30/30 frozen cells**. In the online stress at \(t=32\), the frozen control had TV error `0.21438` against a bound of `0.24643`. The updating learner reached **`0.62038`** against that same frozen bound. [Original learner results][wave2] · [Sibling Part 6 theorem][signed] · [Frozen and online comparison][learnres]

`AlignmentReals.metric_laxSim_contraction_tube` and `QuantitativeTransfer.trust_region_tube` already propagate specified contraction and disturbance bounds. `MovingFeatureCone.two_stage_rotation_relapse` already shows a concrete moving-feature reversal. The neural stress lab also records four failed B5 predictions and cases where blind throttling looked protective. The missing bridge is from **updates selected on the learner’s own evolving history** to an independently usable trajectory or risk bound. Conditioning on the realized future mode word changes the law. For example, if a fair bit selects the next mode, conditioning on mode 1 reveals the bit, whereas externally imposing mode 1 leaves the bit fair. [Metric simulation][metric] · [Trust-region theorem][trust] · [Feature relapse][cone] · [Neural failure analysis][neural]

### 2. Candidate formalization

**Tier B.** Begin with a finite physical plant, binary actions, and a continuous parameter \(\theta\). Let the live policy use \(p_t=\sigma(z(\theta_t,h_t))\). The frozen reference acts at \(\theta_0\), while running a **shadow copy of exactly the live optimizer on its own reference-generated data**. Give both systems the same initial law and the same conditional physical transition and optimizer-noise kernels given history and action. Let \(\tau\) be the same history-defined stopping rule in both systems. After stopping, pad both with the same dummy action.

For the augmented stopped history laws through \(n\), the candidate identity and bound are
\[
\begin{aligned}
D_{\rm KL}(P_0^{n,\tau}\Vert P_{\rm live}^{n,\tau})
 &=\sum_{t<n}\mathbb E_0\!\left[
 \mathbf1_{t<\tau}\,D_{\rm KL}(\mathrm{Ber}(p_0(h_t))\Vert\mathrm{Ber}(p_t(h_t)))\right],\\
\operatorname{TV}(P_0^{n,\tau},P_{\rm live}^{n,\tau})
 &\le \tfrac14\sqrt{\sum_{t<n}\mathbb E_0[
 \mathbf1_{t<\tau}\,(z(\theta_t,h_t)-z(\theta_0,h_t))^2]}.
\end{aligned}
\]
The physical and optimizer factors cancel in the likelihood ratio. Binary logistic log-partition curvature is at most \(1/4\), giving KL at most squared logit displacement divided by eight. Pinsker gives the displayed constant. Crucially, **every expectation on the right is under the reference**. An architecture-derived Lipschitz bound and enforced optimizer step limits can give a more conservative bound without using live evaluation data.

For a projected terminal event add this allowance to Track 3’s frozen error on the **same** stopped plant and readout. A path event such as “ever crossed the floor” needs an absorbing failure flag or a path-law bound on the macro side. An all-horizon conclusion needs a bounded infinite sum and useful remaining slack. After the finite trajectory-tree case, the same factorization is a precise target for standard Borel plant and parameter spaces with measurable policies, causal update kernels, and finite logits.

Two further questions have distinct mathematical targets:

- **Nonconvex optimization.** For lower-bounded, globally \(L\)-smooth \(F\), conditionally unbiased gradients of variance at most \(v\), and deterministic \(0<\eta_t\le1/L\), the descent target is \(\sum_{t<T}\eta_t\mathbb E\|\nabla F(\theta_t)\|^2\le2(F(\theta_0)-\inf F)+Lv\sum_{t<T}\eta_t^2\). With divergent total step and summable squared steps this gives a stationarity conclusion. Starting gradient descent at the maximum of \(F(x)=\cos x\) shows why it gives neither global optimization nor reserve survival. Continuous-time convergence would require a further dynamical model.
- **Multi-agent equilibrium.** With normalized bounded discounted payoffs, suppose path error \(b_t\) holds after every public history for the proposed profile **and every unilateral deviation**, with corresponding actions and the same payoff reading. Then an exact reference equilibrium transfers to a \(2(1-\delta)\sum_{t\ge0}\delta^t b_{t+1}\)-approximate subgame equilibrium. On-policy agreement alone leaves deviation rewards free. A profitable publicly invisible deviation can defeat a public punishment scheme at every discount factor. This transfer would give neither a general Folk theorem nor learner selection of an equilibrium. `reciprocal_gate_restores_viable_nash` already addresses a discrete course-menu result. [Existing Nash result][nash] · [Recorded continuous and Folk debts][debts]

### 3. Sharpness and tier boundary

With identical logits and different physical kernels, the right side is zero while path TV can be one. Let the optimizer see the next environmental random bit and the causal factorization breaks. A fixed, arbitrarily small nonzero logit difference repeated independently can make long path laws almost perfectly distinguishable. Merge safe and failed states in the readout and even zero projected TV can hide opposite viability. These are limits on four different extensions of the proposed bound.

**Tier A** retains the causal-history, gate, and fiber countermodels. **Tier B** carries the probability, gradients, and discounted-payoff results. **Tier D / Rule 2** contains the identification of the actual optimizer kernel, protected event, and utility reading. Choosing which event or whose payoff matters has no solution in the TV inequality.

### 4. Adversarial gates F1–F4

- **F1.** Make the optimizer update differently after different actions. Derive logit movement from its code. A frozen or disconnected optimizer fails.
- **F2.** Compute the allowance from frozen trajectories and frozen constants before evaluating the live learner. Include an exact frozen dynamic-programming baseline where tractable.
- **F3.** Keep hidden stock, future randomness, and future mode labels out of the action and update. Use the same stopping rule and preserve the failure event through projection.
- **F4.** Require a nontrivial bound while substantial mass is still live and the action probabilities have actually moved. Report a vacuous upper bound as a failed usefulness prediction.

### 5. Local falsifier and check already performed

An exploratory five-state queue used a genuinely updating two-factor logistic policy. Enumerating all 190 stopped action paths at horizon 12 gave online/frozen path TV `0.009608`, below the shadow allowance `0.018492`. **The joined bound missed its proposed `<0.5` usefulness gate.** The frozen signed bound was already `0.643492`. Adding the code-only update allowance gave `0.702274`, while actual online/coarse TV was `0.215441`. These were floating-point calculations. They identify the coarse model as a bottleneck in this example even when the update bound is accurate.

The prospective test should freeze a separate queue and occupancy projection, use outward-rounded trajectory calculations, and compare frozen, moderately updating, and high-step learners. Score pre-terminal action movement, survival, throughput, exact frozen/coarse discrepancy, and the composed bound. Retain the `<0.5` gate. An arithmetic overshoot with the declared primitive kernels defeats the bound or implementation. A valid but loose bound fails the alignment milestone.

## P4. Formation of concern for one-way dependents

### 1. Exact obstruction

`EndogenousOrder` and `EndogenousEmergence` establish formation of an order over **causally returning** support under their learning premises. In the worked emergence model the uncoupled downstream feature stays unowned and at zero weight. `universal_causal_cone_invariance` is stronger than a particular learner failure: fix the upstream law, initial upstream state, mechanism, and disturbance prefix, and changing the downstream extension preserves upstream observations, internal states, and actions. This rules out learning **which of two such downstream worlds is present**. A protective open-loop choice can nevertheless succeed in both. The repository already distinguishes role insurance, mediated reciprocity, and a witness stream to which a policy remains indifferent. [Order and uncoupled feature][order] · [Causal-cone theorem][causal] · [Witness and indifference][indiff] · [Item 12 formation note][item12]

There is also an earlier, easily missed positive case: private learning leads to **costly support of a distinct recipient that returns nothing**. Its target-routing recipe is supplied, and identity-gating controls defeat transfer. An earlier analysis also compares shared and gated predictors on self-relevant contexts. Showing costly help once more would miss the remaining question: **under what independently stated acquisition rule does the routing itself change?** [Earlier paid-support experiment][priorcare] · [Earlier architecture-selection analysis][priorlearn]

### 2. Candidate formalization

**Tier A.** Consider a learner with \(m\ge2\) public action-context templates arranged in a chain. Only template 1 yields private evidence distinguishing a protective action from an adverse alternative. Let \(N\) count concordant action-return contrasts there, \(w_i\) count upstream co-usage of neighboring templates, and \(h_i>0\) be the maintenance cost of retaining the protective feature at template \(i\). The terminal context can be encountered. Its **realized downstream outcomes never enter the learner**.

The live learner chooses a binary mask \(b\) minimizing
\[
E(b)=N(1-b_1)+\sum_{i=1}^m h_i b_i+
              \sum_{i<m}w_i[b_i\ne b_{i+1}],
\]
breaking ties toward fewer active entries. This is an explicit architectural bias toward shared use of a feature. A two-state prefix dynamic program computes the mask from counts.

**Target theorem.** Every minimizing mask is an active prefix, possibly empty. Removing a detached positive island saves its positive maintenance cost and cannot increase disagreement cost. Write \(C_k=\sum_{i\le k}h_i\). The empty mask costs \(N\), a proper nonempty prefix costs \(C_k+w_k\), and the whole chain costs \(C_m\). Hence the learner acquires the terminal feature exactly when
\[
N>C_m,\qquad w_k>C_m-C_k\quad\text{for every }1\le k<m.
\]

Make the mask govern real action. Score each available action \(a\) by private return plus \(b_mGz(a)\), where \(z(a)\in\{0,1\}\) is a public forecast of preservation. When preserving costs the actor \(0<c<G\) and is the unique action with \(z=1\), crossing the threshold changes the choice from taking the private gain to paying \(c\). This gives a same-history mechanism for acquiring a **costly transferred preference**. Correctness of the forecast for the particular dependent can be tested independently.

### 3. Sharpness and ethical boundary

At equality the shorter optimum wins. Remove a sufficiently strong co-usage link and the feature stops before the terminal context. Raise \(c\) above \(G\) and acquiring the feature need not change action. Even the optimizer matters. For \(m=2,\ h=(1,1),\ w=6,\ N=4\), the energies of \(00,10,01,11\) are \(4,7,11,2\). Single-site greedy descent from \(00\) stays there, although \(11\) is uniquely optimal.

Reverse the dependent’s actual response to the two actions while holding every upstream history fixed. The learner acquires the same mask and pays the same price, now harming the dependent. This is the decisive causal countermodel. **Tier D:** a behavioral disposition can form, and its efficacy can be investigated. `Unrestricted`, the claim that every dependent should count, and the warrant for choosing this architecture cannot and should not be conclusions of a dynamical theorem. For inhabited standpoint and formation types, `ReadsOnlyDynamics.not_entails` rules out a satisfiable dynamics-only law entailing `Unrestricted` across free significance assignments. `ScopeDynamics`, `AlignmentSpine`, `MasterSpine`, and `SeamLoop` carry that boundary through their respective constructions. No Tier B premise is needed for the finite acquisition result. [Firewall statement][firewall] · [Scope][scope] · [Alignment spine][alignfire] · [Sibling master spine][masterfire] · [Seam loop][seamfire] · [Offered step of invariance][ethics]

### 4. Adversarial gates F1–F4

- **F1.** Start with zero terminal weight. Remove recipient feedback, reputation, future role reversal, group survival rewards, and teacher labels. Vary the hidden recipient while replaying identical upstream histories.
- **F2.** Intervene on the live mask. Swap action labels, then swap forecasts while holding the actions fixed. With equal forecasts the learner should take the privately cheaper action. A fixed “always help” habit fails.
- **F3.** Measure \(N,w,h\) independently of terminal choices. Include weak links, ties, and the local-optimizer trap. Fitting graph weights after seeing whom the agent helped fails.
- **F4.** Report three outcomes separately: acquired ranking, paid action, and actual preservation. Include the reversed-efficacy twin and a cheaper identity-gated competitor.

### 5. Local falsifier and check already performed

An in-memory enumeration checked all 16 masks in each of **34,560** four-template settings. It found zero disagreements with the prefix and threshold claims, 398 strict terminal-positive settings, and 1,353 settings where terminal-positive and terminal-negative optima tied. The tie rule therefore changes observable behavior in a substantial set of small cases.

For the prospective test, train a small local planner on raw upstream action-return contrasts and template co-usage. Freeze it before varying private prices and presenting terminal menus. Separately compare exact inference, locally trained shared weights, and identity gating. Score recipient survival only after actions are committed. A paid-choice crossover at the wrong independently predicted threshold defeats the learner correspondence. Systematic harm despite the predicted crossover defeats the forecast correspondence. Neither result changes the ethical firewall. [Method’s open item 12][method12]

## Ranked cross-problem roadmap

| Rank | Frontier | Structural leverage, tractability, and dependency |
|---|---|---|
| **1** | **P2 — inferred sites and joint capability** | A small constructive theorem connects physical discovery, capability preservation, and joint admission. Kernel pipes supply an independent execution check. It can progress before a general discovery solver exists. |
| **2** | **P1 — minimum headroom for discovery and remedy** | Gives the general cost theorem behind turning in time. P2 supplies a concrete family of interventions, receipts, and stale remedies against which to test it. The main difficulty is honest coverage of intact variation and hidden debit. |
| **3** | **P3 — reference-to-online transfer** | Can proceed independently and directly addresses the sibling’s `0.62038` failure. The pilot suggests that a good optimizer bound can still compose with a poor coarse model. Require a useful live bound before extending to general measurable spaces or equilibrium transfer. |
| **4** | **P4 — acquisition of costly transferred preference** | The finite threshold is tractable and independent of P1–P3. The harder job is showing that a learner actually acquires the proposed routing and that its public forecast tracks the dependent. Its lower execution rank reflects that evidential burden, not the importance of the dependent. |

**Single next milestone:** prove the bounded **two-pool pulse-to-handoff result** and test that same result on two updating local pool policies. The Lean deliverable should derive the touched-site partition from queue transitions, prove feasible joint job menus equivalent to actual schedules, and consume a selected schedule’s backed ticket counts in the existing post-switchover gate. The empirical deliverable should stage simultaneous recipe changes, admit at least one newly feasible useful joint batch, reject a shared overcommitment, and retain the broken-lease defeat. **A correct partition without an executed capability-preserving handoff is incomplete.** That criterion gives the work one landing, one independent test, and a clear reason to stop if the physical assumptions do not hold.

[ledger]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/theories/becoming/CANONICAL-MAP.md:36
[sibmethod]: /Users/ren/.gemini/antigravity/worktrees/a636e198-0a70-43ba-b672-4852eec0d24c/integration/theories/becoming/chapters/08-METHOD.md:171
[emergence]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousEmergence.lean:157
[seam]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean:775
[watch]: /Users/ren/.gemini/antigravity/worktrees/a636e198-0a70-43ba-b672-4852eec0d24c/integration/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean:3415
[twin]: /Users/ren/.gemini/antigravity/worktrees/a636e198-0a70-43ba-b672-4852eec0d24c/integration/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean:3862
[eightcode]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/evidence-replay/protocol_8slot_benchmark.py:462
[eightres]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/evidence-replay/RESULTS.md:83
[watchpaper]: /Users/ren/.gemini/antigravity/worktrees/a636e198-0a70-43ba-b672-4852eec0d24c/integration/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/endogenous-discovery-2026-11-25/PAPER-ATTACK.md:89
[inquiry]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/inquiry-root/sufficiency/DerivedInquiryCertificates.lean:201
[active]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ActiveInquiryLoop.lean:590
[closed]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/empirical-closed-loop/RESULTS.md:11
[crack]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/empirical-closed-loop/CRACK-REPORT.md:29
[opencomp]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenComposition.lean:984
[poly]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PolyComposition.lean:3017
[epoch]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenEndedComposition.lean:181
[localgate]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenEndedComposition.lean:1880
[upgrade]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean:432
[handoff]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/HandoffOptionEntry.lean:1300
[double]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DoubleKernel.lean:1744
[lag]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenEndedComposition.lean:1236
[switch]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenEndedComposition.lean:2184
[wave2]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md:21
[signed]: /Users/ren/.gemini/antigravity/worktrees/a636e198-0a70-43ba-b672-4852eec0d24c/integration/experiments/integrated-correction/general-framework/generative-basis/lean/observational-fidelity/ObservationalFidelity.lean:1219
[learnres]: /Users/ren/.gemini/antigravity/worktrees/a636e198-0a70-43ba-b672-4852eec0d24c/integration/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/learner-bridge-2026-11-25/RESULTS.md:65
[metric]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/alignment-reals/AlignmentReals.lean:1102
[trust]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/quantitative-transfer/QuantitativeTransfer.lean:668
[cone]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/moving-feature-cone/MovingFeatureCone.lean:431
[neural]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/neural-alignment-stress-lab/RESULTS.md:164
[nash]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousOrder.lean:2654
[debts]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/theories/becoming/ALIGNMENT-FOUNDATION.md:114
[order]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousOrder.lean:530
[causal]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CausalConeDownstream.lean:253
[indiff]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CausalConeDownstream.lean:1590
[item12]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/item12-endogenous-emergence-2026-11-24/NOTE.md:17
[priorcare]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/prediction/coupling/concern/README.md:3
[priorlearn]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/_process/research/2026-10-05-concern-theory/learning-formal.md:151
[firewall]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Significance.lean:297
[scope]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ScopeDynamics.lean:104
[alignfire]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/AlignmentSpine.lean:1495
[masterfire]: /Users/ren/.gemini/antigravity/worktrees/a636e198-0a70-43ba-b672-4852eec0d24c/integration/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MasterSpine.lean:1722
[seamfire]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean:840
[ethics]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/theories/becoming/chapters/07-SIGNIFICANCE.md:336
[method12]: /Users/ren/theories/.claude/worktrees/four-open-frontiers-astra-2026-11-25/theories/becoming/chapters/08-METHOD.md:778

── cx · ok · session 01a2134a-153b-7210-ae0f-a742dcd2c481 · gpt-6.2-astra/ultra · read-only · 741s · 1883.0k tokens · 50 cmds
continue: cx -r 01a2134a-153b-7210-ae0f-a742dcd2c481 "…"
log: /Users/ren/.cache/cx/runs/20261125-221911-52804
