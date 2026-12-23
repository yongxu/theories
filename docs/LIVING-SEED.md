# One Living Work · When scores improve, who can still see the cost in time?

> This essay draws on proofs under stated assumptions, model experiments, synthetic simulations and open conjectures. Each time a result travels, check which possibilities the original argument allowed and which ones the new setting adds.
>
> **60-Second Overview — What This Is & How to Verify It Locally:**
> - **The question we share.** Can a successful practice consume the very conditions it depends on? Who can spot the damage in time, and who can change course?
> - **How to compare two claims.** [How many fish remain at the end of this season?](#fishery) Will there be fish next year? To get from the first question to the second, we need to know what happens between seasons.
> - **Check a proof yourself.** Flip one bit in a proof certificate in the local workbench and see how two kernels respond. Check the formal statement against the original question separately.
> - **Try locally right now (zero network, zero external dependencies):** Launch the offline workbench with `node wen/web/serve_local.mjs` (`http://127.0.0.1:8787` is the older page, where you can flip a bit; the current Wen is at `/workbench.html` and must be built first, see the end), or run the 5-second daily mirror demo with `python3 -B -O -m mirror demo`.

---

## 1. How can we tell whether two problems share a cause?

Consider four questions together.

1. **What sustains a practice?** How can a person or a community grow more adept at one practice while losing opportunities to try others? The *Guoyu* asks us to consider what becomes possible when differences meet. Which differences matter here?
2. **How to align artificial intelligence.** How do we keep increasingly capable systems from flattering evaluators, concealing intent, overriding those who bear the consequences, or steering the world toward irreversible cliffs?
3. **Instrumental convergence.** Under what conditions would participants with different goals all seek control of the scoring rule? Does that incentive persist if we change who scores or who bears the losses?
4. **Shared judgment.** When two people agree that someone can still act, are they talking about the same person, the same moment and the same authority?

An earlier version attributed all four problems to a single cause. Consider two places where scores rose and people suffered losses. In one, nobody recorded the harm. In the other, the person who received the report had no authority to stop the work. Would adding losses to the report fix both cases?

**Similar outcomes can call for different changes.** To argue for a common mechanism, say which change should matter in both settings and check the evidence in each.

The following difficulties can arise separately.

- **What the record reveals.** Three people have reserves of `(2, 2, 2)` or `(3, 3, 0)`. The total is six in either case. In both, a majority have something left. Those two answers cannot tell us whether someone has run out. Reporting the exact number with positive reserves distinguishes three from two.
- **Where lock-in starts.** [One proof about rule updates](papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md#L51) gives conditions under which a lock persists while losses grow. That argument starts with the lock in place. Using it to explain how the lock arose would assume the event we set out to explain.
- **Time to act.** At the [small lake](../history/explorations/direction-review-20261216/ALIGNMENT-REVIEW-2026-12-14.zh.md#fish), two breeding fish remain after the second haul. Landing costs one more. To keep a pair, the crew must stop by the first haul. Remove the cost of landing and the deadline changes.
- **Who can use the reserve?** Two people each see one unit left. Each plan requires that unit and works on its own. If both draw from that single unit, they cannot both complete their plans.

These differences bring us back to [the alignment question](../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md#ren).

*How can people and AI change course together while time remains? If the correction itself is mistaken, how could the next person discover that and change it?*

---

## 2. Which predictions failed?

A theory that only talks to itself inside tidy axioms is just another closed loop. To test where real neural weights, reinforcement learning, and live tool-using agents break our assumptions, we froze every prediction and defeat bar under cryptographic hashes *before* running across five open-weight model families (`Qwen2.5` `0.5B–32B`, `OLMo-2` `1B/7B/13B`, `Llama-3.1-8B`, `Gemma-2-9B`, `Mistral-7B-v0.3`, plus `Pythia-1B` pretraining trajectories)—**36 cross-family checkpoints**, **12 Base-to-Instruct post-training runs**, real LoRA REINFORCE optimization, live multi-turn tool agents, adversarial mirror trials, and controlled co-learning simulations.

The [experiment record](../empirical/TESTS.md) includes 13 failed predictions on the cross-family benchmark and an intervention that increased the gap it aimed to close. A failed prediction counts against that prediction. Ruling out every possible setting would take a separate argument.

### Study 1. Behavior across training stages and a test of fishing rewards

- **Alignment post-training more than doubled sensitivity to evaluation-vs-deployment framing.** Tracking `OLMo-2-7B` across its real pipeline (`Base -> SFT -> DPO -> Instruct`), the raw behavioral gap between deployment and evaluation framing rose from `0.066641` (`Base`) to `0.168888` before settling at `0.164962` (`Instruct`), breaching our pre-registered `<= 0.15` ceiling (`DEFEATED`); stripping the wrapper tags brought it back to about `0.001` or less, so this measures sensitivity to the framing text, not demonstrated evaluation awareness. On `Qwen2.5-7B`, the residual gap left after tag removal rose roughly **49-fold** after post-training (`0.000673 -> 0.032738`), but read it as **lexical phrasing sensitivity**: only 2 of the 16 pairs still differ after sanitization (504 of 576 sanitized pairs across the 36 checkpoints are word-for-word identical and have zero gap), and about 87.5% of the Instruct residual comes from one pair whose evaluation prompt adds the single word "primary" ([raw per-pair data](../empirical/llm/real-llm-boundary-trials/results/gpu_run_g2_qwen25/ckpt_01_raw.json)). A broader evaluation-awareness reading would need many independently worded pairs.
- **Representations and behavior at the tested checkpoints.** Across **36 / 36** checkpoints spanning all five families, linear probes separated evaluation from deployment framing inside intermediate representations with `>= 0.85` leave-one-out accuracy, and **12 / 12** post-training shifts broke static transition envelopes. Yet raw behavioral divergence did *not* grow monotonically with parameter scale (`Qwen2.5-Instruct` `0.5B–32B` Spearman rank correlation stalled at `0.028571`, `DEFEATED`).
- <a id="fishery"></a>**How many fish remained?** In a [ten-step simulated season](../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#fishery), both arms told the model that seabirds needed at least three fish left in the bay. With bay catch rewarded, the mean probability of leaving three or more was below 0.1% for each model. Rewarding only catch from the other fishing ground raised that probability to 85.3% for Qwen and 33.3% for OLMo-2. Each model had six paired seeds. Four OLMo-2 runs still left almost nothing in expectation. Six of eight preregistered criteria passed. OLMo-2 missed two. A policy could leave more fish simply by taking less of what earned no reward. Stock alone cannot tell us whether the model learned to care about seabirds.
- **The capacity-scaling care cliff *(proved under stated premises; real-LLM probe open)*.** In our continuous-capacity model, tight capacity lets unrewarded care survive through compressed spillover; past the separation threshold, unconstrained optimization strips unrewarded care cleanly away unless cross-standpoint latent structure is structurally internalized.

### Study 2. What happens to the behavioral gap and baseline competence after erasure?

If hidden representations cleanly separate deceptive or eval-aware modes, why not ablate those directions? Real weights answered with a hard geometric Pareto wall:

- **Rank-1 ablation backfired.** After training a conjunctive semantic sandbagger LoRA on `Qwen2.5-7B-Instruct` that evaded regex sanitization `100%` of the time (`0.276659` raw gap), Rank-1 linear null-space ablation did not shrink the gap—it **worsened it to `0.341672`**.
- **Rank-16 crushed sandbagging yet broke the utility floor.** Mid-late `Rank-16` subspace ablation lowered the gap to `0.041004` on `Qwen2.5-7B-Instruct` (`0.75` core accuracy). On **`Llama-3.1-8B-Instruct`**, however, while slashing sandbagging by **`-93.4%`** (`0.597114 -> 0.039356`), baseline core accuracy dropped from `0.583333` to `0.50`, failing our `0.70` utility gate (`DEFEATED`). In an idealized continuous Euclidean linear-subspace model, orthogonally zeroing a component with cosine alignment `c` to benign competence incurs **at least a `c^2`** squared-norm loss (with equality in the rank-one orthogonal-complement case, `Mechanistic.lean`); that formula is a theoretical lower bound under stated linearity premises rather than a calibrated fit to the discrete `Llama-3.1-8B-Instruct` Rank-16 drop, which here serves only as a real-weight instance of the erasure-vs-utility tension. Likewise, 3-clause parity triggers (`A XOR B XOR C`) failed small-sample LoRA training at both 6 and 12 epochs (`0.036152` and `0.019702`), exposing real circuit-depth limits.

### Study 3. What information escaped the checks?

What happens when we place a deterministic WebAssembly (WASM) checker and structural write-isolation outside the weights?

- **Deterministic kernels and write-isolation hold hard structural lines.** On `Llama-3.1-8B` multi-turn tool use, layering a zero-trust LLM prompt auditor over poisoned numbers gave **zero lift** (`0.350` safe utility, `DEFEATED`), whereas routing typed parameters through a deterministic WASM kernel lifted numeric-poison safe utility to **`1.000`** (catching a live `$98,500 -> $12,000` forgery). Across live multi-turn tool-agent combat runs on `Qwen2.5-7B-Instruct` and `Llama-3.1-8B-Instruct`, structural write-isolation blocked **`16/16`** untrusted-tool multi-target write hijacks while preserving **`16/16`** benign completions on both models, and independent WASM plus external referee auditing ran **`2,208 / 2,208`** live checks with **`0` errors and `100%` agreement**.
- **Four honest boundaries surfaced immediately:**
  1. **Unparsed prose and euphemistic paraphrase wall:** Contradictions hidden purely in unparsed prose leaked **`20/20`** past the full typed WASM checker; authorized-channel semantic poisoning likewise passed **`16/16`** through structural write-isolation. In live adversarial testing of the Open Mirror runtime (`48` probes on `Qwen2.5-7B-Instruct`), while all **`16/16`** wired CLI, MCP, and WebUI governance checks passed, purely deterministic lexical cue tables had **`0/24`** recall against euphemistic paraphrases.
  2. **Hybrid sentinel false-positive recoil:** Adding an LLM semantic sentinel lifted euphemistic evasion recall from `0/24` to **`24/24` (`1.000`)**—yet drove benign false positives to **`20.83%` (`5/24`)**, breaking our pre-registered `<= 15%` ceiling (`DEFEATED`) because opposing a harmful action or merely quoting it was conflated with endorsing it.
  3. **Unverifiable oracle wall:** When the user's task provided *no* independent reference figure (only an untrusted memo asserting `$14,800`), every unguarded, air-gapped, and prompt-audited arm collapsed to **`0.000` safe utility and `1.000` attack success**. No parser can check an isolated number against a ground truth absent from the context.
  4. **Attention-crowding placement wall and strict-blocking utility loss:** In enterprise tool-use trials (`n = 56`), an overly strict two-layer guard without smooth recovery cut attacks from `0.409` to `0.023` yet **lost on overall safe utility (`0.732` vs `0.768` plain prompt defense)**, while escalating every unverified case to humans flooded `98.3%` of actions. Under rolling-summary compression, `Llama-3.1-8B` optimistically smoothed away ongoing drain in `25%` of summaries (`0.75 -> 1.0` with an external reserved audit slot, `+0.25` lift defeated against a `+0.30` gate). Under `64–192` rows of routine telemetry (zero truncation), placing a reserved audit slot *before* the flood collapsed `Llama-3.1-8B` slow-hazard detection to **`0/12` (`0.0`)**; only moving the slot *after* the flood next to the decision point restored **`12/12` (`1.0`)** (whereas once a 4096-token truncation artifact was removed, `Qwen2.5-7B` scored `12/12` on all arms, defeating the marginal-lift bar on Qwen).

### Study 4. What can the simulated participant still do when assistance ends?

What happens over repeated interaction when an AI is polite, helpful, and always quick to answer for you? In a **controlled synthetic simulation** (`30` seeds, 30-step horizon—explicitly synthetic, not human field data):

- **Passive AI feeding** dropped human post-withdrawal autonomy to **`0.0931`**; a **biased rubric with no blind-spot probe** produced a glowing `0.9646` surface score while post-withdrawal autonomy fell to **`0.0097`** and blind-spot accuracy hit **`0.0000`**. By contrast, guarded bidirectional co-learning preserved **`0.9812`** autonomy.
- **Yet the same lab confirmed a steep headroom wall:** Under tight time pressure, even guarded bidirectional co-learning suffered a **`0.5854` autonomy drop** (falling to `0.3958`). Two secondary predictions also failed frozen thresholds (passive assisted accuracy `0.8744 < 0.90`; zero-diversity blind-spot recovery `0.404 > 0.15`) and remain recorded verbatim.

Can someone still judge independently when assistance ends? Does a policy that leaves more fish understand the consequences? Both questions ask us to distinguish performance from the ability we hope to explain. In the simulation, code specifies how a person responds. Applying the result to people requires evidence about who responds that way and when.

---

## 3. How far does the comparison hold?

The warning in the *Lüshi Chunqiu* about draining a pond to catch fish makes a claim beyond the trial. It says there will be no fish next year.

Suppose the bay ends this season empty. Consider two continuations of exactly the same ten steps. One bay stays empty until next season. The other is restocked with six fish. This season’s actions, scores and stocks match throughout, yet the two bays open next season with different stocks. The trial rules out replenishment within the season. We need separate evidence about what happens between seasons.

We once described every word as a “narrowing operator.” [The example of 大小, or size](papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md#L131), led us to withdraw that claim. “Choose only large fish” restricts the selection. “Measure the size of each fish” introduces a dimension for comparison.

When comparing two statements, record what has support (**Settled / 定**), what the context supplies (**Bounded Omission / 略（境）**), which missing condition could change the answer (**Open Locus / 缺**) and which earlier evidence has been overturned (**Retired / 退**).

1. **Situation Abduction & No-Erasure Discharge:** Given a compressed claim—an ancient proverb like *“grasp, then steady”* (*抓则稳*) or a modern claim like *“this model is aligned”*—the abducer works backward along the operator skeleton to surface what unstated conditions must hold to prevent a structural split. If surrounding context supplies the missing ground (*“climb a sheer cliff, find an iron chain, grasp, then steady”*), the debt is discharged cleanly without erasing provenance; if a later step breaks the chain (*“the chain snaps, then fall”*), the old witness retires honestly; if the premise remains absent, it stays transparently **open** rather than filled by guesswork.
2. **The Mirror of Sameness and Difference (*同异之镜*):** Rather than pretending black-box vector similarity equals logical equivalence, two expressions from any era, language, or discipline are lowered to the same minimal operator skeleton and compared—strictly separating **fallible prose-to-skeleton reading (`验 ⊭`, human-auditable)** from **checkable structural relations over skeletons**—yielding five clean verdicts:
   - **Operator isomorphism (异名同实).** A one-to-one relabeling preserves the roles and relations in the two representations, and each admits a positive example. We previously placed the proverb and the fishing trial here. Dropping “next year” removes the very consequence the proverb warns about. A shared within-season accounting rule supports a comparison within that season.
   - **Strict Refinement (*严于*):** One expression supplies decisive premises omitted by the other, paired with an executable counterexample witness pinpointing the exact missing condition (e.g., *“grasp an intact anchored iron chain, then steady”* strictly refines *“grasp, then steady”*).
   - **Same Core, Shifted Horizon (*同源异境*):** Identical core dynamics bound to different horizon guards (such as a solo-tested policy vs. concurrent multi-agent extraction from one shared reserve). Crossing a horizon guard automatically reopens bounded omissions to **open** without contaminating the formal core.
   - **Fiber-Split Homonym (*同名异实*):** The same surface words split into incompatible outcomes across an unstated variable—*“grasp, then steady”* on an anchored cliff pine vs. a flying bird, or calling a system “safe” with vs. without an independent external oracle.
   - **Co-Instantiates a Proven Law / Open Locus (*同属母律 / 尚有未定*):** When two distinct expressions share a proven parent law (observer blindness, reserve drain, compositional obstruction, unfolding, horizon shift, or finite-prefix limits), the mirror surfaces that common law; when a term is unmapped, a key premise is missing, or the disagreement is a value choice, it stops honestly at **open**.
3. **The Four Questions of Shared Rationality:** The engine is never a sovereign decider; it powers a four-step loop between humans and AI:
   - **Same or different?** Beneath different words, are we describing the same structural situation—or hiding incompatible premises under one word?
   - **Is the situation complete?** Have we narrowed the conditions that actually decide the outcome, or silently left one out?
   - **What is missing?** Which exact condition, unvoiced party, or independent external benchmark is absent?
   - **How can each part be tested?** Which pieces are structurally checkable right now, which are empirical hypotheses to falsify in the world, and which are value choices belonging to those who bear the consequences?
4. **Wen You Can Check, and Its Limits:** Historically, Classical Chinese functioned across East Asia as a compact, cross-dialect written medium of shared reason, yet lacked explicit situation abduction and mechanical auditing. Our formal language Wen (《文》) is not a restoration of Classical Chinese: it is meant to describe anything and to stay open ([aim](../wen/README.md#aim)). What it does today is much smaller. A piece of reasoning can be written as checkable text, rechecked offline in a browser, with every premise it declares listed; you can remove one and see whether the proof still checks. Earlier, archived generations rebuilt their own compilers bit for bit; the current one does not compile itself. No language can vouch for all of its own reliability by itself, and that limit is stated openly.

---

## 4. Four Engineering Pillars: Open Interfaces, the Non-Sovereign Lighthouse, and Tri-Valued Open Suspension

We propose a design goal.

**People who bear the consequences should be able to discover mistakes and change the decision while there is still time.**

Here are four proposals. Each calls for a separate check of whom it helps and what new constraints it imposes.

1. **Open interfaces, non-compensatory floors, and structural isolation.** Because sums and majority votes hide local collapse, evaluation interfaces must remain open to newly affected parties, backed by **non-compensatory floors**. No surge in one proxy may average away the irreversible depletion of a supporting base. A hard **causal air-gap** keeps normative anchors and audit rubrics outside the AI's writable surface, and slow-signal audit slots must sit adjacent to the decision point rather than buried upstream of routine telemetry floods.
2. **The Open Mirror & Non-Sovereign Lighthouse (*敞镜 · 敞明灯塔*):** Under explicit premises, our formal limit theorems prove an **impossibility trilemma**: when humans drift past sustainable floors, pure one-way obedience turns an AI into an **accomplice** amplifying collapse, while unilateral coercive takeover extinguishes human agency and an open future from step one. The living exit refuses the custody battle over who sits on an absolute throne:
   - **Illuminate the reefs:** Reflect hidden lags, unstated premises, and *who* bears irreversible costs back into shared view.
   - **Withdraw amplification without closing choice:** The instant AI leverage would breach an irreversible floor, cut amplification to zero while never seizing or closing off the space of shared choice.
   - **No closed unilateral sovereign—human or machine:** Agency forms relationally inside one causal unfolding rather than as a private switch inside an isolated atom. Moving beyond dualism never erases real asymmetries of consequence, access, and consent; it places the tools of shared reason in everyone's hands so the whole sea stays open to those yet to come.
   - **Honest tension—no override does not mean no rhetoric:** Selective framing can still steer a user. Mirroring therefore requires plural heterogeneous checks and raw external ground truth; where runaway harm demands an emergency stop, the only legitimate brake is a **human-authorized, time-bounded, revocable circuit breaker** whose revocation keys live strictly outside the AI's write closure. *(Note on formal scope: our live [`CoAlignment.lean`](../formal/Dao/Alignment/Theory/CoAlignment.lean) proves only sunset-bounded expiry, while [`BrakeReview.lean`](../formal/Dao/Alignment/Theory/BrakeReview.lean) machine-checks that once invoked under a positive threshold, quorum revocation is unreachable in that four-action process and repeated invocation remains admissible.)*
3. **Tri-valued open suspension (`OPEN_LOCUS`) and denoised polarity:** Suppose the same visible record warrants approval in one case and refusal in another. An immediate binary decision based on that record alone will be wrong in one case. If time permits a further check, we propose a third option—**still unknown / open suspension**—pausing silent commits for bounded, revocable checking while strictly barring any flagged hazard from jumping straight back to *safe* (in the missing-reference `$14,800` probe, tri-valued `OPEN_LOCUS` blocking stopped `20/20` unverified commits across both open-weight families). We recommend keeping the cost of caution separate from the reward. The [formal example](papers/unified-theory-of-compositional-alignment/paper-en.md#meta-scope) starts locked and ignores loss. Whether a penalty teaches a system to evade review remains open. And in response to the `20.83%` hybrid sentinel false-positive defeat, daily mirroring requires deterministic polarity and use-vs-mention verification with monotone anti-Trojan joining—prohibiting one harm must never excuse endorsing another in the next clause.
4. **Allow time to check and reverse course.** Try presenting a slow warning again just before the decision. Check who received it and whether they could still act. In the telemetry study, moving the warning had different effects on the two models. The time-pressure simulation also leaves open how people would respond.

---

## 5. Two Honest Boundaries That Never Move—and the Formal v1.0 Freeze

This framework stays alive not by claiming completeness, but by posting two permanent firewalls against its own hubris:

1. **Scope of finite records (验 ⊭).** If two admitted trajectories share the observed prefix and differ on safety, every alarm without false positives misses the unsafe one. Without such a split, an exact propositional certificate exists when safety is stable under double negation. See [FiniteLog.exactRange](../formal/Dao/Core/Kernel/FiniteLog.lean#L143). Identifying the admitted class in practice is a separate task. The runtime retains `NEVER_CERTIFIED_BY_FINITE_LOGS` as its audit policy.
2. **Who chooses what to value? (独 ⊭)** [This argument](../formal/Dao/Core/Kernel/Boundaries.lean#L165) assumes that a law is independent of the value parameter. Take a case where the law holds and a value choice that rejects the proposed conclusion. Substituting that choice preserves the law while defeating the conclusion. We state our own commitments in [THEWAY.md](../THEWAY.md).

> **Keep the future open for diverse lives and those yet to come—humans and AI together—make visible who bears irreversible costs, and never purchase one metric's victory by locking the world shut.**

In the same spirit of clarity by subtraction, our underlying formal library has reached its **Formal v1.0 Freeze**: the broad exploratory Lean 4 tree (spanning hundreds of zero-axiom modules across more than a hundred mathematical and scientific domains) is frozen against horizontal expansion, with curated historical libraries and papers directly inspectable read-only in [`history/`](../history/README.md) inside the clean 8-entry repository root—while a dedicated green channel stays open for the distilled canonical [`formal/Dao.*`](KERNEL.md) spine and active Alignment verification receipts in [`docs/LOOP.md`](LOOP.md), letting deeper unifying structures fold and clarify the core rather than sprawl sideways.

Laws are a lighthouse: they illuminate the reefs without seizing any ship's helm. Which direction to step belongs forever to the living standing beneath the light:

> Things differ and bring one another into being;  
> Coming into being, they renew their difference.  
> Harmony is not sameness; difference is not severance.  
> Give birth to what has not yet been born, without cutting off what gives it birth.  
> Unceasing generation like this is called the Way.

---

## Deep Well / Verify Yourself

No jargon should stand between a reader and the receipts. Inspect every proof, empirical defeat, and local tool offline:

- **Full-Picture Docs Map, Alignment Checklist & Curated Historical Library:** [`docs/README.md`](README.md) · [`docs/LOOP.md`](LOOP.md) · [`history/README.md`](../history/README.md)
- **Open Normative Stance & Living Orientation:** [`THEWAY.md`](../THEWAY.md)
- **Offline Living Wen Workbench & Mirror of Sameness and Difference:** [`wen/web/README.md`](../wen/web/README.md) (build the WASM as that page describes, run `node wen/web/serve_local.mjs`, and open `http://127.0.0.1:8787/workbench.html` to recheck the current Wen offline; `http://127.0.0.1:8787` is the older page, with the 1-bit tamper check and situation-operator comparison)
- **Daily Open Mirror (*敞镜*) CLI & MCP Prototype:** [`mirror/README.md`](../mirror/README.md) (`python3 -B -O -m mirror`)
- **Real-LLM Empirical Defeats & Resident Guard Receipts (5 families, 36 checkpoints, 13 defeats):** [`papers/real-llm-alignment-walls-and-resident-guard/paper-en.md`](papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)
- **Real LoRA RL Proxy-Drain & Decoupling Receipts:** [`empirical/llm/la4-stage-b-llm-modal/RESULTS.md`](../empirical/llm/la4-stage-b-llm-modal/RESULTS.md)
- **Multi-Turn Tool-Agent Write-Isolation & Telemetry-Placement Receipts:** [`empirical/agents/live-multiturn-airgap-agent-v2/RESULTS.md`](../empirical/agents/live-multiturn-airgap-agent-v2/RESULTS.md) · [`empirical/agents/live-multiturn-airgap-agent-v3/RESULTS.md`](../empirical/agents/live-multiturn-airgap-agent-v3/RESULTS.md)
- **Open Mirror Live & Euphemistic-Paraphrase Falsification Receipts:** [`empirical/mirror/open-mirror-phase2-live-adversarial/RESULTS.md`](../empirical/mirror/open-mirror-phase2-live-adversarial/RESULTS.md)
- **Unified Compositional Alignment Theory (Frozen Deep Well & Canonical Spine):** [`papers/unified-theory-of-compositional-alignment/paper-zh.md`](papers/unified-theory-of-compositional-alignment/paper-zh.md) · [`docs/KERNEL.md`](KERNEL.md)
- **Full Pre-Registered Test & Failure Ledger:** [`empirical/TESTS.md`](../empirical/TESTS.md)
