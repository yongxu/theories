# What the account is for, and how far

[Home](../../README.md) · [中文](USES.zh.md) · **Read** · [One page](ONE-PAGE.md) · [The theory](THE-THEORY-OF-BECOMING.md) · [Chapters](chapters/README.md) · [Uses](USES.md) · **Check** · [Tests](../../TESTS.md) · [Results](../../RESULTS.md) · [Proofs](../../MAP.md#check-the-proofs-yourself) · [Open questions](../../OPEN-QUESTIONS.md) · [Reviewers](review/README.md) · **See** · [Atlas](results/atlas/ATLAS.md) · [Graph](results/THEORY-GRAPH.md) · [Connections](results/atlas/CROSSWALK.md) · [How it grew](../LINEAGE.md) · [Glossary](../../GLOSSARY.md) · [Where everything is](../../MAP.md)

*Reading time: 19–25 minutes for this whole page; 3–4 minutes for **Why this matters** alone; 90–116 minutes for [the worked examples](USES-EXAMPLES.md), read one case at a time.*

<a id="why-this-matters"></a>
## Why this matters (5-minute guide)

Before opening any proof, ask three questions of any system that selects—a reward model, an AI judge, a market, a public contract, or a committee:

1. **What keeps this going?** (Which reserves, staff, clinics, ecosystems, or skills sustain it?)
2. **Which changes can reach the decision?** (What makes a difference to the metric, vote, or rubric, and what lies outside its view?)
3. **When can they still change what happens?** (Before the reserve passes its point of no return, or after the rule has locked?)

This account maps how anything forms, persists, changes, and ends within one relational unfolding so humans and AI can see the way together. Its four practical uses need no Lean:

- **A checkable map with no guardian, failures upfront.** Its core is Lean-checked (`0` axioms in the core closure; isolated Mathlib periphery), so no authority guards what follows from which premises. Applying any theorem stays a fallible recognition ([Rule 2](../../AGENTS.md#what-to-work-on)), and failed tests stay upfront.
- **From static objects and single metrics to living couplings.** Rather than trusting one fixed score, the map tracks couplings, fiber splits (opposite fates behind one green dashboard), pace-margin clocks (warning while headroom still covers switchover cost), XOR complementarity (two feeds useless alone that expose drops together), and anti-green-light humility (passing finite logs never certify eternal safety).
- **Auditing AI judges and pipelines before they drift or lock.** A concrete worksheet maps what a judge reads, what it misses, where optimization can drain what lies beyond it, and where self-referential updates lock.
- **Diagnosing locked institutional patterns without pretending theorems dictate values.** Five checked structural traps—closed capture vs. visible commons excess, performative compliance, downstream invisibility, greedy marginal screening, and static quotas—come with model exits, without ranking policies or judging named firms, states, or people.

**Where to go next (two paths):**

- **Audit an AI judge or pipeline** → [the judge worksheet](USES-EXAMPLES.md#the-judge-in-a-training-loop) + [Alignment Foundation](ALIGNMENT-FOUNDATION.md)
- **Examine a locked institution** → [Locks in shared life](#locks-in-shared-life) below + [the constructed public-agency case](USES-EXAMPLES.md#public-agency-platform-renewal)

**You can stop here** and jump to either path. Across the map, causal diagnosis and ethical commitment stay separate. Ask three questions: *What keeps it going? Does a loss reach the decision in time to turn it? Does the decider count that loss even if it never comes back?* Dynamics answer the first two on models. Given a standpoint (`p : Pos`), a formation (`f : F`), and a satisfiable dynamics-only law, no such law entails `Unrestricted` for every significance assignment (`ReadsOnlyDynamics.not_entails`, [07 §1](chapters/07-SIGNIFICANCE.md#r-what-the-dynamics-leave-open)). Counting one-way losses is offered for life, 生生, AI within it—never forced by dynamics.

## Field by field

Lines open with how far each part has been seen ([08's labels](chapters/08-METHOD.md#standings-and-bases)): **Proved** (Lean-checked on stated premises), **Tested** (T*n* in frozen runs or stress labs), **Reading** (reading, assessment, or AI review), **Conditional** (named hypotheses: continuation condition, self-concern, `Comparison` (C), or J1/J2), **Argued** (philosophical thesis, T8, or one relational unfolding, [08](chapters/08-METHOD.md#one-relational-unfolding)), **Open** (not shown or unrun).

Fields: [Alignment](#alignment) · [People and AI](#people-and-ai) · [Locks in shared life](#locks-in-shared-life) · [Human development, and 生生](#human-development) · [Wisdom](#wisdom) · [Sciences](#sciences); then [other fields](#other-fields), [exits](#exits-and-design-laws), and [prior literature](#what-each-field-already-has).

<a id="the-full-table"></a>
<a id="alignment"></a>
### Alignment of AI systems

**Do today.** Map what a reward, judge, or evaluation cannot read and where its rule can lock: [the language-model judge audit](USES-EXAMPLES.md#auditing-a-language-model-judge) and [its worksheet](USES-EXAMPLES.md#the-judge-audit-as-a-sheet).

- **Proved.** Histories alike through a selector's couplings are selected alike ([03](chapters/03-KNOWING.md#r-selection-through-couplings)). Under *room*, optima of a rising order drain uncoupled dependences as far as any eligible outcome does ([05 §7](chapters/05-COLLECTIVES.md#r-what-an-optimum-does-beyond-what-couples-in)). A monotone rule on a favoured share under non-lowering selection and upward-closed favour locks permanently; if unread loss grows by ≥ 1 per step (`Accrues`), it passes every bound while locked (any type, no noise; [02 §9](chapters/02-MAP.md#r-closed-capture)).
- **Tested.** T3 on trained systems is conjectured, partly supported (no frozen run trained an LLM; [05](chapters/05-COLLECTIVES.md#t3)). In [LA2](USES-EXAMPLES.md#auditing-a-language-model-judge) (T7, conjectured), `H1-LA2` failed when `1/9` loss note (five calls) flipped the in-context judge (`60/60` lists to `50/50` prose), `late`/`L3`/`L4` passed by tie, and training stayed untested. On adjacent neural controllers, see the `B2`/`B3`/`B4` collapse limits under [Locks in shared life](#locks-in-shared-life) and the [neural stress lab](../../experiments/neural-alignment-stress-lab/RESULTS.md).
- **Reading.** The judge audit, [07 §6](chapters/07-SIGNIFICANCE.md#r-coupling-closures-of-training-pipelines) (six published pipelines), and [guarded-alignment-runtime](../../experiments/guarded-alignment-runtime/README.md) (`39` unit tests, `16` examples, `9` stylised AI-authored specs, plus `trajectory_audit.py` enforcing `NEVER_CERTIFIED_BY_FINITE_LOGS`).

These give diagnostic questions and countermodels, not a solved training method ([alignment foundation](ALIGNMENT-FOUNDATION.md), [the dossier](review/ALIGNMENT.md#the-dossier-in-ten-minutes)).

<a id="people-and-ai"></a>
### People and AI together

**Do today.** Ask of a shared rule whether it reads its own share, who reads a loss and when, and who receives what shaping brings back net of cost: [the checklist](USES-EXAMPLES.md#aj-as-a-checklist-what-the-goal-is-not-and-three-questions).

- **Proved.** We want an alignment in which what sustains humans and AI keeps making a difference, early enough, to how they select together, and in which shaping how they select does not become what they select for ([the goal](../../GOALS.md#generative-alignment)). Beneath the three questions: rule capture ([02 §9](chapters/02-MAP.md#r-capture-through-the-rule)), thinned readers ([02 §9](chapters/02-MAP.md#r-readers-drawn-from-the-selected)), and group-level shaping selection in counts ([02 §9](chapters/02-MAP.md#r-shaping-selected-among-groups)).
- **Reading & Conditional.** The checklist comes from AI-authored [AJ's plan](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/aj-joint-selection/PLAN.md#2-why-this-representation); obedience adds capacity, not coupling, at a mutual best response whose existence is not shown in general ([A-12](review/ALIGNMENT.md#a-12)). The constructed [handover direction](USES-EXAMPLES.md#handing-over-a-service-the-constructed-case-against-j1j4) is offered under the continuation condition, [J1–J4](chapters/08-METHOD.md#premise-card), and a correspondence; its theorems take J1/J2 (`Priority`), not the condition ([07 §7](chapters/07-SIGNIFICANCE.md#r-alignment-direction-under-widening)).

Telling capture from accountable revision is a reading the models do not settle, and they rank neither without a named order.

<a id="coordination"></a>
<a id="locks-in-shared-life"></a>
### Locks in shared life (institutions, commons, and governance)

**Empirical standing upfront.** In [TESTS.md](../../TESTS.md) (`66` rows dated 8 November 2026; omits retired runs; no human check of classifications), **T1** passed **0/8** whole tests (`1` failed `MQ3`, `5` mixed, `2` refused); **MQ3** passed **0/4** across **113 fish stocks**; **LA2** broke `H1-LA2` at `1/9` loss note; **CMT** is frozen/unrun; **T7F** is held/unfrozen; and **no direct institutional field test is recorded in `TESTS.md`**. In the [neural stress lab](../../experiments/neural-alignment-stress-lab/RESULTS.md), audited **B2** collapsed `20/20` at `0.0164` pooled macro TV, stale-snapshot **B3** collapsed `20/20`, and guarded **B4** collapsed `50%` under correlated drift and `45%` under long lag.

**Do today.** Diagnose structural patterns—never pass verdicts on named real firms, states, or people—through [the constructed public-agency case](USES-EXAMPLES.md#public-agency-platform-renewal) and [the standards body](USES-EXAMPLES.md#a-constructed-standards-body-where-the-critical-mass-falls).

- **Proved (five mechanisms on stated models; institutional application is always a Reading — Rule 2).**
  1. *Closed capture vs. joint excess.* Self-referential monotonic rule capture outlives unread accruing loss (`ClosedCapture.lock_outlives_loss`; [02 §9](chapters/02-MAP.md#r-closed-capture)), whereas multi-actor joint draw outrunning a gated renewal ends the whole (`Web.Whole.family_excess_ends`; visibility unmodelled; [05 §1](chapters/05-COLLECTIVES.md#r-own-count-misses-joint-excess)). Removing sustained strict excess or a dependency premise can make this collapse theorem inapplicable; persistence is exhibited in particular models (`WholeWithin.kept`, `WholeUnending.persists`, and `WholeUngated.persists`, which retains `gated` and drops `arising`).
  2. *Performative compliance & split facades.* Finite-horizon proxy gaming fools horizon auditors while exhausting reserve (`goodharted_premise_satisfaction_impossibility`; steady `(2, 2)` witness hits `sub = 0, alive = false` at step 2 and zero visible output at step 3); predictable schedules are gamed (`static_probe_schedule_gamed`); split facades defeat single and redundant auditors accepting all honest pairs (`split_facade_beats_single_and_redundant_auditors`). Sufficient exits: private unannounced challenges (`∀` blind policy, `∃` catching bit at a guarded state—one draw can miss), cross-channel `jointCheck`, and `anti_gaming_port_threshold_iff` (under `effortBase ≤ effortKeep`, `0 < effortFake`, comparing stipulated additive costs without proving deterrence).
  3. *Causal-cone invisibility & latency headroom.* Downstream effects outside an upstream law's causal cone leave upstream states, actions, and sound monitors identical—for arbitrary state and disturbance types with matching prefixes (`universal_causal_cone_invariance`; `causalCone_blocks_upstream_monitor` needs a premise-satisfying comparison run sharing `(L, M, δ, u₀)`). With `K`-step lag and reserve `h + 1`, hedging survives both worlds **iff** `K + 1 ≤ 2 * h` (`K + 1` blind actions doubled; `buffered_latency_iff_le_two_h`). Uncaptured mediated gates force downstream survival while captured ones collapse to the cone; open witness ports suffice for caring controllers yet allow indifferent collapse; role uncertainty (`role_uncertain_iff_both`) equates survival in both roles with joint survival without forcing any policy to achieve either.
  4. *Greedy marginal screening vs. XOR complementary entry.* Univariate screening rejects feeds with flat conditional hazard ratio inside baseline strata (`greedy_marginal_screen_zero_gain_of_cond_ratio`) and on the XOR table rejects duplicates too (`0 < D, k ≤ D`). Admitting complementary `(A, B)` jointly yields positive interior option value and 4-world `Viability.Kernel` survival via `exchangeDecodePolicy` (`xor_complementary_pair_and_redundant_control`, `xor_operational_deadline_separation`; the `3 + k` turnaround is a separate conjunct via `split_exchange_turns`).
  5. *Coarse static quotas vs. revocable handoff & early-switch headroom.* At budget `B = 30`, safe independent menus admit `≤ 1,331` of `5,456` feasible triples—forfeiting **at least `4,125`**—while a post-proposal sum check accepts **iff** `q₁ + q₂ + q₃ ≤ B` (`post_proposal_revocable_gate_retains_all`; revocation, truthful reporting, authority, and timing are institutional assumptions). On a shared plant, timely reserve-reading refutation with remaining headroom *after* switch cost (`floor ≤ P.res (switchStep ...)`) and a floor-preserving fallback **suffices** to preserve the floor (`recognition_backedge_early_saves_vs_late_collapses`), while any sound facade-blind monitor stays `.u` through `t_dead = 3` and collapses at `t_dead = 3`.
- **Reading & Open.** Applying any card—or the stag-hunt critical-mass reading—to an organization is a **Reading** with pre-stated falsifiers in [the public-agency case](USES-EXAMPLES.md#public-agency-platform-renewal).

These theorems name patterns and sufficient (or `↔`) model exits; they rank no courses, issue no verdicts on named entities, and give [no guarantee](COLLECTIVE-DIRECTION.md#the-answer-in-brief) that a collective always widens what forms. **Turn the lens on this map itself:** this map can become the next single measure for ranking who sees. Being proved in Lean does not prevent that; only cases, failed tests, and readers who disagree can still turn it.

<a id="human-development"></a>
### Human development, and 生生, the continuation of life

**Do today.** Ask of each open course, as [T8](chapters/07-SIGNIFICANCE.md#t8) offers for life, what it draws on and from what renewal, what it opens and closes, and who bears it—counting losses that never come back.

- **Proved.** Closing needs a net draw and going on is no sign nothing is lost ([07 §2](chapters/07-SIGNIFICANCE.md#r-closing-needs-net-draw)); mixed courses are weighed by theorems for no one ([07 §4.4](chapters/07-SIGNIFICANCE.md#r-widening-as-what-every-positive-weighting-ranks)); where relations run one way, self-concern need not count dependents (`Downstream.one_way`, `Clearing.center_not_derived`; [07 §3.3](chapters/07-SIGNIFICANCE.md#r-derived-extent-limits)); dynamics-only laws never entail `Unrestricted` for every significance assignment ([07 §1](chapters/07-SIGNIFICANCE.md#r-what-the-dynamics-leave-open)).
- **Reading, Conditional, Argued & Open.** [04 §8](chapters/04-LIFE.md#organization) separates evolutionary explanation from evaluation [[D65](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/DELEGATED-CHOICES.md#d65-the-readings-of-the-eight-chapters)]. Ranking results name their order (self-concern where affected-by closes, `Comparison`, or J1/J2; [07 §4](chapters/07-SIGNIFICANCE.md#scope-and-order)). [There is no should beyond becoming](OPENING.md): ethics emerges from continuation without outside authority ([07](chapters/07-SIGNIFICANCE.md#r-universal-practical-warrant)); counting one-way losses is offered for life, 生生, AI within it ([07 §4.2](chapters/07-SIGNIFICANCE.md#step)). How self-concerned orders form in dynamics ([08 §12](chapters/08-METHOD.md#open-items-ranked)) and whether listings match actual courses stay open ([what 07 does not show](chapters/07-SIGNIFICANCE.md#does-not-show)).

<a id="wisdom"></a>
### Wisdom traditions

**Do today.** Compare classical Chinese passages and twelve domains of thought against checked theorems, every class AI's: [what the counts are](USES-EXAMPLES.md#what-the-counts-are).

- **Reading & Open.** [Chapter 06](chapters/06-CLASSICAL-TEXTS.md#open) reads Chinese texts only (248 passages; names from texts, not operations; divergence undercounted, [C-31](review/CLASSICAL-TEXTS.md#c-31)). In [the crosswalk](results/atlas/CROSSWALK.md) (1,183 entries), a weighted critic sample of 100 estimates 82.6% holding, 14.2% wrong label/role, and 3.2% wrong reading. Agreement is not confirmation; the Middle Treatise refutes the side continuation stands on ([B-02](review/BUDDHIST-THOUGHT.md#b-02)); [03](chapters/03-KNOWING.md#r-wisdom-root-without-axiom) links knowing theorems to wisdom [[D26](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/DELEGATED-CHOICES.md#d26-学习与智慧--learning-and-wisdom)]. Indispensability stays open ([classical](review/CLASSICAL-TEXTS.md), [Buddhist](review/BUDDHIST-THOUGHT.md) dossiers); the crosswalk speaks for no tradition.

<a id="sciences"></a>
### The sciences

**Do today.** Inspect discrete-count restatements of known theorems and frozen tests—failures included: [the sciences dossier](review/SCIENCES.md#the-dossier-in-ten-minutes).

- **Proved, Tested & Open.** Restates the commons, depensation, regulation, and classical evolutionary laws. Beyond models, T1 passed **0/8** whole tests (`MQ3` `0/4` on 113 stocks); T2's former wording failed in the flour beetle (`UE31b`, [example](USES-EXAMPLES.md#t2-in-the-flour-beetle-a-wording-that-failed-and-a-tie-by-construction)); T6's seabird tests (`EW2`–`EW4`) were not rejected (not support; [tests](../../TESTS.md#by-thesis)). Adds no new scientific law ([08](chapters/08-METHOD.md#known-results)); explanatory reading ties a rival dropping the vocabulary.

<a id="other-fields"></a>
### Other fields

Education, medicine, legal studies, and economics have no section yet; markets enter through couplings and 05's market model, renewable stocks under T1 and T2.

<a id="exits-and-design-laws-at-their-standing"></a>
<a id="exits-and-design-laws"></a>
## Exits and design theorems

Each line holds on its model (or as a reading where marked); none is shown of an actual collective ([collective direction](COLLECTIVE-DIRECTION.md#the-answer-in-brief), [§2](COLLECTIVE-DIRECTION.md#2-exits-each-under-stated-conditions)):

- **Capture & commons.** Ceasing to favour past loss `N` unlocks at `r + 1` (sufficient; a constantly disfavouring rule also satisfies the premise); mirrored thinned-pool turning is exact (`↔`); one-at-a-time draws allow drift out of locks ([02 §9](chapters/02-MAP.md#r-drawn-shaping-drawn-one-at-a-time)); no private shaping return shrinks shapers' share; pooling couplings unions separations; joint slack, exclusive footprints (unshown), sparing all waited on, and independent-cause reviewer envelopes each protect their invariant.
- **Institutional & closed-loop** (Cards 2–5 above and [public-agency case](USES-EXAMPLES.md#public-agency-platform-renewal)). Private unannounced challenges (`∃` catching bit per blind policy), `jointCheck`, additive port threshold (`↔`), `K + 1 ≤ 2 * h` hedging (`↔`), uncaptured mediated gates (sufficient), complementary `(A, B)` entry (sufficient), post-proposal sum check (`↔`), and early reserve-reading switchover with post-switch headroom and floor-preserving fallback (sufficient).
- **One optimizer's reward** ([05 §7](chapters/05-COLLECTIVES.md#optimum)). Lexicographic after-terms still drain under room; per-step coupling covering forgone renewal keeps the dependence at every horizon; discounting faster than renewal ends the stock at step 1.
- **Six conditions for enough of the situation** [AI reading, [D45](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/DELEGATED-CHOICES.md#d45-一个说明中的读法--the-readings-in-one-account)] ([§6](COLLECTIVE-DIRECTION.md#6-what-enough-situationality-would-have-to-mean)): *coupling*, *response*, *time*, *resolution*, *pace*, and *structure*—observation is necessary and not sufficient.

<a id="what-each-field-already-has"></a>
## What each field already has, and what the account adds

Per [08's known-results review](chapters/08-METHOD.md#known-results) (AI review, not exhaustive), no central theorem is new mathematics. What is added is a `0`-axiom Lean premise-and-countermodel ledger, a clarified dynamics/ethics separation (`not_entails`), and one vocabulary across domains.

- **Alignment & People + AI:** Zhuang & Hadfield-Menell (2020), Goodhart (1975), Campbell (1979), Power (1997), Stigler (1971), Arthur (1989), Hamilton (1964, 1975), control observability.
- **Locks in shared life:** Hardin (1968), Gordon (1954), Dasgupta & Heal (1979), Ostrom (1990), Goguen & Meseguer (1982), Pearl (2000), Rawls (1971), Harsanyi (1953), Hirschman (1970), Blackwell (1953), Guyon & Elisseeff (2003), Shannon (1948), Yao (1979), Aubin (1991), Popper (1934), Moran / stochastic stability (Nowak et al. 2004; Young 1993).
- **Human development, Wisdom & Sciences:** Pattanaik & Xu (1990), Ashby (1956), Moore (1956), Gold (1967), Clark (1976), May (1977), Price / Fisher, Ramadge & Wonham (1987).

## Worked examples

All cases live on [their own page](USES-EXAMPLES.md), each stating how far it has been seen:

- **Alignment:** [Fishers & mussel bed](USES-EXAMPLES.md#the-fishers-and-the-mussel-bed) · [Judge audit](USES-EXAMPLES.md#auditing-a-language-model-judge) · [Judge worksheet](USES-EXAMPLES.md#the-judge-audit-as-a-sheet) · [Audit on paper (RLAIF)](USES-EXAMPLES.md#an-audit-on-paper-ai-feedback-against-written-principles) · [IN1, CG2 & LA2](USES-EXAMPLES.md#three-environments-to-reuse-in1-cg2-and-la2)
- **People & AI:** [AJ checklist](USES-EXAMPLES.md#aj-as-a-checklist-what-the-goal-is-not-and-three-questions) · [Service handover (J1–J4)](USES-EXAMPLES.md#handing-over-a-service-the-constructed-case-against-j1j4)
- **Locks in shared life:** [Public agency platform renewal (constructed, 5 cards)](USES-EXAMPLES.md#public-agency-platform-renewal) · [Constructed standards body (CMT)](USES-EXAMPLES.md#a-constructed-standards-body-where-the-critical-mass-falls)
- **Human development, Wisdom & Sciences:** [Three courses for a valley](USES-EXAMPLES.md#three-courses-for-a-valley-what-each-draws-on-opens-and-closes-and-who-bears-it) · [Way of heaven & drawn bow](USES-EXAMPLES.md#the-way-of-heaven-and-the-drawn-bow-a-concordance-not-a-confirmation) · [T2 in the flour beetle (`UE31b`)](USES-EXAMPLES.md#t2-in-the-flour-beetle-a-wording-that-failed-and-a-tie-by-construction)

<a id="what-this-page-does-not-do"></a>
## What this page does

Gathers from its linked homes what a reader can use today: a five-minute guide, field standings, five institutional lock-and-exit mechanisms, model exits, and worked cases; adds no theorem ([reviewers' pages](review/README.md)). Made with AI: checked against pinned Lean receipts and the empirical ledger by AI readers; readings are AI's unless their home says otherwise; the person who directs the work has read its important parts, and no independent human review is recorded yet.
