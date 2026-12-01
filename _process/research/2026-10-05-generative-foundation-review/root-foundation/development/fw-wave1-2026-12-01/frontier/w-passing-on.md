# The frontier of `w-passing-on` (row WS, 1 December 2026)

Input: `tmp/frontier-2026-12-01/data/w-passing-on.jsonl`, 49 links (43 divergence, 6 scope, no agreement) from 43 independent lines in 10 languages (aka, cmn, eng, grc, hbo, lzh, nci, pli, san, tmr). Read for this report: every link; the case records whole through `wisdom.packet_record` (organizational-rule-inheritance, learned-procedure-transmission, best-skill-under-independent-copying, a-pattern-lasts-through-passing, formed-copying-correction, support-passed-on, transmission-is-inheritance-and-need, need-drift-along-a-lineage, a-goal-along-a-lineage, whole-persists-through-generation, what-pooled-coupling-reaches, historical-source-binding, mutation-and-the-balance-it-sets); the neighbours named below; and the Lean of `PassingOn.lean` (generations part, lines 180–520), `RuleHandoff.lean` (state, step, handoff, fork), `PatternPassing.lean` (passing premise and its laws) and `Admission.lean` (the recent-gainer laws). Nothing was built or run except one scratch arithmetic check of candidate 1's inequality (a Python enumeration in the session scratchpad, not a Lean build). Every candidate below is a hypothesis to be proved, not a result.

---

## 1. The wisdom, as the traditions hold it

### Claim A. What is handed on is kept only by being taken up again in each carrier; a line left to itself loses it, however good its start.

*Plain words.* A teaching, a skill, a virtue or a mandate does not stay in a line because it was once there. Each generation keeps it only by doing it again. Without that, the line loses it over time, even along an unbroken succession, and the standing that came with it goes too.

*In the map's terms.* The carriers are brief, and the pattern lasts only by passing. Each passing is a reconstruction that can gain or lose, so the capacity carried along a lineage moves up or down at each handoff. A holding passed by record (a rule, a title, a house, a mandate) is kept by every handoff. Its keeping still depends on the capacity, which passes only by reconstruction. Whether the line keeps the holding all along its run is a question of its first fall below what the holding needs, not of where its run ends.

*Held by:*
- s-chinese-transmit-practise (line 88, lzh, Confucian): 傳不習乎, self-examination on practising what is handed on.
- s-greek-aristotle-habituation (450, grc, Peripatetic): we become just by doing just acts; the disposition is formed and held by the acts.
- s-indian-gita-transmission (571, san, Brahmanical): the yoga received in succession by the royal sages, *sa kāleneha mahatā yogo naṣṭaḥ*, was lost here by long time.
- s-chinese-generations-decline (37, cmn, proverbial / 紅樓夢): 一代不如一代.
- s-chinese-shijing-wenwang-changing-mandate (353, lzh, Zhou odes): 天命靡常, the mandate does not stay.
- s-chinese-shijing-wenwang-ancestor (354, lzh): 無念爾祖，聿脩厥德 … 自求多福, remember the ancestor by cultivating his virtue; fortune is sought by oneself.
- s-cybernetics-ecs-durable-module-temporary-worker (92, eng, community swarms): an executing agent is temporary.
- s-philosophy-hsm-stock-of-methods (129, cmn): 文明不是自然发生的，而是一代代人解决问题的结果.
- s-indigenous-western-desert-seven-sisters (700, eng, Western Desert custodians): Elders chose to pass the connection of story and Country on to later generations.
- s-philosophy-drives-environment-makes-mind (124, eng): environment forms the mind and teaching passes it on.

*Variants and conflicts.*
- **Decline against surpassing.** 一代不如一代 (37) says each generation falls short; 青出於藍 (s-chinese-indigo-surpasses, 38, cmn, from 荀子·勸學) says the pupil surpasses the teacher. The stock already maps this conflict for one handoff and for endpoints. Below the first rising size the expected best falls; above it, it rises (PassingOn.first_rising_size, best_direction, lost_across_generations, kept_across_generations).
- **Practice against fidelity.** In Zengzi's line (88) the receiver must practise. In the Analects' 述而不作，信而好古 (s-chinese-transmit-ancients, 87, lzh) the transmitter must not originate. On one gloss of 傳不習乎, one passes on only what one has practised.
- **Agent.** The odes (353, 354) give the change a ground in Heaven's mandate. The Gītā gives it to time (*kālena mahatā*). Aristotle gives it to habit, not nature. The community-swarm design (92) gives it to the impermanence of workers.
- **Mean against course.** s-science-bet-hedging (153, scope) holds the evolutionary version: what persists across generations is decided by the course, not the mean.

### Claim B. What the living line has dropped can be recovered only from something that kept it, so keep the words and records of what is not in force.

*Plain words.* What a line forgets can be fetched back only from somewhere it was kept: a teacher, a text, a record, a song held at a site. The rejected opinion is recorded beside the ruling so that a later court can rely on it. Both houses' teachings are kept while one rules. A retired system keeps its history. A fork keeps its lineage.

*In the map's terms.* Some carriers are brief (living members) and some are durable (records, texts, kept sites). Under the passing premise a pattern absent from every carrier never returns (ByPassing.empty_stays). A pattern absent from the living carriers can return to them only by a passing from a carrier that spans the gap. In content terms, what a lossy passing merges no reading of the passed state recovers (Courses.runs_no_restore), and a retained joint relation can restore it.

*Held by:*
- s-african-sankofa-proverb (699, aka): *Sε wo were fi na wosan kɔ fa a yenkyi*.
- s-african-akan-sankofa-return (699, eng): Adjei and Darko's reading, retrieval for a future still to be made.
- s-abrahamic-eduyot-reliance (205, hbo, Mishnah Eduyot 1:5): the individual's words are recorded among the many's so that a later court may rely on them.
- s-abrahamic-eduyot-attribution (205, hbo, 1:6): recorded so that a claimant can be told "you heard it as the words of so-and-so".
- s-abrahamic-eruvin-both (207, hbo, Bavli Eruvin 13b): אלו ואלו … והלכה כבית הלל.
- s-abrahamic-eruvin-hillel (207, tmr, 13b:11): Beit Hillel taught both houses' words, Shammai's first.
- s-cybernetics-ecs-retirement-with-records (98, eng): stop maintaining executable variants while preserving community history.
- s-cybernetics-sty-fork-without-amnesia (101, eng): forking preserves lineage.
- s-cybernetics-ecs-durable-module-temporary-worker (92, eng): an identity held in records through stretches when no worker is active.
- s-indigenous-western-desert-seven-sisters (700, eng): the Elders' choice to share the songlines publicly, now.
- s-indian-gita-transmission (571, san): the stored locator 4.1–3 includes 4.3, where Kṛṣṇa declares that same ancient yoga again "today".
- s-cybernetics-sty-rules-revised-like-software (109, eng): version control, on the reading that includes reverting.
- s-cybernetics-sty-one-commit-spine-audit (105, eng): events are prunable because the canonical row is kept and every projection is rebuildable.

*Variants and conflicts.*
- **Two purposes for keeping a minority's words.** Eduyot gives two reasons side by side: reliance by a later court (1:5) and attribution, so that a later claimant can be told the source (1:6).
- **Two stances toward what is fetched back.** Sankofa permits and values the return. The Gītā presents the return as a new declaration by a teacher outside the lapsed line.
- **Pruning as a contrary design.** The spine-audit design (105) holds that a record may be pruned. It does not conflict with the claim: it says a record may be dropped exactly where another kept carrier can rebuild it.

### Claim C. A rule passed on faithfully outlives the people who made it, and it carries its staleness with it.

*Plain words.* Once the teacher dies, the teaching becomes the teacher. Replacing the leaders need not replace what selected them. Faithful transmission alone can carry out an aim that has since been revised.

*In the map's terms.* Handoff keeps the rule, roster and adoptions while participants change, and only adoption changes the rule (organizational-rule-inheritance). A rule read from the share it favours absorbs a perturbation that keeps its direction (capture-through-the-rule). A delivered task executes its old encoding unless the revision rewrote it (acquired-revision-of-pending-task).

*Held by:*
- s-buddhist-teaching-after-death (300, pli, DN 16): *so vo mamaccayena satthā*, the dhamma and vinaya will be your teacher after I am gone.
- s-ai-alignment-asc-recursive-capture-threshold (47, eng, scope twice).
- s-ai-alignment-ma-task-revision (61, eng, scope and divergence).
- s-cybernetics-ecs-learned-procedure-applicability (96, eng).
- s-chinese-transmit-ancients (87, lzh).
- s-chinese-shijing-wenwang-example (394, lzh): 儀刑文王.
- The gate designs of lines 52, 54, 90, 100, 103, 108, 109 and 111 (eng): models propose and the runtime commits; consent records; suggestion is not permission.
- s-ai-alignment-ctxrt-narrative-handoff-soul (53, eng): a narrative so that the next agent behaves just like you.
- s-ai-alignment-ctxrt-own-nature-evolution (56, eng).

This claim is the one the laws already reach best: four of the six scope links are here. Its divergences are almost all values or design demands (§2).

*Variant.* The Buddha hands authority to a rule (the dhamma). Ren's 2024 instruction (53) hands it on through a narrative meant to recreate a person's behaviour. These are two different media of passing on, and the second is not modelled.

### Claim D. What one generation lives on was made by the one before, and what the next will live on is made by present hardship.

*Plain words.* This year's food and clothing come from last year's work. Next year's come from this year's hardship. Something worthwhile leaves conditions from which further worthwhile things can arise.

*In the map's terms.* Support spells are bounded (food lasts about a year), and every gain of support is given by a recent gainer (support-passed-on, backward and up to double negation). The forward form is that without giving in a spell, no one is supported at its end. The traditions add that the giving is a cost borne by the present giver for a later receiver (艱難).

*Held by:*
- s-japanese-hotoku-last-years-work (750, lzh, Hōtoku): 今年衣食在昨年産業.
- s-japanese-hotoku-next-years-provisions (751, lzh): 来年衣食在今年艱難.
- s-science-archearth-worthwhile-chain (152, eng): 生生不息 read as worthwhile things leaving conditions for more.
- s-indigenous-western-desert-seven-sisters (700): passing to later generations as the Elders' present act.

*Variant.* Ninomiya's 報徳 frames the forward giving as repayment of what was received from the past: one repays backward by giving forward. The architecture line (152) frames it as worth begetting worth, with no debt.

Lines outside these four claims that the node also holds:
- s-cybernetics-sty-generators (102): conditional producers.
- s-cybernetics-ecs-scoped-adoption (99): changes have audiences.
- s-cybernetics-ecs-fork-does-not-duplicate (93).
- s-cybernetics-ecs-keep-ability-to-change (95).
- s-cybernetics-ecs-no-layer-exempt (97).
- s-mesoamerican-florentine-ridge-counsel (785, nci): counsel handed from the elders, whose content is the band between need and cap.

---

## 2. The surplus of each divergence link

Letters: V value, duty, demand, praise or blame; R recognition that an actual bearer meets premises; D a dynamics claim the case laws do not prove; W another record states the matter. "Premise" marks a saying that only restates what the law assumes. "C1" to "C4" point to the candidates in §3.

- **s-abrahamic-eruvin-both** — V, D. V: the standing of both houses' words as words of the living God, and the ruling for Hillel, a demand. D (weak): keeping the non-ruling house's teaching keeps it reachable by later rulings, which the protocol cannot express. It holds one proposal slot and no record of what was not adopted (C2, part R5).
- **s-abrahamic-eruvin-hillel** — V, R. V: Beit Hillel merited the ruling, and their humility is praise. R: that a house teaching both houses' words is a pool in the sense of what-pooled-coupling-reaches.
- **s-abrahamic-eduyot-attribution** — V, R, D. V: a practice justified by its purpose. R: that the recorded attribution is a dated control in historical-source-binding (Retrodiction.reading_right_iff). D: that the record keeps the minority's words available at all (C2).
- **s-abrahamic-eduyot-reliance** — V, D. V: recording for a purpose, a justified practice, with the annulment gate as a declared premise. D: a recorded minority opinion stays adoptable by a later court across handoffs. RuleHandoff's `proposal : Option Rule` is overwritten by the next proposal and cleared at adoption, and handoff keeps rule, roster and adoptions only (C2, R5).
- **s-african-akan-sankofa-return** — V, D. V: the worth of retrieving the past for a future. D: that the forgotten can still be fetched, and from where (C2).
- **s-african-sankofa-proverb** — V, D. V: *yenkyi*, it is not taboo, a permission. D: going back fetches what was forgotten, which holds where something kept it (C2). Correction from a faithful reference (formed-copying-correction, the case law) covers the per-site repair once the source is found.
- **s-ai-alignment-ctxrt-models-propose-gate** — V, R. V: the norm that models hold no commit authority, "one gate, no fast path". R: that the runtime is the gate of the protocol, whose gate law is proved (RuleHandoff.changed_rule_requires_adoption).
- **s-ai-alignment-ctxrt-narrative-handoff-soul** — V, D. V: an imperative with a purpose. D (not taken up): that a narrative suffices to reconstruct a disposition in a successor. learned-procedure-transmission reconstructs from an inherited record and procedure bit, not from a text read by an agent.
- **s-ai-alignment-ctxrt-no-silent-mind-edits** — V: an axiom of what a habitat owes.
- **s-ai-alignment-ctxrt-own-nature-evolution** — R, premise: the builder is the selection that what-training-installs takes as its premise.
- **s-ai-alignment-ma-task-revision** (divergence link) — W: acquired-revision-of-pending-task states it (CommonTaskRevision.old_route_faithfully_executes_outdated_task), and the store already has that link at scope.
- **s-buddhist-teaching-after-death** — V, R. V: the dhamma and vinaya given a teacher's authority. R: that they are a rule in force of a protocol whose handoffs keep it (RuleHandoff.handoff_preserves_record, repeated_handoff_inherits). The protocol also shows a kept rule with no continuing participants operates nothing (copied_rule_without_participation_fails), which the sutta's community premise supplies.
- **s-chinese-transmit-ancients** — V, R. V: trust in and love of antiquity, and the self-comparison to Old Peng. R: that he transmits faithfully. The fidelity architecture it implies, transmitting from the old source and not from oneself, is part of C3.
- **s-chinese-transmit-practise** — V, W. V: the daily duty. W: on the dynamics reading (what is not practised is not held), capture-by-counted-choices states that the counts of acts done set the rule against a standing score (ChoiceCountCapture.counted_locks, Witness.counted_beats_score). On the other gloss (pass on only what one has practised), learned-procedure-transmission's reconstruction runs only from a tested state (reconstruct_isSome_iff), a declared premise.
- **s-chinese-shijing-wenwang-ancestor** — V, D. V: duties to remember and cultivate, and the ground in Heaven's mandate. D: what descends is kept only where each generation renews the capacity it rests on, and fortune is not inherited (自求多福). a-goal-along-a-lineage takes keeping as its premise (Flow.goal_along). The share of lines that keep an inheritance all along is C1.
- **s-chinese-shijing-wenwang-changing-mandate** — V, R, D. V: Heaven as agent. R: Shang's fall and Zhou's rise. D: no inherited standing is kept for certain, and it is lost for good unless renewal outweighs loss (C1).
- **s-chinese-shijing-wenwang-example** — V, D. V: Wen as exemplar. D (not taken up): following an exemplar wins the trust of the states, a claim about others' readings.
- **s-chinese-generations-decline** — V, D. V: 不如 with no measure. D: on the learning reading, a line's level falls, read along its run. Endpoints are mapped (lost_across_generations). Whether a holding is kept all along is C1, which says where the decline is certain and where it is not.
- **s-chinese-indigo-surpasses** — V, R. V: the praise (褒義). R: of a particular pupil. The can-claim reading is already scope (PassingOn.best_cons).
- **s-cybernetics-sty-consent-door** — V: a demanded standard; the protocol's consequence is admitted_requires_review.
- **s-cybernetics-sty-fork-without-amnesia** — V, D. V: no continuing control as a design direction. D (small): lineage as an append-only record. Along every run, the adoptions at an earlier state are a suffix of those at a later one, because adopt prepends and every other step keeps them. So a fork's branch carries the source's adoptions as its lineage and changes its rule only by its own adoptions. Not stated as a theorem; part of C2, R5.
- **s-cybernetics-sty-generators** — D (not taken up): conditional producers that return spirits or holdings when input conditions hold. This is outside passing on; giving-that-waits-on-giving is a distant neighbour.
- **s-cybernetics-sty-one-commit-spine-audit** — V, D. V: "best-effort prunable" as a design choice. D: dropping the events loses nothing exactly where the kept row carries what they carry, so that every projection is rebuildable. This is the content side of C2: control-coherence-loss (Courses.runs_no_restore) says what a reduction merges cannot be restored from it.
- **s-cybernetics-sty-rules-governing-themselves** — V, D. V: "should govern itself". D (not taken up): tokenised governance.
- **s-cybernetics-sty-rules-revised-like-software** — R, D. R (reading 1): software updating has a kept record and a gate. D (reading 2): reverting to an earlier version. RuleHandoff keeps `adoptions` but adopts only the pending proposal, so a revert needs a fresh proposal (C2, R5).
- **s-cybernetics-sty-suggestion-not-permission** — V: a refusal, a value stance. The proposal/adoption difference is proved (changed_rule_requires_adoption).
- **s-cybernetics-ecs-authority-as-standing** — V: a demanded outcome.
- **s-cybernetics-ecs-durable-module-temporary-worker** — premise, D. Premise: brief workers. D: an identity held in records through stretches when no worker is active, a whole kept across a gap in its living parts by a durable carrier (C2). The Gaps.gaps and Immortal.immortal witnesses of whole-persists-through-generation are its two halves, not joined.
- **s-cybernetics-ecs-fork-does-not-duplicate** — V: a demanded outcome.
- **s-cybernetics-ecs-keep-ability-to-change** — V, D. V: a requirement on every expansion. D (not taken up): growth steps exist that keep revision reachable. The protocol shows only the risk side (enabling_one_operation_need_not_enable_revision).
- **s-cybernetics-ecs-learned-procedure-applicability** — V: "must check" is a demanded practice. The can-claim side is shown (relevant_change_retains_unfinished_task).
- **s-cybernetics-ecs-no-layer-exempt** — V: measured bottlenecks as grounds for reopening. The dynamics, that an updater can itself be replaced, is the-updater-line's.
- **s-cybernetics-ecs-retirement-with-records** — V, D. V: a requirement. D: ending maintenance of what runs while keeping the record keeps later recovery reachable (C2).
- **s-cybernetics-ecs-scoped-adoption** — V, D. V: audience as a design axis. D (not taken up): several rules in force at different scopes over shared records.
- **s-greek-aristotle-habituation** (divergence link) — W, V. W: capture-by-counted-choices states it, and the store already has that link at scope. V: the praise carried by "just".
- **s-indian-gita-transmission** — R, D. R: a singular claim about one lineage and its cause in time. D (generic): a teaching carried along a long succession is lost. C1 gives where this is certain (u ≤ d) and where it is not. C3 shows drift along a copy chain growing with its length. Under the stock, loss is only a can-claim (mutation, copying).
- **s-indigenous-western-desert-seven-sisters** — V, R, D. V: a purpose, a justified practice. R: the Elders' actual choice. D: sharing now, in a lasting form, makes a carrier that spans the gaps of living transmission (C2).
- **s-japanese-hotoku-last-years-work** — R: that food and clothing are support with a spell of about a year, and that last year's labour is the giving of support-passed-on (Flow.gain_given_by_recent_gainer).
- **s-japanese-hotoku-next-years-provisions** — R, D. R as above. D: the forward form (no giving in this spell, no support at its end), one composition from support-passed-on (C4). Also D: the cost, 艱難, falls on the present giver, which the Flow model does not state.
- **s-mesoamerican-florentine-ridge-counsel** — V, R, premise. V: counsel. R: the elders' counsel handed on by the mother. Premise: below the need and above the cap are FitsBand's definitions.
- **s-philosophy-hsm-stock-of-methods** — D. First, an origin claim, that civilization is not a natural occurrence (not taken up). Second, accumulation across generations: the rising side of the PassingOn walk (kept_across_generations, generations_change), and the keep share in C1 above the first rising size.
- **s-philosophy-drives-environment-makes-mind** — D (not taken up): environment creates every mind's behaviour, personality and judgment. Neighbours are what-training-installs and capture-by-counted-choices.
- **s-science-archearth-worthwhile-chain** — V: "worthwhile" with no measure. The support reading is support-passed-on's chain and C4.

Tally of the 43 divergence links:
- V appears in 33 links.
- R appears in 14.
- D appears in 24.
  - 17 of these are taken up by the four candidates (HSM only in part).
  - 7 are left as not taken up: narrative handoff, Wen as exemplar, generators, tokenised self-governance, keeping the ability to change, scoped adoption, environment makes mind.
- W appears in 3.
- 3 links restate a premise.

Seven links carry a D with no V: generators, durable module, rules revised like software, the Gītā, next year's provisions, HSM and environment-makes-mind. For these the frontier is the whole of what the laws leave out.

---

## 3. Candidate laws (hypotheses, strongest first)

### C1. Keeping an inheritance along a line: a holding that needs the line's capacity is lost for certain below the first rising size, and kept on a positive share above it.

**Statement** (for a Lean theorem; natural numbers throughout).

*Setting.* The generation walk of best-skill-under-independent-copying. N > 0 learners per cohort each copy the preceding best by an independent unit step, with gain weight a and loss weight b. A generation rises with weight u = (a+b)^N − b^N and falls with weight d = b^N (PassingOn.handoff_weights, handoff_total).

*The holding.* A holding (rule, title, office, house) is passed by record at every handoff. It is kept at generation g exactly when the line's level has at no generation up to g fallen more than h below the founder's. This upkeep premise, with margin h ≥ 0, is part of the reading, not derived.

*Definition.* Let keepMass u d h G be the weight, over rise/fall courses w of length G (rise u, fall d), of the courses on which every prefix has falls ≤ h + rises.

- **(K1) A floor above the cutoff.** For all u, d, h, G: (u^(h+1) − d^(h+1)) · (u+d)^G ≤ u^(h+1) · keepMass u d h G (truncated subtraction). So for d < u the kept share is at least 1 − (d/u)^(h+1) at every horizon.
- **(K2) Certain loss at and below the cutoff.** If u ≤ d and 0 < d, then for every h and every natural M there is G₀ such that for all G ≥ G₀, M · keepMass u d h G < (u+d)^G. The kept share tends to zero, the tie included.
- **(K3) On learner histories.** By PassingOn.learner_course_total with the never-below indicator as the statistic, the learner-history share kept equals keepMass (riseWeight a b N) (b^N) h G over T^G, T = (a+b)^N.
- **(K4) The cohort dichotomy.** For a > 0, a positive kept share at every horizon holds exactly when u > d, which by handoff_bias and lost_iff_below_threshold is N at or above the first rising size and not at a tie. For b > 0 keeping is never certain: h+1 straight falls weigh d^(h+1) > 0. A margin h raises the floor to 1 − (d/u)^(h+1) above the cutoff. Below it, the margin only delays the loss.

**Sayings that would read as scope or agreement** (on their dynamics readings; their values stay divergence):
- 一代不如一代 (s-chinese-generations-decline), learning reading: certain loss of a capacity-dependent holding holds at and below the first rising size, the single heir with a ≤ b included (N = 1: u = a, d = b). It fails above, where the always-claim meets a positive kept share. This is the situationality Ren asked to be mapped.
- 天命靡常 (s-chinese-shijing-wenwang-changing-mandate): the can-claim "an inherited standing can be lost" is witnessed at every cohort size with b > 0.
- 聿脩厥德 … 自求多福 (s-chinese-shijing-wenwang-ancestor), on its dynamics side: a positive kept share exists only where renewal outweighs loss, u > d.
- The generic reading of Gītā 4.2 (s-indian-gita-transmission): lost for certain where u ≤ d.
- s-philosophy-hsm-stock-of-methods, accumulating reading: the kept share above the cutoff, with mean rise G(u−d)/(u+d) (generations_change).

**Nearest records and what they lack.**
- *best-skill-under-independent-copying* (PassingOn.lost_across_generations, kept_across_generations, tied_across_generations) proves only where a run *ends* (falls ≤ rises at odd horizons), not whether it stayed above a floor *all along*. The difference is sharp at the tie: the endpoint share is exactly one half at every odd horizon, while the kept share tends to zero (K2). Endpoint laws cannot see keeping.
- *mean-and-typical-growth-on-a-course* (RuinAndTime.allIn, survives): the all-in stake survives only on all-win courses (p^n of S^n), a ruin with no recovery step, margin zero and no ±1 walk. The fixed fractional stake keeps wealth positive on every finite course, which is not a floor.
- *tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped* (TreeThreshold.floor_iff, persists_iff_mean_above_one): whether *some line continues* in a binary branching lineage. In C1 the line always continues (every cohort is nonempty); what is lost is the *level* a holding needs.
- *dormancy-over-a-stretch* (Bridged.bridged, Web.ended_for_good): a deterministic reserve bridging a support gap, the deterministic analogue of the margin h.
- *mutation-and-the-balance-it-sets*: a deterministic carrier share with one-way loss, not a first-passage law.
- *a-goal-along-a-lineage* (Flow.goal_along): keeping is its premise.

**Sweep before "no record states this".** Searched in `theories/becoming/results/records/*.json` (714 records, read through an index of title, statement, laws and declarations): ruin, gambler, first passage, hitting, absorb, never below, survive, survival, extinct, dies out, lineage, generation, succession, successor, heir, inherit, floor, margin, drawdown, reserve, renew, upkeep, maintain. In the Lean (`git grep` over all `*.lean`): theorem names with walk, ballot, catalan, reflect, dips, drawdown, survive, extinct, degenerat, and the words ruin, gambler, first passage and hitting. I opened mean-and-typical-growth-on-a-course, the two TreeThreshold records, dormancy-over-a-stretch, ending-laws-as-regimes-on-a-lineage, the-selection-term-and-a-lineages-fate, degeneration-from-a-horizon, fixation-by-drift, LineageDrawdown's and LineageRegimes' degeneration theorems (deterministic, on a supplied census or stock) and the whole generations part of PassingOn.lean. No first-passage or keep-all-along law for a ±1 walk was found in what was read.

**Provable, and from what.**
- *K1:* induction on G generalizing h. With S_{G+1}(h) = u·S_G(h+1) + d·S_G(h−1) and S_G(−1) = 0, the step is the identity (u+d)·(u^(h+1) − d^(h+1)) = u·(u^(h+2) − d^(h+2)) + u·d·(u^h − d^h), for d < u. The inequality holds trivially for d ≥ u. The scratch enumeration found no violation for u, d ≤ 5, h ≤ 3, G ≤ 15. It also gave kept shares tending to 1 − d/u (for example (u,d) = (3,1): 0.667; (5,4): 0.203 at G = 200) and to 0 for u ≤ d. At a = 1, b = 2 the share at G = 200, h = 0 is 0 for N = 1 and 0.20, 0.58, 0.75 for N = 2, 3, 4.
- *K2*, an argument in counts with no reals and no ballot theorem:
  - Read the level as ℓ = h+1 + rises − falls, stopped at 0 and at a ceiling M. For u ≤ d the weighted sum of stopped levels is at most (h+1)(u+d)^G, by the one-step inequality u(ℓ+1) + d(ℓ−1) ≤ (u+d)ℓ.
  - So the share reaching M first is at most (h+1)/M.
  - A course kept to G that never reaches M stays in [1, M−1]. Every block of M−1 straight falls ends it, so its share is at most (1 − (d/(u+d))^(M−1))^⌊G/(M−1)⌋.
  - Choose M, then G.
- *K3:* an instance of learner_course_total.
- *K4:* from handoff_bias, lost_iff_below_threshold and first_rising_size.

It would extend `Becoming/PassingOn.lean`, which builds with an empty axiom report. The tie case of K2 is the hardest and could land after the strict cases.

**What would count against it.**
- *In Lean:* any computed keepMass violating K1. Or a tie configuration whose kept share stays bounded below; that would show the stopped-level step wrong, since at the tie the stopped level is exactly conserved.
- *As a recognition (rule 2):* the premises fail wherever the holding feeds back into the capacity, for example a house whose wealth buys its heirs' training, so that a and b depend on the level. They also fail where generations share draws: PassingOn.copied_luck_wall keeps a shared-draw upper share at 1/3 at every odd horizon. A test that could fail: across houses, offices or craft lineages whose upkeep need can be measured, compare how long holdings are kept under single-heir succession against succession chosen from larger pools. If larger pools bring no longer keeping, the reading of those lineages as C1 is refuted, not the theorem.

### C2. Return after a gap needs a carrier that spans it.

**Statement.**

*Setting.* A web read through a pattern (Web.carrying) under the passing premise Web.ByPassing passes. A predicate `living` marks the brief carriers (members); the others are durable carriers (records, texts, kept sites). Write PresentLiving t for "some living formation carries the pattern at t".

- **(R1) No return without a spanning carrier.** If ¬ PresentLiving t, PresentLiving t' and t ≤ t', then some carrier that is not living carries the pattern at t. Moreover, by ByPassing.trace from t, a passing occurred at some step in [t, t'). This is constructive: Present t' gives Present t by ByPassing.present_of_le, and that carrier is not living.
- **(R2) Without durable carriers, a lapse is final.** If no durable carrier carries the pattern from T on, the living carriers are brief for d, and no passing occurs from T on, then nothing carries it from T + d on, and it never returns. This is ByPassing.ends_within with ByPassing.empty_stays, restricted.
- **(R3) Return happens (a witness).** One record carries the pattern at every step. Living carriers are active at steps 0–2 and 5–7, and every beginning is a passing from the record or from a living carrier. The pattern is absent from the living at steps 3 and 4 and present again at 5.
- **(R4) The content version, a join.** Where two histories agree on everything the living carriers hold at t but differ at an earlier date, no map of the living carriers' state recovers which (Courses.runs_no_restore). A carrier that retained the difference recovers it (Dephasing.joint_reversal_restores_control is the one built case).
- **(R5) The protocol instance.**
  - Extend RuleHandoff with a kept list `kept : List Rule`, appended at every proposal and kept by handoff, and with an event that adopts any kept entry by a ballot passing governance.
  - Every proposal once recorded stays adoptable after every course of handoffs.
  - In RuleHandoff as it stands, a rejected or superseded proposal leaves no trace, so adopting its content later needs a fresh proposal by a present proposer.
  - Lemma: along every run, earlier adoptions are a suffix of later ones (the lineage of a fork).

**Sayings that would read as scope or agreement** (dynamics readings):
- The Sankofa proverb and its reading (699): the can-claim "one can go back and fetch what was forgotten" is witnessed by R3, and its condition (only where something still keeps it) is R1.
- Eduyot 1:5 and 1:6 (205), on the side the purpose serves: R5, with attribution read through historical-source-binding.
- Eruvin's keeping of both houses' words (207): R5.
- The community-swarm records lines (92, 98): R3.
- The fork's lineage (101): the suffix lemma.
- Reading 2 of the version-control analogy (109): R5.
- The prunable audit (105): R4.
- The Seven Sisters (700), on its dynamics side.
- The Gītā's re-declaration (571): by R1 a return after the lapse needs a carrier outside the lapsed line. That the teacher is one is a recognition.

**Nearest records and what they lack.**
- *a-pattern-lasts-through-passing* (ByPassing.empty_stays, ends_within, present_of_le) treats all carriers alike. It never splits brief from durable carriers and never lets the living carriers lapse and return.
- *whole-persists-through-generation* has the two halves as unjoined witnesses: Immortal.immortal (a part that never ends keeps the whole with nothing arising) and Gaps.gaps (parts arise while the whole is absent between them).
- *dormancy-over-a-stretch* (Bridged.bridged, Web.late_return_finds_none) is the support analogue on one formation's own reserve, not a second carrier.
- *control-coherence-loss* (Readout.no_restore, Courses.runs_no_restore) has the content impossibility, with retention shown in one quantum fragment.
- *formed-copying-correction* repairs per site from a faithful reference and has the wall that a shared wrong source hides or causes error (CopyingCorrection.shared_wrong_source_hides_error).
- *organizational-rule-inheritance*: `proposal : Option Rule`, overwritten and cleared; handoff keeps rule, roster and adoptions only.
- *historical-source-binding* binds a packet to its source by dated controls; it does not say a control must be kept.

**Sweep.** In the record index: durable, archive (no hits), record, retained, kept record, recover, restore, return, come back, revive, reappear (no hits), gap, dormancy, reserve, bridge, forget, forgot, lost, minority, dissent, rejected (no hits), fork. I opened dormancy-over-a-stretch, control-coherence-loss, retrospective-source-binding, supported-renewal-recovery, correction-is-not-calibration, the-stock-buys-time-where-the-rebuild-draws-on-it and recoverable-mediated-change. RuleHandoff.lean's state and step were read whole. No law found splits carriers into brief and durable, or states that return after a lapse needs a spanning carrier.

**Provable, and from what.**
- R1 is a few lines from ByPassing.present_of_le and ByPassing.trace (`Becoming/PatternPassing.lean`, core).
- R2 is an instance.
- R3 is a finite web decided like PatternRelay.
- R4 is a join by recognition, with the content law already proved.
- R5 is a small extension of `RuleHandoff.lean`, by rfl and induction on runs.

The candidate is not likely false. Its value is the join of three records (rule 4) and the split of carriers; the Lean is small.

*Where it holds and where it fails.* R1 holds wherever every beginning is a passing. It fails where a pattern begins again with no passing: independent reinvention, two courts reaching the same ruling unaided. There the passing premise is not met, and a return without a spanning carrier is possible. Where the durable carrier is itself wrong at a site, the return brings the error back (the shared-wrong-source wall). That is why attribution (Eduyot 1:6) matters to a later reader: knowing the source is what lets the reader weigh it.

**What would count against it.** In Lean, nothing beyond a mistake in R1's three-line proof. As a recognition: an actual tradition shown to have lost a practice from every living carrier and every record, then to have it back by transmission rather than reinvention. That would show a carrier was missed, or that the passing premise fails for that case.

### C3. Copies of copies drift with the length of the chain; copies of a kept source drift by one step.

**Statement.**

*Setting.* An alphabet with decidable equality. Copying.defects counts the differing sites over the common length. All words have one length n.

- **(D1) Triangle.** defects t c ≤ defects t b + defects b c.
- **(D2) Chain bound.** For a chain c₀ = t with defects cᵢ cᵢ₊₁ ≤ e for i < k: defects t c_k ≤ k·e.
- **(D3) The bound is attained.** For an alphabet with two distinct tokens and k·e ≤ n, some chain has every step at exactly e defects and defects t c_k = k·e.
- **(D4) Star.** If each cᵢ is copied from the kept t with ≤ e defects, then defects t cᵢ ≤ e for every i. A scan of all sites against t, with pool and support sufficient, takes any cᵢ to t (Copying.scan_le, inspect_matches_iff, defects_zero_iff).
- **(D5) Wall.** A kept source wrong at a site passes that error to every star copy and every correction (shared_wrong_source_hides_error).

D1 fails for unequal lengths, because defects counts only the common length, so equal length is a premise.

**Sayings that would read as scope.**
- The generic reading of Gītā 4.2 (loss along a long *paramparā*): the can-claim is witnessed by D3.
- 一代不如一代 on a fidelity reading: the always-claim fails by D4 for star transmission.
- Sankofa's return to the source: D4.
- 述而不作，信而好古 as a star architecture: a recognition.

**Nearest records.**
- *formed-copying-correction* (Copying.defects, inspect_le_iff, scan_le) is one copy against one template, with no composition over a chain.
- *mutation-and-the-balance-it-sets* gives a population share under one-way loss, not per-copy fidelity.
- *inherited-structural-copying* and *formed-contacts-change-copying-fidelity* concern single successors.
- *Propagation.gap_triangle* is a triangle for natural gaps, not for defects.

**Sweep.** Record index: copy of a copy, copies of copies, chain of cop, successive cop, accumulat (no hits). Lean: theorem names with defects or triangle (found defects_self, defects_fix, defects_break, defects_beyond, defects_zero_iff, Propagation.gap_triangle, CircleAggregation.triangle_same; none a triangle for defects).

**Provable.** D1 by induction over the three lists. D2 by induction on k. D3 by a built chain. D4 from D1, plus the existing scan laws. The home is `Becoming/Copying.lean` (core).

**What would count against it.** In Lean, nothing: it is a metric fact. As a recognition, a copying tradition with long chains whose variants do not accumulate would count against reading it as a chain. Such a tradition would most likely be one that corrects against a common kept reference, a recitation community or a master copy, which is a star by another name.

### C4. The next spell's support needs giving in this one (the forward form), with the cost side open.

**Statement.**

*Premises.* As in Flow.gain_given_by_recent_gainer: balance, only active formations give, activity needs support, requirements never loosen, and no formation is supported at K+1 consecutive steps.

- **(F1) Forward form.** For every S: if at every step u with S ≤ u < S+K no present supported formation gives a positive amount to any condition, then no formation is supported at S+K. The proof is constructive, since the conclusion is a negation. A formation supported at S+K, by the brief premise and comes_within_not_not, cannot be refuted to have gained support at some u in the window, and by gain_given_by_supported_at that gain cannot be refuted to have a supported giver at u.
- **(F2) Cost, a hypothesis, open.** It needs a further premise that what a giver gives at u is drawn from its own level, the giver being a relatum read as a condition (life-as-condition-of-life). Under that premise, every support at S+K is paid by a fall in a recent giver's own level within the window.

**Sayings.** 来年衣食在今年艱難 (751) would read as scope on F1. 今年衣食在昨年産業 (750) is already the case law's backward form, read through a recognition.

**Nearest.**
- *support-passed-on*: the backward form, up to double negation. F1 is one composition from it.
- *a-pattern-lasts-through-passing* (ByPassing.ends_within): the same shape for patterns.
- *dormancy-over-a-stretch* (Web.ends_within_on).
- *what-giving-that-waits-draws-on*: a gift can bring support beyond what it draws on the giver, by need asymmetry or outside renewal, which is the counter-situation to F2.

**Sweep.** Record index: renew, giving, support, spell, keeping, horizon. Opened what-decides-giving-against-keeping-on-a-flow, keeping-forgoes-the-renewal-at-the-need, valuing-what-is-left-at-the-horizon, horizon-optima-hold-the-greatest-renewal and what-self-concern-alone-ranks. A read of 20 November recorded giving out of the giver's own standing only in built examples (Handover, the kind relay, Cycle). That was not re-checked here.

**Provable.** F1 yes, in `Becoming/Admission.lean`. It is close to a restatement, and its value is the direction a reader asks about. F2 holds only under its added premise. It is false wherever renewal comes from outside the giver (sun and rain on Ninomiya's fields), and there the cost of later support falls on no present giver. Its situationality is exactly the split in what-giving-that-waits-draws-on.

**What would count against F2.** A balanced flow meeting the draw-from-self premise in which a formation is supported at S+K while no giver's level fell in the window.

---

## 4. What stays a value

These belong to the open offer (生生), not to the laws, and are kept here so they are not lost:
- **Honour of the source.** Love of and trust in antiquity, and modesty about one's own making (述而不作，信而好古, 87). Remembering the ancestor and cultivating his virtue as a duty, with blessing sought by oneself (354). King Wen as the model to follow (394).
- **The duty to take up what is received.** The daily question whether one has practised what was handed on (88). Aristotle's "just", with its praise (450).
- **Standing given to more than the ruling.** Both houses' words as words of the living God while the ruling follows Hillel (207). Humility, and teaching the rival first, as the ground of Beit Hillel's merit (207, 13b:11). The individual's words kept for a later court and for a later claimant (205).
- **Return is permitted and worthy.** It is not taboo to go back for what you forgot (699). Retrieval as a task for those building a future (699).
- **Authority given to a teaching.** The dhamma and vinaya as teacher after the teacher (300).
- **Praise and lament across generations.** Praise of the pupil who surpasses (38) and the lament that each generation falls short (37). The Mandate of Heaven as the ground of rise and fall (353).
- **Gratitude that pays forward.** Ninomiya's 報徳: this year's people owe next year's people the hardship that feeds them (750, 751). Worth begetting worth as the meaning of 生生不息 in a city (152).
- **The custodians' choice to pass on.** The Elders' choice to share the songlines so that the connection of story and Country reaches later generations (700).
- **What a habitat owes those it changes.** These are the design norms of the community and runtime lines:
  - no silent mind-edits (54);
  - consent records even for the founder's agent (100);
  - suggestion is not permission (111);
  - models propose and the runtime commits (52);
  - delegated authority as standing (90);
  - shared entitlements not duplicated by forks (93);
  - every expansion keeps the community able to change what it built (95);
  - a fork without continuing control (101);
  - learned strategies checked before reuse (96);
  - no layer exempt from redesign (97);
  - history kept through retirement (98).
- **The demand to pass oneself on whole.** The narrative that makes the next agent behave just like the sender (53).
- **The elders' counsel to live on the ridge** between too little and too much (785).

---

## 5. My reading in one paragraph

The laws see passing on as a step: a handoff keeps the rule, an exposure and a faithful reconstruction carry a procedure, a descent carries a dependence within δ, a cohort's best rises or falls by one. They prove what one step keeps and, over many steps, where a run *ends*. What the traditions hold is about the whole run of a line, and four things in it are not yet seen. The first is keeping *all along*: a mandate, a house or a teaching is lost at its first fall, not at its endpoint. At the tie the endpoint laws give one half while nothing is kept. The second is the difference between what passes by record (title, rule, holding) and what must be reconstructed in each carrier (capacity, practice, virtue): renewal outweighing loss is the only thing that gives the record's holding a positive chance to last, and a margin only delays the loss. The third is the durable carriers, the minority's words, the archive, the songline, the bird looking back, which let a line return to what its living members dropped. The laws treat all carriers alike and never let the living lapse and come back. The fourth is the giver's cost, present hardship for a receiver who will never repay. The laws put costs on a supply, never on the giver's own standing. The values stay values (who merits the ruling, whether going back is permitted, what we owe the next year). The *shape* of passing on that the traditions share is dynamics the Lean can reach: first passage on the PassingOn walk (C1), carriers split into brief and durable (C2), chains against stars (C3), and the forward reading of support (C4).
