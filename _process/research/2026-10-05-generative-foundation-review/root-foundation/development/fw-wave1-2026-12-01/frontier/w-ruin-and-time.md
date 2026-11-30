# The frontier of wisdom: `w-ruin-and-time` (row WS, 1 December 2026)

Reader: one Claude session (Opus), read only, following `tmp/frontier-2026-12-01/BRIEF.md`. Input: the 36 links in `data/w-ruin-and-time.jsonl`, which are 26 divergence, 7 scope and 3 contrary-reading links over 35 sayings (`s-economics-wamo-rational-ruin` has two links). I read each case record whole through `wisdom.packet_record`, and I read the Lean where a record's words left the matter open (`RuinAndTime.lean`, `Optimum.lean` around `reread_deadline_iff`, `Reserve.lean` around `late_return_finds_none` and `Bridged`, `ConditionalWeights.lean` around `fallsWithin`, `PacedStock.lean` around `threePhase_hold_widens_viability`). Every candidate law below is a hypothesis to be proved, not a result. The numbers I give for the candidates were computed here in Python and are not Lean.

The node was named by row WD on 29 November ([his words](../../../../../../../sources/15-codex-theory-conversations/2026-11-29-six-core-wisdoms-onto-the-map.md); coverage at `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/wisdom-domains-2026-11-29/COVERAGE.md` §1): "under multiplied stakes a policy that maximizes expected wealth is ruined on almost every course while the mean still grows". Row WD then built `RuinAndTime` (record `mean-and-typical-growth-on-a-course`), and that record carries most of the node.

---

## 1. The wisdom, as the traditions hold it

The links hold four claims about the dynamics. Each is given in plain words first and then in the map's terms.

### Claim 1. Putting everything at stake ends you in time, and holding something back keeps you going. What grows on average is not what you live through.

*Plain.* Whoever stakes the whole is ruined as soon as one loss comes, and given enough rounds a loss does come. Whoever keeps back a part is never wiped out. The average of the bold can rise while almost every bold course ends.

*Map.* Take a course of multiplied stakes on independent draws, where zero is final (an absorbing zero). The even-money all-in stake survives only on all-win courses, of weight pⁿ out of Sⁿ (`RuinAndTime.allIn`). A stake below the whole keeps wealth positive on every finite course (`survives`). All-in uniquely maximizes the weighted endpoint sum (`mean_max_n`), but whatever the means, the larger geometric block wins on a share tending to one (`typical_order`, `bet_hedging`, `kelly_ahead`). A block below holding ends below every fixed fraction of the start while the mean grows (`below_every_fraction`). For a cap rather than a zero: a part's gifts beyond the margin to the cap close the band (`Flow.fitsBand_iff_within_margins_at`).

*Held by:*
- `s-greek-thucydides-melos-hope` (grc, Greek historiography, line 526): a venture from abundance hurts but does not ruin, and those who put their all on it see it truly only when ruined.
- `s-economics-irreplaceable-stake` (eng, practical risk, line 117; an independent dated witness for this wording is still owed): "never stake what you cannot lose".
- `s-chinese-reserve-room` (cmn, proverbial, line 83): 留有餘地 (leave room to spare).
- `s-chinese-stop-peril` (lzh, Daoist, 老子 44, line 86): 知止不殆，可以長久 (know when to stop and you are not imperilled; you can last long). The sentence before it in the chapter, 多藏必厚亡 (much hoarding must lose heavily), is another claim.
- `s-indian-kural-axle` (tam, Kural 475, line 630): even peacock feathers break the axle when piled in excess. This is the cap form.
- `s-science-bet-hedging` (eng, ecology, line 153): lower in mean, faster in typical growth.
- `s-economics-stocks-always-rise` (eng, line 27): the maxim, which Faber quotes in order to deny it.

*Variants and conflicts:*
- `s-roman-turnus-fortune` (lat, Aeneid 10.284, line 29): *audentis Fortuna iuuat* (fortune helps the bold). Read by the mean, it agrees with all-in. Read by the typical course, it is denied.
- `s-economics-discounted-mean-rule` (eng, line 28): the mean-maximizing rule, which Markowitz states in order to reject it.
- `s-ai-alignment-asc-horizon-and-slack` (eng, line 41): "the reward for winning is the obligation to keep winning". Its tradition holds that a race leaves the winner no reserve, so this conflicts with keeping back. It is contrary-read by `Optimum.InTurn.Stopping.perfect_keeps`.
- `s-economics-wamo-rational-ruin` (eng, line 119): "if I don't pollute the river, my competitor will". Here the race forbids restraint.

So the traditions agree on keeping back, and the race lines say why actual drawers often cannot.

### Claim 2. A reserve, laid up in plenty or spread among others, carries you through the lean stretch. It defers the end and does not escape it, and support that returns after the reserve is spent finds no one.

*Map.*
- A carried reserve lets a formation be active, while unsupported, at most as often as the reserve (`Web.Carries.lasts`, `active_not_recurring`).
- A held condition can be the reserve (`Flow.carries_of_held`).
- A reserve spanning the gap bridges it (`Bridged.bridged`, a witness).
- A return later than a decaying reserve finds none (`Web.late_return_finds_none`).
- A balanced level m above a need reaches it within n steps on at most n·p·q/m² of the weight (`ConditionalWeights.fallsWithin_bound`).
- A stock buys time under a cut exactly where the rebuild draws on it (`ReaderRebuilding`).

*Held by:*
- `s-abrahamic-q-joseph` (arb, Qur'an 12:47–49, line 228): lay up in the seven good years, left in the ear, all but the little you eat. 12:48 adds that the hard years will eat it, "but a little of what you keep (تُحْصِنُونَ)".
- `s-chinese-hanshu-likui-grain` (lzh, 漢書 食貨志, line 390): 取有餘以補不足 (take from the surplus to make up the shortfall), a store across years that keeps the price from rising in famine.
- `s-chinese-reserve-room` (line 83).
- `s-science-archearth-persists-at-first` (eng, line 149): vegetation persists at first under a deck.
- `s-ai-alignment-ma-slack` (eng, line 60): "slack is what the advantage runs on". This is the same reserve seen from the side that drains it.

*Variant (spread, not stored):*
- `s-african-wiessner-hxaro` (eng ethnography of the Ju/'hoansi, line 698): gift partnerships give a household access to another's place when its own shortage is local.
- `s-philosophy-sspiral-sample-size-hedge` (eng, line 145): split into independent units, "like cells … or city states", so that when some collapse others replace them.

These two hold the reserve across places or units whose bad draws do not coincide, not across time. No law of the stock yet states this variant (candidate 2).

*Conflict within the claim:* Joseph's counsel and Li Kui's store treat a well-sized store as sufficient. The exit law says a store against balanced fluctuation is spent in time (candidate 1), so sufficiency holds only for a known stretch (Joseph's seven years) or with a favourable intake.

### Claim 3. The turn must come before the point of no return. Delay is paid out of the margin, late correction is no correction, and the new must stand before the old falls.

*Map:*
- `NoReturnAt.recoverable_iff` and `Web.readableInTime_iff`.
- `Optimum.reread_deadline_iff`: the need is kept exactly where the switch at T comes with m + T(k − r) ≤ x₀.
- `PacedStock.threePhase_hold_widens_viability`: floor + dFast + (lag − 1)·dHold + dGate ≤ res₀, exactly.
- `EndogenousDetectionRace.race_in_time` and `race_late_after_registration`.
- `RegimeTransition.positive_seed_finite_landing` and `zero_seed_never_lands`.
- `Web.late_return_finds_none`.

*Held by:*
- `s-ai-alignment-asc-latency-window` (formula, line 44): τ_eval + τ_decide + τ_reverse < T_irreversible.
- `s-ai-alignment-zhishan-pacing-invariant` (cmn, line 67): 纠偏必须快于伤害 (correction must be faster than harm).
- `s-ai-alignment-asc-transition-path` (eng, line 49).
- `s-philosophy-sspiral-point-of-no-return` (eng, line 143).
- `s-economics-fork-build-alongside-hold-window` (eng, line 112): build the new alongside the old before it collapses.
- `s-chinese-sima-guang-acquired-habits` (lzh, 訓儉示康, line 382): 由儉入奢易，由奢入儉難 (from thrift into luxury is easy, from luxury back to thrift is hard). This is the asymmetry that makes a late turn dear.
- `s-cybernetics-sty-no-cached-allow` (eng, line 104): a reading passed before a change goes stale.

Most of these lines are the project's own corpus (lines 44, 49, 67, 104, 112, 143). Of the traditions, Sima Guang and Laozi 44 (知止) hold the claim.

### Claim 4. Who and what time a choice spans decides whether it drains its base. A race for position or a short horizon draws everything.

*Map:*
- Over a horizon, every optimum of an order rising with the draw holds a level of greatest renewal and leaves nothing (`Optimum.frontier_holds`).
- Valuing what is left changes which optima there are (`frontier_holds_left`).
- A weighting falling faster than renewal ends the base (`a-weighting-faster-than-renewal-ends-the-base`).
- A race for position draws everything where what stands from nothing is least (`position_perfect_draws`).

*Held by:*
- `s-indigenous-parker-unborn` (eng/Haudenosaunee, line 674): "the unborn of the future Nation".
- `s-indigenous-onondaga-seventh-generation` (line 675).
- `s-ai-alignment-asc-instrumental-convergence-a-frame` (cmn, line 43): 当只诸于物，则instrumental convergence (when attention rests only on 物, instrumental convergence follows).
- `s-ai-alignment-zhishan-irreversible-closure-priority` (eng, line 65).
- `s-ai-alignment-asc-self-interest-selfishness` (48), `s-ai-alignment-asc-positional-residual` (46), `s-economics-wamo-rational-ruin` (119) and `s-philosophy-drives-dimensional-collapse` (123): a short reward window flattens what unfolds over long time.
- `s-indigenous-whyte-kinship-time` (703): time told by changes in relations of responsibility.

This claim is held mostly as a duty, not as a statement of dynamics (section 4).

*At the node's edge* (linked here but carrying other wisdoms): `s-buddhist-agama-end-of-succession` (passing on, 滅於相續), `s-ai-alignment-ma-vs-instrumental-convergence` and `s-ai-alignment-asc-optimization-spends-slack` (training and evaluation).

---

## 2. The surplus of each divergence link

Letters: V means a value, duty, demand or name. R means a recognition. D means a claim about the dynamics that the case laws do not prove. W means the wrong law: another record states the matter.

1. **`s-abrahamic-q-joseph`**: **V, R, W.**
   - V: فَذَرُوهُ is an imperative.
   - R: that seven hard years will come is a foretelling; that leaving grain in the ear slows its decay is a fact about grain that supplies `Web.Decays`.
   - W: the bridging, a store sized to a gap carrying through it until support returns, is in `dormancy-over-a-stretch` (`Bridged.bridged`, `late_return_finds_none`), not in the case record, whose DNS says it does not cover a reserve bridging to returning support. "A little of what you keep" (12:48), a seed held back, is `Optimum.gated_stays_below` (a gated level drawn below its need stays below).
   - No D is left for the stated seven-and-seven stretch.
2. **`s-african-wiessner-hxaro`**: **D, W, R.**
   - D: under reading 2, a tie that opens another's place carries partners through shortages that do not strike every place at once. No record states the worth of spreading across independent draws (candidate 2).
   - W: that delayed gifts keep the tie is in `giving-that-waits-on-giving` (with memory one, withholding ends all giving it reaches) and `mutual-giving-after-a-breach`.
   - R: that the Ju/'hoansi meet the premises.
3. **`s-ai-alignment-ma-slack`**: **W.**
   - Reading 1 (the advantage lasts while the slack lasts, then the endgames) is stated by `the-verdict-on-a-kind-at-the-horizon-and-in-the-system`. In `SelectionHorizon`, drawing is favoured in the group at every step before the crossing, the crossing comes within `crossingBound`, and at it the whole selects against drawing or every group ends.
   - `when-success-spends-its-reserve` adds that success empties its reserve by a computed step.
   - A small D is left: "fastest growth" compares growth rates across strategies, which `SelectionHorizon` does not rank.
4. **`s-ai-alignment-ma-vs-instrumental-convergence`**: **D** (off this node). The hardening of a means into a terminal goal is a change in what is aimed at, and no record states it. It belongs to the training and capture laws.
5. **`s-ai-alignment-asc-latency-window`**: **W.**
   - Under reading 1, with the reversal complete at T = τ_e + τ_d + τ_r and a constant overdraw k > r before it, `Optimum.reread_deadline_iff` gives the need kept exactly where m + T(k − r) ≤ x₀. That is T < T_irr, with T_irr = ⌊(x₀ − m)/(k − r)⌋ + 1, the first step below the need. This is the paper's inequality.
   - `PacedStock.threePhase_hold_widens_viability` gives the same budget with a different drain in each phase, exactly (iff).
   - Reading 2 is a case of the existing link's record. Both readings meet a law, so with the right cases the link would no longer need divergence.
6. **`s-ai-alignment-asc-optimization-spends-slack`**: **W, D.**
   - W: evaluators bent by the course they evaluate are stated in `readers-drawn-from-the-selected`, `the-lock-draws-its-readers-out` (readers of a loss are removed by it and not readmitted) and `shaping-read-by-readers-drawn-from-the-selected`. Whether these readers are "evaluation" as the paper means it should be judged by a reader who did not write this report.
   - D: updates aimed at another objective bending the evaluator's values remain unstated (off this node).
7. **`s-ai-alignment-asc-positional-residual`**: **V, R, D.**
   - V: a held preference for position.
   - R: that actual actors hold it.
   - D (off this node): how arguments move a chooser.
8. **`s-ai-alignment-asc-self-interest-selfishness`**: **V.** 自私 as blame. The states are proved (`Flow.joint_keeps`, `Flow.joint_excess_ends`).
9. **`s-ai-alignment-zhishan-irreversible-closure-priority`**: **V, W, D.**
   - V: the lexical priority, that no ordinary gain compensates.
   - W: that the loss is irreversible, so no later gain restores what it ended, is stated by `Run.not_possible_returns` and `Web.late_return_finds_none`.
   - D (off this node): that the meta-capacities are conditions of judging benefit and harm. This is chapter 07 §1's territory (evaluation with respect to a reference).
10. **`s-ai-alignment-zhishan-pacing-invariant`**: **V, W.**
    - V: an invariant set as a standard; 举证责任 (burden of proof) is a duty.
    - W: "faster than harm" as a rate comparison is `reread_deadline_iff`, under which the turn must come within (x₀ − m)/(k − r) steps. Its ground (late correction is no correction) is proved by `NoReturnAt.recoverable_iff` and `Web.too_late_of_alike`.
11. **`s-buddhist-agama-end-of-succession`**: **V, R.**
    - V: 是名苦邊 (this is called the end of suffering) is a naming.
    - R: that 苦 is the pattern the succession carries.
    - The ending is proved (`Web.ByPassing.ends_within`). The link sits at the node's edge.
12. **`s-chinese-stop-peril`**: **V.** 辱 (disgrace) is a loss of standing, a name of praise and blame. 知止不殆，可以長久 and its join are proved (`Web.course_kept_iff` and `course_lost_iff`).
13. **`s-chinese-hanshu-likui-grain`**: **D, W, V/R.**
    - D: a two-sided store across years, inflow from surplus and outflow to shortfall, of finite size against balanced harvests, is emptied or overfilled in time. Only the upper bound on how fast is in the stock (candidate 1).
    - W (partly): `exit-from-a-margin` states the store's time scale from above (at most n·p·q/m² spent within n).
    - V or R: if 以 is read as purpose, a practice; that the people do not scatter is a recognition.
14. **`s-chinese-reserve-room`**: **V, W, D.**
    - V: counsel.
    - W: for staking, the record `mean-and-typical-growth-on-a-course` states it. A stake below the whole survives every course, and Kelly keeps 2q of c back and is ahead of each other fixed stake on a share tending to one. For options, `what-a-course-keeps-reachable` states it.
    - D: that room against balanced fluctuation buys time of order m², not safety (candidate 1).
15. **`s-cybernetics-sty-no-cached-allow`**: **V.** A design law set as absolute. Why a stale certificate fails is proved (`TemporalInspection`).
16. **`s-economics-fork-build-alongside-hold-window`**: **W, R, D.**
    - W: the implied claim that taking the old down first falls into chaos is, for dependents, `Web.late_return_finds_none`. A support gap longer than a dependent's reserve ends it, and the support that returns finds none.
    - "Alongside" is partly `RegimeTransition.zero_seed_never_lands` and `positive_seed_finite_landing`: the new must already hold a positive share, and the old stock must cover the landing time (`supported_finite_transition`). Whether that reading of "alongside" is the speaker's is R.
    - D: two systems run side by side with a handoff between them. No record has the second system as a formation of its own.
17. **`s-economics-discounted-mean-rule`**: **R, V.** What investors maximize (R) or should maximize (V). The rule's outcome (all-in, ruined off the all-win courses) is proved.
18. **`s-economics-irreplaceable-stake`**: **V, D.**
    - V: a prohibition.
    - D: what you cannot lose, held at a finite margin above a floor, is lost in time under balanced or adverse play, and is kept with a share bounded away from one only under favourable play. For the floor zero with all-in this is `allIn`. For a positive floor, `no_uniform_floor` and the DNS "a positive reserve can leave wealth below any prescribed positive floor" name the gap (candidates 1 and 3).
19. **`s-economics-wamo-rational-ruin`** (link to `the-rest-outruns-the-renewal`): **V, D.**
    - V: "so I must pollute" grounds a practice.
    - D (off this node): "he will out-price me", that restraint loses market share to drawers, since the record has no prices. The nearest records are `what-a-rise-draws-from-beyond` (`Flow.share_not_against`) and `relative-position-is-zero-sum`.
20. **`s-greek-thucydides-melos-hope`**: **V, D, W.**
    - V: the permission reading.
    - D (off the map's quantities): hope as "danger's comforter", a reading that moves a chooser's stake.
    - W: the other side, seeing hope truly "only when they are ruined", is a loss read only once it has happened (`Web.too_late_of_own`).
    - The stake side is proved (`survives`, `allIn`), but only for proportional stakes (candidate 1 maps where abundance fails).
21. **`s-indigenous-whyte-kinship-time`**: **R, V.**
    - R: that climate history is a history of changing relations of responsibility.
    - V: the responsibilities and the repair of consent.
    - The step index from own exchanges is proved. I found no dynamics claim left.
22. **`s-indigenous-parker-unborn`**: **V.** A charge laid on chiefs.
23. **`s-indigenous-onondaga-seventh-generation`**: **V, W.**
    - V: the responsibility.
    - W: the dynamics of a decision's span (how far its weighting reaches) are in `a-weighting-faster-than-renewal-ends-the-base` and `keeping-forgoes-the-renewal-at-the-need`, which grows with the horizon.
24. **`s-philosophy-drives-dimensional-collapse`**: **R, W, D.**
    - R: that engagement optimization reads only those measures.
    - W: such a training does not tell apart what the measures lump (`Training.trained_alike_iff`). Before a crossing, a group's selection favours the drawing kind over the holding kind whose worth shows only later (`SelectionHorizon.selected_draw_ends`).
    - D: that long-unfolding attractors cease to exist as attractors, a claim about attractor structure under projection that no record states.
25. **`s-philosophy-sspiral-sample-size-hedge`**: **D, V.**
    - D: independent units that replace one another survive where coupled ones end together (candidate 2).
    - V: under the purpose reading, a practice.
26. **`s-roman-turnus-fortune`**: **V, R.** *iuuat* (helps) is evaluative, and which measure of success Turnus means is the reader's to supply. Under each measure the dynamics are proved.

*Tally.*
- D on this node: 13, 14, 18 and 25, with 2 as an independent fourth line.
- D off this node: 4, 6, 7, 9, 19, 20 and 24.
- W: 1, 2, 3, 5, 6, 9, 10, 14, 16, 20, 23 and 24.

Links 3 and 5 are W with no surplus left of the claim they were read for. They would read as scope or agreement against the named records, so they should be re-read under them.

---

## 3. Candidate laws

I give three. I considered a fourth: a general bridging law, that a reserve at least each support gap, refilled between gaps, carries a formation without end. It turns out to be stated already in substance. `Lasting.lasts_iff_ladder` says a start lasts n steps exactly when a ladder holds it, `Lasting.kernel_iff_lasts` gives every horizon, and `Bridged.bridged` and `late_return_finds_none` give its two sides. So it is not a frontier, and Joseph's link is W, not D.

### Candidate 1. A balanced level is ruined in time while its mean is kept.

*Statement* (hypothesis). These are Typicality's courses at p = q = 1 (each step raises the level by one or lowers it by one, with equal weight), and `ConditionalWeights.fallsWithin 1 1 m` is the event that a level starting m above a need reaches it at some step.

(a) **Reflection, exact.** For every m ≥ 1 and n, the courses of n steps on which the level never reaches the need are exactly as many as the courses whose endpoint stands, relative to the start, in (−m, m]:
`mass (courses n) (weight 1 1) (not ∘ fallsWithin 1 1 m) = mass (courses n) (weight 1 1) (fun w => −m < ahead w − behind w ≤ m)`.

(b) **Ruin in time.** For every m and r there is an N such that for every n ≥ N:
`r · mass (courses n) (weight 1 1) (not ∘ fallsWithin 1 1 m) < 2ⁿ`.
By (a) the count is at most m·C(n, ⌊n/2⌋). Since C(2k, k)²·(3k + 1) ≤ 16ᵏ, which follows by induction (the step reduces to 48k³ + 112k² + 76k + 16 ≤ 48k³ + 112k² + 80k + 16), N = 2⌈(r²m²)/3⌉ + 2 suffices.

(c) **Mean kept.** The level stopped at the need, summed over the courses of n steps with weight 1 each, is m·2ⁿ at every n. The mean is unchanged while the share still standing tends to zero: it is carried by fewer and higher courses.

(d) **The margin's worth by drift.** The same ±1 steps with weights p > q. The share of courses reaching the need from m at some step within any horizon is at most (q/p)ᵐ. With p < q it tends to one. So a margin buys safety exponentially in m where play is favourable. Where play is balanced it buys only time, of order m², bracketed by `fallsWithin_bound` from above and (b) from below.

(e) **Two-sided band** (the Li Kui store). A level held in a band of width B by a store that takes in surplus and gives out shortfall, under balanced draws, leaves the band (store empty or full) on a share tending to one. This follows from (b) applied at each wall.

*Computed here* (exhaustive over courses, Python):

| m | n | courses never reaching the need | of 2ⁿ | bound m·C(n, n/2) |
|---|---|---|---|---|
| 1 | 16 | 12870 | 65536 | 12870 (equal) |
| 3 | 16 | 35750 | 65536 | 38610 |

The identity (a) holds at every n ≤ 16, m ≤ 3. Part (c) holds at m = 3 for every n ≤ 11. For (d) at p = 2, q = 1, the shares reaching the need within 14 steps are 0.483, 0.230 and 0.104 for m = 1, 2, 3, below (1/2)ᵐ.

*Sayings that would then read as scope or agreement:*
- **`s-economics-irreplaceable-stake`**, its dynamic side: a floor held at a finite margin is reached in time under balanced or adverse play. The prohibition stays V, so the link stays divergence.
- **`s-chinese-hanshu-likui-grain`**, its store side, by (e) with (d): a store regulating balanced harvests lasts on the order of its size squared, and indefinitely only with a favourable intake.
- **`s-chinese-reserve-room`**, its time side.
- **`s-greek-thucydides-melos-hope`**, mapped. "From abundance … not ruin" holds for proportional stakes (`survives`) under any play. For fixed-size stakes it holds with a share at least 1 − (q/p)ᵐ under favourable play, and fails, as an always-claim, under balanced play, where abundance only defers. That makes it contrary-read under (b) when the venture is a fixed amount a round.

*Nearest records and what they lack:*
- `exit-from-a-margin`: only the upper bound n·p·q/m². Its DNS reads "That a level leaves every margin in time: a balanced walk recurs, which is not proved here", and `ConditionalWeights.lean` line 107 says the same.
- `reserve-defers-ending`: deterministic, and only for "unsupported from some step on".
- `mean-and-typical-growth-on-a-course`: multiplicative. `below_every_fraction` needs a strict block gap. `fraction_without_gap` covers only u = d = c, the trivial case, and says nothing of a log-balanced stake's running minimum.
- `expected-dissipation-and-the-sublevel-exit-bound`: gives Ville's bound (reals, `ConstructiveSynthesis.StochasticDissipativity`). That is the tool for (d), not its statement.

*Sweep.*
- Records searched (`git grep -il` over `theories/becoming/results/records/*.json`): ruin, absorb, recur, point of no return, slack, granary / buffer / carry-over, refill / replenish, returning support / bridges, drawdown, maximal inequality, anytime, ville / supermartingale, horizon. I opened `exit-from-a-margin`, `typicality-by-counting`, `expected-dissipation-and-the-sublevel-exit-bound`, `dormancy-over-a-stretch`, `the-stock-buys-time-where-the-rebuild-draws-on-it`, `when-success-spends-its-reserve` and `margin-of-a-regime`.
- Lean: `grep -rl` over `lean/becoming/Becoming` for reflection principle, ballot, centralBinom / central binomial and recurrent. The only hits were the comment in `ConditionalWeights.lean` that names recurrence as unproved, and unrelated ballots in `JudgingTogether` and `RuleHandoff`.
- No record I found states (a), (b), (c) or (e). (d) is not stated either, but it is an application of the existing Ville bound.

*Provable?* Yes, I expect so, with 0 axioms in counts.
- (a) is the reflection principle: a bijection on `List Bool` that flips the steps after the first time the level reaches the need. It is the one new piece of combinatorics.
- (b) follows from (a) and the central-binomial inequality, an elementary induction.
- (c) is an induction pairing each course's two extensions, as `adaptive_total` does.
- (d) applies `stochastic_sublevel_exit_bound` to the storage (q/p)^(level − start) (a martingale), or a counting maximal form of it.
- The general balanced form (steps +q and −p with weights p and q, as in `exit-from-a-margin`) is also true (a mean-zero walk on a line recurs), but its proof is not a reflection. I would hold it to a second stage.
- It would extend `ConditionalWeights` or sit as a leaf beside `RuinAndTime`. The classical sources, from memory and not checked here, are Feller vol. 1, ch. III (reflection) and ch. XIV (gambler's ruin).

*What would count against it:* a single (m, n) at which the count in (a) differs, or a balanced course family in which the never-reaching share stays above some fixed positive fraction as n grows. Neither appears at n ≤ 16. As a reading of actual stores, the defeater is a store whose intake is not balanced (Li Kui's graded buying may give it a favourable drift, the case of (d)), or whose shocks are not independent.

### Candidate 2. Spreading across independent draws: pooling defers ruin geometrically in the number pooled and raises typical growth. On shared draws it does nothing.

*Statement* (hypothesis). Take n bearers. At each step each bearer draws win or lose independently with natural weights p and q (a step is an n-tuple, weighted by the product; `ConditionalWeights.mass_meetsEach` gives products over any finite alphabet). Alone, a bearer multiplies its holding by u on a win and d on a loss. A pooled group splits its total equally after every step, so each member multiplies by (k·u + (n − k)·d)/n when k of the n win.

(i) **Mean unchanged.** The pooled member's weighted endpoint sum equals the lone bearer's, (p·u + q·d)ᵀ per unit of weight, at every horizon T.

(ii) **Ruin deferred, not escaped.** With d = 0 (a loss ends a lone bearer), the pooled group's wealth is positive at T exactly on the courses in which at every step at least one member wins. That mass is (Sⁿ − qⁿ)ᵀ out of S^(nT), against pᵀ·S^((n−1)T) for a lone bearer. So the per-step ruin share falls from q/S to (q/S)ⁿ, but a positive share of all-at-once loss still ends the group in time. On copied draws (every member draws the same at each step) the pooled and the lone survive on the same courses (compare `SurvivingDraws.copied_does_not_decay`).

(iii) **Typical growth raised.** With u ≠ d both positive and pq > 0, the pooled member's geometric block, Πₖ (k·u + (n − k)·d)^(C(n,k)·pᵏ·q^(n−k)), exceeds nᴺ·G(u, d)^(S^(n−1)), the lone block over the same draws (N the total weight Sⁿ). This is weighted AM–GM, with equality exactly where u = d or pq = 0. So the pooled member is ahead of the lone bearer on a share of courses tending to one, by a finite-alphabet `typical_order`.

(iv) **The sign can turn.** There are factors at which the lone bearer's block is below holding (it ends below every fraction, `below_every_fraction`) while the pooled member's block is above holding.

Witness: (u, d, c) = (15, 6, 10) at p = q = 1, the record's own example.
- Lone: 15·6 = 90 < 100, a typical factor of 0.9487 a step.
- n = 2: still below (0.998).
- n = 3: members' factors 18, 27, 36 and 45 thirtieths with weights 1, 3, 3, 1. The block is 6·9³·12³·15 = 113,374,080 > 10⁸, a typical factor of 1.0158 a step.
- The same stake that ruins each bearer alone grows typically once three independent bearers pool.

*Sayings that would then read as scope or agreement:*
- **`s-african-wiessner-hxaro`**: under reading 2, the joint "the tie opens another's place, so partners pass through local shortages" becomes a case of (ii) and (iii), with `giving-that-waits-on-giving` for how the tie is kept. Both readings would then reach scope, and the link would leave divergence unless a value is found.
- **`s-philosophy-sspiral-sample-size-hedge`**: the can-claim, that with independent units that replace one another collapse is not inevitable, gets a witness from (ii) for every finite horizon. As an always-claim ("not inevitable" without end) it is contrary-read by (ii)'s deferral. The situationality is exact: it is escaped only where the weight of all-at-once loss is zero.
- **`s-science-bet-hedging`** gains a spatial twin, and stays scope.

*Nearest records and what they lack:*
- `mean-and-typical-growth-on-a-course`: one bearer, and two types on one shared course. Its DNS notes that copying a draw changes the all-in survival share, but it has no several bearers on independent draws and no transfer between them.
- `groups-whose-conditions-are-coupled`: deterministic. Groups on one coupled family end together and ending selects between families, but it gives no share of courses in which independent groups end together.
- `odd-jury-error`: the same independence-against-copying pattern for votes, not for holdings.
- `reviewers-count-by-independent-causes`: for certificates.
- `what-giving-that-waits-draws-on`: single deterministic witnesses (need asymmetry, outside renewal).
- `selection-with-returns-to-groupmates`: Hamilton's rule, deterministic.
- `Correlation.harris`: rising events hold together; a tool, not this law.

*Sweep.*
- Records: pool (many hits; I opened those about wealth or draws), share equally / split, insurance / pooling risk / mutual aid (no hits), diversif (no hits), metapopulation / recoloni / spreading, independent draw / fresh draw / shared cause / common cause, condorcet, survivor.
- Lean: pooled wealth, pool their, split equally, shared equally, risk-sharing, SurvivingDraws, meetsEach. The hits were `SurvivingDraws` (survival of a rule over draws), `Correlation` and `ConditionalWeights.mass_meetsEach`. None pools holdings.

*Provable?* Yes, I expect so.
- (i) is linearity.
- (ii) is `mass_meetsEach` over the alphabet of n-tuples with the event "not all lose".
- (iii) needs weighted AM–GM in counts (`FreeEnergyCounting` has the allocation bound) and a generalization of `RuinAndTime.typical_order` from two outcomes to finitely many. That generalization is the main work.
- The law is known in ergodicity economics as the advantage of cooperation under multiplicative growth. From memory, and not checked: Yaari and Solomon 2010; Peters and Adamou 2015 or 2022.
- The stronger form, that the typical factor rises with n, is true by convex ordering of sample means. I would leave it to a second stage.

*Where it fails, so the situationality is mapped:*
- With unlike bearers the better can lose. A holder at (1, 1) pooled equally with a bearer at (1.6, 0.5) gets factors (1.3, 0.75). Their block, 1.3 × 0.75 = 0.975, is below 1, the holder's own (a typical factor of about 0.987 a step). So (iii) needs exchangeable bearers.
- A transfer cost per step must be below the block gain.
- Shared draws nullify the gain.
- A member who takes from the pool and does not give in its good steps breaks (i) to (iii) for the others. That is why the tie must be kept by giving (`giving-that-waits-on-giving`).

*What would count against it:* a factor pair with u ≠ d, pq > 0, n ≥ 2 and identical bearers at which the pooled block is not above the lone one. AM–GM forbids this, so a computed counterexample would mean the statement is wrongly transcribed. As a reading of actual ties, the defeater is shortages that are not independent across the places a tie reaches (a regional drought), the copied case.

### Candidate 3. The floor at any step: proportional stakes and what you cannot lose.

*Statement* (hypothesis). This uses `RuinAndTime`'s even-money stakes a out of c (c > 0), wealth `stakeWealth`, and a floor f = 1/r of the start (r ≥ 1).

(a) **Kelly's floor, anytime.** The Kelly stake (on c = S, the stake p − q) falls to or below 1/r of its start at some step within n on at most 1/r of the weight, for every n. At a fixed horizon this is already a case of `kelly_numeraire`: take the zero-stake rule, so A = cⁿ, and the event r·K·cⁿ ≤ cⁿ·Sⁿ is "the Kelly ratio is at most 1/r". The anytime form is not stated. It holds because the inverse of the Kelly ratio is a martingale: (p/S)·(S/2p) + (q/S)·(S/2q) = 1. So Ville's bound (`stochastic_sublevel_exit_bound`), or a counting maximal form of `kelly_numeraire`, gives it.

(b) **Log-balanced types reach every floor.** This part is stated for a type with fixed natural factors u, d against holding c, as in `below_every_fraction`, not for even-money stakes. At even money with p = q the block equals holding only at the zero stake, and with p > q only at an irrational stake. Where u and d are integer powers of one base over c and G(u, d) = G(c, c) (for instance p = q = 1, c = 2, u = 4, d = 1: factors 2 and 1/2), log-wealth is candidate 1's balanced walk. So wealth, though never zero, falls below every fixed fraction of its start at some step on a share tending to one. The non-lattice case waits on the general balanced form of candidate 1.

(c) **Strictly favourable stakes keep a floor with positive share.** Where the block is strictly above holding and d > 0, there is θ > 0 with p·(c/u)^θ + q·(c/d)^θ ≤ S. The share ever reaching 1/r of the start is then at most r^(−θ) at every horizon, bounded away from one. At Kelly θ = 1, which is (a).

*Sayings that would then read as scope or agreement:*
- **`s-economics-irreplaceable-stake`**, its dynamics for a positive floor: what you cannot lose is reached in time under any stake whose typical growth is not strictly positive (b, and `below_every_fraction`). Even the growth-best stake reaches a floor of 1/r on up to 1/r of the weight (a). Only stakes below Kelly push the share lower (c with θ > 1). The prohibition remains V.
- **`s-roman-turnus-fortune`**: the boldest stake, all-in, is `allIn`. A bold course short of all-in whose block is at or below holding is (b) or `below_every_fraction`.
- **`s-greek-thucydides-melos-hope`**: abundance holds against a floor only in (c).
- **`s-economics-stocks-always-rise`**: (b) adds the case the strict gap leaves out. A stock whose block equals holding also falls below every fraction in time, though it ends above its start on about half the courses.

*Nearest records and what they lack:* `mean-and-typical-growth-on-a-course`.
- `kelly_numeraire` is at a fixed horizon, and its DNS reads "the numeraire bound holds at each fixed horizon … neither states Breiman's almost-sure optimality or almost-sure ruin on infinite courses".
- `no_uniform_floor` is a single family of losing courses, not a share.
- The DNS "A positive reserve can leave wealth below any prescribed positive floor after enough losses" is a non-implication, not a share.
- `below_every_fraction` is at the end, and only under a strict gap.

*Sweep:* as for candidate 1, plus kelly, geometric, bet-hedg, drawdown and floor in records, and `RuinAndTime.lean` read in full for floors (`no_uniform_floor`, `fraction_without_gap`, `numeraire_attained`, `numeraire_walls`).

*Provable?* Yes, I expect so.
- (a) by Ville, or by a maximal form of `kelly_numeraire` in counts.
- (b) from candidate 1(b).
- (c) by Ville on wealth^(−θ). That θ exists is a one-variable convexity fact; in naturals one would choose θ and the factors so that the inequality is checked numerically.
- The classical results, from memory and not checked: Kelly 1956; Breiman 1961; the drawdown bound for growth-optimal betting in MacLean, Thorp and Ziemba's collection.

*What would count against it:* for (a), a horizon at which the Kelly course family reaches 1/r at some step on more than 1/r of the weight. Kelly's discrete betting has no overshoot problem for Ville's bound, so I expect none. For (c), d = 0 voids it, since all-in has block zero. The law should state d > 0 and not claim more.

---

## 4. What stays a value

These belong to the open offer (生生) and are kept, not lost:

- **Prudence as a virtue, and its prohibitions:** "never stake what you cannot lose"; 留有餘地 as counsel in speech and act; 知足 (contentment) and the honour 不辱 it protects; the Melians' warning against hope. The laws say what staking does. That one should not stake so is held, not proved.
- **Stewardship and provision:** Joseph's command to lay up and eat little, and Li Kui's 取有餘以補不足 as a ruler's duty that the people not scatter.
- **Duty to those not yet here:** the Great Law's charge to keep in view "the unborn of the future Nation", the Onondaga council's responsibility to the seventh generation, and Whyte's kinship responsibilities and the repair of consent and reciprocity.
- **Duties of timing and proof:** 纠偏必须快于伤害 set as an invariant a system must meet; 举证责任在加速的一方 (the burden of proof lies with whoever accelerates); "policies must be judged by their transition paths"; "any solution must be implemented quickly and decisively"; "a cached allow is never Authority" as a design law.
- **Priorities among goods:** that ordinary gains cannot compensate the loss of the meta-capacities (a lexical priority), and 自私 as blame, against 自利.
- **Praise of daring:** *audentis Fortuna iuuat* as Turnus' exhortation. Courage is praised there, and the dynamics say only which measure the bold stake wins on.
- **Release:** 是名苦邊, the end of the succession named as the end of suffering, a soteriological aim.
- **Counsel on transitions:** build alongside rather than tear down, held as a preference for a transition without chaos.

---

## 5. My reading in one paragraph

The laws already see the first half of this wisdom sharply. Staking everything is ruined off the all-win courses, the mean can rise while almost every course falls, a reserve defers an end it does not escape, and the turn must come before a computable deadline. Three things are missing, and all three concern time and number rather than any one step.

First, the laws do not yet see that time by itself spends any finite margin when play is balanced: the walk recurs. The traditions' sense that a store or a room to spare buys time and not safety therefore has an upper bound in Lean (`exit-from-a-margin`) and no lower one.

Second, the laws see one bearer, or two types on one shared course, and never several bearers on independent draws who share. So the oldest human answer to ruin, the tie that spreads a household's bad years across places that are not struck together (hxaro, reciprocity, the city-states that replace one another), has no law. Yet it is exactly where pooling turns a ruinous stake into a growing one, and it is also exactly where shared draws undo it.

Third, the floor that "what you cannot lose" names is seen only at a fixed horizon, not at any step along the way.

Each of the three is classical mathematics that the counting layer can reach. Taken together, they would turn the traditions' advice into a situational map: keeping back is enough where stakes are proportional; a margin is enough where play is favourable; spreading is enough where draws are independent and the tie is kept by giving; and none of these is enough where everything can be lost at once.
