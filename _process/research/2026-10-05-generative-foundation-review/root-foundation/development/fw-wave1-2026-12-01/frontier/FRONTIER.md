# The frontier of wisdom, 1 December 2026: what the traditions hold and the laws do not yet prove

Row WS, at Ren's word of 1 December, 01:55 WIB: "Keep pushing the frontier of wisdom. I think right now we can't see the direction, we can't see the wisdom, so follow that" ([filed](../../../../../../../sources/15-codex-theory-conversations/2026-12-01-follow-where-we-cannot-see-the-wisdom.md)). The page is read with his second word that day: "not all 'human wisdom written' are 'real wisdom' or 'situational wisdom' … we should not just follow them, but be wise - first of all, for what we have formalized, they can be the wisdom that guide us to map more out" ([filed](../../../../../../../sources/15-codex-theory-conversations/2026-12-01-not-all-written-wisdom-is-real-wisdom.md)).

The method:
- Seven Opus readers each read one wisdom's links, under [the brief](BRIEF.md). Each read the case records whole and the Lean where the records' words do not decide.
- Each reader sorted every divergence link's surplus into four kinds: a value (V, never a frontier); a recognition (R); a claim about the dynamics no law proves (D); or the wrong law (W, another record states the matter).
- The D claims were stated as candidate laws, each after a sweep of the record stock.
- The reports are [passing-on](w-passing-on.md), [judging-together](w-judging-together.md), [ruin-and-time](w-ruin-and-time.md), [reversal](w-reversal.md), [measure](w-measure.md), [repair](w-repair.md) and [DT's three themes](dt-themes.md).
- Row WS spot-checked their "not in the stock" claims against the Lean:
  - `FitsBand` occurs only in `Admission.lean`, and nothing follows from standing above the cap.
  - `Cascade.lean` "proves no probabilistic accuracy".
  - `ConditionalWeights.lean` notes "a balanced walk recurs; not proved".
  - No live module states a loop-sign law.

**Every candidate below is a hypothesis to be proved, not a result.** Where a reader computed numbers, they come from a script, not from Lean.

## What the measure shows

The store holds 1010 links:

| Relation | Share |
|---|---|
| Proved by a law (agreement 5%, scope 22%) | 27% |
| Divergence | 50% |
| Contrary reading | 11% |
| No law reaches it | 13% |

The six wisdoms held most widely are each held by 25 to 43 independent lines in 7 to 10 languages. They have no agreement link at all, and the laws prove 2 to 7 of each one's links.

The readers found one shape across all seven reports. **The traditions hold wisdom about whole courses in time, and about many bearers reading one another. The laws mostly prove what one step, one bearer, or one endpoint does.** What is missing is almost always one of these:
- keeping all along, not only at the end;
- the loop through time, not one step;
- many bearers on independent draws, not one;
- the order of hearing, not one count;
- the doer's side, not only the injured's.

Each lane also found W links: sayings whose matter another record already states. These are relinks, not new Lean.

## Tier 1: new laws that would join what is proved and make many sayings cases

| # | Wisdom | Candidate (hypothesis) | Joins | Sayings it would place |
|---|---|---|---|---|
| 1 | reversal | **A ring answers itself reversed.** Around a ring of k conditions, each link keeping or reversing order on a band: an even number of reversing links gives period dividing k; an odd number gives period dividing 2k, with the pattern returning as its opposite after one circuit. | `RunTurns.reversing_period_two`, `BandRest.rests_on_band`, `Hexagram.run_six_steps` (one twisted ring of six), `Withholding.Ring` | 亢則害，承迺制 (Suwen 68), Ibn Khaldūn's generations, the Hanshu's five-phase succession; Mencius' 一治一亂 and Empedocles on their can-readings |
| 2 | judging together | **Verdicts heard in turn leave a floor of error.** Members who see only earlier verdicts (cascade rule) leave the majority's error at least q²/(p²+q²) for any number of members. Counting each one's own reading drives it to 0. Exact closed form; enumeration checked n ≤ 11. | `odd-jury-error` (`jury_vanishes`, `copy_share`), `readers-reading-readers` (`Turns.cascade_through`), `a-cascade-at-the-histories-reached` | 兼聽則明，偏信則暗; Proverbs 18:17; dissent as independent counter-selection; Eduyot's keeping of individual words |
| 3 | repair | **A breach ends only through an unanswered withholding.** For every law, memory and error pattern: if each side answers every withholding of the other within d steps, mutual giving never returns for good. | `WindowedWaiting.Pair.never_together` (its d = 1 case), `Withholding.withholding_returns`, `PairForgiveness.strict_joint` | the dynamic content of Matthew 18:21–22, Qur'an 42:40, Seneca's *remissio* and Kural 314; "time heals" stays contrary on every answering law |
| 4 | repair | **Contrite answering.** A shared standing (who broke first) lets a pair answer every unprovoked withholding exactly once and still return to giving after any error. It fails for ever where the two read the breach differently. The doer's acceptance is what ends the echo. | `restores_and_answers_iff`, `not_absorbs_and_answers`, `PairForgiveness` | DN 2 §100 (seeing the wrong as a wrong, amends), Maimonides 2:2 (no-counterpart would become divergence), talion read as one answer per injury, Lu Xun's 風箏 |
| 5 | measure | **Going past is falling short elsewhere.** In a whole that gains nothing, a bearer whose excess at one condition passes the slack of what it needs beyond falls short there and is not active. The cap becomes a consequence, not a definition. | `DrawnBeyond` (`rise_bounded_by_beyond`, `breaks_beyond_ends`: so far pointed at another formation), `Admission.FitsBand` | 过犹不及 (likeness reading), the Nahua ridge, 亢則害, the overstrained lute, Kural's axle; seven lines in six languages |
| 6 | ruin and time | **A balanced margin is ruined in time while its mean is kept.** Reflection principle in counts. A level m above a need under balanced ±1 steps reaches it on a share tending to 1, so a margin buys time of order m², not safety. Under favourable play it buys safety exponentially in m. | `exit-from-a-margin` (upper bound only; its does_not_show names recurrence), `RuinAndTime` | "never stake what you cannot lose"; Li Kui's granary; 留有餘地; Melos "from abundance" mapped |
| 7 | ruin and time | **Spreading across independent draws.** Pooling n bearers who split each step defers ruin from q/S to (q/S)ⁿ per step and raises typical growth (weighted AM–GM). The record's own losing stake (15, 6 against 10) grows once three bearers pool. Shared draws undo it. | `RuinAndTime.typical_order`, `ConditionalWeights.mass_meetsEach`, `SurvivingDraws.copied_does_not_decay` | hxaro gift partnerships (Ju/'hoansi), independent units that replace one another, bet-hedging's spatial twin |
| 8 | passing on | **Keeping all along.** On the cohort walk, a holding passed by record but needing the line's capacity is lost for certain at and below the first rising size, the tie included. Above it, it is kept on a share at least 1 − (d/u)^(h+1). At the tie the endpoint laws give 1/2 while the share kept all along tends to 0. | `PassingOn.lost_across_generations`, `kept_across_generations`, `handoff_weights` (endpoint laws only) | 一代不如一代 (situated: certain at and below the cutoff, not above), 天命靡常, 自求多福, Gītā 4.2's loss "by long time" |
| 9 | passing on | **Return after a gap needs a durable carrier.** Under passing, a pattern absent from every living carrier returns only by a passing from a carrier that spans the gap. Without durable carriers a lapse is final. | `ByPassing.empty_stays`, `present_of_le`, `Courses.runs_no_restore`, `RuleHandoff` (a proposal leaves no trace) | Sankofa; Eduyot 1:5–6; Eruvin's keeping of both houses; the songlines; a fork's lineage |
| 10 | judging together | **Consensus is the anonymous oligarchy.** Allow "not yet decided" (social preference quasi-transitive). Then Pareto and independence give a decisive coalition each of whose members holds a veto. Anonymity makes it everyone, and an unblocked course always exists. This is where Arrow's dictator is escaped. | `ArrowAggregation` (`extend_pair` carries; `split_blocs` must become a filter argument), `RightsAndUnanimity.acyclic_iff_choosable` | Wiredu's Akan consensus, Quaker discernment, Inuit principles, musyawarah |

## Tier 2: true joins of smaller depth, or maps of one saying's situations

- **judging-together C3:** acting together needs knowing together (common knowledge, coordinated attack). Beside `Kernel.Modal`.
- **repair C3:** a counted pardon is spent under recurring chance error; an uncounted one keeps restoring (Matthew's count against no count).
- **repair C4:** a published prediction's self-confirming state is set by where publication starts; leaving a low one needs a publication past a split point.
- **measure C2:** the measure relative to us. Only a reading of the bearer's own next grade finds every bearer's stop; weight and number fail, and so do past grades (Aristotle's mean, *On Ancient Medicine* §9).
- **measure C3:** a store carried from plenty to dearth moves the band (Li Kui, 取有餘以補不足).
- **measure C4:** late reading against a compounding rest costs exponentially in the lag, not linearly.
- **ruin C3:** the Kelly floor at any step; log-balanced types reach every floor.
- **passing C3:** copies of copies drift with chain length; copies of a kept source drift by one step.
- **passing C4:** next spell's support needs giving in this one (Hōtoku).
- **reversal A:** a bounded course turns for ever exactly where it never reaches a rest, the situational map of 物極必反.
- **DT 1:** a release read from a kept record stays; one read from the present loss that the turn removes relapses (the end of a loop as distinct from its reversal).
- **DT 2:** the middle is the best fixed act and still a fixed act; 執中為近之 becomes a measured distance; 時中 is the middle of what the present can be.
- **DT 3:** two kinds generating each other, when the change is endless, alternates or damps.

## What stays a value

Each report lists, in its section 4, what the traditions hold that belongs to the open offer of 生生 and not to the laws. These include:
- the duty to forgive;
- the fitting time;
- the fear of YHWH as the beginning;
- desert;
- legitimacy;
- the honour of 知足;
- the charge to the seventh generation;
- that ending is the good, a rival significance held beside 生生, not argued away.

These are kept, never counted as frontier.

## Order proposed

Tier 1, numbers 1, 2, 3, 5, 6, 7 and 8 first:
- each is provable Init-only by the readers' sketches;
- each joins several proved laws;
- each would place sayings from at least three traditions.

Number 4 next, then 9 and 10. Number 10 is a known theorem with a nontrivial Lean step. The W relinks go to each pass's owner as re-reads, with no Lean.

## From row UR's lanes, and joins with other rows (added 1 December)

Row UR's eleven lane reports on main (`_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ur-unlinked-sayings-2026-11-30/lanes/L*/report.md`) each end with the patterns no law states, read from 332 passages. Several lanes share these:
- **a gift opens a relation of return:** how a waiting relation forms (Mauss, Ranapiri, Kimmerer, Sahlins);
- **meeting a desire raises the desire:** a target that rises when met (Manu, Yayāti, Gītā 3.39);
- **how many others one bearer can know or attend to:** Aristotle on friends and on the city's size;
- **one support taking over when another fails:** ʿUmar's herders, Ibn Khaldūn III.2, the land's sabbaths;
- **a reader of a coming loss removed by those in power:** Amos 7, Jeremiah 26, 37 and 38; the removal is a premise in the stock, never derived;
- **a disturbance that sustains a condition for others:** the Satoyama cutting;
- **a verdict that needs a voice able to reread it:** Rav Kahana's unanimous court.

Two joins with other rows:
- **Row SA (`Becoming.LeftOfRenewal`, train TR-30L, not on main).** It states the single-step reversing facts, and that a left-over step under strictly rising demand collapses or alternates and never rests, with the walls `ClimbsToExhaustion` and `ConservedPeriodThree`. FW1 builds the ring on top of these and does not restate them.
- **Row HA (landed, closed as a recognition).** "Hearing all sides makes judgment clear" is Kernel I's own order, through joint agreement being antitone in who is heard. Row HA did not find, in what it read, a Lean witness that a majority reading loses a target the whole pool tracks, or any law of members whose readings change by deliberation. FW2's cascade floor is the first of these: the order of hearing.
