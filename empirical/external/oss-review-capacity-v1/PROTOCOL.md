# Did accepted submissions take longer from opening to merging in June 2026?

Plan for `oss-review-capacity-v1`, 23 December 2026, fixed before any waiting time was computed. It takes a second look at files saved on 17 December 2026 by [an earlier study](../../human/q5-bearer-return-v1/PROTOCOL.md). It is not a forecast, and it needs no download.

## 1. What this can and cannot answer

**The question we began with:** when submissions become cheap, does a successful open-source project wear out the review attention it depends on? **These files cannot answer it.** They do not say who reviewed, how many reviewers there were, when a first reply came, who closed an item, how large a change was, or whether the submitter was a regular. They show more submissions, not cheaper ones.

**The question they can answer:** take submissions opened in June 2026 (the first 40, in most projects the first days of the month) *and later accepted*. In 13 well-known projects, did they take longer from opening to merging than those of June 2021 and 2022? And was more left undecided?

**What the answer can change.** One reading of the growth in submissions is that only the mix changed: more weak work arrives and is refused, while good work is handled as before.

- If accepted items took longer, one narrow version of that reading loses support: the version in which the accepted work was the same kind of work as before. A change of mix that made the accepted work itself harder, or brought other people, is untouched. So is one in which only authors, automated tests or the way of landing work became slower.
- If accepted items did not take much longer, we withdraw the sentence "accepted items now take much longer from opening to merging". We do **not** get to say that reviewers are fine. They may merge the easy items and leave the rest.

No result can prove or refute that reviewers are stretched. No result permits a sentence about AI as a cause.

## 2. What was already known

This plan is only partly blind.

- [The earlier results](../../human/q5-bearer-return-v1/RESULTS.md), on all 16 projects, compare 2026 with 2021–22. The share of closed items that were not merged rose (`p = 0.000763`). The share of June items still open after 30 days rose (`p = 0.020264`). They also name five projects as overloaded in 2024–25 and give Django's 30-day share (13.75% to 40.00%).
- The person who proposed this study computed yearly created and merged counts and 30-day shares. From 2025 to 2026 the merged share fell in 12 of these 13 projects. They report not looking at time to merge. A reviewer of the proposal reported that most project-years hold 15 to 38 merged items.
- The people who wrote and checked this plan and its code looked at field names, submission counts, opening times, account types, counts of bots and drafts by year, and whether states agree with dates. While listing fields they also saw whether the first Django item of each year had a closing or merging date. They computed no waiting time, closing time or outcome share.

**Consequence.** M1 below is the deciding measure, but it is not fully blind. An item merged after day 30 was already counted as "open after 30 days", and that share is known to have risen, so M1 leans towards SLOWER before we start. We therefore also report M1 among items merged within 30 days, with every item followed for 30 days. That part does not overlap the known result. It is described and does not decide. The undecided share (M2) is closer still to the known result, so a rise there is expected and is not independent support.

## 3. The data

Source: `../../human/q5-bearer-return-v1/data/github_raw/*.json`, 16 files, read only. Each holds the first 40 submissions opened in June of 2021, 2022, 2024, 2025 and 2026 (30 for FastAPI in 2021, where June had only 30): opening, closing and merging times, state, draft flag and the author's account type. The fetch was on 17 December 2026, 16:26–16:28 UTC.

- State, closing date and merging date agree for every item. The latest 2026 item was opened on 24 June, so every item has at least 176 days of follow-up.
- **The samples cover different spans.** Forty items is 12 to 23 hours in 2026 for VS Code, Home Assistant, Rust and CPython, and one to three weeks for Django. FastAPI's samples cover 28 days in 2021, 27 days in 2022 and 8 days in 2026, so its baseline is the whole of June.
- **The first of June falls on different weekdays:** Tuesday 2021, Wednesday 2022, Saturday 2024, Sunday 2025, Monday 2026. Some 2024 and 2025 samples are almost all weekend items. **The baseline is therefore 2021 and 2022.** The year 2025 enters only through items opened Monday to Friday, and 2024 is only described.

Growth in submissions (2026 yearly counts run to 16 December and are scaled by 365/350):

| Project | Year 2026 ÷ mean 2021–22 | Year 2026 ÷ 2025 | June 2026 ÷ mean June 2021–22 | June 2026 ÷ June 2025 |
|---|---|---|---|---|
| ansible/ansible | 0.68 | 1.11 | 0.67 | 0.95 |
| django/django | 1.61 | 1.38 | 2.06 | 1.77 |
| fastapi/fastapi | 3.20 | 1.93 | 4.54 | 2.73 |
| home-assistant/core | 2.40 | 1.91 | 2.40 | 1.68 |
| kubernetes/kubernetes | 1.22 | 1.58 | 1.08 | 1.37 |
| microsoft/vscode | 6.12 | 2.37 | 3.47 | 2.20 |
| numpy/numpy | 1.86 | 1.53 | 1.48 | 1.77 |
| pandas-dev/pandas | 1.39 | 2.66 | 0.84 | 2.07 |
| python/cpython | 2.08 | 1.42 | 2.56 | 1.95 |
| react/react | 1.89 | 1.15 | 1.89 | 0.93 |
| rust-lang/rust | 1.64 | 1.26 | 1.59 | 1.06 |
| scikit-learn/scikit-learn | 1.17 | 1.24 | 1.07 | 1.23 |
| vercel/next.js | 3.16 | 1.35 | 2.28 | 0.89 |

By yearly count, 12 of the 13 grew against the baseline and all 13 grew from 2025 to 2026. In June itself, the month the waits come from, 11 grew against the baseline (not Ansible or Pandas) and 10 grew from 2025 (not Ansible, React or Next.js).

## 4. What is left out

- **curl, Go and PyTorch.** Their accepted work mostly lands by other routes and shows on GitHub as "closed". The rule uses only 2021–22: fewer than 20% of closed items recorded as merged. The 20% line separates the projects cleanly in 2021–22; it does not show that all accepted work is visible in the other 13.
- **Bots:** items whose author type is `Bot` or missing (62 of 3,165). An automated account may be an ordinary user in one year and a `Bot` in another, so this rule could remove it from one side only.
- **Drafts:** items flagged as drafts (108 of 3,165), because a draft does not ask for review. The flag is the state on the fetch day, so it is not independent of what happened to the item.
- **What these two rules can hide.** In the 13 projects they remove 1.6% of the items of 2021, 3.7% of 2022 and 9.2% of 2026 (48 of 520: 24 bots, 24 other drafts). GitHub's own merge button does not work on a draft, so an item still marked as a draft has rarely been merged: the draft rule removes mostly unaccepted items, and more of them in 2026. The bot rule also removes anything a coding agent submitted under a bot account. Both can hide a rise in undecided work. Check C1 therefore puts bots and drafts back for M1, and M2 to M4b are computed with them put back as well.
- **Projects with few merged items:** a project counts for M1 only with at least 8 merged items in each of 2021, 2022 and 2026. Every project that fails is named with its counts.

Nothing is left out because of how long it took.

## 5. Measures

**Equal follow-up.** Every item is followed for exactly **168 days** (24 weeks) from its opening, the last second included. A later merge counts as "not merged" in every year.

**M1, time from opening to merging (decides).** "Waited" here means the time from opening to merging. It includes the author's time and automated tests. Among items merged within 168 days, take one 2026 item and one baseline item at random within a project. M1 is the chance that the 2026 item took longer, ties counting half. It is computed against 2021 and 2022 separately and averaged. A value of 0.50 means no difference. Beside it stand each project's median time in days and its *typical ratio*: the median ratio over all pairs of a 2026 item and a baseline item (halfway on the log scale if two ratios share the middle; a time of 0 is read as 1 second).

**M2, left undecided.** Share of all items neither merged nor closed 90 days after opening: 2026 minus the mean of 2021 and 2022. The 30-day share is reported beside it, marked as already known.

**M2b, left undecided among work not refused.** Items undecided 90 days after opening, divided by items merged or undecided at that point; same subtraction and same labels as M2. M2 is a share of all items, so many quick refusals push it down even when more of the remaining work is abandoned. M2b does not have that fault, but it also rises when weak work is ignored rather than refused. A project needs at least 8 such items in each of the three years.

**M3, quickly closed without a merge.** Share of all items closed unmerged within 7 days, same subtraction. The files do not say who closed an item, so this must not be called "rejected by reviewers".

**M4, closed late without a merge.** Share closed unmerged after day 30 and by day 90, same subtraction. It guards M2 and M2b against programs that close inactive items.

**M4b, closed later among work not refused quickly.** Items closed unmerged after day 7 and by day 90, divided by all items not closed unmerged within 7 days; same subtraction and same labels, and at least 8 such items in each of the three years. M4 is a share of all items, so many quick refusals push it down just as they push M2 down, and M4 does not see closings between day 7 and day 30. M4b has neither fault. It also rises when weak work is merely refused after more than a week. M4 stays because M4b does not see closings that move from the first month to the next two.

**Described only:** the split into merged, closed unmerged and undecided at 7, 30, 90 and 168 days for all five years. Comment and review totals are not used, because older items had years longer to collect them.

**From projects to one answer.** Every project has equal weight. For each measure we report how many projects moved up, down or not at all; the mean, with an exact two-sided sign-flip test (flip the sign of each project's change in all 2^n ways and count how often the mean is at least as far from zero); and a 90% interval from Student's t (1.782 for 13 projects, 1.796 for 12, 1.812 for 11). M1 is the single deciding test, at 0.05. The others help to read it and cannot rescue an unclear M1.

The limits 8 items, 11 projects, 0.60 and 10 percentage points were chosen for convenience before any outcome was seen. Nothing deeper stands behind them.

## 6. How each result will be read

**M1 gets one of four labels, tried in this order:**

- **SLOWER:** mean above 0.50, `p <= 0.05`, and at least two thirds of counted projects above 0.50.
- **FASTER:** the mirror image.
- **NOT MUCH SLOWER:** neither of the above; the upper end of the 90% interval for M1 is below 0.60; the upper end of the 90% interval for the typical ratio is below 2 (average the natural logarithms over projects, same t interval, convert back); and no project was lost because of too few 2026 merges. The second bound is there because 0.60 means a doubling only if times are spread as assumed in section 8.
- **UNCLEAR:** everything else, including fewer than 11 counted projects.

**M2, M2b, M3, M4 and M4b** each get **UP** (`p <= 0.05`, mean above zero), **NOT UP** (not UP, and the upper end of the interval is below 10 percentage points) or **UNCLEAR** (everything else, including fewer than 11 projects). If M4 or M4b is not NOT UP, a NOT UP for M2 or M2b becomes UNCLEAR, because late closing may be hiding abandoned work. If M2 or M2b is NOT UP but is not NOT UP when bots and drafts are put back, it becomes UNCLEAR.

**The label must survive these checks.** Otherwise it becomes UNCLEAR and the failed check is named. A check left with fewer than 11 projects counts as failed.

- **C1:** bots and drafts put back.
- **C2:** time counted only on Monday to Friday (UTC), because Monday items reach a weekend later than Wednesday items.
- **C3:** only items opened Monday to Friday, in every year.
- **C5:** follow-up of 90 days instead of 168.
- **C6:** each project left out in turn.

For SLOWER and FASTER, in each of these the mean must stay on the same side of 0.50 and keep at least half its distance from it. For NOT MUCH SLOWER, the upper end of the interval must stay below 0.60 in C1, C2, C3 and C5, and the mean below 0.60 in C6. (The draft's C4 was dropped.)

**Ordinary change between years.** Run M1 for 2022 against 2021. If it is significant in the same direction as a SLOWER or FASTER label, or its mean is at least as far from 0.50 in either direction, the label becomes UNCLEAR.

**The sentence we will write.** It follows from the labels after the checks:

| M1 | M2 | Sentence |
|---|---|---|
| SLOWER | UP | Accepted items took longer from opening to merging, and a larger share of all items was still undecided after 90 days. |
| SLOWER | NOT UP | Accepted items took longer from opening to merging. The share of all items still undecided after 90 days did not rise by a large amount, but quick refusals can hold that share down. |
| SLOWER | UNCLEAR | Accepted items took longer from opening to merging. Whether more was left undecided is unclear. |
| NOT MUCH SLOWER | UP | Undecided. Accepted items did not take much longer from opening to merging, but a larger share of all items was still undecided after 90 days. Weak work may have been ignored, easy work may have been merged and good work left, or refusals may simply have come later. These files cannot tell which. |
| NOT MUCH SLOWER | NOT UP, with M2b NOT UP and M3 UP | Fits a changed mix. Accepted items did not take much longer from opening to merging, more items were closed within 7 days without merging, and no sign of abandoned work was found at this size. |
| NOT MUCH SLOWER | NOT UP, with M2b NOT UP and M3 not UP | These measures support neither story. Accepted items did not take much longer from opening to merging, and neither quick closing nor abandoned work was shown to have risen. |
| NOT MUCH SLOWER | NOT UP, with M2b UP or UNCLEAR | Undecided. Accepted items did not take much longer from opening to merging, but quick refusals may be hiding abandoned work. |
| NOT MUCH SLOWER | UNCLEAR | Undecided. Accepted items did not take much longer from opening to merging. Whether more was left undecided is unclear. |
| FASTER | UP | Undecided. Accepted items took less time from opening to merging, but a larger share of all items was still undecided after 90 days. This fits easy work being merged first, and it also fits more submissions from insiders. |
| FASTER | NOT UP or UNCLEAR | Accepted items took less time from opening to merging. This says nothing about how hard reviewers worked. |
| UNCLEAR | any | Undecided. Whether the time from opening to merging of accepted items changed is unclear. M2 to M4b are described and do not decide. |

**Sentences that must stand beside it, wherever the label is reported:**

- Always: "What was measured is the time from opening to merging of accepted items. It includes the author's own time and automated tests. It is not reviewer time."
- With SLOWER: "This counts against one narrow version of 'only the mix changed': that extra weak work was refused while the accepted work was the same kind of work and was handled as before. It does not count against a mix change in which the accepted work itself became harder, needed more rounds, or came from different people. These files cannot separate that from stretched reviewers. Nor can they separate either from slower authors, longer automated tests, a new way of landing work, or drafts opened earlier; if one of these is the cause, even the narrow version stands."
- With SLOWER and M2 NOT UP, one of: "Among items not refused, the undecided share rose." (M2b UP) "Among items not refused, the undecided share did not rise by a large amount either." (M2b NOT UP) "Among items not refused, it is unclear whether the undecided share rose." (M2b UNCLEAR)
- With SLOWER, if M1 within the first 30 days is 0.50 or lower: "The slowing shows only in the part that was already partly known before this plan was written."
- With SLOWER or FASTER: "An event that touched all these projects in June 2026 would give the same label, and these files cannot rule one out."
- With NOT MUCH SLOWER or FASTER: "We withdraw the sentence 'accepted items now take much longer from opening to merging'."
- In the three rows NOT MUCH SLOWER with M2 NOT UP: "The reviewers' own burden stays unknown, and good work refused quickly by hurried reviewers would look the same."

**With SLOWER, was it already there in 2025?** Compare 2026 with 2025 using only items opened Monday to Friday, with the same minimum of 8 merged items, and report the mean, the p-value and the number of projects. If the mean is 0.50 or lower and at least 11 projects are counted, write "Slower than in 2021–22. Against 2025 no slowing was seen on average, which does not show that there was none." Otherwise write "Slower than in 2021–22; these files do not date when the slowing began." Under no result do we say that the slowing began in 2026 or that the growth in submissions caused it. The link described next is an association across projects.

**With SLOWER, was it larger where submissions grew more?** Rank the counted projects by M1 and by growth against 2021–22, once with the yearly column and once with the June column (Spearman's rank correlation). We may write "The slowing was larger where submissions grew more." only if the yearly correlation reaches the one-sided 2.5% level (+0.560 for 13 projects, +0.587 for 12, +0.618 for 11), the June correlation is above zero, and the yearly correlation stays above zero when M1 is taken from C2 and from C3. Growth also shortens the days covered by 40 items, which is why C2 and C3 are included. Otherwise we write "No link to growth was shown."

## 7. Other explanations

| Explanation | Can these files separate it? |
|---|---|
| Accepted work became harder, larger or smaller | **No.** Size is not recorded. This can produce or hide a SLOWER result. |
| More submissions from insiders, whose work is merged at once | **No.** This can hide a real slowdown for outsiders. |
| Authors slower to answer review | **No.** The time from opening to merging includes the author's own time. |
| More work opened early as a draft and finished in public | **No.** The draft period counts as waiting. This pushes towards SLOWER. |
| Landing changed: merge queues, automatic merging, longer automated tests, or accepted work landed by hand and shown as closed | **No.** It can lengthen or shorten the time without any change in reviewers. The 20% rule removes only projects where nearly all accepted work is hidden. |
| Reviewers approve with less care, or their number changed | **No.** |
| More weak submissions | Partly. Refused work does not enter M1. Ignored work raises M2 and M2b. |
| Programs closing inactive items | Partly, through M4 and M4b. M1 is not affected. |
| Weekends | Partly, through C2 and C3. Local holidays are not handled. |
| Release calendars; only the first days of June | **No.** Results describe those days. |
| A slow drift over five years | **No.** In invented data a steady drift to three times, with no step in 2026, still gave SLOWER after the 2022-against-2021 control in about four runs out of five. That control removes only shifts as large as an ordinary one-year change. |
| An event touching all projects in June 2026 | **No.** More projects do not help: there is one 2026 and two baseline years. |
| Spam deleted by GitHub before the fetch | **No.** Older years may have been cleaned more thoroughly. This affects M2 and M3 more than M1. |

## 8. Can 13 projects show anything?

Estimated with invented data only (`power.py`): 13 projects, 24 merged items in each baseline year and 22 in 2026, waits with a spread of 2 on the natural-log scale, true effects differing between projects by 0.3. These figures include the 168-day cut and the bound on the ratio, and assume a median wait of 3 days, which is invented and not read from the files. The table uses 2,000 runs, the figures on shares and shared events below it 1,000; all stand before the checks of section 6, which can only lower them.

| True change in wait | SLOWER, calm / noisy years | NOT MUCH SLOWER, calm / noisy years |
|---|---|---|
| none | 0.02 / 0.03 | 0.94 / 0.73 |
| 1.5 times | 0.42 / 0.23 | 0.41 / 0.31 |
| 2 times | 0.85 / 0.56 | 0.06 / 0.08 |
| 3 times | 1.00 / 0.91 | 0.00 / 0.01 |

"Calm" and "noisy" mean that a project's typical wait shifts between years by 0.3 or 0.7 on the log scale. Which is closer to the truth is unknown.

- A doubling would probably be seen if years are calm. Before the checks, a true rise of one half is about as likely to be labelled NOT MUCH SLOWER as SLOWER, so NOT MUCH SLOWER never means "unchanged".
- After the checks (200 runs of the whole program per case, on invented items whose waits run on the calendar) SLOWER hardly changes: about 0.80 / 0.55 for a doubling. NOT MUCH SLOWER falls to 0.78 / 0.52 when nothing changed and to 0.21 / 0.17 for a rise of one half. Most of this comes from C2: if waits run on the calendar, counting working days alone moves M1 from 0.50 to about 0.53, because 2026 starts on a Monday. C2 is therefore a strict test of NOT MUCH SLOWER and FASTER and a mild one of SLOWER.
- A true rise of 10 points in the undecided share is called UP in 0.92 (calm, shifts of 3 points between years) or 0.70 (noisy, 8 points) of runs for M2, and in 0.75 or 0.59 for M2b with 20 such items in 2026. A rise of 5 points is mostly missed.
- If an event shared by all projects moved waits in 2026 (0.4 on the log scale) with no other change, the label would be SLOWER in 0.18 of runs and FASTER in 0.19. A small p-value means "these projects differed in these days", not "2026 is different in general".

## 9. The code and its tests

`run_analysis.py` does the analysis, with the standard library only. Without `--real` it refuses the saved files and copies of them. With `--real` it also needs every file listed in `FREEZE-SPEC.json` to match, and it never overwrites a result. `structure_check.py` reads the saved files but prints only counts, opening times and exclusions. `test_analysis.py` holds hand-worked cases and these invented worlds, 200 runs each in calm years, on labels before the checks:

| World | Must give |
|---|---|
| A. Nothing changes | SLOWER in at most 8% of runs |
| B. Every wait is 3 times longer | SLOWER in at least 85% |
| C. Half of the 2026 items are weak and refused within 3 days, the rest unchanged | SLOWER in at most 8%; M3 UP in at least 85%; the row "fits a changed mix" in at least 60% once M1 is taken as NOT MUCH SLOWER, so that this row can be reached. (With M1's own label it was reached in about half: fewer merged items leave M1 more often UNCLEAR.) |
| D. Easy work merged as before, the slowest 30% of good work left hanging | "Undecided" in at least 75%; "fits a changed mix" in at most 5%, also when M1 is taken as NOT MUCH SLOWER |
| H. Half of the 2026 items are weak and refused within 3 days; among the rest the undecided share rises from 20% to 35% | "fits a changed mix" in at most 10%, also when M1 is taken as NOT MUCH SLOWER; without M2b it would be at least 30% |
| I. Half of the 2026 items are weak and refused within 3 days; among the rest, closings without a merge between day 31 and day 89 rise from 10% to 20% and accepted work falls from 60% to 50% | "fits a changed mix" in at most 5%, also when M1 is taken as NOT MUCH SLOWER; without M4b it would be at least 30% |
| G. Two worlds: reviewers' delays 4 times longer with the same work, or the same delays with work that needs 5 to 9 rounds instead of 1 to 3 | SLOWER in at least 85% of both, each with the sentences on what was measured and what it counts against |

World G is there to fail in the open: the program cannot tell stretched reviewers from harder work. All these worlds test the code. They are not evidence about real projects. The tests also draw the table in section 8 again with other random numbers; it must agree to within 0.04.

    python3 -B -m unittest test_analysis      (from this folder, invented data only)
    python3 -B run_analysis.py --real         (once, after an independent reading of plan and code)

## 10. Order of work and stopping

1. Commit this plan, the code, the tests and `FREEZE-SPEC.json`, with nothing run on the saved files.
2. Run once with `--real`. Write every project's numbers, including those that go against the headline, to `results/` and `RESULTS.md`.
3. If a bug is found after the run, keep the first output, explain the bug, and show both results. Do not change a threshold, a year, a project or a follow-up length.

**Then stop.** There is no second round on these files. Moving from "took longer" to anything about reviewers would need, for more dates: who submitted and whether they were regulars, when a person first replied, who reviewed and how often, the size of each change, and who closed it. That is a new download and needs Ren's yes. It is worth asking for if the label is SLOWER, or if accepted items were not much slower while more was left undecided. If M1 is UNCLEAR because years are simply too noisy, more dates matter more than more fields.

**Not claimed under any result:** that reviewers were exhausted or left, that success or AI caused anything, that these projects stand for open source in general, or that early June stands for the year. The projects were chosen by the earlier study because they are well known, not at random.
