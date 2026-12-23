# When more is submitted, does accepted work wait longer?

Plan for `oss-review-capacity-v1`, written 23 December 2026, before any waiting time was computed. This is a second look at files saved on 17 December 2026 by [an earlier study](../../human/q5-bearer-return-v1/PROTOCOL.md). It is not a forecast. It needs no download and no contact with people.

## 1. What this can and cannot answer

**The question we began with:** when submissions become cheap, does a successful open-source project use up its reviewers?

**These files cannot answer it.** They do not say who reviewed, how many reviewers there were, when a first reply came, who closed an item, how large a change was, or whether the submitter was new or a regular. Nothing in them shows what a submission cost to make. They show more submissions, not cheaper ones.

**The question they can answer:** in 13 well-known projects, did code submissions opened in early June 2026 *and accepted* wait longer than those opened in early June 2021 and 2022? And was more work left undecided?

**What the answer can change.** Two readings are open. In the first, reviewers are stretched and even good work waits. In the second, only the mix changed: more weak work arrives and is turned down, while good work is handled as before.

- If accepted work waited longer, the second reading fails as stated, unless the accepted work itself became harder or came from different people (section 7).
- If accepted work did not wait much longer, we withdraw the sentence "accepted work now waits much longer". We do **not** get to say reviewers are fine. Stretched reviewers may take only the easy items and leave the rest.

So the test can count against "only the mix changed". It cannot refute "reviewers are stretched", and it cannot prove it. No result permits a sentence about AI as the cause.

## 2. What was already known when this was written

This plan is only partly blind.

- [The earlier results](../../human/q5-bearer-return-v1/RESULTS.md), on all 16 projects, compare 2026 with 2021–22. The share of closed items that were not merged rose (`p = 0.000763`). The share of June items still open after 30 days also rose (`p = 0.020264`). Comments plus reviews per item showed no clear change (`p = 0.495`). They also name five projects as overloaded in 2024–25 and give Django's 30-day share (13.75% to 40.00%).
- The person who proposed this lane computed yearly created and merged counts and 30-day open shares. From 2025 to 2026 the merged share fell in 12 of these 13 projects. Growth in submissions and loss of merged share ranked opposite to what the overload reading predicts (+0.62, partly built in because both use the same counts). They report not looking at time to merge. The critic reported that most project-years hold 15 to 38 merged items.
- For this plan I looked at field names, submission counts, creation times, account types, one pooled count of drafts (108 of 3,165) and the checks in section 3. While listing fields I also saw whether the first Django item of each year had a closing or merging date. I computed no waiting time, closing time or share.

**Consequence.** Time to merge (M1) is the only confirmatory measure. The share left undecided (M2) is close to a known result, so a rise there is expected and is not independent support.

## 3. The data

Source: `../../human/q5-bearer-return-v1/data/github_raw/*.json`, read only. The code must check each file against the SHA-256 values in that study's `FREEZE-SPEC.json` and stop on any mismatch.

Each file holds the **first 40** submissions created in June of 2021, 2022, 2024, 2025 and 2026 (30 for FastAPI in 2021, where June had only 30). Each item has its creation, closing and merging times, its state, a draft flag, the account type of its author, and total counts of comments and reviews. The fetch was on 17 December 2026, 16:26–16:28 UTC.

Checks made on structure:

- State, closing date and merging date agree for every item. Merging and closing times differ by at most one second.
- The latest 2026 item in any file was created on 24 June 2026, so every item has at least 176 days of follow-up.
- **The samples cover very different spans.** Forty items is 12 to 21 hours in 2026 for VS Code, Home Assistant and Rust, and one to three weeks for Django or FastAPI. In a project that grew, the same 40 items cover less time.
- **The first of June falls on different weekdays:** Tuesday 2021, Wednesday 2022, Saturday 2024, Sunday 2025, Monday 2026. The 2024 sample is entirely weekend for Home Assistant and CPython, and almost entirely for Rust (38 of 40). In 2025, 35 of Home Assistant's 40 are weekend items.

The last point fixes the comparison. **The baseline is 2021 and 2022**, which start on working days like 2026. The years 2024 and 2025 enter only through working-day items. The same caution applies to the earlier study's June comparison of 2024–25 with 2021–22.

Submissions per year (count to 16 December 2026, scaled by 365/350):

| Project | 2026 ÷ mean of 2021–22 | 2026 ÷ 2025 |
|---|---|---|
| ansible/ansible | 0.68 | 1.11 |
| django/django | 1.61 | 1.38 |
| fastapi/fastapi | 3.20 | 1.93 |
| home-assistant/core | 2.40 | 1.91 |
| kubernetes/kubernetes | 1.22 | 1.58 |
| microsoft/vscode | 6.12 | 2.37 |
| numpy/numpy | 1.86 | 1.53 |
| pandas-dev/pandas | 1.39 | 2.66 |
| python/cpython | 2.08 | 1.42 |
| react/react | 1.89 | 1.15 |
| rust-lang/rust | 1.64 | 1.26 |
| scikit-learn/scikit-learn | 1.17 | 1.24 |
| vercel/next.js | 3.16 | 1.35 |

Twelve of the 13 grew against the baseline. Ansible did not. All 13 grew from 2025 to 2026.

## 4. Who and what is left out

- **curl, Go and PyTorch** are left out of the main analysis. Their accepted work is mostly landed by other routes and appears on GitHub as "closed", so time to merge cannot be read. The rule uses only 2021–22: fewer than 20% of closed items recorded as merged. Exactly these three fail it.
- **Bots:** items whose author type is `Bot`, or is missing, are left out. There are 62 among all 3,165 items. Some automated accounts are ordinary user accounts and cannot be recognised here. Submissions opened directly by a coding agent may carry the `Bot` type and be dropped, so check C1 puts all bots back.
- **Drafts:** items flagged as drafts are left out, because a draft does not ask for review. The flag is the state on the fetch day, so it is not fully independent of what happened to the item. Check C1 puts drafts back too. For items that began as drafts and later became ready, the waiting time includes the draft period. The files cannot remove it.
- Nothing is left out because of how long it took. There is no trimming.
- **Thin cells:** a project counts for M1 only with at least 8 merged items in each of 2021, 2022 and 2026. A project that fails is named with its counts. If it fails because of 2026, that may itself be a sign of trouble, so "not much slower" (section 6) may then not be concluded.

## 5. Measures and calculation

**Equal follow-up.** Every item is followed for exactly **168 days** (24 weeks) from its own creation. Anything later is treated as not having happened. A merge after 168 days counts as "not merged within 168 days" in every year. This stops 2021 from benefiting from five extra years.

**M1, time to merge (decides).** Among items merged within 168 days, for each project take one 2026 item and one baseline item at random. M1 is the chance that the 2026 item waited longer, counting ties as half. It is computed against 2021 and 2022 separately and averaged. A value of 0.50 means no difference. If waiting times are spread as widely as assumed in section 8, 0.60 is roughly a doubling. The results must also give each project's median wait in days and the typical ratio of waits (the median over all 2026–baseline pairs), so that no reader depends on that assumption.

**M2, left undecided.** Share of all items neither merged nor closed 90 days after creation: 2026 minus the mean of 2021 and 2022. The 30-day share is reported beside it, marked as already known.

**M3, quickly closed without a merge.** Share of all items closed unmerged within 7 days, same subtraction. The files do not say who closed an item, so this includes authors withdrawing their own work. It must not be called "rejected by reviewers".

**M4, closed late without a merge.** Share closed unmerged between day 30 and day 90, same subtraction. This is a guard against programs that close inactive items (section 7).

**Described only, no verdict:** time to any closure; the full split into merged, closed unmerged and undecided at 7, 30, 90 and 168 days for all five years. Time to any closure and the share left undecided are the same curve read two ways, so they are not counted as separate evidence. Comment and review totals are not used. They were counted on the fetch day, so older items had years longer to collect them, and they mix people with programs.

**From projects to one answer.** Each project gives one number, and every project has equal weight. For each measure report:

1. how many projects moved up, down or not at all;
2. the mean change, with an exact two-sided sign-flip test: flip the sign of each project's change in all 2^n ways and count how often the mean is at least as far from zero;
3. a 90% interval for the mean, using Student's t (critical value 1.782 for 13 projects, 1.796 for 12, 1.812 for 11).

M1 is the single deciding test, at 0.05. M2 to M4 help interpret it. They cannot rescue an unclear M1, and their p-values are reported without being called discoveries.

## 6. How each result will be read

**M1 gets one of four labels, tried in this order:**

- **SLOWER:** mean above 0.50, `p <= 0.05`, and at least two thirds of counted projects above 0.50.
- **FASTER:** the mirror image.
- **NOT MUCH SLOWER:** neither of the above, the upper end of the 90% interval is below 0.60, and no project was lost because of too few 2026 merges.
- **UNCLEAR:** everything else, including fewer than 11 counted projects.

**M2, M3 and M4** each get **UP** (`p <= 0.05`, mean above zero), **NOT UP** (not UP, and the upper end of the 90% interval is below 10 percentage points), or **UNCLEAR**. If M2 is NOT UP but M4 is not also NOT UP, M2 becomes UNCLEAR, because late closures may be hiding abandoned work.

| M1 | M2 | What we will say |
|---|---|---|
| SLOWER | UP | Accepted work waited longer and more work was left undecided. "Only the mix changed" fails as stated. This is compatible with stretched reviewers but does not show it. |
| SLOWER | NOT UP | Accepted work waited longer, without a large rise in undecided work. "Only the mix changed" fails as stated. |
| SLOWER | UNCLEAR | Only the first half: accepted work waited longer. |
| NOT MUCH SLOWER | UP | **Undecided.** Either weak work is being ignored, or reviewers take easy work and leave good work. The files cannot tell which. |
| NOT MUCH SLOWER | NOT UP | If M3 is UP: fits a changed mix, and we withdraw the overload reading as far as waiting is concerned. If M3 is not UP: these measures show no sign of either story. In both cases the reviewers' own burden stays unknown. |
| NOT MUCH SLOWER | UNCLEAR | Undecided. We withdraw only "accepted work now waits much longer". |
| FASTER | UP | **Undecided.** Fits picking easy work, and also fits more submissions from insiders. |
| FASTER | NOT UP or UNCLEAR | Accepted work waited less. We withdraw "accepted work now waits longer" and say nothing about reviewers. |
| UNCLEAR | any | **Undecided.** M2 to M4 are described and do not decide. |

Because the 30-day share is already known to have risen, the rows with M2 NOT UP are unlikely. The live question is mostly whether we land in a SLOWER row or in an undecided one.

**A SLOWER or FASTER label must also survive these checks.** In each of C1 to C5 the mean must stay on the same side of 0.50 and keep at least half its distance from it. In C6 it must stay on the same side. Otherwise the label becomes UNCLEAR and the failed check is named. For NOT MUCH SLOWER, the mean must stay below 0.60 in all six.

- **C1:** bots and drafts put back.
- **C2:** waiting time counted only on Monday to Friday (UTC), because Monday items reach a weekend later than Wednesday items.
- **C3:** only items created on Monday to Friday, in every year.
- **C4:** for VS Code, Home Assistant and Rust, whose 2026 samples span less than a day, only baseline items created in the same hours of the day. Cells with fewer than 5 merged items are listed as not checked, and that project keeps its main value.
- **C5:** follow-up of 90 days instead of 168.
- **C6:** each project left out in turn. The run without Ansible, the one project that did not grow, is also shown on its own.

**Two controls on a SLOWER label**

- **Ordinary change between years.** Run M1 for 2022 against 2021. If it is significant in the same direction, or its mean is at least as far from 0.50 as the 2026 result, the label becomes UNCLEAR: such shifts happened before.
- **Was it already there in 2025?** Compare 2026 with 2025 using working-day items only, with the same minimum of 8 merged items. Home Assistant drops out, with 5 such items in 2025. If the mean is 0.50 or lower, we must write "slower than in 2021–22, but not slower than in 2025", and may not connect the slowing to the 2026 rise in submissions.

**Link to volume.** Rank the 13 projects by growth (first column of the table above) and by M1, and compute Spearman's rank correlation. Only at `+0.56` or more may we write "the slowing was larger where submissions grew more". Otherwise we write "no link to growth was shown", not "there is no link". Without this link, a SLOWER result is not evidence that *success* caused the slowing.

## 7. Other explanations

| Explanation | Can these files separate it? |
|---|---|
| More weak submissions | Partly. M1 looks only at accepted work, so weak work that is refused does not enter it. Weak work that is ignored raises M2. |
| Accepted work became harder, larger or smaller | **No.** Size is not recorded. This can produce or hide a SLOWER result. |
| More submissions from project insiders, whose work is merged at once | **No.** Names and roles are not recorded. This can hide a real slowdown for outsiders. |
| Reviewers approve with less care | **No.** Waiting times would look healthy. |
| Programs closing inactive items | Partly. They can hide abandoned work in M2. M4 watches for this, but the files do not say who closed an item. M1 is not affected. |
| Maintainers added or lost | **No.** A project that recruited reviewers could absorb more work. Our result is about waiting, not effort per person. |
| Holidays and weekends | Partly. C2 and C3 handle weekends. Local holidays are not handled. |
| Release calendars and code freezes | **No.** One early June per year may fall at a different point in a project's cycle. |
| Only the first days of June are sampled | **No.** Results describe those days. For the busiest projects that is one day. C4 handles only the hour of day. |
| A slow drift over five years | Partly, through the two controls above. |
| An event touching all projects in June 2026 | **No.** More projects do not help: there is one 2026 and two baseline years. |
| Spam deleted by GitHub before the fetch | **No.** Older years may have been cleaned more thoroughly. This affects M2 and M3 more than M1. |

This list is why "slower on every measure" is read here as *slower service*, not as *overload*. The review of the proposal suggested the stronger reading. Harder accepted work, or a different set of submitters, would give the same picture without any shortage of reviewers.

## 8. Can 13 projects show anything?

This was estimated with invented data only: 13 projects, 24 merged items in each baseline year and 22 in 2026. Waiting times were assumed to vary widely (standard deviation 2 on the natural-log scale) and the true effect to differ between projects (0.3). The table gives the share of 600 runs, before the checks in section 6, which can only lower the SLOWER column.

| True change in wait | Labelled SLOWER, calm / noisy years | "Much slower" ruled out, calm / noisy years |
|---|---|---|
| none | 0.03 / 0.03 | 0.94 / 0.77 |
| 1.5 times | 0.52 / 0.27 | 0.33 / 0.26 |
| 2 times | 0.87 / 0.57 | 0.03 / 0.06 |
| 3 times | 1.00 / 0.92 | 0.00 / 0.00 |

"Calm" and "noisy" mean that a project's typical wait shifts between years by a standard deviation of 0.3 or 0.7 on the log scale. Which is closer to the truth is unknown, and we chose not to look.

- A doubling or more would probably be seen if years are calm. A rise of one half would often be missed or labelled NOT MUCH SLOWER, so that label never means "unchanged".
- For M2, a true rise of 10 points is called UP in 0.91 (calm) or 0.69 (noisy) of runs, and a rise of 5 points in 0.41 or 0.23. For M2, calm and noisy mean shifts of 3 and 8 points.
- For the link to volume, a true correlation of 0.5 passes the bar in only 0.38 of runs, and 0.7 in 0.71.
- These figures assume that projects vary independently. If something shared by all projects moved waits in 2026 (standard deviation 0.4), with no other change, the test would flag a difference in 0.33 of runs. A small p-value therefore means "these projects differed in these days", not "2026 is different in general".

## 9. Test of the code before it sees the real files

The program (`run_analysis.py`, standard library only, exact integers and fractions except for the t interval) must first pass tests on invented files with the same JSON layout. The simulation behind section 8 goes in the same folder as `power.py`, rebuilt from the description above with seed 20261223. It must agree with the table to within 0.06.

**Small cases worked by hand**

- Waits {1, 3} against {2, 2} give M1 = 0.50. Waits {5} against {1, 5} give 0.75. Swapping the two sides gives one minus the value.
- Thirteen equal positive changes give `p = 2/8192`.
- An item closed exactly at 168 days counts as inside. One second later it is outside.
- Friday 18:00 to Monday 06:00 is 12 hours on the working-day clock.
- A changed input file, or a state that contradicts the dates, stops the program.

**Invented worlds with a known answer.** Use 200 runs each, with the section 8 calm settings. Unless stated, the figures are for the label before the checks of section 6.

| World | Must give |
|---|---|
| A. Nothing changes | SLOWER in at most 8% of runs |
| B. Every wait is 3 times longer | SLOWER in at least 85% |
| C. Many weak items added and closed within 3 days, good work unchanged | SLOWER in at most 8%; M3 UP in at least 85% |
| D. Easy work merged as before, 30% of good work left hanging | "Undecided" from the reading table in at least 75%; "fits a changed mix" in at most 5% |
| E. Nothing changes, but old items also have merges years later | same limits as A; without the 168-day cut the medians must visibly differ, which shows that the cut does its job |
| F. A third of items abandoned in 2026 and closed by a program on day 60 | M2 ends as NOT UP in at most 5% |
| G. Reviewers unchanged, accepted work 3 times harder | SLOWER in at least 85%, **the same as B** |

World G is there to fail in the open. It shows that the program cannot tell stretched reviewers from harder work, and the results page must say so beside any SLOWER label. These invented worlds test the code. They are not evidence about real projects.

## 10. Order of work and stopping

1. The coordinator commits this plan.
2. Write the code and tests. Run them on invented files only. The program must refuse to open the real files until `FREEZE-SPEC.json` exists and matches.
3. Write `FREEZE-SPEC.json` with SHA-256 values for this plan, the code, the tests and the 13 input files. Commit.
4. Run once on the real files. Write every project's numbers, including those that go against the headline, to `results/` and `RESULTS.md`.
5. If a bug is found after the run, keep the first output, explain the bug, and show both results. Do not change a threshold, a year, a project or a follow-up length.

**Then stop.** Whatever the label, there is no second round on these files. Moving from "waited longer" to "reviewers were used up" would need, for a wider set of dates: who submitted and whether they were regulars, when a person first replied, who reviewed and how often, the size of each change, and who closed it. That is a new download and needs Ren's yes. It is worth asking for if the label is SLOWER, or if the result is the undecided pattern "accepted work not much slower, more left hanging", since those fields would separate the remaining stories. If M1 is UNCLEAR because years are simply too noisy, more dates per year matter more than more fields.

**Not claimed under any result:** that reviewers are exhausted, that they left, that AI caused anything, that these projects stand for open source in general, or that early June stands for the year. The projects were chosen by the earlier study because they are well known. They are not a random sample.
