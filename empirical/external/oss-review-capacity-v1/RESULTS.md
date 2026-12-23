# Result: whether accepted submissions took longer to merge in June 2026 is unclear

`oss-review-capacity-v1`, run once on 23 December 2026 under the [frozen plan](PROTOCOL.md). All numbers are in [results/results.json](results/results.json).

## The question and the answer

We began with this question: when submissions become cheap, does a successful open-source project wear out the review attention it depends on? The saved files cannot answer it. They can answer a smaller one: in 13 well-known projects, did submissions opened in early June 2026 and later accepted take longer from opening to merging than those of June 2021 and 2022?

**Label: UNCLEAR.** The sentences fixed in advance for this case are:

> Undecided. Whether the time from opening to merging of accepted items changed is unclear. M2 to M4b are described and do not decide.
>
> What was measured is the time from opening to merging of accepted items. It includes the author's own time and automated tests. It is not reviewer time.

So we may not say that accepted work now takes longer, and we may not say that it does not take much longer. The reading "only the mix of submissions changed" is neither weakened nor supported.

## The deciding measure (M1)

M1 is the chance that an accepted 2026 item took longer than an accepted item of 2021 or 2022 from the same project. A value of 0.50 means no difference. The items are the first 40 submissions of June in each year (30 for FastAPI in 2021). "Accepted" means merged within 168 days of opening. Bots and items marked as drafts are left out unless a line says they were put back. The typical ratio is the median of 2026 time divided by earlier time over all such pairs, averaged over projects on a log scale.

- **Mean 0.507, 90% interval 0.417 to 0.597, p = 0.90.** Seven projects moved up and six down. All 13 counted.
- **Typical ratio of waiting times: 0.88, 90% interval 0.31 to 2.45.** Anything from a third of the old time to more than double remains possible.

SLOWER failed: the mean is almost exactly one half. NOT MUCH SLOWER failed because the upper end for the ratio is 2.45 and the plan required less than 2. The upper end for M1, 0.597, only just met its own limit of 0.60.

The projects disagree strongly. Among accepted items, FastAPI's median went from 82 and 69 days to 4 hours, and React's from 1 and 14 hours to 15 days.

## The other named measures

| Measure | Mean | 90% interval | p | Up / down |
|---|---|---|---|---|
| C1, bots and drafts put back | 0.497 | 0.414 to 0.581 | 0.96 | 7 / 6 |
| C2, only Monday to Friday counted | 0.521 | 0.430 to 0.612 | 0.70 | 8 / 5 |
| C3, only items opened Monday to Friday | 0.509 | 0.416 to 0.602 | 0.88 | 8 / 5 |
| C5, 90 days of follow-up (12 projects) | 0.540 | 0.472 to 0.609 | 0.31 | 7 / 5 |
| 2022 against 2021, ordinary change | 0.525 | 0.445 to 0.606 | 0.58 | 7 / 6 |
| 2026 against 2025, opened Monday to Friday (12 projects) | 0.579 | 0.496 to 0.662 | 0.12 | 9 / 3 |
| Items merged within 30 days only (12 projects) | 0.531 | 0.462 to 0.600 | 0.44 | 6 / 6 |

- With each project left out in turn (C6), the mean stays between 0.485 (without pandas) and 0.544 (without FastAPI).
- The checks decide only when there is a label to test. Here there was none. Had the ratio met its limit, C2, C3 and C5 would still have refused NOT MUCH SLOWER, since their upper ends exceed 0.60.
- On average, 2022 moved further from 2021 (0.525) than 2026 moved from the two together (0.507).
- Projects left out for having fewer than 8 merged items in a needed year: FastAPI in C5 (6 in 2021, 12 in 2022, 17 in 2026) and in the 30-day version (3, 4 and 17); Home Assistant in the 2025 comparison (4 in 2025, 35 in 2026). In the main measure the 13 projects have between 12 and 36 merged items a year, so each project's own figure is rough.

Shares, 2026 minus the mean of 2021 and 2022, in percentage points. None of these decides.

| Measure | Mean | 90% interval | p | Up / down | Label | Bots and drafts put back |
|---|---|---|---|---|---|---|
| M2, undecided after 90 days | +2.5 | −4.9 to +9.9 | 0.63 | 11 / 2 | UNCLEAR | +2.0, UNCLEAR |
| M2b, the same among items not refused | +3.3 | −7.1 to +13.6 | 0.68 | 11 / 2 | UNCLEAR | +3.4, UNCLEAR |
| M3, closed unmerged within 7 days | +5.2 | +0.8 to +9.5 | 0.055 | 9 / 3 | NOT UP | **+6.1, p = 0.030, UP** |
| M4, closed unmerged from day 31 to 90 | +1.9 | −0.2 to +4.0 | 0.12 | 7 / 5 | NOT UP | +2.4, NOT UP |
| M4b, closed unmerged from day 8 to 90, among items not refused in 7 days | **+5.6** | +1.3 to +9.9 | 0.033 | 9 / 3 | **UP** | +6.6, p = 0.005, UP |
| Undecided after 30 days (already known) | +4.1 | −6.2 to +14.3 | 0.56 | 10 / 3 | UNCLEAR | +3.7, UNCLEAR |

- **The undecided share moved up in 11 of 13 projects, yet its mean is unclear.** One of the 11, pandas, moved by only 0.03 points. FastAPI fell by 43 points and pulls the mean down. A check made after the result was known, outside the plan: without FastAPI the rise in M2 is 6.3 points (90% interval 3.0 to 9.5, `p = 0.002`) and in M2b 8.7 points (4.6 to 12.7, `p = 0.001`). This decides nothing, because leaving out a project after seeing its result is not a fair test. Taken by itself, M2 met the rule for NOT UP. It became UNCLEAR because M4b rose and late closing may hide abandoned work.
- **M4b is the only one of these labelled UP in the main sample.** It leans on FastAPI too: in a check made after the result was known, outside the plan, leaving FastAPI out gives +5.3 points (90% interval 0.6 to 9.9, `p = 0.066`). It may mean abandoned work closed late, or weak work refused after more than a week. These files cannot tell which. Several measures were tested without a correction for their number.
- M3 just misses UP, and reaches it when bots and drafts are put back. "NOT UP" there does not mean "no rise".
- The earlier study found a rise in the 30-day share (`p = 0.020`) with 16 projects and a test on ranks. Our test on the mean shows no clear rise, mainly because one project, FastAPI, fell by a large amount. A check made after the result was known, outside the plan: a rank test on these same 13 projects gives `p = 0.048`. The earlier finding is therefore not contradicted.
- **Link to growth.** The rank correlation of M1 with growth in submissions is −0.39 by year and −0.55 by June (−0.30 and −0.37 with C2 and C3). The plan allows a sentence on this only under SLOWER, so we write none.

## Every project

M1 above 0.50 means longer in 2026. The last five columns are changes in percentage points.

| Project | Median time to merge 2021 / 2022 / 2026 | M1 | Typical ratio | M2 | M2b | M3 | M4 | M4b |
|---|---|---|---|---|---|---|---|---|
| ansible/ansible | 1.9 d / 11.2 h / 21.0 h | 0.53 | 1.48 | +7.5 | +7.5 | 0.0 | −1.2 | −4.3 |
| django/django | 10.2 h / 20.4 h / 1.2 d | 0.58 | 1.76 | +2.1 | +5.9 | +13.5 | +4.2 | +4.7 |
| fastapi/fastapi | 81.8 d / 68.9 d / 4.1 h | 0.06 | 0.0025 | −43.0 | −61.7 | +14.3 | −1.0 | +9.5 |
| home-assistant/core | 2.4 h / 6.1 h / 2.1 h | 0.38 | 0.49 | −1.1 | −1.3 | −5.1 | −1.2 | −1.4 |
| kubernetes/kubernetes | 3.5 d / 7.1 d / 6.1 d | 0.54 | 1.23 | +10.7 | +12.2 | +2.4 | −2.6 | −3.0 |
| microsoft/vscode | 6.8 h / 0.9 h / 1.2 h | 0.48 | 0.81 | +20.4 | +22.6 | +1.0 | +3.0 | +3.2 |
| numpy/numpy | 6.6 h / 7.2 h / 17.4 h | 0.64 | 2.56 | +9.9 | +12.8 | +2.7 | +4.9 | +4.5 |
| pandas-dev/pandas | 4.6 h / 1.6 d / 3.8 d | 0.76 | 5.64 | 0.0 | +1.5 | +16.8 | +5.1 | +20.0 |
| python/cpython | 1.2 h / 23.8 h / 2.9 h | 0.41 | 0.42 | +1.3 | +0.7 | −6.4 | −1.2 | +1.2 |
| react/react | 1.1 h / 14.0 h / 15.1 d | 0.75 | 21.0 | +11.2 | +21.6 | +2.9 | +1.5 | +20.1 |
| rust-lang/rust | 2.6 d / 17.6 h / 2.3 d | 0.59 | 1.52 | +0.4 | +1.4 | +11.4 | 0.0 | 0.0 |
| scikit-learn/scikit-learn | 4.8 d / 2.7 d / 1.6 d | 0.39 | 0.40 | +4.1 | +10.4 | +18.6 | +13.2 | +18.1 |
| vercel/next.js | 2.3 d / 2.2 d / 1.1 d | 0.48 | 0.76 | +8.7 | +8.9 | −5.0 | +0.2 | +0.2 |

curl, Go and PyTorch were left out by the plan, because GitHub does not show most of their accepted work as merged. The five-year split into merged, closed and undecided is in the JSON file.

## Deviations

None from the frozen plan. The first frozen version (`0351559b68`) was changed after a check by a separate AI agent that had not written it, and frozen again (`41839f146c`). Another separate AI agent checked the refrozen version on invented data and found nothing that blocked the run. No frozen file was changed afterwards.

After the run, a further separate AI agent recalculated the results and found no error in the stored numbers. This page was then corrected: three rounded interval ends, missing definitions and counts, and the reading of the undecided shares. No label or stored result changed.

One remark made after seeing the result: the projects differed from each other more than the invented data in section 8 of the plan assumed. The spread of the ratios, on the natural-log scale, is 2.1. In invented data with the plan's settings it averages about 0.65 (calm years) to 0.93 (noisy years); these two figures come from the last agent's own simulation, which is not saved with this study. Much of the spread comes from FastAPI; without it the spread is 1.15. The power table was therefore too hopeful for these files.

## What this does not show

- It does not show that nothing changed. The interval still includes more than a doubling.
- It says nothing about whether reviewers are stretched, tired or fewer, and nothing about AI. The files record neither.
- It is not a blind forecast: the rise in the 30-day share was known before the plan was written.
- It covers the first submissions of June in well-known projects, not open source in general and not the year.

## What would change it

The plan allows no second round on these files. More dates per project would reduce the noise within projects and between years. They would not by themselves explain why projects such as FastAPI and React moved in opposite directions. To say anything about reviewers, one would also need who reviewed and when they first replied, who submitted, how large each change was, and who closed it. Either is a new download and needs Ren's yes.
