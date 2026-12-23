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

M1 is the chance that an accepted 2026 item took longer than an accepted item of 2021 or 2022 from the same project. A value of 0.50 means no difference.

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
| 2022 against 2021, ordinary change | 0.525 | 0.445 to 0.605 | 0.58 | 7 / 6 |
| 2026 against 2025, opened Monday to Friday (12 projects) | 0.579 | 0.496 to 0.663 | 0.12 | 9 / 3 |
| Items merged within 30 days only (12 projects) | 0.531 | 0.462 to 0.600 | 0.44 | 6 / 6 |

- With each project left out in turn (C6), the mean stays between 0.485 (without pandas) and 0.544 (without FastAPI).
- The checks decide only when there is a label to test. Here there was none. Had the ratio met its limit, C2, C3 and C5 would still have refused NOT MUCH SLOWER, since their upper ends exceed 0.60.
- On average, 2022 moved further from 2021 (0.525) than 2026 moved from the two together (0.507).
- FastAPI drops out of C5 and of the 30-day version, and Home Assistant out of the 2025 comparison, for having fewer than 8 merged items in a needed year.

Shares, 2026 minus the mean of 2021 and 2022, in percentage points. None of these decides.

| Measure | Mean | 90% interval | p | Up / down | Label | Bots and drafts put back |
|---|---|---|---|---|---|---|
| M2, undecided after 90 days | +2.5 | −4.9 to +9.9 | 0.63 | 11 / 2 | UNCLEAR | +2.0, UNCLEAR |
| M2b, the same among items not refused | +3.3 | −7.1 to +13.6 | 0.68 | 11 / 2 | UNCLEAR | +3.4, UNCLEAR |
| M3, closed unmerged within 7 days | +5.2 | +0.8 to +9.5 | 0.055 | 9 / 3 | NOT UP | **+6.1, p = 0.030, UP** |
| M4, closed unmerged from day 31 to 90 | +1.9 | −0.2 to +4.0 | 0.12 | 7 / 5 | NOT UP | +2.4, NOT UP |
| M4b, closed unmerged from day 8 to 90, among items not refused in 7 days | **+5.6** | +1.3 to +9.9 | 0.033 | 9 / 3 | **UP** | +6.6, p = 0.005, UP |
| Undecided after 30 days (already known) | +4.1 | −6.2 to +14.4 | 0.56 | 10 / 3 | UNCLEAR | +3.7, UNCLEAR |

- **The undecided share moved up in 11 of 13 projects, yet its mean is unclear.** FastAPI fell by 43 points and pulls the mean down. M2 alone met the rule for NOT UP; it became UNCLEAR because M4b rose and late closing may hide abandoned work.
- **M4b is the only one of these labelled UP in the main sample.** It may mean abandoned work closed late, or weak work refused after more than a week. These files cannot tell which. Several measures were tested without a correction for their number.
- M3 just misses UP, and reaches it when bots and drafts are put back. "NOT UP" there does not mean "no rise".
- The earlier study found a rise in the 30-day share (`p = 0.020`) with 16 projects and a test on ranks. With these 13 projects, these exclusions and a test on the mean, no clear rise appears.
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

None from the frozen plan. The first frozen version (`0351559b68`) was changed after an outside reading and frozen again (`41839f146c`) before the one run. No frozen file was changed afterwards.

One remark made after seeing the result: the projects differed from each other far more than the invented data in section 8 of the plan assumed. The spread of the ratios, on the natural-log scale, is 2.1, against about 0.7 to 1.0 in the invented worlds. The power table was therefore too hopeful for these files.

## What this does not show

- It does not show that nothing changed. The interval still includes more than a doubling.
- It says nothing about whether reviewers are stretched, tired or fewer, and nothing about AI. The files record neither.
- It is not a blind forecast: the rise in the 30-day share was known before the plan was written.
- It covers the first submissions of June in well-known projects, not open source in general and not the year.

## What would change it

The plan allows no second round on these files. Because the projects and years are noisy, more dates per project would help more than more fields. To say anything about reviewers, one would also need who reviewed and when they first replied, who submitted, how large each change was, and who closed it. Either is a new download and needs Ren's yes.
