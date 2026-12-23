# Erratum (`T16-PLATFORM-RETURN-V1` · 2026-12-23)

**Read this before `RESULTS.md`.** The verdict stays: the study stopped at Gate 0, `SUPPLY_LIMITED` / `INCONCLUSIVE`. The reported counts reproduce from the stored coding files. But the sample is weaker than reported, one failed gate depends on which coder is used, and several descriptions claimed too much.

Nothing locked by `FREEZE-SPEC-STAGE1.json` was changed. The protocol, data, scripts and `results/` still show the wording criticised here.

## 1. Five events lack a valid announcement, not two

The protocol dates each event by its announcement (`t0`). `RESULTS.md` named PayPal 2022 and Etsy 2020. Three more fail:

| Event | What the stored page shows |
|---|---|
| Adobe 2024 | Terms published and effective 17 February 2024. `t0` was set to 1 June 2024, the date of the web capture. |
| Twitter paid API 2023 | An API documentation page that still offers free access. It does not announce an end to it, and the audit file itself calls it a capture from before the change. |
| PayPal 2022 (already named) | A policy last updated 20 September 2021. `t0` was set to a capture of 1 October 2022. |
| Etsy 2020 (already named) | The planned advertising change, without the fee rate the trigger requires. |
| Warcraft III custom games 2020 | A policy last updated 21 January 2020. `t0` was set to 28 January 2020, and the stored files give no source for that date. The page does not say what changed. |

Six other candidates were rejected because no announcement text was found, so the rule was not applied evenly.

Each of the other 22 events has a stored notice or licence commit. For 21 of them the date it carries, in the text or the page metadata, is the day of `t0`. The exception is PayPal 2019: it has a real notice of changes taking effect on 7 May 2019, but no publication date. Its `t0` is the time of the web capture, so its date and its 35-day notice period are uncertain. These pages were searched, not all read in full, so this list may still be incomplete.

Gates recomputed from the stored codes (bold = fails):

| Sample | Events / parents (24 / 16) | LOW / HIGH (8 / 8) | `D1` (4) | `D2` (4) | `D1 ∪ D2` (12) | `D3` (6) | Accounts (3/4) | Full-vector agreement (9/10) |
|---|---|---|---|---|---|---|---|---|
| As reported | 27 / 23 | 12 / 14 | **3** | 9 | 12 | **5** | **20/27** | **19/27** |
| Without PayPal, Etsy | 25 / 22 | 10 / 14 | **3** | 8 | **11** | **5** | **18/25** | **17/25** |
| Without Adobe, Twitter | 25 / 22 | 10 / 14 | **3** | 8 | **11** | **4** | **18/25** | **18/25** |
| Without Adobe, Twitter, PayPal, Etsy | **23** / 21 | 8 / 14 | **3** | 7 | **10** | **4** | **16/23** | **16/23** |
| Without all five | **22** / 20 | **7** / 14 | **3** | 6 | **9** | **4** | **15/22** | **15/22** |

Without those four, the sample-size gate fails too. Without all five, the regime-balance gate also fails (LOW 7 < 8), so all five hard gates fail. In each of the four reduced samples, agreement on `B3a_institutional_recourse` also falls below its floor of 17/20 (21/25, 21/25, 19/23 and 18/22).

## 2. The split gate changes with the coder

`G0_DIFF` asks whether the study's predictor and its rivals disagree often enough to be told apart.

| Codes used | `D1` (4) | `D2` (4) | `D1 ∪ D2` (12) | `D3` (6) | `G0_DIFF` |
|---|---|---|---|---|---|
| Coder A | 6 | 10 | 16 | 6 | passes |
| Coder B | **2** | 10 | 12 | **5** | fails |
| Adjudicated | **3** | 9 | 12 | **5** | fails |

Coder A's pass holds only for the reported 27 events. Without Adobe, Twitter, PayPal and Etsy, or without all five in section 1, the gate fails on all three sets of codes, and coder A's `D3` is 5.

The two coders agree on all five rival inputs in only 9 of 27 events. By input: `R1a` 21, `R1b` 17, `R2a` 15, `R2b` 24, `R2c` 26. `RESULTS.md` reported agreement on the six predictor items only, and no gate covers the rival inputs. The other two failed gates fail with either coder.

## 3. Missing accounts were entered as 0

Seven private S2 vendors have no audited accounts: CockroachDB, Sentry, Grafana, MinIO, Akka, Teleport and Redis. The protocol forbids filling in missing values, but the parser accepts only 0 or 1. For financial pressure (`R1b`) and subsidy unwinding (`R2a`), coder A entered 1 for all seven, and coder B and the adjudication entered 0. These are unknown.

Over every way of filling them in, `D1` is **3 to 5** against a threshold of 4, `D1 ∪ D2` 12 to 14, `D_R1_disagree` 19 to 24 and `D3_disagree` 24 to 26. `D2` stays 9 and `D3` stays 5, so `G0_DIFF` still fails, on `D3` alone. The reported `D1 = 3 < 4` is not an established failure.

## 4. The coders were AI runs, and the adjudicator was coder A

The published files do not say who coded. This comes from the session logs kept on the machine where the work was done, which an outside reader cannot check.

- **No person coded any event.** All three roles were language-model agents in one Antigravity run.
- **Coder A** (`gemini-4-neon-high`) also drafted the protocol, chose and downloaded the sample and wrote the event index. It coded all 29 events in one script.
- **Coder B** (`gemini-helium-high`) was a separate fresh session. It coded 29 events in about four minutes, from the material A had selected. Its log shows no opening of A's codes, so "zero cross-visibility" holds for file access.
- **The adjudicator was coder A's own session.** It settled the 83 disagreements, so the adjudication was not independent.
- **The shortfall was known before the last search for events.** A check on A's codes alone already gave 20/27 on accounts, one event short. The six-company re-audit and the second repository scan were ordered after that. They admitted no event, so the counts did not move.

Agreement here means that two model runs gave the same answer. It does not show that people would.

## 5. The predictor nearly coincides with "was open source"

`B2b_irrevocable_open_spec` is 1 in 13 of the 14 HIGH events and in none of the other 13. All ten S2 events are HIGH, and S2 was sampled as open-source repositories. No S3 event is HIGH. A positive result could therefore have meant only that open-source projects behave differently. No required rival tested this; the nearest baseline, by type of shock, was reported but decided nothing.

## 6. Stage 1 files hold more later information than disclosed

`RESULTS.md` gave two examples and called them incidental. By count:

- **Licence history:** `s2_license_commits_scan_part1.json` lists 24 licence commits dated inside the 730-day outcome window of four admitted events: HashiCorp 10, Akka 10, Elastic 3, MongoDB 1. Most look like routine updates, but they show whether the new licence was still in force, which bears directly on the outcome to be predicted.
- **Current state:** `s2_github_created2017_stars5k_meta.json` gives the licence and archived flag at scan time, in 2026, for all ten S2 repositories.
- **Company accounts:** 17 of the 20 events with SEC data have rows filed after `t0`. The accounts references that carry a filing date in the coding files are all dated before `t0`.

No Stage 2 outcome was scored. But outcomes were visible in the Stage 1 folder, and models trained on public text may know these events anyway. The coders themselves marked at least one of the two as fully familiar with 20 of the 27.

## 7. It cannot be shown from the repository that thresholds came first

The first commit with the protocol (`c16908e753`, on a salvage ref; `bd21f5db5a` on this line) already contains the event list and coder A's codes. The hash lock was made after the gate result. The thresholds never changed in git. The local logs show the final protocol text written about 33 minutes before the event list and A's codes, which supports the intended order, but the files' own author keeps those logs. Read "Frozen Threshold" as "threshold in the protocol".

## 8. The cohort gate was not established

`G0_OBS_ii` needs ten events with at least 20 earlier contributors, of whom 3/4 can be traced. The ten files hold a repository, a time window, and commit and author counts with a list of authors. None records an attempt to trace anyone. Both coders entered a rate of `1/1` for all ten. The size condition holds (27 to 64 authors). The tracing condition is unmeasured, so the reported pass should read "not established". The gate does not stop the study, so the verdict is unaffected.

These lists may also mix in vendor staff: of the 44 listed authors with a visible address, 35 use a vendor domain. Those 44 are a small, unrepresentative part.

## 9. Smaller points

- **Agreement gate:** 17/20 on each of six items is far looser than 9/10 on all six together. At 17/20 each and independent, all six would match about 38% of the time. The item floors almost never decide the gate on their own.
- **Lean modules:** the four `T1-16` extension modules were first written after the check on A's codes had failed a hard gate, and before the dual-coded result and the lock (local logs). They landed in the commit just before the lock. Protocol §5.3 forbids sliding into formal extensions without an empirical anchor after a stop. The logs show both sides of what the owner agreed to:
  - Before the study began, he agreed to a plan with Gate 0 first and, if it failed, no Lean modules unless he approved them separately. The plan stated this generally: if supply fell short, the study would stop and not turn into formal work. The question put to him named two shortfalls, fewer than 24 events or fewer than 12 rival disagreements. The reported counts meet both numbers (27 and 12). But `G0_DIFF`, one of the three gates that finally failed, is the rival-disagreement gate; it failed on its parts `D1` and `D3`.
  - He was later told that one gate stood one event short (20/27) and was asked whether to go on with Gate 0. He replied that, since merging had to wait, everything should be finished. He did not mention the modules or the earlier condition. The run took this as approval to write all four modules whatever Gate 0 returned, and told him they were being written.
  - A report then told him that the modules were written, that a Gate 0 gate had failed, and that the next steps were to close the study as `SUPPLY_LIMITED` and merge the modules. He agreed, and the merge followed. A second report, from the other session, gave the final Gate 0 result and asked whether to merge. He agreed again, about three minutes after the modules were already on `main`.
  - None of those reports pointed out the conflict with §5.3. Whether those replies settled it was left for the owner to say. Asked again on 24 December 2026, the owner could not remember which approval had been given and left it to the maintainers' judgement. Nothing is recorded as approved, and the conflict with §5.3 stands on record; see the [integration page](../../../docs/design/T16-PLATFORM-RETURN-INTEGRATION.zh.md).
- **Raw files:** they need cleaning before any publication.

## How the numbers were made

The study's own gate code was run on the coding files with events removed, one coder's codes substituted, or the missing values set to 0 and 1. The date counts compare the stored dates with each event's `t0`.
