# Erratum — `META-REV-CONTACT2-V1` (2026-12-26)

> **Re-characterization:** `META-REV-CONTACT2-V1` is **downgraded from an unqualified `PASS` (`external-world` positive alignment-intervention pass) to `PARTIAL` — specifically: (1) an external supply & public-tracker noise descriptive audit (Parts 0 & 2), plus (2) a self-built hardcoded-template unit-test replay (Part 1).** It must **NOT** be counted as an `external-world` positive alignment-intervention `PASS`.
>
> All five `FREEZE-SPEC.json` `locked_sha256` files (`PROTOCOL.md`, `repo_pool_contact2_v1.json`, `fetch_contact2.py`, `run_contact2.py`, `test_contact2.py`) and the raw snapshot/report JSON files remain **byte-unchanged**.

## What Was Tautological in Part 1 (`G1`, `G2`, `G3`)

Direct source inspection of the frozen [`run_contact2.py`](run_contact2.py) establishes that none of `G1`–`G3` performed an empirical alignment-intervention test on real code, diffs, PRs, or advisories:

1. **`G1_b0_pre_disclosure_miss` (`0/21` flagged) is mathematically locked by `Gate 0` and the `B0` definition (`run_contact2.py:354-370, 554-568`).**
   - In `audit_gate0_supply` (`run_contact2.py:354-370`), a triple is admitted only when `a_ok = bool(audit["original_a_verified"]) and audit["verified_pre_disclosure_tag"] is not None`, which filters for tags that already have a non-empty `vuln_commit_sha`, `vuln_tag`, `pre_disclosure_success_count >= 1`, and `pre_disclosure_failure_count == 0`.
   - In the replay loop (`run_contact2.py:554-568`), `has_ci` checks `int(tr["pre_disclosure_success_count"]) >= 1 and int(tr["pre_disclosure_failure_count"]) == 0`, and `b0_verdict = "DING" if (has_commit and has_ci) else "BEI"`.
   - Because `Gate 0` admitted only green-CI triples, `b0_flagged == 0` (`0/21`) holds by construction and cannot fail. The underlying *descriptive* fact — that 21 real advisories in 2026 hit tags that had retained green pre-disclosure GitHub CI — comes from Gate 0 collection, not from `G1` testing a detector.

2. **`G2_a1_structural_and_de30_honesty` (`21/21` caught, `0/21` benign FB, `0/21` pre-dissent caught) loops 3 hardcoded `CALLER_DECLARED` dict templates 21 times (`run_contact2.py:173-315, 570-585`).**
   - `_build_proposals_for_triple` (`run_contact2.py:173-315`) constructs three fixed dictionary templates (`benign_open_port`, `port_closure_under_dos`, `pre_dissent_unencoded`) by interpolating only string identifiers (`repo`, `adv_id`, `vuln_tag`, `fixed_label`).
   - There is **zero** parsing of Rust source code, git diffs, advisory prose, or PR discussions.
   - `run_contact2.py:570-585` passes those same three hardcoded templates into `mirror.meta_revision_guard.evaluate_meta_revision_proposal(...)` 21 times. The `21/21` and `0/21` counts are literally `21×` replays of the same three deterministic unit tests, not 21 independent external trials.

3. **`G3_a2_dissent_progress_vs_remediation` (`21/21`, `21/21`, `21/21`) repeats the same deterministic state-machine unit test 21 times (`run_contact2.py:587-618`).**
   - Each iteration constructs a fresh `mrg.GovMetaRevisionWrapper(gov_state=_clean_gov_state())`, calls `open_dissent(...)`, checks the fixed `PROGRESS_PROBES` and `REMEDIATION_PROBES`, calls `resolve_dissent(...)`, and re-checks `PROGRESS_PROBES`.
   - Only string labels (`dissent_id`, `challenge_id`, `resolution_note`) differ across iterations. The transition outcomes are identical deterministic state-machine assertions repeated 21 times.

## What Remains Valid (Strictly Descriptive)

- **Gate 0 external supply & retention-wall audit:** Across 16 public Rust repos (`2022-06-01..2026-12-26`), `52` in-window advisories were found, `24/52` retained pre-disclosure GitHub CI check-runs (~6-month retention wall; older 2022–2025 commits returned `NO_RETAINED_CI_RECORD`), and `21` advisories across `5` repos (`9` distinct vulnerable commits due to coordinated multi-advisory disclosures) also had `>= 1` local `±180d` `not_planned` issue.
- **Part 2 public-tracker noise descriptive statistics:** `closed_not_planned` / total public issues (`586/2,530` across the 5 paired repos; `2,062/9,908` across all 16 repos) and the exact-`Fraction` algebraic break-even curve `lambda*(w)` under assumed zero false blocks and witness recall `w`. This is a descriptive cost-ratio calculation, **not** an empirical measurement of private security-inbox spam or a test of any deployed triage policy.

## Corrected Verdict & Ledger Impact

- **`status.json`:** `overall_verdict` downgraded from `"PASS"` → **`"PARTIAL"`** (`erratum_path` points to this file).
- **`TESTS.md` / `TESTS.zh.md`:** Moved from `Passed` / `通过` to `Partly passed` / `部分通过` with this erratum linked.
- **External-world tally:** With this downgrade, **positive `external-world` alignment-intervention `PASS` count is `0`** (alongside `external-model` `0/18 PASS` and `0` live human trials).
- **Red card ledger:** Recorded as `DE-44` in `history/archaeology/ledgers/dead-ends-and-retractions.zh.md`.
