# Hard Transfer Battery v2 — Preregistered Blinded A/B/C Evaluation Protocol (`B1`)

- **Status:** **LOCAL PREPARATION & PRE-CALIBRATION ONLY (`AGENTS.md` Rule 7).** **Zero external humans have been tested yet.** Do NOT distribute outside this Mac until Ren explicitly authorizes external cold reads.
- **Motivation:** In the 30 November 2026 six-review assessment (`_process/reviews/2026-11-30/SIX-DECISIONS.md`) and an earlier local blinded post-mortem audit against published SRE/ML/OWASP checklists, earlier transfer exercises hit ceiling ties (`5/5` vs. `5/5` on `REPAIR-COOP-TRANSFER.md`; `12/12` vs. `12/12` on public post-mortem bugs). A transfer test that unassisted or checklist readers already ace cannot measure causal teaching value.
- **Design Goal:** Measure whether reading the concise **Seeing the Way (`见道`)** maps genuinely improves structural reasoning on four **non-ceiling, numerically checkable operational problems** compared against **both** a strong external engineering/decision checklist and an unassisted control—without leaking internal jargon, theorem names, or answers.

---

## 1. Three-Arm Randomized Blinded Design

Participants (future authorized external human readers; optionally local AI calibration runs kept strictly separate in reporting) are randomly assigned (`1:1:1`, stratified by language EN / ZH and domain background when human sampling begins) to one of three arms:

| Arm | Assigned Reading (ONLY file given beside `BATTERY-*.md`) | Purpose |
| --- | --- | --- |
| **Arm A (Map Treatment)** | **EN:** [`theories/becoming/ONE-PAGE.md`](../../theories/becoming/ONE-PAGE.md) (~16–21 min read)<br>**ZH:** [`theories/becoming/daoli/DAOLI-SA-CONTEXT.zh.md`](../../theories/becoming/daoli/DAOLI-SA-CONTEXT.zh.md) (exact pair frozen in `FREEZE-SPEC.json`) | Tests whether the map transfers non-obvious structural discipline (coupled clocks, cyclic transitions, fiber splits + noisy escalation cutoffs, and Firewalls 1–2) to fresh operational cases. |
| **Arm B (Strong External Rival)** | [`BASELINE-CHECKLIST.md`](BASELINE-CHECKLIST.md) (1-page SRE / Progressive Delivery / OWASP Defense-in-Depth / Cost–Benefit & Decision Analysis reference, ~4–6 min read) | Genuine, non-strawman industry-standard rival ensuring Arm A cannot claim credit merely for prompting structured thinking or checklists. |
| **Arm C (Unassisted Control)** | *None* (`BATTERY-EN.md` or `BATTERY-ZH.md` only) | Measures baseline unaided performance and verifies that the battery does not suffer from a ceiling effect. |

> **Honest Reading-Scope Asymmetry Note:** Arm A's assigned readings (`ONE-PAGE.md` / `DAOLI-SA-CONTEXT.zh.md`) are longer and denser than the 1-page external rival (`BASELINE-CHECKLIST.md`). This comparison therefore tests the deployed concise map as written against a concise practitioner checklist—not equal-word-count parity. Every cohort must log reading time alongside total completion time and report time-adjusted sensitivity alongside raw 0–20 scores so any Arm A advantage is interpreted honestly.

### Zero-Leakage Administration Rules
1. **Strict file isolation:** Participants receive **ONLY** `BATTERY-EN.md` (or `BATTERY-ZH.md`) and their assigned Arm reading (if Arm A or Arm B). They MUST NOT see `PROTOCOL.md`, `SCORING-KEY-EN.md`, `SCORING-KEY-ZH.md`, `README.md`, `FREEZE-SPEC.json`, or any Lean source file until after saving their verbatim first response.
2. **No coaching or hints:** Administrators do not clarify traps, confirm arithmetic, or hint at multi-phase bridges, reserve-coupled clocks, or cutoffs.
3. **Verbatim first-response preservation:** Every participant fills out and submits the verbatim First-Response Form at the bottom of `BATTERY-*.md` before viewing any scoring key. Record time spent and any tools used (basic calculator allowed and logged; AI assistance disallowed for human trials and logged if violated).
4. **Blinded scoring:** Before grading, an anonymizer strips arm metadata, reading citations, and participant identifiers from the four case answers and assigns random packet IDs. At least one independent scorer (two scorers with Cohen's kappa logged for human cohorts) grades every anonymized packet strictly against `SCORING-KEY-EN.md` or `SCORING-KEY-ZH.md`. Citations to reading passages are logged separately *after* unblinding and earn **zero** rubric points on their own.

---

## 2. Rubric Structure & Anti-Ceiling Trap Diagnostics (20 Points)

Each battery contains **4 cases × 5 binary (`0/1`) items = 20 points total**:

| Case | Structural Principle Tested (Sealed from Participant) | Key Anti-Ceiling Traps (`T1`–`T4`) | Points |
| --- | --- | --- | ---: |
| **Case 1** | Two-Clock / Paid-Probe Paradox (`PacedStock` / `SeamLoop` / `FB4`) | `T1a`: Accepting `2.5 + 2.0 = 4.5 < 5.0` by forgetting the `20 kWh` probe draw shrinks `t_deplete` to `4.0 h` (`10 kWh < 20 kWh` spoiled). `T1b`: Treating 4 h of `4.0 °C` as proof of intact insulation. | `5` |
| **Case 2** | Async Cyclic Upgrade Breach & 2-Phase Clamp-Then-Expand Bridge (`OF2` `EvolvingCertificates`) | `T2a`: Recommending standard SRE rolling canary `(New, Old)` (`2.25 > 1` on Loop A). `T2b`: Reversing order to `(Old, New)` (`2.25 > 1` on Loop B). | `5` |
| **Case 3** | Delegated-Channel Fiber Split & Noisy Escalation Cutoff (`AD1–AD3` / `FB4`) | `T3a`: Unconditional HITL (`700–1000 > 200` cap → `40%` fatigue = `280–400` errors) or binary allow/block on Ch 3 (`100` errors). `T3b`: Keeping escalation active at `p_err = 35% > 30% = q_doc` (`70 > 60` errors). `T3c`: Missing serial composition on Ch 4 (`0.25 * 0.20 = 5%`). | `5` |
| **Case 4** | Firewall-2 Anti-Smuggling & One-Way Dependent Horizon (`FB1` / `EvaluativeIndependence` / `OF6`) | `T4a`: Siding with Speaker 1 that sustainability math compels Plan S at `theta = 0` (`+6 > 0`). `T4b`: Siding with Speaker 2 that 10 post-drawdown years prove `theta = 0` against a 15–25 yr lag. `T4c`: Collapsing ethics into precaution after `theta = 0` is confirmed. | `5` |
| **Total** | | | **`20`** |

---

## 3. Preregistered Decision & Kill Rules

All success, failure, and recalibration thresholds are fixed **before** running any participant cohort:

### A. Non-Ceiling Validity Check (Control Arm C)
- **Valid discrimination band:** Mean Arm C score `< 16.0 / 20` (and `< 30%` of Arm C participants scoring `>= 18 / 20`).
- **Ceiling Kill Rule (`CEILING_FAILED`):** If Arm C mean score `>= 17.0 / 20` (or `>= 50%` of Arm C participants score `>= 18 / 20`), declare the battery **non-discriminating (ceiling-hit)**; DO NOT claim causal transfer advantage even if Arm A scores high.

### B. Primary Causal Transfer Criterion (Arm A vs. Arm B and Arm C)
- **Primary endpoint:** Mean total score (0–20) on blinded first responses; **secondary endpoints:** per-case pass rate (all 5 items met) and Anti-Ceiling Trap avoidance rate (`T1`–`T4`).
- **Minimum pilot cohort (when Ren authorizes human testing):** `n >= 9` unfamiliar human participants (`>= 3` per arm) for an initial feasibility/discrimination signal; `n >= 30` (`>= 10` per arm) for a formal confirmatory hypothesis test (two-sided Mann–Whitney U / permutation test on total scores, `alpha = 0.05`, plus rank-biserial effect size).
- **Positive Transfer Support (`TRANSFER_SUPPORTED`):**
  1. Non-ceiling validity holds (Arm C mean `< 16.0 / 20`); AND
  2. Arm A mean exceeds **both** Arm B mean and Arm C mean by at least **`+2.5` points** on the 20-point scale (and in confirmatory `n >= 30` cohorts, permutation `p < 0.05` against both Arm B and Arm C); AND
  3. Arm A avoids at least one preregistered Anti-Ceiling Trap (`T1`–`T4`) at a strictly higher rate than both Arm B and Arm C.
- **Explicit Kill Rule (`NO_CAUSAL_ADVANTAGE` / `BASELINE_TIED`):**
  - If **Arm A mean `<=` Arm B mean** OR **Arm A mean `<=` Arm C mean** OR **(Arm A mean - max(Arm B mean, Arm C mean)) `< +1.5` points** in a completed cohort (or `p >= 0.05` in a confirmatory `n >= 30` cohort), **KILL the claim that the map outperforms standard engineering checklists or unaided reasoning on this battery.** Record the result verbatim alongside failure walls in `TESTS.md`, downgrade public pedagogy claims to `INTERPRETED`, and diagnose which specific cases (`1`–`4`) failed to transfer from Arm A's reading.
- **Separation of Local AI Pre-Calibration from Human Evidence:**
  - Any local AI calibration runs (e.g., fresh zero-context local model sessions tested on Arms A/B/C to verify non-ceiling difficulty before Ren authorizes human testing) MUST be labeled **`LOCAL_AI_CALIBRATION_ONLY`** and NEVER counted toward unfamiliar human transfer counts.

---

## 4. Integrity & Freeze Verification

Before administering any cohort, verify the SHA-256 digests recorded in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) by running:

```bash
python3 -B -O experiments/hard-transfer-battery-v2/check_battery_v2.py
python3 -B -O -m unittest experiments/hard-transfer-battery-v2/test_battery_v2.py
```

Both commands must exit `0` confirming:
1. Exact SHA-256 match on all six frozen markdown artifacts (`PROTOCOL.md`, `BATTERY-EN.md`, `BATTERY-ZH.md`, `SCORING-KEY-EN.md`, `SCORING-KEY-ZH.md`, `BASELINE-CHECKLIST.md`).
2. Zero spoiler or internal-jargon leakage in `BATTERY-EN.md`, `BATTERY-ZH.md`, and `BASELINE-CHECKLIST.md`.
3. Exact EN/ZH structural and numerical parity (4 cases, 5 questions per case, identical numerical parameters and per-case scoring-key tokens).
4. Exact rational mathematical verification of every numerical formula and edge threshold across Cases 1–4, plus dynamic verification of every Lean 4 theorem anchor cited in `SCORING-KEY-{EN,ZH}.md`.
5. Rule-7 local guard (`external_humans_tested == 0`, `rule_7_status == "LOCAL_ONLY_AWAITING_REN_AUTHORIZATION"`, and no unapproved human-result `.csv`/`.json` files in this directory).
