# Hard Transfer Battery v2 (`B1` Human-Transfer Readiness)

> **Rule-7 Local Status:** **Zero external humans have been tested yet.** This battery is pre-calibrated, frozen, and verified locally on this Mac so that it is ready for blinded external cold reads if and when Ren authorizes external distribution. Do not push, share externally, or run paid external APIs until authorized.

## Why Battery v2 Exists

In the 30 November 2026 independent-use review ([`SIX-DECISIONS.md`](../../_process/reviews/2026-11-30/SIX-DECISIONS.md)), both the map-assisted reader and the unassisted control reader scored `5/5` on [`REPAIR-COOP-TRANSFER.md`](../wenli-reading-transfer/REPAIR-COOP-TRANSFER.md) (a ceiling tie that cannot establish causal teaching value). **Hard Transfer Battery v2** replaces ceiling-prone intuition checks with **four plain-language, numerically exact operational scenarios** built around genuine non-obvious obstructions proved in our Lean 4 kernel (`SeamLoop` / `PacedStock`, `OF2` `EvolvingCertificates`, `AD1–AD3` / `FB4` `TrustWriteSeparation`, and `FB1` / `EvaluativeIndependence` / `OF6` `AsymmetricZhige`), pitted against a **genuine 1-page external SRE/security/decision-analysis rival** under a preregistered blinded A/B/C protocol with explicit kill rules.

- **Fair interpretation of reading scope:** Arm A's assigned maps (`ONE-PAGE.md` for EN; `DAOLI-SA-CONTEXT.zh.md` for ZH) are longer and denser than the 1-page Arm B rival (`BASELINE-CHECKLIST.md`). As recorded in [`PROTOCOL.md`](PROTOCOL.md), cohorts must log reading time and report time-adjusted sensitivity alongside raw scores so comparisons reflect deployed-artifact effectiveness without overclaiming equal-length parity.
- **Cohort alignment with `PRC1`:** When Ren authorizes external human cold reads, this protocol is designed to share participant metadata, randomization logging, and blinded rubric handling with `PRC1`'s `experiments/prc-phase3-eval/HUMAN-AB-BLIND-PROTOCOL.md` (landing in `HC-TRAIN-6`) so future human cohorts avoid duplicating evaluation infrastructure.

## File Inventory

| File | Role | Show to Participant? |
| --- | --- | :---: |
| [`PROTOCOL.md`](PROTOCOL.md) | Blinded randomized A/B/C design, 20-point rubric, non-ceiling gate, and explicit kill rules | **No** (Administrator only) |
| [`BATTERY-EN.md`](BATTERY-EN.md) | Clean, zero-jargon English participant prompt (4 cases × 5 questions + verbatim first-response form) | **Yes** (EN cohorts) |
| [`BATTERY-ZH.md`](BATTERY-ZH.md) | Clean, zero-jargon Chinese participant prompt (exact parity with EN + verbatim first-response form) | **Yes** (ZH cohorts) |
| [`BASELINE-CHECKLIST.md`](BASELINE-CHECKLIST.md) | Fair, non-strawman 1-page external SRE / Progressive Delivery / OWASP / Decision-Analysis rival checklist | **Arm B only** |
| [`SCORING-KEY-EN.md`](SCORING-KEY-EN.md) | Sealed English deterministic 20-point scoring key, anti-ceiling traps (`T1`–`T4`), and verified Lean 4 anchors | **No** (Sealed until verbatim answer saved) |
| [`SCORING-KEY-ZH.md`](SCORING-KEY-ZH.md) | Sealed Chinese deterministic 20-point scoring key (exact parity with EN + verified Lean 4 anchors) | **No** (Sealed until verbatim answer saved) |
| [`FREEZE-SPEC.json`](FREEZE-SPEC.json) | Preregistered SHA-256 digests of the six frozen protocol/battery/key/checklist files | **No** |
| [`check_battery_v2.py`](check_battery_v2.py) | Standalone `-O`-safe verifier checking zero leakage, EN/ZH parity, exact math consistency, and SHA-256 freeze integrity | **No** |
| [`test_battery_v2.py`](test_battery_v2.py) | Standalone `-O`-safe unit and mutation test suite verifying positive passes and negative tamper/leakage rejection | **No** |

## Quick Local Verification

```bash
python3 -B -O experiments/hard-transfer-battery-v2/check_battery_v2.py
python3 -B -O -m unittest experiments/hard-transfer-battery-v2/test_battery_v2.py
```
