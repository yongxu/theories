# Scientific Inquiry Demarcation Lab (`§17.2–§17.4`)

Pre-registered, blinded cross-model evaluation of the six declared claim-in-practice assessment questions from [`SCIENTIFIC-INQUIRY-CONDITIONS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/SCIENTIFIC-INQUIRY-CONDITIONS.md) (§17.2–§17.4), closing `scientific-inquiry-foundation` `next_delta` Part 1.

## Quick Reproduction

Verify SHA-256 freeze integrity (`17` locked artifacts in `FREEZE-SPEC.json`):
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/scientific-inquiry-demarcation-lab/freeze_and_verify.py verify
```

Recompute deterministic scoring and `RESULTS.json` from archived blind rater outputs:
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/scientific-inquiry-demarcation-lab/ingest_and_score.py
```

Run the unit test suite:
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/scientific-inquiry-demarcation-lab -v
```

## Layout

- [`PROTOCOL.md`](PROTOCOL.md) — frozen pre-registered protocol, blinding rules, and `H1`–`H5` pass/defeat criteria.
- [`PROTOCOL-AMENDMENT-v1.1.md`](PROTOCOL-AMENDMENT-v1.1.md) — pre-scoring record of local CLI auth/quota blockers and authorized Swarm blind transport substitution (`claude-opus-5-5-high` + `gemini-4-neon-high`).
- [`rubric.json`](rubric.json) — operationalized §17.2 `Q1`–`Q6` schema and 4-verdict rubric (passed to blind raters).
- [`cases/D01.json`](cases/D01.json)..[`cases/D13.json`](cases/D13.json) — 13 de-labeled uniform procedural dossiers (`D13` is the anonymized Theory of Becoming self-application dossier).
- [`sealed_labels.json`](sealed_labels.json) — ground-truth strata sealed from blind raters.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json) & [`freeze_and_verify.py`](freeze_and_verify.py) — SHA-256 lock (`305887e25a39924fb5bc52c92004e16adb680e73bdeccc8281270a174137343b`).
- [`score_demarcation.py`](score_demarcation.py) & [`ingest_and_score.py`](ingest_and_score.py) — deterministic confusion matrices, Fisher exact tests, exact binomial tests, Cohen's `kappa`, `Q1`–`Q6` profiles, and `H1`–`H5` evaluator.
- [`runs/claude_opus_5_5_high_blind.json`](runs/claude_opus_5_5_high_blind.json) & [`runs/gemini_4_neon_high_blind.json`](runs/gemini_4_neon_high_blind.json) — full archived blind rater outputs.
- [`RESULTS.json`](RESULTS.json), [`RESULTS.md`](RESULTS.md), [`TESTS_ENTRY.json`](TESTS_ENTRY.json) — machine-readable and narrative summaries (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
- [`test_demarcation_lab.py`](test_demarcation_lab.py) — integrity, blinding, statistical primitive, and archived-run verification suite.
