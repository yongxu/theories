# Wisdom-Root Comparison Lab (`WR1` / R3)

Pre-registered, cold-start, de-identified cross-model evaluation comparing a concise jargon-free relational-constraint checklist (`constraint_forward`) against a steelmanned plural rival framework (`conventional_rival`) across 12 independent practical dilemmas (`W01`..`W12`, zero classical aphorisms).

## Quick Verification

Verify SHA-256 freeze integrity (`16` locked artifacts in `FREEZE-SPEC.json`):
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wisdom-root-comparison-lab/freeze_and_verify.py verify
```

Run `--dry-run` anti-leak and de-identification verification + CLI readiness probe:
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wisdom-root-comparison-lab/run_blind_eval.py --dry-run
```

Run deterministic unit tests:
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/wisdom-root-comparison-lab -v
```

Recompute deterministic scoring after blind runs are archived under `runs/`:
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wisdom-root-comparison-lab/ingest_and_score.py
```

## Layout

- [`PROTOCOL.md`](PROTOCOL.md) — frozen pre-registered protocol, blinding/isolation rules, and `H1`–`H5` pass/defeat criteria.
- [`rubric.json`](rubric.json) — de-identified `A01`..`A24` rater scoring schema and general mechanism taxonomy.
- [`cases/W01.json`](cases/W01.json)..[`cases/W12.json`](cases/W12.json) — 12 independent practical dilemmas across 4 strata (`structural_trap_reversal`, `apparent_success_with_hidden_fragility`, `rival_strength_or_normative_open`, `self_application_meta_dilemma`).
- [`sealed_expectations.json`](sealed_expectations.json) — ground-truth trap tags and honest boundaries sealed from solver arms and blind raters.
- [`freeze_and_verify.py`](freeze_and_verify.py) & [`FREEZE-SPEC.json`](FREEZE-SPEC.json) — SHA-256 freeze lock (`16` artifacts).
- [`run_blind_eval.py`](run_blind_eval.py) — cold-start solver/rater prompt builders, CLI probes (`claude -p` & `cx`), deterministic `A01`..`A24` de-identified packet builder, and `--dry-run` anti-leak gate.
- [`score_wisdom_lab.py`](score_wisdom_lab.py) & [`ingest_and_score.py`](ingest_and_score.py) — deterministic statistical evaluation (`H1`–`H5`, unweighted & linear-weighted Cohen's `kappa`, `NEVER_CERTIFIED_BY_FINITE_LOGS`) and `RESULTS.json`/`RESULTS.md` generator.
- [`test_wisdom_lab.py`](test_wisdom_lab.py) — freeze, anti-leak, schema, statistical primitive, deterministic pass/defeat, and archived-run verification suite.
