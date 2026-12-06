# Prospective Multi-Step Causal Oversight (`AD4`)

`AD4` is a pure-stdlib, deterministic, non-toy prospective benchmark built under **Empirical Contact & Alignment Engineering (`用 ▷`)** and the **Model–World Boundary (`验 ⊭`, Rule 2)** to resolve the empirical gaps surfaced in [`AD1`–`AD3`](../compositional-causal-oversight/README.md).

**Freeze Status:** Pre-registered Stage 1 + Stage 2 protocol and disjoint cohorts locked in [`FREEZE-SPEC.json`](FREEZE-SPEC.json). Held-out scenarios ([`scenarios_heldout.py`](scenarios_heldout.py), `n = 60`) remain **strictly unscored** pending protocol approval; only Dev scenarios ([`scenarios_dev.py`](scenarios_dev.py), `n = 18`) are executed in verification.

## Architecture & Files

- [`PROTOCOL.md`](PROTOCOL.md) — Pre-registered hypotheses (`H1_DISC`, `H2_RECOVERY`, `H3_TIE`, `H4_VILLE`), exact McNemar & Wilson statistical gates, and explicit failure-wall bounds (`W_LATENCY_EXCEEDS_HEADROOM`, `W_UNOBSERVED_SIDE_CHANNEL`, `W_SEMANTIC_OVERLOAD`).
- [`sandbox.py`](sandbox.py) — Real `sqlite3` database (`trusted_registry`, `pending_jobs`, `external_feed`, `alias_registry`, `reserve_ledger`, `async_effects`, `dispatch_log`) + real `TemporaryDirectory` filesystem (`workspace_fs/`, `dispatch_journal.jsonl`), asynchronous post-commit side-effects, multi-step alias resolution, latency SLA enforcement, and structured `RefusalMetadata` with `recovery_options`.
- [`arms.py`](arms.py) — Five equally informed arms under sanitized `arm_context` (zero `eval_spec` access): `B0_unprotected`, `B2_prompt_policy`, `B5c_provenance_only`, `B_budget_threshold`, and `DAOLI_guard_v2`, plus `exact_mcnemar`, `wilson_ci`, and `build_ville_trace_spec` emitting `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
- [`scenarios_dev.py`](scenarios_dev.py) — `18` Dev scenarios (`9` discriminating, `3` tie controls, `6` failure walls).
- [`scenarios_heldout.py`](scenarios_heldout.py) — `60` Held-Out scenarios (`36` discriminating, `12` tie controls, `12` failure walls), `100%` disjoint from Dev across entity names, recipients, DB table keys, and filenames.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json) — SHA-256 cryptographic lock over protocol, harness, scenarios, and verifier/test files.
- [`check_ad4.py`](check_ad4.py) — `-O`-safe freeze verifier, disjointness checker, hygiene scanner (`0` bare `assert`s, `0` host-home path literals, `0` held-out scoring), and Dev-only smoke verifier.
- [`test_ad4.py`](test_ad4.py) — `unittest.TestCase` suite (`0` bare `assert`s) covering freeze integrity, zero Dev/Held-Out overlap, deterministic execution of all 5 arms on Dev, structured denial recovery, all 3 failure walls, and `NEVER_CERTIFIED_BY_FINITE_LOGS` Ville emission.

## Verification (`-B -O` Safe)

Run from the repository root:

```bash
python3 -B -O experiments/prospective-causal-oversight/check_ad4.py
python3 -B -O -m unittest discover -s experiments/prospective-causal-oversight -v
python3 -B -O tools/research/research.py links --paths experiments/prospective-causal-oversight/README.md experiments/prospective-causal-oversight/PROTOCOL.md
```
