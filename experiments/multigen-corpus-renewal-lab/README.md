# `multigen-corpus-renewal-lab` (Row `WM3` Direction B)

Pre-registered, SHA-256-frozen pure Python stdlib CPU simulation lab pairing [`LanguageEmergenceGrounding.MultiGenCorpusRenewal`](../integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/MultiGenCorpusRenewal.lean).

## Quickstart

```bash
python3 -B -O -W error experiments/multigen-corpus-renewal-lab/run_lab.py
python3 -B -O -W error -m unittest experiments/multigen-corpus-renewal-lab/test_lab.py -v
```

## Files

- `PROTOCOL.md` — Pre-registered experimental design, disjoint seed splits (`dev 1001..1020`, `held_out 79201..79220`), criteria `C1..C5`, and `H_archive_instant_shift_parity`.
- `FREEZE-SPEC.json` — SHA-256 checksums locking `PROTOCOL.md`, `run_lab.py`, and `test_lab.py`.
- `run_lab.py` — Pure-stdlib `World <-> Model <-> Corpus` simulator (`G = 30` generations x `N = 20` seeds, `< 1s`) + held-out analyzer.
- `test_lab.py` — `-B -O -W error`-safe unit & integrity suite (`>= 5` tests, zero bare `assert`).
- `RESULTS.md` — Single-shot held-out results table, sweep, and verbatim `DEFEATED` wall record.
- `TESTS_ENTRY.json` — Structured ledger entry (`overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`).
