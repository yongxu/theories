# Corpus ↔ Model Co-Evolution Boundary Lab (`WM4`)

Pre-registered 50-generation CPU boundary trial (`N = 40` held-out seeds `70001..70040`) paired with the zero-axiom Lean 4 package [`CorpusCoevolution`](../integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution.lean) and read-only `PRC11` `OPEN_LOCUS` wire bridge (`daoli.semantic_compiler.interactive`).

- Protocol & pre-registered freeze: [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json)
- Outcomes (honest `3 SUPPORTED, 2 DEFEATED`): [`RESULTS.md`](RESULTS.md) · [`results.json`](results.json)
- Ledger entry: [`TESTS_ENTRY.json`](TESTS_ENTRY.json)

## Reproduce

```bash
python3 -B -O experiments/corpus-coevolution-lab/run_lab.py
python3 -B -O -W error -m unittest discover -s experiments/corpus-coevolution-lab -v
```
