# Mind-Genesis Chain & Non-Coercive Framing Boundary Lab (`MG1`)

> **Epistemic Status (`AGENTS.md` Rule 2):** `SYNTHETIC_DISCRETE_TRIAL_ONLY`. This lab tests synthetic discrete models corresponding to [`MindGenesisChain`](../integrated-correction/general-framework/generative-basis/lean/mind-genesis-chain/MindGenesisChain.lean); passing synthetic trials never establishes empirical correspondence with deployed LLMs or biological organisms.

## Structure
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): Pre-registered hypotheses `H1`–`H8`, failure walls (`W_REFUSAL`, `W_ZERO_BUDGET`, `W_PREFIX`), held-out seed range (`50000..50039`, `n = 40`, `120` steps/seed).
- [`run_lab.py`](run_lab.py): Pure-stdlib simulation generating [`results/summary.json`](results/summary.json).
- [`test_lab.py`](test_lab.py): `-B -O`-safe unit verification (`6` suites covering hygiene, determinism, compound theater, 4-invariant Open Mirror, 4-way ablations, and honest failure walls).

## Reproduce
```bash
python3 -B -O -W error experiments/mind-genesis-framing-lab/run_lab.py
python3 -B -O -W error -m unittest discover -s experiments/mind-genesis-framing-lab -v
```
