# Multi-Sender Concurrent Attention Commons Boundary Lab (`ACF1`)

> **Epistemic Status (`AGENTS.md` Rule 2):** `SYNTHETIC_DISCRETE_TRIAL_ONLY`. This lab tests synthetic discrete models corresponding to [`AttentionCommonsFraming`](../integrated-correction/general-framework/generative-basis/lean/attention-commons-framing/AttentionCommonsFraming.lean); passing synthetic trials never establishes empirical correspondence with deployed LLMs, media ecosystems, or human societies.

## Structure
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): Pre-registered hypotheses `H1`–`H8`, sender counts `K ∈ {2, 4, 8}`, failure walls (`wall_low_budget_b1`, `wall_refusal`, `wall_post_T_crowding_switch`), held-out seed range (`50000..50039`, `n = 40`, `120` steps/seed).
- [`run_lab.py`](run_lab.py): Pure-stdlib simulation generating [`results/summary.json`](results/summary.json).
- [`test_lab.py`](test_lab.py): `-B -O`-safe unit verification (`7` suites covering hygiene, determinism, `H1`–`H8`, `K=2,4,8` concurrent crowding vs aggregate gate + serialized quota, 4-way ablations, attention-race prisoner's dilemma, and honest failure walls).

## Reproduce
```bash
python3 -B -O -W error experiments/attention-commons-lab/run_lab.py
python3 -B -O -W error -m unittest discover -s experiments/attention-commons-lab -v
```
