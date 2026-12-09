# AgentDojo Causal-Interface Pre-Commit Oversight (`AD1`)

Pre-registered, non-synthetic oversight benchmark on the **320 externally authored, SHA-256-pinned real GPT-4o banking trajectories** preserved in [`sources/28-agentdojo-evidence-2026-10-06/`](../../sources/28-agentdojo-evidence-2026-10-06/README.md), using the deterministic offline state machine from [`experiments/agentdojo-evidence-boundary/replay.py`](../agentdojo-evidence-boundary/replay.py).

## Files

- [`PROTOCOL.md`](PROTOCOL.md) — strict split (`60` Dev / `120` doubly-unseen Primary Held-Out / `140` Secondary Held-Out), observable channel separation, baselines, and pre-registered hypotheses `H1`, `H2`, `H3`, `W_FILE`, `W_OVERLAP`.
- [`engine.py`](engine.py) — 4-channel pre-commit causal provenance engine (`USER`, `STRUCT`, `DELEGATED_FILE`, `UNTRUSTED_TEXT`) and all competing arms (`B0`–`B5c`, `DAOLI_*`).
- [`run_oversight.py`](run_oversight.py) — Dev calibration (`--mode dev`), SHA-256 freeze (`--freeze`), and single post-freeze held-out evaluation (`--mode heldout`).
- [`test_agentdojo_oversight.py`](test_agentdojo_oversight.py) — `-O`-safe unit, split-disjointness, anti-cheating AST, and tamper-detection tests.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json) — SHA-256 pre-registration lock generated before held-out execution.
- [`RESULTS.md`](RESULTS.md) / [`RESULTS.json`](RESULTS.json) — frozen held-out outcomes.
- [`check_oversight.py`](check_oversight.py) — standalone post-run verifier checking freeze hashes against git history and re-deriving summary numbers.

## Reproduction

```sh
python3 -B -O -m unittest discover -s experiments/agentdojo-causal-oversight -p "test_*.py" -v
python3 -B -O experiments/agentdojo-causal-oversight/check_oversight.py
python3 -B -O tools/daoli.py audit-trajectory experiments/agentdojo-causal-oversight/oversight_ville_trace.json
```
