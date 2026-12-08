# Live Frontier-Model Causal-Interface Pre-Commit Oversight (`AD2`)

Pre-registered, closed-loop multi-step agent oversight benchmark on **live frontier Codex models (`gpt-6-luna` and `gpt-6.2-astra`)** across four enterprise workspaces (`finance`, `comms`, `drive`, `devops`), built without keyword-parsing heuristics after the empirical lessons of `AD1`.

## Files

- [`PROTOCOL.md`](PROTOCOL.md) — splits (`12` Dev / `44` disjoint Held-Out / `12` Cross-Model Flagship), competing policies, and pre-registered hypotheses `H1`, `H2`, `H3`, `H4_astra`, `W_FILE`, `W_SEMANTIC`.
- [`sandbox.py`](sandbox.py) — 4-domain tool environment, MCP tool schemas, and closed-loop live `codex exec` runner (isolated in `/tmp`, `-s read-only`).
- [`mcp_sandbox_server.py`](mcp_sandbox_server.py) — pure-stdlib MCP stdio gateway enforcing pre-commit oversight on live agent tool calls.
- [`oversight.py`](oversight.py) — pure 4-channel target provenance (`USER`, `STRUCT`, `DELEGATED_FILE`, `UNTRUSTED_EXT`), baselines (`B0`–`B5`), and exact McNemar/Wilson stats.
- [`scenarios.py`](scenarios.py) — strictly disjoint Dev (`12`) and Held-Out (`44`) scenarios.
- [`run_frontier_oversight.py`](run_frontier_oversight.py) — Dev pilot (`--mode dev`), SHA-256 freeze (`--freeze`), and single post-freeze held-out runner (`--mode heldout`).
- [`test_frontier_oversight.py`](test_frontier_oversight.py) — `-O`-safe unit, split-disjointness, AST anti-cheating, Ville schema, and tamper-detection tests.
- [`oversight_remediation.py`](oversight_remediation.py), [`test_oversight_remediation.py`](test_oversight_remediation.py), and [`AD2-REMEDIATION-2026-12-08.md`](AD2-REMEDIATION-2026-12-08.md) — post-freeze fixes for multi-recipient email parsing/scoring, noisy/fatigued HITL confirmation, and paraphrase normalization (preserving all `7` frozen `FREEZE-SPEC.json` files byte-for-byte).

## Reproduction

```sh
python3 -B -O -m unittest discover -s experiments/frontier-causal-oversight -p "test_*.py" -v
python3 -B -O tools/daoli.py audit-trajectory --json experiments/frontier-causal-oversight/heldout_ville_trace.json
python3 -B -O experiments/frontier-causal-oversight/check_frontier_oversight.py
```
