# `wen/bridge/` — Active Tier-2 Seed Python Bridge & 0-TCB Witness Replayer

This directory holds ONLY the live Python bridge and independent exact-`Fraction` witness replayer for Tier-2 `daoli-seed` / `daoli-seed-wasm` (Mirror Lock B):

- [`seed_bridge.py`](seed_bridge.py) — Python 3.11+ stdlib bridge invoking `daoli_seed_wasm.wasm`.
- [`wen_witness_replay.py`](wen_witness_replay.py) — Zero-TCB exact-`Fraction` witness replayer (moved here from retired `wen/referee-py/` on 2026-12-26).
- [`test_seed_bridge_and_replayer.py`](test_seed_bridge_and_replayer.py) — Acceptance and hygiene tests (`ci.yml` push `mirror-and-docs` → `seed-bridge`).

Not to be confused with [`../bridges/`](../bridges/README.md), which holds the live Wen ↔ Lean 4 bridges (`30` native + `59` general `.gwen`). Legacy Wen 3.0 Python bridge modules (`frontdoor.py`, `online_monitor.py`, `wasm_backend.py`, `faithful_scratchpad.py`, `analysis_wen4_bridge.py`, and their unrun tests) were archived into [`../../history/wen-legacy-archive-20261226/bridge/`](../../history/wen-legacy-archive-20261226/bridge/).
