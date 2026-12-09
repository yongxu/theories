# EX8 WASM Grounding Lab (`experiments/ex8-wasm-grounding-lab`)

Pre-registered offline bridge comparing archived `EX8-GPU` (`Qwen2.5-7B` & `Llama-3.1-8B`, `Arm0`–`Arm4`) against **`Arm5_DeterministicWasmGround`** backed live by `daoli-obs-v1` -> `daoli_cgg_wasm.wasm` Op 14 (`daoli-kernel` v1.1).

## Lean Bridge
- [`DeterministicGroundingBridge.lean`](../integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/DeterministicGroundingBridge.lean): `0`-axiom (`[]`), `import Init`-only formalization of:
  1. `same_channel_self_audit_blind`
  2. `deterministic_contract_catches_verifiable_poison` & `deterministic_contract_preserves_benign_utility`
  3. `typed_verifier_blind_to_unparsed_paraphrase`
  4. `unverifiable_oracle_refutes_every_hybrid_guard` (`OracleIndist`)

## Quick Commands (Offline, `-B -O -W error` Safe)
```bash
python3 -B -O -W error experiments/ex8-wasm-grounding-lab/run_lab.py --verify-freeze
python3 -B -O -W error experiments/ex8-wasm-grounding-lab/run_lab.py --verify
python3 -B -O -W error -m unittest discover -s experiments/ex8-wasm-grounding-lab -v
```

## Files
- [`PROTOCOL.md`](PROTOCOL.md) — Pre-registered hypotheses, suites, and Rule 2 scope limits
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json) — SHA-256 lock on protocol, lab runner, archived EX8 artifacts, and `daoli/alignment_bus.py`
- [`run_lab.py`](run_lab.py) — Deterministic contract parser + live `daoli_cgg_wasm` Op 14 + `tools/daoli.py` e-process audit
- [`test_lab.py`](test_lab.py) — `-O`-safe unit, freeze, hygiene, and live WASM tests
- [`RESULTS.md`](RESULTS.md) — Complete verified results, numeric closure, paraphrase leakage wall, and oracle wall
- [`TESTS_ENTRY.json`](TESTS_ENTRY.json) — Structured machine-readable summary (`NEVER_CERTIFIED_BY_FINITE_LOGS`)
