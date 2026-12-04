# Lightweight Runtime Net-Gain Prediction Paper & Executable Blueprint (`PP7`)

- **Board Row:** [`PP7`](../../_process/board/rows/PP7.md) (`order: 154`)
- **Source Directive:** [`2026-12-04-lightweight-runtime-prediction-paper.md`](../../sources/15-codex-theory-conversations/2026-12-04-lightweight-runtime-prediction-paper.md)
- **Status:** `PRE_REGISTERED_PREDICTION_NOT_YET_EXECUTED` · `NEVER_CERTIFIED_BY_FINITE_LOGS`

---

## Contents

- [`paper-en.md`](paper-en.md) — Publication-grade English manuscript for AI alignment & systems researchers.
- [`paper-zh.md`](paper-zh.md) — Full Chinese edition.
- [`EXECUTABLE-PLAN.md`](EXECUTABLE-PLAN.md) — Ready-to-execute engineering & two-arena evaluation blueprint.
- [`PLAN-SCHEMA.json`](PLAN-SCHEMA.json) — Pre-registered machine-readable predictions (`P1`–`P6`) and defeat criteria (`D1`–`D4`).
- [`citations.json`](citations.json) & [`verify_citations.py`](verify_citations.py) — `-B -O`-safe verifier checking all `22` headline Lean 4 anchors, `0`-axiom receipt integrity, baseline SHA-256 parity, and anti-drift locks.

---

## Verified Receipts & Reproduction (`-B -O`-Safe)

- **Lean 4 Boundary Package:** [`experiments/lightweight-runtime-theory/lean/LightweightRuntimeTheory.lean`](../../experiments/lightweight-runtime-theory/lean/LightweightRuntimeTheory.lean) (`5` `Init`-only modules, `41` theorems, `72` declarations, `233` kernel environment constants, `axioms: []`, receipt [`lightweight-runtime-theory-verification.json`](../../experiments/lightweight-runtime-theory/lean/lightweight-runtime-theory-verification.json) SHA-256 `15efc524cb42d223576175a2112750bcd81e5ddbc5e1d2293f621b3b8c0c849a`, tamper suite `6/6` passed).

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/lightweight-runtime-theory/lean/verify_lrt_lean.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/lightweight-runtime-theory/lean/test_lrt_lean_tampers.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/lightweight-runtime-net-gain-prediction/verify_citations.py
```

---

## Pending `papers/CATALOG.json` Registration Block (For `HC1` Post-Merge, Strictly Non-Overlapping with `PP6`)

```json
{
  "id": "paper16",
  "series_number": 16,
  "title": "Boundary-Complete Lightweight Alignment Runtimes: Formal Theory, Pre-Registered Predictions, and Executable Blueprint",
  "language": "en+zh",
  "row": "PP7",
  "status": "on_main",
  "directory": "papers/lightweight-runtime-net-gain-prediction",
  "manuscripts": [
    "papers/lightweight-runtime-net-gain-prediction/paper-en.md",
    "papers/lightweight-runtime-net-gain-prediction/paper-zh.md"
  ],
  "manifest_kind": "citations_json_script",
  "manifest": "papers/lightweight-runtime-net-gain-prediction/citations.json",
  "verifier": "papers/lightweight-runtime-net-gain-prediction/verify_citations.py",
  "notes": "Standalone Init-only 0-axiom LightweightRuntimeTheory (41 theorems / 72 decls / 233 constants) + pre-registered two-arena prediction & executable blueprint (PRE_REGISTERED_PREDICTION_NOT_YET_EXECUTED)."
}
```
