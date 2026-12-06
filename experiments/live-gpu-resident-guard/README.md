# `CONV2` — Live Modal Cloud `A100-80GB` Dual-Family Resident Guard (`Qwen2.5-7B` & `Llama-3.1-8B`)

[Results & Honest Defeats](RESULTS.md) · [Authorization Record](../../sources/15-codex-theory-conversations/2026-12-07-ev19-stage3-and-modal-tier2-authorization.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [Formal Kernel](../../theories/becoming/KERNEL.md) · [`CONV1` Crucible](../convergence-crucible/README.md)

> **Authorized Run & Budget Ledger:** Executed on **`NVIDIA A100-SXM4-80GB` (`79.28 GiB`)** under Ren's 2026-12-07 02:19 WIB Tier-2 authorization (`$4.00` cap). Inner GPU wall-clock **`396.08s`** (`~$0.275` raw GPU compute; total cumulative including 2 aborted container runs `~$0.58`). Pre-registered freeze locked BEFORE Modal invocation; **ALL `PASS` (`3/6`) and `DEFEATED` (`3/6`) verdicts retained verbatim**, and lifted through live `daoli_cgg_wasm` (`Op 14`) -> frozen `daoli-kernel` v1.1 (`18a4c3069ffa...`).

## Local Verification (`EXACT_LEAN=0`, Pure Python + Live WASM)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/live-gpu-resident-guard/verify_and_lift_receipts.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/live-gpu-resident-guard -v
```
