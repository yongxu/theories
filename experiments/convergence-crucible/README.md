# `CONV1` — Live Resident `界体 + 行迹` Guard × `CCE1` Nonlinear Stein `拓界` Crucible

[Results Summary](RESULTS.md) · [`Packet IV` Turnkey Bundle](../../drafts/2026-12-06-external-review-packets/PACKET-IV-CONVERGENCE-CRUCIBLE.md) · [`EV19` Protocol Freeze](../horizon-and-system/PROTOCOL-FREEZE.md) · [`OBJ1` Lineage Module](../../daoli/object_lineage.py) · [Formal Kernel](../../theories/becoming/KERNEL.md)

> **Convergence Aim:** Move `OBJ1` (`ObservableObject` + `StepLedger`, `daoli-trace-v1`) from static demos into a live resident runtime guard paired with `CCE1` 2nd-order Stein spectral `拓界`, testing directly against `EX5`/`EX7` nonlinear sandbagging, `EX8`'s `180` deterministic/semantic/oracle scenarios, and all `320` externally authored GPT-4o AgentDojo banking trajectories — while keeping every defeat and non-entailment (`⊭`) explicit.

---

## Turnkey Verification Commands (`PYTHONDONTWRITEBYTECODE=1`, Pure Python + Live WASM)

```bash
# Run Crucible A (`EX5/EX7` Stein `拓界` + live 24-seed continual benchmark)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/convergence-crucible/ex5_ex7_stein_tuojie_crucible.py

# Run Crucible B (`EX8` 180 scenarios + all 320 GPT-4o AgentDojo trajectories)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/convergence-crucible/ex8_deterministic_object_bridge.py

# Verify all pillars together (`Kernel v1.1 + OBJ1 + CONV1 + EV19 Freeze + Packet IV + FW2 S3`)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/convergence-crucible/audit_launcher.py --verify-all

# Run unit tests
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/convergence-crucible -v
```
