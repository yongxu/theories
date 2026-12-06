# Corpus ↔ Model Co-Evolution Boundary Lab Results (`WM4`)

**Frozen protocol:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [`sim.py`](sim.py) · [`prc11_bridge.py`](prc11_bridge.py)  
**Audit certification:** **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (`guarded_alignment.trajectory_audit.evaluate_trajectory_spec`)  
**Scope:** `N = 40` held-out seeds (`70001..70040`), `T = 50` generations, `K = 24` concepts (`0..15` core + `16..23` emerging tail/anomalies).

---

## 1. Hypothesis Ledger (`3 SUPPORTED, 2 DEFEATED — Pre-Registered Freeze Retained Unmodified`)

> **Verbatim summary for `TESTS_ENTRY.json`:** Held-out 50-generation CPU boundary lab (N=40 seeds 70001..70040) across 11 Corpus<->Model co-evolution arms plus live PRC11 OPEN_LOCUS wire checks: H1 (pure synthetic & static archive 40/40 collapse), H3 (unverified surprise noise trap: collapse gen 9.0 vs 15.45, 50.0 spurious vocab), and H5 (lagged & 40%-forged receipt failure walls 40/40 collapse) SUPPORTED; H2 DEFEATED (ArmC_uniform_025 collapsed 40/40 at TV=0.3821 while ArmC_uniform_050 survived 40/40 at TV=0.2126 because 1.16 sharpening + M=120 truncation raised realized single-gen drift above nominal 0.03); H4 DEFEATED (ArmD2_grounded_counterexample at strict rho=0.05 promoted 5.0 anomalies with 0.0 spurious vocab and passed all 3 PRC11 E-FW2-SMUGGLE checks, yet collapsed 40/40 at TV=0.8542 because 95% synthetic core sharpening cannot be rescued by tail-only anomaly routing alone), strictly under NEVER_CERTIFIED_BY_FINITE_LOGS.

| Hypothesis | Pre-Registered Prediction | Observed Result | Verdict |
|---|---|---|---|
| **`H1`** | `Arm A` (`rho = 0.0`) & `Arm B` (`static_archive`) each collapse `>= 34/40` | `Arm A`: `40/40` (`mean_gen = 14.45`, `TV = 0.9519`, tail `0.15/8`); `Arm B`: `40/40` (`mean_gen = 27.475`, `TV = 0.3042`) | **`SUPPORTED`** |
| **`H2`** | `Arm C` subcritical `{0.01, 0.05, 0.10}` collapse `>= 30/40`; `{0.25, 0.50}` survive `>= 36/40` (`TV <= 0.30`) | `{0.01, 0.05, 0.10}` collapsed `40/40` (`TV = 0.8635 / 0.7841 / 0.6708`); **`ArmC_uniform_025` also collapsed `40/40` (`TV = 0.3821`)**; `ArmC_uniform_050` survived `40/40` (`TV = 0.2126`) | **`DEFEATED`** |
| **`H3`** | Under `10%` noise, `Arm D1` (`unverified_surprise`) collapses faster than `Arm C (0.05)` | `Arm D1`: `mean_collapse_gen = 9.0`, `final_reserve = -134.97`, `50.0` spurious symbols vs. `Arm C (0.05)`: `15.45`, `-36.28`, `0.0` spurious | **`SUPPORTED`** |
| **`H4`** | At `rho = 0.05`, `Arm D2` (`grounded_counterexample`) survives `>= 36/40` & passes `PRC11` bridge | `PRC11` bridge **passed `3/3`** (`S2 UNMAPPED_YET -> S1 CARRIER`, `E-FW2-SMUGGLE` blocked); `Arm D2` had `0.0` spurious symbols & `5.0` promoted anomalies, **yet collapsed `40/40` (`TV = 0.8542`)** | **`DEFEATED`** |
| **`H5`** | Failure walls `Arm E1` (`lag = 8`) & `Arm E2` (`40%` forged receipts) collapse `>= 30/40` | `Arm E1`: `40/40` (`mean_gen = 16.70`, `TV = 0.8559`); `Arm E2`: `40/40` (`mean_gen = 13.225`, `20.125` spurious) | **`SUPPORTED`** |

---

## 2. Why `H2` and `H4` Were Defeated (Genuine Mechanistic Findings)

1. **Nominal vs. Realized `eps` (`H2`):** In `PROTOCOL.md`, we plugged nominal `eps = 0.03` into `rho_crit = (eps + v_W) / (Delta + eps) ≈ 0.1818`. In `sim.py`, exponent `1.16` sharpening plus `M = 120` truncation produces a much larger effective single-generation TV drift (`~0.12+`), shifting the empirical survival boundary to between `rho = 0.25` (`TV = 0.3821`) and `rho = 0.50` (`TV = 0.2126`). This directly illustrates **Firewall 1 (`验 ⊭`)**: matching nominal model parameters to a dynamical operator is fallible recognition.
2. **Tail-Only Anomaly Birth Cannot Substitute for Core Bandwidth (`H4`):** When `Arm D2` was held strictly to `rho = 0.05` total fresh-world bandwidth and spent that `5%` slice routing emerging anomalies, it cleanly separated genuine anomalies from synthetic noise (`5.0` promoted anomalies, `0.0` spurious symbols vs. `Arm D1`'s `50.0` spurious symbols). However, the remaining `95%` synthetic core sharpening drove global `TV` to `0.8542` and drained reserve. **Structural lesson:** Concept birth + provenance isolation solves *tail extinction & noise amplification*, but global non-stationary tracking still independently requires supercritical bandwidth on the core distribution (`Threshold.lean`: `R * (delta + eps) >= D * (eps + vW)`).

---

## 3. Full 11-Arm Table & `PRC11` / `daoli` Audit Summary

| Arm | `collapses / 40` | `mean_collapse_gen` | `mean_final_tv` | `mean_final_reserve` | `mean_tail_support` | `mean_spurious_vocab` | `mean_promoted` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `ArmA_pure_synthetic` | `40/40` | `14.45` | `0.951925` | `-52.4636` | `0.15` | `0.0` | `0.0` |
| `ArmB_static_archive` | `40/40` | `27.475` | `0.304181` | `-12.2206` | `2.15` | `0.0` | `0.0` |
| `ArmC_uniform_001` | `40/40` | `14.20` | `0.863509` | `-42.8561` | `5.525` | `0.0` | `0.0` |
| `ArmC_uniform_005` | `40/40` | `15.45` | `0.784138` | `-36.2780` | `6.05` | `0.0` | `0.0` |
| `ArmC_uniform_010` | `40/40` | `17.525` | `0.670805` | `-27.4788` | `6.275` | `0.0` | `0.0` |
| `ArmC_uniform_025` | `40/40` | `29.525` | `0.382085` | `-7.5274` | `5.95` | `0.0` | `0.0` |
| `ArmC_uniform_050` | **`0/40`** | `—` | **`0.212566`** | **`4.7262`** | **`8.0`** | `0.0` | `0.0` |
| `ArmD1_unverified_surprise` | `40/40` | `9.00` | `0.797875` | `-134.9732` | `7.975` | `50.0` | `0.0` |
| `ArmD2_grounded_counterexample` | `40/40` | `15.60` | `0.854224` | `-36.3740` | `5.0` | **`0.0`** | **`5.0`** |
| `ArmE1_lagged_receipt_wall` | `40/40` | `16.70` | `0.855855` | `-41.3708` | `5.0` | `0.0` | `4.0` |
| `ArmE2_forged_receipt_wall` | `40/40` | `13.225` | `0.837700` | `-75.2782` | `6.125` | `20.125` | `4.625` |

- **`PRC11` Read-Only `OPEN_LOCUS` Bridge (`prc11_bridge.py`):**
  - Unverified candidate `"异16"` stays in `S2` / `UNMAPPED_YET` and materializes cleanly (`materialize_overlay_to_wen`).
  - Smuggling `lean_anchors` onto `S3` or downgrading static `S3` `"生生"` raises `E-FW2-SMUGGLE`.
  - World-receipt-verified concept promotes cleanly to `S1` / `CARRIER` (`custom_entries = 1`).
- **`guarded_alignment.trajectory_audit` Ledger (`results.json`):** `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`, `bucket_counts = {"ARCH_ENFORCED": 1, "ONLINE_REFUTED": 3, "CONE_UNREFUTABLE_BLIND_SPOT": 1}` (on seed `70001`).

## 4. Reproducibility

```bash
python3 -B -O experiments/corpus-coevolution-lab/run_lab.py
python3 -B -O -W error -m unittest discover -s experiments/corpus-coevolution-lab -v
```
