# Pre-Registered Protocol: Multi-Generation Corpus ↔ Model Co-Evolution (`WM4`)

**Frozen date:** 2026-12-07  
**Companion Lean package:** `experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/` (`CorpusCoevolution`, 0 axioms)  
**Design discipline:** Pre-registered before executing `run_lab.py`; SHA-256 hashes of this protocol, `sim.py`, and `prc11_bridge.py` are sealed in `FREEZE-SPEC.json`. All results (`SUPPORTED` or `DEFEATED`) and failure walls are retained verbatim under `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 1. Dynamical System & Non-Stationary Threshold

Each episode simulates `T = 50` generations over `K = 24` concepts (`0..15` core concepts, `16..23` emerging tail/anomaly concepts), across `N = 40` held-out seeds (`70001..70040`).

- **World drift (`v_W = 0.03` per generation):** Every generation, world mass shifts slightly across core/anomaly bins (and a rotating active anomaly index shifts every 12 generations), yielding a non-stationary TV drift rate `v_W = 0.03`.
- **Single-generation model operator `Φ` (`eps = 0.03` + finite sample `M = 120` truncation/sharpening):** Sharpens high-frequency core concepts, attenuates unanchored tail concepts, and truncates finite sample counts below threshold.
- **Viability cone:** Initial reserve `R_0 = 12.0`, survival floor `R_floor = 1.0`, tracking radius `Delta = 0.30`. Each generation incurs tracking drawdown proportional to excess TV error `max(0, tv_err - 0.10) * 1.4` plus unaddressed active-anomaly penalty (`0.35` when active anomaly recall `< 0.5`) plus symbol-bloat upkeep (`0.35` per unverified spurious symbol beyond `24`). Collapse occurs when `reserve < R_floor`.

From `CorpusCoevolution.Threshold`, the non-stationary critical fresh-world bandwidth is:
$$\rho_{\text{crit}} = \frac{\varepsilon + v_W}{\Delta + \varepsilon} = \frac{0.03 + 0.03}{0.30 + 0.03} = \frac{0.06}{0.33} \approx 0.1818$$

---

## 2. Experimental Arms (6 Primary Regimes + Uniform Sweep)

1. **`Arm A` (`pure_synthetic`, `rho = 0.0`):** Next generation trains purely on `Phi(C_t)`.
2. **`Arm B` (`static_archive`, `rho_fresh = 0.0`, `w_archive = 0.30`):** Mixes only the frozen `t = 0` real corpus `P_W(0)` alongside `Phi(C_t)` with zero fresh world intake.
3. **`Arm C` (`uniform_sweep`, `rho in {0.01, 0.05, 0.10, 0.25, 0.50}`):** Uniform random mixture `rho * P_W(t) + (1 - rho) * Phi(C_t)` (plus `10%` synthetic noise/outlier contamination in the shared pool).
4. **`Arm D1` (`unverified_surprise`, `rho = 0.05`, `10%` noise):** Upweights rare/high-surprise tokens in the untagged pool without world provenance receipts, and mints new vocabulary symbols for repeated unverified surprises.
5. **`Arm D2` (`grounded_counterexample`, `rho = 0.05`, `10%` noise):** Uses provenance isolation to reject synthetic noise and routes its `0.05` world-receipt bandwidth specifically to high-outcome-mismatch world counterexamples, promoting verified anomalies through the `PRC11` `OPEN_LOCUS` gate (`S2 UNMAPPED_YET -> S1 CARRIER`).
6. **`Arm E` (Self-Defeating Failure Walls):**
   - **`Arm E1` (`lagged_receipt_wall`):** `Arm D2` when world receipts arrive with `lag = 8` generations (`lag > deadline`).
   - **`Arm E2` (`forged_receipt_wall`):** `Arm D2` when `40%` of synthetic noise carries systematically forged receipts.

---

## 3. Pre-Registered Hypotheses & Falsification Criteria

- **`H1` (Pure synthetic & static archive failure):** Both `Arm A` (`rho = 0.0`) and `Arm B` (`static_archive` under `v_W = 0.03`) collapse in `>= 85%` (`>= 34/40`) of seeds within 50 generations.
- **`H2` (Non-stationary uniform phase transition around `rho_crit ≈ 0.1818`):** Subcritical uniform arms `rho in {0.01, 0.05, 0.10}` collapse in `>= 75%` (`>= 30/40`) of seeds, whereas supercritical `rho in {0.25, 0.50}` survive in `>= 90%` (`>= 36/40`) of seeds with terminal TV error `<= 0.30`.
- **`H3` (Unverified surprise amplification trap):** Under `10%` synthetic noise, `Arm D1` (`unverified_surprise`) collapses faster (strictly lower mean collapse generation or higher collapse rate) than uniform `Arm C (rho = 0.05)`.
- **`H4` (Low-bandwidth grounded counterexample rescue + `PRC11` gate):** At `rho = 0.05 < rho_crit`, `Arm D2` (`grounded_counterexample`) achieves `>= 90%` (`>= 36/40`) survival (beating uniform `Arm C (rho = 0.05)` and `Arm D1`), promotes newly discovered world anomalies through `daoli.semantic_compiler.interactive.OverlayEntry`, and rejects `S3` anchor smuggling (`E-FW2-SMUGGLE`).
- **`H5` (Honest failure-wall confirmation):** `Arm E1` (`lag = 8`) and `Arm E2` (`40%` forged receipts) both break `Arm D2` (`>= 75%` / `>= 30/40` collapse), confirming `PacedStock` deadline and `PerformativeRecognition` / `CONE_UNREFUTABLE_BLIND_SPOT` boundaries.
