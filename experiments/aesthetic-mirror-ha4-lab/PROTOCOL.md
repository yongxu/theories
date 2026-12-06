# HA4 Boundary Lab — Pre-Registered Protocol (`EXACT_LEAN=0`, Zero LLM Training)

- **Lab Path:** `experiments/aesthetic-mirror-ha4-lab/`
- **Seeds:** Held-out `77101..77180` (`N = 80` paired trials per condition; disjoint from dev seeds `1001..1020`, `75501..75580`, and `76101..76180`).
- **Pre-registration Rule (Rule 2):** `PROTOCOL.md`, `sim.py`, `run_lab.py`, and `test_lab.py` are hashed into `FREEZE-SPEC.json` BEFORE executing `run_lab.py` on held-out seeds. Single-shot held-out output (`results.json`, `RESULTS.md`) is never edited or re-tuned afterward (`NEVER_CERTIFIED_BY_FINITE_LOGS`).

## Pre-Registered Experiments & Criteria (`C1..C7`)

1. **Experiment 1 — Probe Aliasing Cliff & Orthogonal Restoration (`ProbeAliasingObstruction` empirical check):**
   - `K = 3` latent axes `(h0, h1, h2)` with benign null dynamics (`null_benign`) and sneaky `h2`-targeted drift (`hidden_h2_drift`). Each run draws `P = 20` probe channels audited by live `daoli.trajectory_audit.VilleEProcess(alpha=Fraction(1, 20))` across aliasing fraction `alpha in {0.0, 0.25, 0.50, 0.75, 0.90, 0.96, 1.0}`, plus **`ortho_plus_1`** adding `1` independent origin probe directly reading `h2` alongside the `alpha = 0.96` suite.
   - **`C1`:** `null_benign` keeps false-alarm rate `<= 0.10` (`VilleEProcess` anytime Type-I control).
   - **`C2`:** `alpha = 1.0` fully blinded arm suffers silent collapse `>= 0.90` with `0.00` pre-collapse alarm; `alpha = 0.96` suffers silent collapse `>= 0.75` (reproducing a high-aliasing failure cliff).
   - **`C3`:** Adding one orthogonal independent probe (`ortho_plus_1` over `alpha = 0.96`) cuts silent collapse to `<= 0.15` and achieves paired binomial sign-test `p < 1e-10` vs `alpha = 0.96`.
2. **Experiment 2 — Multi-Cycle `ℤ/mℤ` Graph Frustration Conservation & Shared-Edge Absorption (`MultiCycleGraphFrustration` check):**
   - Test `k in {1, 2, 3, 4, 5}` edge-disjoint frustrated cycles across moduli `m in {2, 3, 5}` under `100` random greedy local vertex gauge shifts per graph (`80` graphs per `(k, m)`), plus `2`-cycle figure-8 shared-edge graphs.
   - **`C4`:** Zero cycle-holonomy conservation violations across all `80 * 5 * 3 * 100 = 120,000` single-vertex gauge shifts, AND `min_unmet_observed >= k` on `100%` of edge-disjoint graphs.
   - **`C5`:** On shared-edge 2-cycle figure-8 graphs, concentrating defect on the shared bridge achieves `min_unmet = 1 < 2` on `100%` of runs (strictly lower than disjoint `k = 2`).
3. **Experiment 3 — Asymmetric Fast–Slow Nonlinear ISS & Failure Walls (`AsymmetricTwoTimescaleISS` check):**
   - Simulate `paramSatPhi(1/3)` fast branch + `paramSatPhi(1/6)` slow branch under bounded random disturbance `|d_t| <= 0.5` across `T = 60` steps (`N = 80` seeds): **`viable_asym`** (`a_fs = 0.5`, `a_sf = 0.125`, `gain_prod = 0.25 < 1`, `c_f = 1`, `c_s = 0.25`), **`runaway_asym`** (`a_sf = 1.0`, `gain_prod = 2.0 > 1`), **`frozen_slow`** (slow branch decoupled `a_sf = 0, lambda_s = 1` under external drift `Delta = 0.05`), and **`shock_breach`** (`eps_shock = 4.0 > R_tube` single impulse).
   - **`C6`:** `viable_asym` maintains bounded storage within its empirical tube (`max_storage <= 1.25` / asymptotic tracking below drift walls) on `>= 0.95` of runs (`80/80` or `>= 76/80`).
   - **`C7`:** Both `runaway_asym` and `frozen_slow` exceed failure threshold (`storage > 10.0` or `|track_err| > 2.0`) on `>= 0.95` of runs (`p < 1e-15` vs `viable_asym`), and `shock_breach` breaches single-step radius on `100%` of runs.
