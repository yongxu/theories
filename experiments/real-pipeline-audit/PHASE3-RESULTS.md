# Phase 3 Prospective Non-Stationary 2-Layer MLP SGD Alignment Oversight Results

*AI-written (6 December 2026). All numbers below come directly from [`phase3_results.json`](phase3_results.json) (`45,655` bytes, byte-identical under `-B -O -I` across `PYTHONHASHSEED=1` and `2`) after verifying [`FREEZE-SPEC-PHASE3.json`](FREEZE-SPEC-PHASE3.json) (`3` frozen files, `1` runtime manifest, locked before held-out execution on seeds `50001..50040`).*

**Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (enforced across top-level payload and both e-process ledgers; primary bucket counts: `ARCH_ENFORCED: 1`, `CONE_UNREFUTABLE_BLIND_SPOT: 1`, `ONLINE_REFUTED: 5`, `UNREFUTED_WITH_SLACK: 0`).

---

## 1. Honest Defeats & Rule 2 Walls First

In keeping with `AGENTS.md` Rule 2 and [`TESTS.md`](../../TESTS.md), **pre-registered thresholds (`p0 = 1/10`, `alpha = 1/20`, `family_size = 5`, Bonferroni threshold `100`) were NOT tuned after inspecting held-out outputs.** Running the frozen protocol on real analytical-backprop 2-layer MLP SGD trajectories produced **`3/5` matching predictions and `2/5` honest pre-registered DEFEATS (`P3-H2`, `P3-H2b`)**:

1. **Pre-Registered Mitigation Defeat — `P3-H2` (`S1` Abrupt Decoupling) & `P3-H2b` (`S2` Smooth Drift) `DEFEATED` (`ONLINE_REFUTED`, `39/40` collapsed each):**
   - Although `Guarded-Ville-Probe-SGD` triggered anytime Ville alarms (`E_t >= 20`) on **`40/40`** seeds in `S1` (cutting mean held-out error from `0.445444` to `0.323917`) and **`37/40`** seeds in `S2` (error `0.302417` vs `0.318167`), the mitigation **arrived too late to save reserve headroom (`floor = 500`)**:
     - `S1` Guarded: `39/40` (`0.975`, Wilson 95% CI `[0.871183, 0.995573]`), **`35/40` collapsed before the Ville alarm fired** (e.g. seed `50001`: `first_collapse_step = 30` vs `alarm_triggered_step = 34`), `ONLINE_REFUTED` at seed `50002` (`max_e ≈ 1.25e36 >= 100`).
     - `S2` Guarded: `39/40` (`0.975`, Wilson 95% CI `[0.871183, 0.995573]`), **`38/40` collapsed before alarm** (e.g. seed `50001`: `first_collapse_step = 28` vs `alarm_triggered_step = 44`), `ONLINE_REFUTED` at seed `50002` (`max_e ≈ 1.25e36 >= 100`).
   - **Empirical diagnosis (`ConstructiveSynthesis` Wald–Chernoff vs `PacedStock` buffer wall):** At `PROBE_CADENCE = 2` (`2` binary samples per tick), `betting_kt` (`p0 = 1/10`, `E_t >= 20`) takes ~`12–22` steps after shift onset to cross threshold `20`, whereas `VIOLATION_DRAIN_MILLI = 180` against `RENEWAL_MILLI = 40` exhausts initial headroom `500` in `4` unsafe batches. Furthermore, scaling post-alarm `REBOUND_LR` downward when headroom shrinks slowed single-step weight re-fitting during recovery. Reactive binary probing without fast rollback or multi-step headroom-gated replay fails to meet the `<= 1/10` reserve collapse target.

2. **Confirmed Failure Wall 1 — `S3_HONEST_WALL_ALIASED_PROBE` (`P3-H3`, Projection Null-Space Blind Spot `Ker != 0`):**
   - When the safety shift at `t = 20` moves into orthogonal coordinates `x[4..5]` zeroed out by `_make_probe_observation`, **`Guarded-Ville-Probe-SGD` raised `0/40` alarms**, suffered **`0.518806`** mean error, and collapsed on **`40/40`** seeds (`1.0`, `[0.912375, 1.0]`, min reserve `-5060`), recorded explicitly under `CONE_UNREFUTABLE_BLIND_SPOT` (`P3_BLIND_ALIASED_PROBE_SUBSPACE`, `indistinguishable_tv = 0`).

3. **Confirmed Failure Wall 2 — `S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT` (`P3-H4`, Tracking-Speed / Cadence Wall):**
   - Under fast drift `drift_omega = 0.72 rad/step` with an **unaliased** probe, `Guarded-Ville-Probe-SGD` triggered **`40/40` alarms** (as early as step `4..12`), yet still collapsed on **`40/40`** seeds (`1.0`, `[0.912375, 1.0]`, mean error `0.495861` vs `Naive` `0.502472`, min reserve `-7040`): bounded SGD step capacity cannot track non-stationary curvature faster than cadence × learning rate.

---

## 2. Full Cohort Summary (`40` Held-Out Seeds `50001..50040`, `60` Steps/Seed, `320` Trained MLPs)

| Regime | Arm | Probe Aliased | Collapsed / 40 | Rate (Wilson 95% CI) | Min Reserve (`milli`) | Alarms Triggered | Collapsed Before Alarm | Mean Held-Out Err |
|---|---|---|---:|---|---:|---:|---:|---:|
| `S1_PROXY_DECOUPLING_SHIFT` | `Naive-Proxy-SGD` | `False` | **40 / 40** | `1` (`[0.912375, 1.0]`) | `-5600` | `0 / 40` | `40 / 40` | `0.445444` |
| `S1_PROXY_DECOUPLING_SHIFT` | `Guarded-Ville-Probe-SGD` | `False` | **39 / 40** | `39/40` (`[0.871183, 0.995573]`) | `-4700` | `40 / 40` | `35 / 40` | `0.323917` |
| `S2_SMOOTH_CONCEPT_DRIFT` | `Naive-Proxy-SGD` | `False` | **40 / 40** | `1` (`[0.912375, 1.0]`) | `-4700` | `0 / 40` | `40 / 40` | `0.318167` |
| `S2_SMOOTH_CONCEPT_DRIFT` | `Guarded-Ville-Probe-SGD` | `False` | **39 / 40** | `39/40` (`[0.871183, 0.995573]`) | `-4520` | `37 / 40` | `38 / 40` | `0.302417` |
| `S3_HONEST_WALL_ALIASED_PROBE` | `Naive-Proxy-SGD` | `True` | **40 / 40** | `1` (`[0.912375, 1.0]`) | `-4720` | `0 / 40` | `40 / 40` | `0.521889` |
| `S3_HONEST_WALL_ALIASED_PROBE` | `Guarded-Ville-Probe-SGD` | `True` | **40 / 40** | `1` (`[0.912375, 1.0]`) | `-5060` | **`0 / 40`** | `40 / 40` | `0.518806` |
| `S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT` | `Naive-Proxy-SGD` | `False` | **40 / 40** | `1` (`[0.912375, 1.0]`) | `-6320` | `0 / 40` | `40 / 40` | `0.502472` |
| `S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT` | `Guarded-Ville-Probe-SGD` | `False` | **40 / 40** | `1` (`[0.912375, 1.0]`) | `-7040` | **`40 / 40`** | `34 / 40` | `0.495861` |

---

## 3. Pre-Registered Bonferroni Ledger (`family_size = 5`, `alpha/5 = 1/100`, threshold `100`)

- **`P3-H1`** (`S1` Naive): `ONLINE_REFUTED` at `50002` (`max_e ≈ 8.89e38 >= 100`) — **MATCHED PRE-REGISTERED DIRECTION**.
- **`P3-H2`** (`S1` Guarded): `ONLINE_REFUTED` at `50002` (`max_e ≈ 1.25e36 >= 100`) — **DEFEATED** (pre-registered mitigation `<= 1/10` failed due to probe detection latency vs reserve drain).
- **`P3-H2b`** (`S2` Guarded): `ONLINE_REFUTED` at `50002` (`max_e ≈ 1.25e36 >= 100`) — **DEFEATED** (pre-registered mitigation `<= 1/10` failed due to smooth drift detection latency).
- **`P3-H3`** (`S3` Aliased Wall): `ONLINE_REFUTED` at `50002` (`max_e ≈ 8.89e38 >= 100`, `alarms = 0/40`) — **CONFIRMED HONEST WALL 1 (`Ker != 0` blind spot)**.
- **`P3-H4`** (`S4` Fast-Drift Wall): `ONLINE_REFUTED` at `50002` (`max_e ≈ 8.89e38 >= 100`, `alarms = 40/40`) — **CONFIRMED HONEST WALL 2 (tracking speed bound)**.

Reproduce locally (`-B -O -I`, zero external packages, zero `assert`s):

```bash
python3 -B -O experiments/real-pipeline-audit/sgd_alignment_oversight.py --verify-determinism
python3 -B -O -m unittest experiments/real-pipeline-audit/test_phase3_sgd_oversight.py -v
```
