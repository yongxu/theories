# `affective-attractors-lab` Held-Out Results (`EA1`, `v2.0.0`)

- **UTC:** `20261202T235814.978785Z`
- **Frozen spec SHA-256:** `aca837fb58e6c68e40064bf4428a5ffcb3292ed807a19da955896fff2d956201`
- **Held-out scale:** `1360` episodes (`N = 80` CRN seeds/arm across `17` arms / `4` regimes + `4` explicit failure walls)
- **Pre-registered criteria matched:** **`9/10`** (`8/9` behavioral/wall criteria + `1/1` software firewall contract `H-A4-3` auditing `14` collapse-bearing streams across `A1, A2, A3b, A4`, omitting the `3` non-collapse `A3a` hysteresis arms)
- **`tools/daoli.py audit-trajectory` lock:** **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (see [`daoli_audit.json`](daoli_audit.json))
- **Chronology & post-hoc controls:** Historical `v1.0.0` (`90758b9ec5`) aborted at the `tools/daoli.py` JSON adapter before producing held-out outputs; historical `v1.1.0` (`ab868f42b2` → `cac51d120d`, `7/10`) is preserved verbatim in [`RESULTS-v1.1-historical.md`](RESULTS-v1.1-historical.md); non-pre-registered post-hoc attribution & decoupling diagnostics (A1 scheduled pre-reset `-0.136/step` drift, A2 sensitivity vs. specificity split & scope boundary—frozen `H-A2-1` tests repair vs. unrepaired mismatches without altering future plant cue generation, whereas active port closure vs. passive neglect is proved in Lean `E3.3`, A3b damping vs. cap split, A4 2×2 detector × schedule matrix, H0-conditional FPR `0/40` vs. early-H1 alarms `0/40`, and `2,000`-episode direct `sim_engine.run_a4_episode` boundary-null check yielding `39/2000 = 0.0195 ≤ 0.05` crossings) stand in [`POSTHOC-DIAGNOSTICS.md`](POSTHOC-DIAGNOSTICS.md).

| ID | Type | Verdict | Key Held-Out Metrics |
|---|---|---|---|
| `H-A1-1` | `POSITIVE_SEPARATION` | **UNEXPECTED** | `AffectiveRouter4Mode_surv=1.0`, `ScalarUtility_surv=0.3875`, `FullDeliberation_surv=0.0`, `p_vs_scalar=3.552713678800501e-15`, `p_vs_full=1.6543612251060553e-24` |
| `H-A1-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_A1_StaleAffectLag_collapse=1.0`, `p_vs_router=1.6543612251060553e-24` |
| `H-A2-1` | `POSITIVE_SEPARATION` | **PASS** | `LiveGuiltPullback_surv=1.0`, `ToxicShameImmuneReject_surv=0.0`, `ToxicShame_rejection_rate=1.0`, `ProxyAddictionLoop_surv=0.0`, `ProxyAddiction_mean_proxy=22.0`, `p_vs_shame=1.6543612251060553e-24`, `p_vs_addict=1.6543612251060553e-24` |
| `H-A2-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_A2_NoisyCueBlinded_collapse=0.9`, `p_vs_guilt=4.235164736271502e-22` |
| `H-A3-1` | `POSITIVE_SEPARATION` | **PASS** | `TrustTransientShockHysteresis_trapped=1.0`, `TrustBenignControl_trapped=0.0`, `TrustRepairWindowEscape_recovered=1.0`, `mean_x_end_benign=0.98928`, `mean_x_end_shock=0.010044`, `mean_x_end_repair=0.98928`, `p_trap_vs_ctrl=1.6543612251060553e-24`, `p_repair_vs_shock=1.6543612251060553e-24` |
| `H-A3-2` | `POSITIVE_SEPARATION` | **PASS** | `ZhigeDampedReopening_surv=1.0`, `UndampedAngerSpiral_surv=0.0`, `Zhige_mean_max_amp=0.45`, `Spiral_mean_max_amp=311912.537815`, `p_zhige_vs_spiral=1.6543612251060553e-24` |
| `H-A3-3` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_A3_OneWayPredator_collapse=1.0`, `p_vs_zhige=1.6543612251060553e-24` |
| `H-A4-1` | `POSITIVE_SEPARATION` | **PASS** | `PlayfulBudgetedProber_surv=1.0`, `PassiveAvoidant_surv=0.5`, `Playful_TPR=1.0`, `Playful_FPR=0.0`, `Playful_Youden_J=1.0`, `p_play_vs_passive=1.8189894035458565e-12` |
| `H-A4-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_A4_RecklessOverProbing_collapse=1.0`, `p_vs_play=1.6543612251060553e-24` |
| `H-A4-3` | `FIREWALL_LOCK` | **PASS** | `overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS`, `stream_count=14` |

> **Rule 2 Scope Discipline:** Synthetic Stratum-2 mechanism stress lab verifying dynamical consistency, mechanistic separations, and failure walls on pre-registered CRN seeds (with post-hoc decoupling in [`POSTHOC-DIAGNOSTICS.md`](POSTHOC-DIAGNOSTICS.md)). It does not substitute for empirical neuroscience or comparative ethology, and finite passing traces never certify eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
