# Row `WM3` Direction B: Multi-Generation Corpus Renewal Lab — Pre-Registered Protocol

*Pure Python 3 standard library (`argparse`, `datetime`, `hashlib`, `json`, `math`, `pathlib`, `random`, `sys`, `time`, `unittest`); `-B -O -W error` safe, zero bare `assert`, zero home paths, zero paid APIs/GPU.*

**Rule 2 Anti-Certification Boundary:** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Finite held-out runs test whether stochastic multi-generation `World <-> Model <-> Corpus` co-evolution obeys the phase boundaries formalized in `LanguageEmergenceGrounding.MultiGenCorpusRenewal` under explicit discrete assumptions. Passing finite runs never certify real-world language models (`验 ⊭`), and identical dynamical orbits admit opposite normative stances (`独 ⊭`).

---

## 1. Experimental Design (`G = 30` Generations x `N = 20` Held-Out Seeds)

- **Concept Universe:** `K = 24` discrete concepts. Pre-shift live world (`g = 0..11`) activates `16` concepts (`0..15`) with mild Zipf tilt `w_r = 1 / (1 + 0.06 * r)`. At `g_shift = 12`, concepts `12..15` retire and `4` novel shifted concepts (`16..19`) enter (`POST_ACTIVE = 0..11 + 16..19`).
- **Per-Generation Loop (`TOKENS_PER_GEN = 120`):**
  1. Synthetic resampling draws `M = 120` tokens from temperature-sharpened `p_{g-1}^{1/0.84}` and prunes tail concepts below `PRUNE_EPS = 0.032` (lossy compression `delta`).
  2. Live world-residual `贯` injection draws `M = 120` tokens from `world_distribution(g)`.
  3. Anchored OLG archive (`Arm3`) averages up to `ARCHIVE_WINDOW = 4` prior snapshots that passed the live world-viability receipt (`viability_recall >= 0.50`).
  4. Next-generation corpus distribution mixes `alpha * syn_p + gamma * live_p + anchor_w * arch_p`.

### Four Primary Arms

| Arm | `alpha` | `gamma` | `anchor_w` | Role |
|---|---:|---:|---:|---|
| `Arm0_PureSynthetic` | `1.00` | `0.00` | `0.00` | Pure synthetic self-refit (`meta-attractor` + `idiom_drift`) |
| `Arm1_SubthresholdGrounding` | `0.92` | `0.08` | `0.00` | Subthreshold grounding (`gamma < delta`, honest failure wall) |
| `Arm2_SufficientGrounding` | `0.58` | `0.42` | `0.00` | Sufficient grounding (`gamma >= delta`, sustains & absorbs shift) |
| `Arm3_AnchoredOverlappingArchive` | `0.42` | `0.08` | `0.50` | Anchored OLG archive at same low `gamma = 0.08` |

Plus a 8-point `alpha` vs `gamma` phase sweep across `gamma in [0.00, 0.06, 0.12, 0.18, 0.24, 0.30, 0.36, 0.42]` (`alpha = 1 - gamma`).

---

## 2. Disjoint Seeds & Pre-Registration Freeze

- **Dev Calibration Seeds (disjoint):** `1001..1020` (`N = 20`), used solely via `run_lab.py --calibrate` prior to freezing `FREEZE-SPEC.json`.
- **Held-Out Evaluation Seeds (disjoint):** `79201..79220` (`N = 20` per arm, paired across arms).
- **Freeze Rule:** `FREEZE-SPEC.json` locks exact SHA-256 checksums of `PROTOCOL.md`, `run_lab.py`, and `test_lab.py` prior to running single-shot on held-out seeds `79201..79220`.

---

## 3. Pre-Registered Criteria (`C1..C5`) & Falsifiable Hypothesis (`H_archive_instant_shift_parity`)

1. `C1_pure_synthetic_collapse_and_idiom_drift`: `Arm0` collapses to `active_support <= 2` on `>= 90%` of seeds while `mean_late_surface_consistency >= 0.90`, `mean_final_viability_recall <= 0.15`, and `0.0` novel shift recall (`g = 18`).
2. `C2_subthreshold_grounding_wall`: `Arm1` (`gamma = 0.08 < delta`) degrades (`active_support <= 5`) on `>= 85%` of seeds with `mean_final_viability_recall <= 0.35`, strictly worse than `Arm2` (`sign test p < 0.01`).
3. `C3_sufficient_grounding_sustains_and_recovers`: `Arm2` sustains `active_support >= 12` on `>= 90%` of seeds, `mean_final_viability_recall >= 0.75`, and `mean_shift_recall_at_18 >= 0.75`, beating `Arm0` and `Arm1` (`sign test p < 0.001`).
4. `C4_anchored_archive_lowers_gamma_floor`: At the exact same low `gamma = 0.08` as `Arm1`, `Arm3` sustains `active_support >= 7` on `>= 90%` of seeds with strictly higher `viability_recall` (`sign test p < 0.001`).
5. `C5_eval_indep_and_sweep_monotonicity`: `alpha` vs `gamma` sweep support rises monotonically (within `0.5` MC tolerance) and `100%` of paired orbits admit opposite evaluative stances (`独 ⊭`).
6. `H_archive_instant_shift_parity` *(pre-registered falsifiable hypothesis — preserved verbatim whether `PASS` or `DEFEATED`)*: At low live `gamma = 0.08`, `Arm3_AnchoredOverlappingArchive` achieves `mean_shift_recall_at_15 >= 0.75` and `>= 0.90 * Arm2.mean_shift_recall_at_15` within 3 generations post-shift (`g = 15`).

---

## 4. Scope & Limitations (Rule 2)

- Finite multinomial concept loops do not establish empirical fit to neural LLM pretraining/post-training pipelines without real-model experiments.
- Finite `N = 20` held-out seeds never certify unbounded future stability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamical trajectories never entail normative choices (`独 ⊭`).
