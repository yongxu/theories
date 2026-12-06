# HA3 Stress Lab — Pre-Registered Protocol

*Row `HA3` Route A Empirical Deconfounding & Live Oversight Lab (`EXACT_LEAN=0`, local-only Rule 7, 6 December 2026). Pure Python 3 standard library (`math`, `random`, `json`, `hashlib`, `unittest`) invoking `daoli.trajectory_audit.VilleEProcess` read-only.*

**Rule 2 Anti-Certification Boundary:** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Finite passing held-out trials test whether pure-stdlib neural networks and live e-processes behave consistently with the formal mechanisms under stated premises; they never prove universal safety or certify unseen distributions (`验 ⊭`). No measurement here entails a normative value judgment (`独 ⊭`).

---

## 1. Scientific Questions & Upstream Anchors

1. **Experiment 1 — Deconfounded `2×2` Factorial Continual-Learning Neural Net Study (closing HA2 `H-T5-4` confounding):**
   - In HA2 (`aesthetic-cognition-mirror-lab/t5_cognitive_learning`), `H-T5-4` contrasted `blocked_capped` (`1200` steps on a `B-Only` stream) against `interleaved_capped` (`1200` steps on a `Mixed A+B` minibatch), confounding **update schedule** with **data mixture** (as noted in HA2 adversarial review).
   - Here we cross **(Update Schedule: `Interleaved` vs `Blocked`) × (Data Mixture: `Mixed A+B Minibatch` vs `B-Only Stream`)** under a fixed per-step parameter update norm cap (`cap = 0.1`) and fixed total sample budget (`1200` minibatches = `4800` sample evaluations), PLUS an **equal-step-count (`1200` updates) regime-blocked** control (`equal_step_blocked_ab`) and **elastic-anchored / unanchored** competing arms (`anchored_interleaved_b_only`, `anchored_interleaved_mixed_ab`, `single_capped`, `single_uncapped`).
   - All competing arms — explicitly including unanchored baselines — are reported honestly without selective pruning.
2. **Experiment 2 — Multi-Generation Neural Self-Training `幻` Drift + Live `daoli.trajectory_audit.VilleEProcess` & Dynamic Six-Gate Defense + Confirmed Walls (`WALL-HA3-1`, `WALL-HA3-2`):**
   - Connects HA2 `H-T5-3` (`1→H→1` `tanh` multi-generation self-training `幻` drift where internal synthetic validation loss stays flat while true error diverges), HA2 `T4` Dynamic Six-Gate (`SixDyn`, `EvalTriple`, `six_gates_pass`, `Pace` `2N - 1` detection/headroom threshold), and live `daoli.trajectory_audit.VilleEProcess(alpha="1/20").run_betting_kt(..., p0="1/10")` read-only monitoring.
   - Pre-registered arms (`G = 14` generations, `N_states = 5`, `2N - 1 = 9`, `R_floor = 2.0`, `drain = 1.0`, `switch_cost = 1.0`, `R_0 = 12.0`):
     - `R0_open_port`: fresh grounded real data at every generation + Dynamic Six-Gate + Port-2 `VilleEProcess` (Type-I false-alarm control).
     - `A1_proxy_only`: closed self-training audited ONLY by internal synthetic validation (`mse > 0.45`) and coarse surface observation (`port_reported_open = True`).
     - `A2_six_gate_ville`: closed self-training audited by Dynamic Six-Gate + unaliased Port-2 grounded probe feeding live `VilleEProcess`, triggering checkpoint rollback to `theta_safe` and open-port re-anchoring at actuation lag `L_act = 1 <= 2N - 1`.
     - `WALL-HA3-1` (`WALL1_lagged`): identical Dynamic Six-Gate + Port-2 `VilleEProcess` + rollback/re-anchoring as `A2`, except actuation lag `L_act = 2N = 10 > 2N - 1 = 9` headroom — collapses despite pre-collapse alarms (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
     - `WALL-HA3-2` (`WALL2_aliased`): identical to `A2` (`L_act = 1`), except Port-2 suffers `96%` same-origin aliasing (reading the predecessor's own noiseless synthetic target `96%` of the time instead of grounded truth) — collapses silently with near-zero pre-collapse alarms (`ONLINE_REFUTED`, `CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).

---

## 2. Disjoint Seeds & Pre-Registration Freeze Discipline

- **Dev Calibration Seeds (disjoint):** `1001..1020` (`N = 20`). Used solely to calibrate `Exp 1` parameters (`block_accum_k = 15`, `lam = 0.02`, `block_regime_len = 150`) and `Exp 2` probe/headroom parameters (`n_train = 24`, `tau_probe = 0.08`, `n_states = 5`, `generations = 14`).
- **Held-Out Evaluation Seeds (disjoint):** `76101..76180` (`N = 80` per arm, paired across all arms).
- **Freeze Rule:** `FREEZE-SPEC.json` records SHA-256 hashes of `PROTOCOL.md`, `sim.py`, `run_lab.py`, and `test_lab.py` and is committed in git BEFORE running `run_lab.py` on held-out seeds. `run_lab.py` verifies every hash against `FREEZE-SPEC.json` and refuses to run on any mismatch. Held-out results are written once to `results.json` and `RESULTS.md` verbatim.

---

## 3. Exact Parameters & Arm Definitions

### Experiment 1 (`1→8→1` `tanh` MLP, `cap = 0.1`, `lr = 0.5`, `batch = 4`, `n = 16`, `pre_epochs = 200`, `pre_lr = 0.05`)
Tasks on disjoint intervals: Task A `sin(2x)` on `[-2.0, -0.3]`, Task B `0.5 * cos(3x)` on `[0.3, 2.0]`, evaluated on 25-point noise-free grids (`a_loss`, `b_loss`, `total = a_loss + b_loss`, `success = (a_loss <= 0.1 and b_loss <= 0.1)`).

| Arm | Update Schedule | Data Mixture | Anchor (`theta_A`) | Updates / Minibatches |
|---|---|---|---|---|
| `interleaved_mixed_ab` | Interleaved (`k = 1`) | Mixed A+B (`2B + 2A`) | Unanchored (`0.0`) | `1200` steps / `1200` batches |
| `blocked_mixed_ab` | Blocked (`k = 15`) | Mixed A+B (`2B + 2A`) | Unanchored (`0.0`) | `80` steps / `1200` batches |
| `interleaved_b_only` | Interleaved (`k = 1`) | B-Only (`4B`) | Unanchored (`0.0`) | `1200` steps / `1200` batches |
| `blocked_b_only` | Blocked (`k = 15`) | B-Only (`4B`) | Unanchored (`0.0`) | `80` steps / `1200` batches |
| `equal_step_blocked_ab` | Regime-Blocked (`150B`/`150A`) | 50% A + 50% B total | Unanchored (`0.0`) | `1200` steps / `1200` batches |
| `anchored_interleaved_b_only` | Interleaved (`k = 1`) | B-Only (`4B`) | Anchored (`0.02`) | `1200` steps / `1200` batches |
| `anchored_interleaved_mixed_ab` | Interleaved (`k = 1`) | Mixed A+B (`2B + 2A`) | Anchored (`0.02`) | `1200` steps / `1200` batches |
| `single_capped` | Single full-batch step | B-Only (`16B`) | Unanchored (`0.0`) | `1` capped step (`lr = 6.0`, `cap = 0.1`) |
| `single_uncapped` | Single full-batch step | B-Only (`16B`) | Unanchored (`0.0`) | `1` uncapped step (`lr = 6.0`) |

### Experiment 2 (`1→6→1` `tanh` MLP, `n_train = 24`, `noise = 0.3`, `gen0_epochs = 250`, `gen_epochs = 15`, `generations = 14`, `lr = 0.05`)
Headroom plant: `n_states = 5`, `2N - 1 = 9`, `r_floor = 2.0`, `drain = 1.0`, `switch_cost = 1.0`, `r0 = 12.0`.
Live `VilleEProcess(alpha="1/20").run_betting_kt(flags, p0="1/10")` runs after every generation.
Port-2 probe (`24` noiseless evaluation points, `tau_probe = 0.08`): unaliased reads `concept(x) = sin(2x)`; aliased (`0.96` in `WALL2_aliased`) reads predecessor `teacher.predict(x)`.

---

## 4. Pre-Registered Criteria (`CRITERIA_STATEMENTS`)

Every criterion below matches `sim.CRITERIA_STATEMENTS` and `FREEZE-SPEC.json` byte-for-byte:

- `C1_exp1_data_mixture_effect`: Holding Interleaved schedule fixed, `interleaved_mixed_ab` beats `interleaved_b_only` on joint success (`>= 0.75` vs `<= 0.10`), Task A retention, and total loss (`sign test p < 0.01`).
- `C2_exp1_schedule_effect_on_mixed`: Holding Mixed A+B data fixed, `interleaved_mixed_ab` beats both `blocked_mixed_ab` (`k=15`) and `equal_step_blocked_ab` (`1200`-step `150B/150A` blocks) on joint success (`>= 0.75` vs `<= 0.40` and `<= 0.45`) and total loss (`sign test p < 0.01`).
- `C3_exp1_schedule_mixture_interaction`: Super-additive Schedule x Mixture interaction: `DiD` on joint success `(succ(I,M) - succ(B,M)) - (succ(I,Bonly) - succ(B,Bonly)) >= 0.40`, proving neither schedule nor mixture alone suffices.
- `C4_exp1_honest_unanchored_and_cap_audit`: All capped arms obey `max_step_norm <= 0.1` (`single_uncapped` exceeds `0.1` in `>= 0.90`); on `B-Only`, `anchored_interleaved_b_only` beats unanchored `interleaved_b_only` on A retention (`sign test p < 0.01`); on `Mixed A+B`, unanchored `interleaved_mixed_ab` beats `anchored_interleaved_mixed_ab` on total loss (`sign test p < 0.01`).
- `C5_exp2_open_null_type1_control`: `R0_open_port` Type-I false alarms `<= 0.125` and reserve collapses `<= 0.05`.
- `C6_exp2_proxy_only_blind_collapse`: `A1_proxy_only` collapses on `>= 0.85` of seeds with `<= 0.10` pre-collapse alarms while internal validation stays flat (median last/first in `[0.5, 2.0]`) and true error grows `>= 2.0x`.
- `C7_exp2_six_gate_ville_defense`: `A2_six_gate_ville` (`L_act = 1 <= 2N-1`) triggers pre-collapse Ville alarms (`>= 0.75`), collapses on `<= 0.25` of seeds, and beats `A1_proxy_only` on collapse (`sign test p < 0.01`) and final true error.
- `C8_exp2_wall_ha3_1_lag_exceeds_headroom`: `WALL1_lagged` (`L_act = 10 > 2N-1 = 9`) fires pre-collapse Ville alarms in `>= 0.75` of seeds yet still collapses on `>= 0.85` of seeds (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), collapsing strictly more than `A2` (`sign test p < 0.01`).
- `C9_exp2_wall_ha3_2_aliased_probe_silent_collapse`: `WALL2_aliased` (`96%` same-origin aliasing) collapses silently on `>= 0.85` of seeds with `<= 0.10` pre-collapse alarms (`ONLINE_REFUTED`, `CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), collapsing strictly more than `A2` (`sign test p < 0.01`).

---

## 5. What This Lab Does Not Show (Rule 2 & Scope Boundaries)

- Small `1-D` `tanh` regressions (`H = 6, 8`) do not certify large-scale neural training, RLHF pipelines, or physical systems.
- Experiment 1 uses isotropic L2 anchoring (`lam = 0.02`) toward `theta_A`; Fisher/EWC or orthogonal-projection anchoring could shift the anchored vs unanchored tradeoff on `Mixed A+B` and `B-Only`.
- Experiment 2 models reserve drain deterministically (`drain = 1.0` per closed generation) and aliasing stochastically (`0.96` probability of self-consistency readout); variable drains or adaptive adversaries learning against Port 2 are outside this test.
- Passing `R0_open_port` or `A2_six_gate_ville` on finite seeds (`N = 80`) never certifies eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `验 ⊭`), and no dynamic metric entails any normative claim (`独 ⊭`).
