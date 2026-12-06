# Row `IT12` Scope Phase Boundary Lab — Pre-Registered Protocol (`EXACT_LEAN=0`)

*Pure Python 3 standard library (`ast`, `fractions.Fraction`, `hashlib`, `json`, `math`, `random`, `unittest`) invoking `daoli.trajectory_audit.VilleEProcess` read-only. Local-only per Rule 7; zero LLM training.*

**Rule 2 Anti-Certification Boundary:** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Finite held-out runs test whether discrete/stochastic multi-agent, signal-headroom, and overlapping-generations trajectories obey the sharp Item-12 phase laws formalized in `Item12ScopePhaseBoundary.{EndogenousCouplingEvolution,StochasticOrderThreshold,OverlappingGenerationsCrux}` under their explicit assumptions. Passing finite runs never certify real-world agents or unseen distributions (`验 ⊭`), and no dynamical rate or order induces a normative choice (`独 ⊭`).

---

## 1. Scientific Questions & Three Phase Boundaries

1. **Experiment 1 (`EXP1`) — Pillar 1: Endogenous Coupling Evolution, Reciprocal Lock Threshold, & Decoupling Wall-Building Trap (`WALL_IT12_1`):**
   - Tests co-evolving reciprocal exchange (`b_recip`, `c_sustain`, `c_sever`, assortativity `q_assort`) under finite-reserve viability (`horizon = 40`, `init_reserve = 24.0`, `ruin_floor = 4.0`, delayed shock onset `t_shock = 18`).
   - Compares four arms:
     - `P1_0_null_coupled_baseline`: stable assortative coupling (`b_recip = 2.8`, `c_sustain = 1.2`, `c_sever = 2.0 > c_sustain`) audited by live `daoli.trajectory_audit.VilleEProcess(alpha=1/20)`.
     - `P1_1_reciprocal_lock_above_threshold`: assortative spread (`b_recip = 3.2 > c_sustain + r_sever`, `c_sever = 2.2 > c_sustain`, `q_assort = 0.85`), locking wide-scope `EndoRelevantAt` / `Weighting.IncreasingInOwn` and buffering delayed shocks.
     - `P1_2_wall_it12_1_decoupling_trap` (`WALL_IT12_1`): cheap severing (`c_sever = 0.4 < c_sustain = 1.2`) and short-horizon deficit (`b_recip_short = 0.9 < c_sustain`) cause reserve-maximizing persistence to actively sever external coupling (`ZeroReturnAtAllHorizons`), contracting `EndoRelevantAt` and breaching `ruin_floor` once delayed shocks arrive at `t >= 18` despite `VilleEProcess` alarms (`ONLINE_REFUTED`).
     - `P1_3_hysteresis_irreversible_wall`: post-severing regime (`q_assort = 0.15` after decoupling lag exceeds `H = 4`), where small local perturbations (`delta_p <= 0.35`) cannot overcome the re-coupling barrier and stay trapped in contracted scope.

2. **Experiment 2 (`EXP2`) — Pillar 2: Stochastic Signal-Headroom Phase Law (`T_headroom * Δ` vs Le Cam Confusion Wall `WALL_IT12_2`, SPRT Emergence, & KL-DPI Coarse Loss):**
   - Tests the finite-headroom separation between endogenous depletion (`H_1`: step rate `p_1 = p_0 + Δ`) and benign exogenous noise (`H_0`: `p_0 = 0.15`), audited by an explicit log-likelihood ratio (`LLR`) SPRT rule (`threshold = log(1/δ)`, `δ = 0.05`) and live `VilleEProcess`.
   - Compares four arms (paired `H_0`/`H_1` balanced classification in `P2_1` and `P2_3`, `H_0` null in `P2_0`, `H_1` emergence in `P2_2`):
     - `P2_0_exogenous_noise_null`: pure exogenous noise (`Δ = 0`, `T = 36`), checking `<= 0.10` Type-I false endogenous lock.
     - `P2_1_wall_it12_2_subthreshold` (`WALL_IT12_2`): sub-threshold regime (`T_headroom = 10`, `Δ = 0.08`, `T * KL < log(1/δ)`) where Le Cam / Bretagnolle–Huber forces unavoidable combined error (`false_exo_collapse + false_endo_lock`) across both SPRT and matched Neyman–Pearson rules.
     - `P2_2_suprathreshold_sprt_emergence`: supra-threshold regime (`T_headroom = 40`, `Δ = 0.45`, `T * KL >> log(1/δ)`), where the constructive LLR updater switches active `Weighting` to `IncreasingInOwn` before floor breach (`<= δ` error).
     - `P2_3_coarse_quantized_dpi_loss`: identical `H_1`/`H_0` source (`Δ = 0.45`, `T = 40`) degraded by a lossy coarse channel `f` (`p_1' = 0.20` vs `p_0' = 0.15`), verifying KL data-processing degradation pushes error back into the confusion regime.

3. **Experiment 3 (`EXP3`) — Pillar 3: Overlapping-Generations (`OLG`) Transitive Scope Lift vs Terminal-Generation Cutoff (`WALL_IT12_3`) & `07 §4.7` Crux Boundary:**
   - Simulates `G = 12` generations (`0..11`), each with finite lifespan `τ = 4` steps where late-stage viability depends on generation `g + 1` handoff (`OverlapHandoffCoupling`).
   - Compares three arms:
     - `P3_0_olg_unbounded_handoff`: unbroken handoff across `0..11` lifts `IncreasingInOwn` past generation `0`'s own finite lifespan (`τ = 4`) across downstream generations `1..6`.
     - `P3_1_wall_it12_3_terminal_cutoff` (`WALL_IT12_3`): terminal cutoff at `N_term = 3` (severed `3 -> 4` handoff, `ZeroReturnAtAllHorizons` for `m > 3`) preserves `0..3` yet drops post-terminal `4..7`.
     - `P3_2_crux_equivalence_and_indep_check`: verifies `07 §4.7` Crux invariance agreement on clearing OLG formations alongside `100%` identical pre-cutoff survival orbits (`0..3`) between opposite post-terminal stances (`独 ⊭`) and unrefuted `[0, 12)` finite prefixes (`验 ⊭`).

---

## 2. Disjoint Seeds & Pre-Registration Freeze Discipline

- **Dev Calibration Seeds (disjoint):** `1001..1020` (`N = 20`). Used solely via `run_lab.py --calibrate` prior to freezing.
- **Held-Out Evaluation Seeds (disjoint):** `79101..79180` (`N = 80` per arm, paired across arms).
- **Freeze Rule:** `FREEZE-SPEC.json` locks exact SHA-256 checksums of `PROTOCOL.md`, `sim.py`, `run_lab.py`, and `test_lab.py` BEFORE running `run_lab.py` on held-out seeds `79101..79180`. Held-out outputs (`results.json`, `RESULTS.md`) are generated single-shot and never edited or re-tuned afterward.

---

## 3. Pre-Registered Falsifiable Criteria (`C1..C7`)

- `C1_p1_null_type1_control`: `P1_0_null_coupled_baseline` keeps `VilleEProcess` false-alarm rate `<= 0.125` and ruin collapse `<= 0.05`.
- `C2_p1_reciprocal_lock_vs_wall_it12_1`: `P1_1_reciprocal_lock_above_threshold` maintains wide-scope reciprocal lock (`IncreasingInOwn`) on `>= 0.90` of seeds with collapse `<= 0.05`, whereas `P1_2_wall_it12_1_decoupling_trap` (`c_sever < c_sustain`) severs external coupling on `>= 0.90` of seeds and breaches `ruin_floor` on `>= 0.85` of seeds despite `VilleEProcess` alarms (`>= 0.85`), collapsing strictly more than `P1_1` (`sign test p < 0.01`).
- `C3_p1_hysteresis_irreversible_wall`: `P1_3_hysteresis_irreversible_wall` remains trapped in contracted myopic scope on `>= 0.90` of seeds (`<= 0.05` restorations), strictly failing recovery vs `P1_1` (`sign test p < 0.01`).
- `C4_p2_exogenous_null_control`: `P2_0_exogenous_noise_null` keeps both SPRT and `VilleEProcess` false endogenous-lock alarms `<= 0.10`.
- `C5_p2_wall_it12_2_subthreshold_vs_sprt_emergence`: `P2_1_wall_it12_2_subthreshold` (`T_headroom * KL < log(1/delta)`) suffers total error `>= 0.45` across both SPRT and matched Neyman–Pearson oracle, whereas `P2_2_suprathreshold_sprt_emergence` (`T_headroom * KL >> log(1/delta)`) switches to `IncreasingInOwn` pre-breach on `>= 0.90` of seeds with total error `<= 0.05` (`<= delta`, beating `P2_1` at `sign test p < 1e-6`).
- `C6_p2_coarse_dpi_degradation`: `P2_3_coarse_quantized_dpi_loss` exhibits `KL_coarse < KL_fine` (`100%`) and total error `>= 0.45`, strictly worse than `P2_2` (`sign test p < 1e-6`).
- `C7_p3_olg_transitive_lift_vs_wall_it12_3_cutoff`: `P3_0_olg_unbounded_handoff` preserves downstream generations `1..6` past generation `0`'s lifespan (`tau = 4`) on `>= 0.95` of seeds; `P3_1_wall_it12_3_terminal_cutoff` preserves `<= N_term = 3` on `>= 0.95` yet drops post-terminal `4..7` on `>= 0.95` (`sign test p < 1e-10` vs `P3_0`); and `P3_2_crux_equivalence_and_indep_check` confirms `>= 0.95` clearing Crux agreement plus `100%` identical pre-cutoff survival orbits for opposite post-terminal stances (`独 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).

---

## 4. What This Lab Does Not Show (Rule 2 & Scope Boundaries)

- Finite-horizon Bernoulli/Gaussian simulations and discrete `OLG` reserve trajectories do not prove empirical fit to biological lineages, markets, or deployed LLMs (Rule 2 correspondence wall).
- Finite passing logs (`N = 80`) never certify eternal coupling, safety, or future stability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- No statistical error bound, coupling threshold, or OLG transitive closure entails a normative ethical choice (`独 ⊭`).
