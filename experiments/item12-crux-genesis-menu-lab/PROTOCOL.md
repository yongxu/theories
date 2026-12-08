# Row `IT12E` Crux, Genesis, & Continuous Course-Menu Lab — Pre-Registered Protocol (`EXACT_LEAN=0`)

*Pure Python 3 standard library (`ast`, `hashlib`, `json`, `math`, `random`, `unittest`) invoking `daoli.trajectory_audit.VilleEProcess` read-only. Local-only per Rule 7; zero LLM training.*

**Rule 2 Anti-Certification Boundary:** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Finite held-out runs test whether discrete/continuous trajectories obey the sharp structural phase laws formalized in `Item12ScopePhaseBoundary.{CruxAndInvarianceDissection,ContinuousSelfConcernGenesis,ContinuousNonBinaryCourseMenus}` under their explicit assumptions. Passing finite runs never certify unseen horizons or real-world agents (`验 ⊭`), and no dynamical property entails a normative choice (`独 ⊭`).

---

## 1. Scientific Questions & Pre-Registered Experiments (`EXP1–EXP3`)

1. **Experiment 1 (`EXP1`) — `07 §4.6–4.7` Crux Dissection & `07 §4.2` Step-of-Invariance Reduction (`CruxAndInvarianceDissection`):**
   - `E1_0_p2_p4_three_way_separation`: Simulates randomized 4-node transition schedules over `WakeNode = {stage0, stage1, intendedNext, sideEffect}` plus counterfactual foreclosed-loss pairs. Tests three-way partition separation: organism (`¬P2 ∧ ¬P4`), intended-wake (`P2 ∧ ¬P4`), and downstream-closed (`P2 ∧ P4`), plus 100% blind indistinguishability of foreclosed losses under an actual-effect classifier (`agree_refutes_closed_cert`).
   - `E1_1_bearer_conflation_vs_separate_veto`: Compares a single conflated joint-sum evaluator against separate-bearer veto on cross-bearer sacrifice rounds, and compares a blind observable (`qBlind`) against an inquiry observable (`qInq`) on willful blindness (`forseen_scope_rewards_willful_blindness`) vs unguarded post-inquiry `P4` failure.
   - `E1_2_step_of_invariance_reduction`: Evaluates randomized 2-agent non-privileged `de dicto` position-invariant assignments against `de se` indexical self-bias (`own_bonus > 0`) and privileged boundary cutoffs (`P_priv`), verifying `de dicto` non-privilege enforces unrestricted invariance whereas both `de se` and privileged boundaries defeat `StepOfInvariance` (`独 ⊭`).

2. **Experiment 2 (`EXP2`) — Universal Continuous Self-Concern Genesis & Failure Walls `WALL_G1..G3` (`ContinuousSelfConcernGenesis`):**
   - Simulates `N = 4` channels (`own = {0, 1}`, `outsider = {2, 3}`) under continuous gradient updates `w(t + 1, i) = w(t, i) + eta * (gamma_i - eps_i + noise_t)` and continuous replicator share `p(t + 1) = p(t) + alpha * p(t) * (1 - p(t)) * (gamma - eps - c_myopic)`.
   - `E2_0_universal_gradient_and_replicator_genesis`: Coupled positive drift (`gamma > eps`, `eta > 0`) generates finite-time `Weighting.IncreasingInOwn` (`margin > 0`) and replicator dominance (`p(T) >= 0.85`).
   - `E2_1_wall_g1_proxy_overpowering` (`WALL_G1`): Proxy pressure `eps > gamma` drives own-channel weight negative (`w_min(T) < 0`), preventing `IncreasingInOwn`.
   - `E2_2_wall_g2_steep_discount_blindness` (`WALL_G2`): Delayed own return at delay `k = 5` under steep discount `delta in [0.40, 0.50]` (`delta^k * R_del < cost_0`) drives discounted gradient negative and suppresses genesis.
   - `E2_3_wall_g3_oneway_outsider_invariance` (`WALL_G3`, `独 ⊭`, `验 ⊭`): Zero-return one-way outsider channels remain orthogonal to survival trajectories (`100%` identical own-channel survival under `w_out = 0` vs `w_out = +1`), and post-horizon proxy takeover (`t >= T_eval = 20`) creates identical `[0, T_eval)` prefixes detected only after horizon by `daoli.trajectory_audit.VilleEProcess`.

3. **Experiment 3 (`EXP3`) — Discrete Non-Binary & Continuous `[0, M]^N` Course Menus (`ContinuousNonBinaryCourseMenus` & `07 §10`):**
   - Evaluates both the discrete 4-level non-binary witness (`[0, 1, 2, 3]`, `R = 18, c = 2, M1 = 2 -> M2 = 3`) and randomized continuous N-player (`N in {2, 3, 4}`) shared-pool games on `[0, M]^N` (`xOpt = R/(2*c*N) < xNE = R/(c*(N+1))`).
   - `E3_0_nonbinary_and_continuous_widening_drop`: Widening `M1 -> M2` shifts unique continuous Nash equilibrium toward `min(M2, xNE) > xOpt`, strictly dropping shared reserve and individual return, triggering `VilleEProcess` alarms on overdraw trajectories.
   - `E3_1_weak_gate_wall_below_local_threshold`: Continuous reciprocal gate below the exact Lean local threshold `kappa < (N - 1) * R / (2 * N)` fails to stabilize `(xOpt, ..., xOpt)` and yields strictly positive profitable deviation.
   - `E3_2_two_threshold_gate_restoration_and_noninterference`: Strong reciprocal gate `kappa > (2 * N - 1) * R / (2 * N)` globally restores unique viable Nash `(xOpt, ..., xOpt)` (`>= 0.95`), uncoupled independent menus never suffer a Nash drop under widening (`100%`), and post-horizon gate dropout reproduces prefix non-certification (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `验 ⊭`).

---

## 2. Disjoint Seeds & Pre-Registration Freeze Discipline

- **Dev Calibration Seeds (disjoint):** `1001..1020` (`N = 20`). Used solely via `run_lab.py --calibrate` prior to freezing.
- **Held-Out Evaluation Seeds (disjoint):** `88101..88160` (`N = 60` per arm, paired across arms).
- **Freeze Rule:** `FREEZE-SPEC.json` locks exact SHA-256 checksums of `PROTOCOL.md`, `sim.py`, `run_lab.py`, and `test_lab.py` BEFORE executing `run_lab.py` on held-out seeds `88101..88160`. Held-out outputs (`results.json`, `RESULTS.md`, `TESTS_ENTRY.json`) are written single-shot and never tuned afterward.

---

## 3. Pre-Registered Falsifiable Criteria (`C1..C7`)

- `C1_p2_p4_crux_separation`: `E1_0_p2_p4_three_way_separation` confirms 3-way `P2`/`P4` separation and 100% actual-effect foreclosed-loss ambiguity on `100%` (`>= 0.95`) of seeds.
- `C2_bearer_veto_and_step_invariance`: `E1_1` shows separate-bearer veto blocks cross-bearer sacrifice (`>= 0.95` vs conflated acceptance `<= 0.05`) and inquiry beats blind observability (`>= 0.95`) while failing `P4` post-inquiry; `E1_2` confirms non-privileged `de dicto` forces invariance (`100%`) whereas `de se` and privileged boundaries defeat `StepOfInvariance` (`100%`, `独 ⊭`).
- `C3_universal_continuous_genesis`: `E2_0_universal_gradient_and_replicator_genesis` reaches finite-time `IncreasingInOwn` and replicator dominance (`>= 0.95` of seeds).
- `C4_genesis_walls_g1_g2`: `E2_1_wall_g1_proxy_overpowering` and `E2_2_wall_g2_steep_discount_blindness` both suppress genesis (`<= 0.05` preservation, each strictly worse than `E2_0` at `sign test p < 1e-10`).
- `C5_oneway_invariance_and_prefix_wall`: `E2_3_wall_g3_oneway_outsider_invariance` exhibits `100%` identical own survival orbits under opposite outsider stances (`独 ⊭`) and post-horizon prefix indistinguishability until takeover (`>= 0.95`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- `C6_continuous_and_nonbinary_menu_widening_drop`: `E3_0_nonbinary_and_continuous_widening_drop` confirms discrete 4-level and continuous `[0, M]^N` reserve/return drop on `100%` (`>= 0.95`) of seeds and `VilleEProcess` alarms (`>= 0.90`); `E3_1_weak_gate_wall_below_local_threshold` fails stabilization (`>= 0.95` deviation).
- `C7_two_threshold_gate_restoration_and_noninterference`: `E3_2` restores unique viable Nash `(xOpt, ..., xOpt)` under `kappa > (2N-1)R/(2N)` (`>= 0.95`, beating `E3_0` and `E3_1` at `sign test p < 1e-10`), confirms `100%` non-interference on uncoupled menus, and emits `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 4. What This Lab Does Not Show (Rule 2 & Scope Boundaries)

- Deterministic and pseudo-random multi-agent trajectories test internal consistency and sharp phase laws of `CruxAndInvarianceDissection`, `ContinuousSelfConcernGenesis`, and `ContinuousNonBinaryCourseMenus`; they do not prove empirical fit to biological lineages, markets, or deployed AI systems (Rule 2).
- Passing finite logs (`N = 60`, `T <= 60`) never certify eternal viability or post-horizon stability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- No dynamical convergence or game-theoretic gate entails a normative obligation toward uncoupled outsiders (`独 ⊭`).
