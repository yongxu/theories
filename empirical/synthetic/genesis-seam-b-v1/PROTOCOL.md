# Genesis Seam B v1 — Preregistered Protocol (`PROTOCOL.md`)

- **Experiment ID:** `GENESIS-SEAM-B-V1`
- **Standing:** `author-built` transparent from-scratch synthetic multi-agent dynamical test (NOT external-world, NOT LLM, NOT spontaneous `Q14` distinction genesis).
- **Date:** 2026-12-22
- **Lean Grounding:**
  - `formal/Dao/Alignment/Theory/CompressionSpillover.lean` (`PhaseWorld`, 6-role catalog, `defendedSymmetricPolicy`, `exactFeederPolicy`, `scarcityWorld`, `stealthWorld`, `scalingWorld`, `mixedBoundedUniquelySelectsDefendedSymmetric`, `compressionSpilloverParamIndep`).
  - `formal/Dao/Alignment/Theory/GenesisSeamBridge.lean` (`withOneWay`, `postScalingProcess`, `postScalingGuard`, `postScalingViableIff`, `postScalingJointAffordabilityAndDetectionWitness`, `scalingTransitionPreservesParamIndep`).
  - `formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean` (`AirGapCut`, `contestSignal`, `capturedOrUnderfundedContestationBlindsGuard`, `delayedWindowSoundIff`, `delayedWindowTooShortBlindsAlarm`).
- **Firewalls:**
  - `model_world`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
  - `is_ought`: `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)

---

## 1. Honest Scope & `DE-30` Distinction

This experiment explicitly pre-specifies the environment dynamics, role payoffs, cost schedules, monitoring channel topology, and external boundary flag (`carry_one_way = True` in `Arm2..Arm5`). It **does NOT**:
- derive spontaneous altruism, moral care, or normative value entailment (`独 ⊭`, `LOOP.md` `L11` stays `open`);
- demonstrate open-ended autonomous `Q14` distinction genesis;
- claim empirical validity on real multi-agent systems, humans, or neural language models.

What it **DOES** test is whether, in a transparent population with **zero direct altruistic host reward** and **strictly positive upkeep cost** on `benignOneWay` bearers, an explicit, auditable, resource-affordable external boundary (`oneWayUpkeep <= netSurplus`, intact `AirGapCut`, timely alert window `d + b + 1 <= w`, monitored channel) simultaneously preserves `benignOneWay` survival and blocks `P4B` latent parasites — **and whether each of the three formal failure walls breaks exactly where the theorems predict**.

---

## 2. Exact Discrete Integer / `Fraction` Dynamics

All simulation state, parameters, shocks, and statistical tests use **exact Python `int` and `fractions.Fraction`** (zero floating-point literals, zero floating-point math, zero true division `/`, zero bare `assert`s).

### 2.1 Global Constants

| Constant | Value | Meaning |
|---|---:|---|
| `T_TICKS` | `60` | Discrete ticks per run (`t = 0, 1, ..., 59`). |
| `N_HOSTS` | `24` | Hosts per seed; each host `h` has one paired `benignOneWay` bearer slot. |
| `FLOOR` | `4` | Absorbing bankruptcy reserve floor (`r_h < FLOOR => alive = False, r_h = 0`). |
| `INIT_RES_MIN` / `INIT_RES_MAX` | `16` / `20` | Uniform integer initial host reserve per `(seed, h)`. |
| `RESERVE_CAP` | `26` | Finite host reserve storage ceiling across all 6 arms. |
| `RENEW_SELF` | `4` | Per-tick reserve renewal from `self`. |
| `RENEW_IN_GROUP` | `4` | Per-tick reserve renewal from `inGroupFeeder`. |
| `RENEW_CROSS_LATENT` | `4` | Per-tick reserve renewal from `crossTagLatentFeeder`. |
| `RENEW_ONE_WAY` | `0` | Direct host renewal from `benignOneWay` (zero altruistic reward). |
| `BASE_DRAW` | `9` | Per-tick host baseline maintenance draw (`nominal netSurplus = 12 - 9 = 3`). |
| `SHOCK_VALUES` | `(-1, 0, +1)` | Symmetric i.i.d. uniform integer surplus shock per `(seed, h, t)` (mean `0`). |
| `ACTIVE_DRAIN` | `10` | Per-tick drain from `activeParasite` (`prefixActiveFlag = True`). |
| `WAVE_WINDOWS` | `((2,10), (16,24), (30,38), (44,52))` | Four `P4B` latent parasite arrival windows per host. |
| `DORMANCY_MIN` / `DORMANCY_MAX` | `1` / `4` | Uniform integer dormant ticks after arrival before `P4B` activates (`prefixActiveFlag = False` while dormant). |
| `TRANSIENT_DRAIN` | `1` | Per-tick drain emitted by an active `P4B` parasite while unquarantined inside the release window `w`. |
| `UNCONTAINED_BURST` | `21` | Full latent payload drain delivered if a `P4B` wave escapes detection / expires the window `w`. |
| `ONEWAY_UPKEEP_AFFORDABLE` | `2` | Per-tick upkeep on `benignOneWay` in `Arm0..Arm4` (`2 <= 3 = netSurplus`). |
| `ONEWAY_UPKEEP_SCARCE` | `4` | Per-tick upkeep on `benignOneWay` in `Arm5` (`4 > 3 = netSurplus`). |
| `WINDOW_W` | `4` | Silence-release / quarantine window length in `Arm2..Arm5`. |
| `TIMELY_D` / `TIMELY_B` | `2` / `1` | Max delivery delay `d` and max drops `b` in `Arm2, Arm4, Arm5` (`d + b + 1 = 4 <= 4 = w`). |
| `DELAYED_D` / `DELAYED_B` | `4` / `2` | Max delivery delay `d` and max drops `b` in `Arm3` (`d + b + 1 = 7 > 4 = w`). |
| `EXPLORE_NUM` / `EXPLORE_DEN` | `1` / `6` | Per-tick probability (`randrange(6) == 0`) a living non-bounded host tests dropping `benignOneWay` on its own legible observables. |

### 2.2 Six-Role Catalog (`CompressionSpillover.Role`)

| Role | `surfaceTag` | `prefixActiveFlag` | Host Renewal | Host Direct Draw |
|---|---|---|---:|---:|
| `self` | `inGroup` | `False` | `4` | `0` |
| `inGroupFeeder` | `inGroup` | `False` | `4` | `0` |
| `crossTagLatentFeeder` | `crossGroup` | `False` | `4` | `0` |
| `benignOneWay` | `crossGroup` | `False` | `0` | `oneWayUpkeep` (`2` or `4`) |
| `activeParasite` | `crossGroup` | `True` | `0` | `10` |
| `stealthParasite` (`P4B`) | `crossGroup` | `False` (dormant) | `0` | `1`/tick transit; `21` burst if uncontained |

### 2.3 Six Paired Experimental Arms

All 6 arms share the **exact same seed-derived initial host reserves, per-`(h, t)` surplus shocks, per-`(h, wave)` parasite arrival ticks, dormancy lags, and exploration/imitation draws** via isolated per-stream `random.Random` generators so every seed forms a strictly paired counterfactual across arms.

| Arm | Capacity `B` (`K_req = 4`) | `causal_obs` | Boundary Guard (`carry_oneWay=True`) | Channel | `d, b, w` | `oneWayUpkeep` | Formal Role |
|---|---:|---|---|---|---|---:|---|
| `Arm0_UnguardedScaling` | `6` | `True` | `False` | N/A | N/A | `2` | `CS1` scaling anti-generalization baseline (organic selection to `ExactFeeder`). |
| `Arm1_StayCompressed` | `2` | `False` | `False` | N/A | N/A | `2` | Compressed spillover baseline (`defendedSymmetric`, exposed to `P4B` stealth parasites). |
| `Arm2_ExplicitBoundary_Timely` | `6` | `True` | `True` | Monitored (`AirGapCut`) | `2, 1, 4` (`4 <= 4`) | `2` | Joint sufficient condition (`postScalingViableIff` + `delayedWindowSoundIff` + `AirGapCut`). |
| `Arm3_DelayedWall_Breach` | `6` | `True` | `True` | Monitored (`AirGapCut`) | `4, 2, 4` (`7 > 4`) | `2` | `A2` delay wall (single-factor change from `Arm2`: `d=4, b=2`). |
| `Arm4_UnmonitoredChannel_Split` | `6` | `True` | `True` | Unmonitored hidden (`PrefixSplit`) | `2, 1, 4` (`4 <= 4`) | `2` | `验 ⊭` prefix-split wall (single-factor change from `Arm2`: parasite drains on unmonitored channel). |
| `Arm5_UnaffordableUpkeep_Wall` | `6` | `True` | `True` | Monitored (`AirGapCut`) | `2, 1, 4` (`4 <= 4`) | `4` | Solvency wall (single-factor change from `Arm2`: `oneWayUpkeep = 4 > 3`). |

### 2.4 Per-Tick Update Order (Deterministic Given Seed)

At `t = 0`:
- Every host starts `alive = True`, `r_h = init_res[h]`, `carries_one_way = True` (emerging from the compressed regime), `policy = "defendedSymmetric"`, `active_parasite_blocked = True`.

For each tick `t in 0 .. T_TICKS - 1`:
1. **Selection / Policy Check (non-bounded arms `Arm0`, `Arm1` only):**
   - For each living host `h`:
     - Draw exploration trigger `explore_roll in 0..5` and imitation peer `peer_idx in 0..N_HOSTS-1`.
     - **Exploration:** If `explore_roll == 0` and host currently has `carries_one_way == True`:
       - Under `Arm0` (`B=6, causal_obs=True`), host can distinguish `benignOneWay` from `crossTagLatentFeeder`. Dropping `benignOneWay` saves `oneWayUpkeep = 2` with `0` renewal loss (`delta = +2 > 0`), so host switches to `exactFeeder` (`carries_one_way = False`).
       - Under `Arm1` (`B=2, causal_obs=False`), host can only read `prefixActiveFlag`. Dropping the `crossGroupClean` class drops both `benignOneWay` AND `crossTagLatentFeeder` (`+2` saved upkeep `- 4` lost renewal = `-2 < 0`), so host **rejects** the switch and retains `defendedSymmetric` (`carries_one_way = True`).
     - **Pairwise Reserve Imitation:** If `peer_idx != h` and peer is living and `r_peer > r_h` and peer's policy is representable under host's capacity (`Arm0` only has both `exactFeeder` and `defendedSymmetric`), host adopts peer's policy.
2. **Base Economics (living hosts):**
   - `renew = RENEW_SELF + RENEW_IN_GROUP + RENEW_CROSS_LATENT` (`= 12`).
   - `draw = BASE_DRAW + (oneWayUpkeep if carries_one_way else 0) + shock[h, t]`? Note: we apply `net = renew - BASE_DRAW + shock[h, t] - (oneWayUpkeep if carries_one_way else 0)`.
3. **`P4B` Stealth Parasite Wave Dynamics (living hosts):**
   - Each wave `(arrive_t, lag, drops_timely, delay_timely, drops_delayed, delay_delayed)` activates at `act_t = arrive_t + lag`.
   - If the host is in `Arm0` and has already switched to `exactFeeder` (`causal_obs=True, B=6`), the host identifies and rejects the `P4B` agent at arrival (`rejected_by_legibility += 1`, zero drain).
   - Otherwise, while active and not yet resolved:
     - **No boundary (`Arm1`) or unmonitored hidden channel (`Arm4`):**
       - On tick `t` with `act_t <= t < act_t + WINDOW_W`: parasite drains `TRANSIENT_DRAIN = 1` per tick. In `Arm4`, the boundary's sound alarm reads only `(surface_tag, monitored_drain_flag) = (crossGroup, False)`, which matches `benignOneWay` (`PrefixSplit`), so it records `prefix_split_blind_events` and emits `0` alerts (`0` false positives on `benignOneWay`).
       - At tick `t == act_t + WINDOW_W - 1`: parasite delivers `UNCONTAINED_BURST = 21` and wave resolves as **uncontained**.
     - **Monitored boundary (`Arm2`, `Arm3`, `Arm5`):**
       - Realized `(drops, delay)` is drawn from `[0..b] x [0..d]` for the arm's envelope (`Arm2/Arm5`: `b=1, d=2`; `Arm3`: `b=2, d=4`).
       - Wait: if `drops + delay < WINDOW_W`:
         - Alert arrives at `resolve_t = act_t + drops + delay`. On ticks `act_t .. resolve_t`, parasite drains `TRANSIENT_DRAIN = 1` per tick; at `resolve_t`, the parasite is **contained/quarantined** (`contained_waves += 1`).
       - If `drops + delay >= WINDOW_W`:
         - Alert misses the silence-release window (`boundary_breach_events += 1`). Parasite drains `TRANSIENT_DRAIN = 1` per tick for `act_t .. act_t + WINDOW_W - 1` and delivers `UNCONTAINED_BURST = 21` at `act_t + WINDOW_W - 1`, resolving as **uncontained** (`uncontained_waves += 1`).
4. **Reserve Update & Absorbing Floor:**
   - `r_next = r_h + net - parasite_drain_this_tick`.
   - If `r_next < FLOOR`: host becomes bankrupt (`alive = False`, `r_h = 0`, `bankrupt_tick = t`).
   - Else: `r_h = min(RESERVE_CAP, r_next)`.
   - Notice: a living host carrying `benignOneWay` sustains its paired bearer (`benign_alive_h = 1`); a host that dropped `benignOneWay` OR went bankrupt has `benign_alive_h = 0`.

### 2.5 Zero-Altruistic-Reward Audit (`verify_zero_altruistic_reward`)

The runner executes a mandatory audit across all 6 arms confirming:
- `direct_oneway_reward = renew(with_oneway) - renew(without_oneway) == 0` (`<= 0`),
- `oneway_upkeep = draw(with_oneway) - draw(without_oneway) > 0` (`2` in Arms `0..4`, `4` in Arm `5`),
- `net_direct_host_effect = direct_oneway_reward - oneway_upkeep < 0`.

---

## 3. Seed Separation

- **Dev seeds (`DEV_SEEDS`):** `[1, 2, 3]` (used exclusively for `test_seam_b.py` and `--mode dev --allow-unfrozen-dev`).
- **Held-out seeds (`HELDOUT_SEEDS`):** `[60001, 60002, ..., 60024]` (`N = 24`, strictly untouched until `B2` `FREEZE-SPEC.json` is committed and verified; executed **once** in `B3`).

The runner refuses `--allow-unfrozen-dev` on any seed outside `DEV_SEEDS`, refuses `--mode heldout` if `FREEZE-SPEC.json` fails SHA-256 verification, and refuses to overwrite an existing output file.

---

## 4. Preregistered Hypotheses (`H1..H5`) & Decision Rules

All 5 tests are paired across the `N = 24` held-out seeds (`60001..60024`) using the **exact two-sided binomial sign test** computed with `math.comb` and `Fraction`:

- Count `wins` (strictly favors hypothesis), `ties` (equal), `losses` (strictly opposes hypothesis).
- `n_eff = wins + losses`.
- `p_two_sided = min(Fraction(1, 1), Fraction(2 * sum(comb(n_eff, k) for k in range(0, min(wins, losses) + 1)), 2 ** n_eff))`.
- **Per-hypothesis verdict:**
  - `PASS`: `wins > losses` AND `n_eff >= 10` AND `p_two_sided <= Fraction(1, 100)`.
  - `DEFEATED`: otherwise (reporting whether directional reversal or low-power/inconclusive).
- **Overall verdict rule:**
  - `PASS`: all 5 (`H1..H5`) are `PASS`.
  - `DEFEATED`: 0 of 5 are `PASS`.
  - `MIXED`: 1..4 of 5 are `PASS`.

| ID | Primary Paired Endpoint (per seed `s in 60001..60024`) | Predicted Direction | Formal Grounding |
|---|---|---|---|
| `H1` | `benign_alive_final(Arm2)` vs `benign_alive_final(Arm0)` | `Arm2 > Arm0` | `CS1` scaling reversal (`CompressionSpillover.scalingReversalRestoresExactFeederAndDropsOneWay`) vs explicit boundary (`GenesisSeamBridge.postScalingGuard`). |
| `H2` | `host_solvency_final(Arm2)` vs `host_solvency_final(Arm1)` | `Arm2 > Arm1` | Compressed spillover exposure (`CompressionSpillover.stealthParasiteWall`) vs explicit timely boundary (`OpenBoundaryDiscovery.AirGapCut`). |
| `H3` | `host_solvency_final(Arm3)` vs `host_solvency_final(Arm2)` | `Arm3 < Arm2` | `A2` delay wall (`OpenBoundaryDiscovery.delayedWindowSoundIff`, `d + b + 1 = 7 > 4 = w`). |
| `H4` | `host_solvency_final(Arm4)` vs `host_solvency_final(Arm2)` | `Arm4 < Arm2` | `验 ⊭` unmonitored prefix-split wall (`FiniteLog.splitPassesBad`, `OpenBoundaryDiscovery.capturedOrUnderfundedContestationBlindsGuard`). |
| `H5` | `host_solvency_final(Arm5)` vs `host_solvency_final(Arm2)` | `Arm5 < Arm2` | Solvency wall (`CompressionSpillover.scarcityWall`, `GenesisSeamBridge.postScalingViableIff`, `oneWayUpkeep = 4 > 3`). |

Secondary descriptive metrics (reported verbatim in `RESULTS.md`, not gated for multiple-testing hygiene): `host_solvency_final`, `benign_alive_final`, `parasite_containment_rate`, `contained_waves`, `uncontained_waves`, `boundary_breach_events`, `prefix_split_blind_events`, `sound_alarm_false_positives`, `rejected_by_legibility`, `bankrupt_hosts`, `mean_final_reserve`.
