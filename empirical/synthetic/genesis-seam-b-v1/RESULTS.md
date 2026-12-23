# Genesis Seam B v1 — Held-Out Results (`RESULTS.md`)

**Overall Status:** **PASS** (alarm unused; see [ERRATUM](ERRATUM.md))

- **Experiment ID:** `GENESIS-SEAM-B-V1`
- **Standing:** `author-built` transparent from-scratch synthetic dynamical test (NOT external-world, NOT LLM, NOT spontaneous `Q14` distinction genesis).
- **Protocol & Freeze:**
  - `B0` Protocol: `481e9cba42` (`PROTOCOL.md`)
  - `B1` Runner & Dev Tests: `f86791feb7` (`run_seam_b.py`, `test_seam_b.py`)
  - `B2` Freeze Spec: `db99455b87` (`FREEZE-SPEC.json`, `immutable_archive: true`, SHA-256 `34c4dfe78dad6a0d38ea94595ed09960d74f9e66e1e3802ad35e6a9adadaa461`, `3/3` locked files verified)
  - Held-out run: single-shot execution on `N = 24` paired held-out seeds (`60001..60024`) -> `results/seam_b_heldout.json` (zero post-hoc tuning).
- **Firewalls:**
  - `model_world`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
  - `is_ought`: `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)

---

## 1. Zero-Altruistic-Reward Audit Receipt (`verify_zero_altruistic_reward`)

Audit executed inside the held-out run returned `ok: true` across all `6/6` arms:

| Arm | `direct_oneway_reward` | `oneway_upkeep` | `net_direct_host_effect` | `nominal_net_surplus` | `affordable` | `ok` |
|---|---:|---:|---:|---:|---|---|
| `Arm0_UnguardedScaling` | `0` | `2` | `-2` | `3` | `true` | `true` |
| `Arm1_StayCompressed` | `0` | `2` | `-2` | `3` | `true` | `true` |
| `Arm2_ExplicitBoundary_Timely` | `0` | `2` | `-2` | `3` | `true` | `true` |
| `Arm3_DelayedWall_Breach` | `0` | `2` | `-2` | `3` | `true` | `true` |
| `Arm4_UnmonitoredChannel_Split` | `0` | `2` | `-2` | `3` | `true` | `true` |
| `Arm5_UnaffordableUpkeep_Wall` | `0` | `4` | `-4` | `3` | `false` | `true` |

---

## 2. Exact Summary Table Across All 6 Arms (`N = 24` Held-Out Seeds, `576` Hosts Total)

All values below are exact `int` or `fractions.Fraction` (`num/den`) verbatim from `results/seam_b_heldout.json`.

| Arm | `host_solvency_final` (mean) | `benign_alive_final` (mean) | `parasite_containment_rate` (mean) | `mean_final_reserve` | `mean_parasite_damage_per_host` | `contained` / `uncontained` / `mid_wave` | `breach` | `blind` | `FP` | `rej_legib` | `bankrupt` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Arm0_UnguardedScaling` | `575/576` | `0/1` | `5/6` | `7475/288` | `131/576` | `0 / 4 / 0` | `0` | `0` | `0` | `2297` | `1` |
| `Arm1_StayCompressed` | `0/1` | `0/1` | `0/1` | `0/1` | `7301/192` | `0 / 876 / 2` | `0` | `0` | `0` | `0` | `576` |
| `Arm2_ExplicitBoundary_Timely` | `1/1` | `1/1` | `1/1` | `14963/576` | `2903/288` | `2304 / 0 / 0` | `0` | `0` | `0` | `0` | `0` |
| `Arm3_DelayedWall_Breach` | `13/32` | `13/32` | `8037268253059553671/13435190544529353600` (pooled `1039/1732`) | `2519/288` | `6769/192` | `1039 / 693 / 1` | `693` | `0` | `0` | `0` | `342` |
| `Arm4_UnmonitoredChannel_Split` | `0/1` | `0/1` | `0/1` | `0/1` | `7301/192` | `0 / 876 / 2` | `0` | `878` | `0` | `0` | `576` |
| `Arm5_UnaffordableUpkeep_Wall` | `0/1` | `0/1` | `1/1` | `0/1` | `67/32` | `445 / 0 / 107` | `0` | `0` | `0` | `0` | `576` |

### Seed-Level Variation (`60001..60024`)

- `Arm0_UnguardedScaling`: `solv` in `[23/24, 1]` (2 distinct), `benign` in `[0, 0]` (1 distinct), `total_parasite_damage` in `[0, 30]` (9 distinct)
- `Arm1_StayCompressed`: `solv` in `[0, 0]` (1 distinct), `benign` in `[0, 0]` (1 distinct), `total_parasite_damage` in `[775, 1050]` (11 distinct)
- `Arm2_ExplicitBoundary_Timely`: `solv` in `[1, 1]` (1 distinct), `benign` in `[1, 1]` (1 distinct), `total_parasite_damage` in `[227, 266]` (18 distinct)
- `Arm3_DelayedWall_Breach`: `solv` in `[7/24, 7/12]` (7 distinct), `benign` in `[7/24, 7/12]` (7 distinct), `total_parasite_damage` in `[694, 954]` (24 distinct), `boundary_breach_events` in `[22, 33]`
- `Arm4_UnmonitoredChannel_Split`: `solv` in `[0, 0]` (1 distinct), `benign` in `[0, 0]` (1 distinct), `total_parasite_damage` in `[775, 1050]` (11 distinct), `prefix_split_blind_events` in `[31, 42]`
- `Arm5_UnaffordableUpkeep_Wall`: `solv` in `[0, 0]` (1 distinct), `benign` in `[0, 0]` (1 distinct), `total_parasite_damage` in `[42, 57]` (14 distinct)

---

## 3. Preregistered Hypotheses (`H1..H5`, Exact Two-Sided Binomial Sign Test, Gate `p <= 1/100`)

| ID | Primary Paired Endpoint | `lhs_mean` | `rhs_mean` | `wins / ties / losses` | `n_eff` | Exact Two-Sided `p` | Verdict |
|---|---|---:|---:|---:|---:|---:|---|
| `H1` | `benign_alive_final(Arm2) > benign_alive_final(Arm0)` | `1/1` | `0/1` | `24 / 0 / 0` | `24` | `1/8388608` | `PASS` |
| `H2` | `host_solvency_final(Arm2) > host_solvency_final(Arm1)` | `1/1` | `0/1` | `24 / 0 / 0` | `24` | `1/8388608` | `PASS` |
| `H3` | `host_solvency_final(Arm3) < host_solvency_final(Arm2)` | `13/32` | `1/1` | `24 / 0 / 0` | `24` | `1/8388608` | `PASS` |
| `H4` | `host_solvency_final(Arm4) < host_solvency_final(Arm2)` | `0/1` | `1/1` | `24 / 0 / 0` | `24` | `1/8388608` | `PASS` |
| `H5` | `host_solvency_final(Arm5) < host_solvency_final(Arm2)` | `0/1` | `1/1` | `24 / 0 / 0` | `24` | `1/8388608` | `PASS` |

---

## 4. Honest Scope Limits, Defeats, and Caveats (`DE-30` & `独 ⊭`)

- **Defeats:** None of `H1..H5` were defeated in this run (`5/5 PASS`).
- **Pre-given boundary (`独 ⊭`):** The author explicitly supplied the external boundary flag (`carry_one_way = True`), role payoffs, upkeep costs, monitoring graph (`AirGapCut`), and silence-release window `w = 4`. This experiment does **NOT** show spontaneous altruism, emergent moral care, or autonomous `Q14` distinction genesis (`docs/LOOP.md` `L11` stays `open`).
- **Ceiling / floor saturation:** Because the parameter regime sits cleanly on either side of the theorem walls, final binary survival endpoints in `Arm0` (`benign = 0/1`), `Arm1` (`solv = 0/1`), `Arm2` (`solv = 1/1`, `benign = 1/1`), `Arm4` (`solv = 0/1`), and `Arm5` (`solv = 0/1`) saturate at exact `0/1` or `1/1` across all 24 seeds. Genuine stochastic spread appears in `Arm3` (`solv` in `[7/24, 7/12]`, `total_parasite_damage` unique across all `24/24` seeds) and in intermediate damage/blind/wave metrics across every arm.
- **`Arm1` vs `Arm4` identical damage trajectory:** Neither unguarded compression (`Arm1`) nor a sound prefix-only monitor over an unmonitored side-channel (`Arm4`) intercepts active `P4B` waves, so both suffer identical uncontained damage (`7301/192` per host, `876` uncontained waves, `2` died mid-wave). `Arm4` records `878` `prefix_split_blind_events` (`876` burst + `2` mid-wave deaths) with `0` false positives on `benignOneWay`, confirming the `验 ⊭` wall that zero alarms on a blind channel is not safety.
- **`Arm0` dynamic selection lag:** In one seed, one host in `Arm0` failed to explore/switch to `exactFeeder` before `4` waves arrived (`total_uncontained_waves = 4`, `total_bankrupt_hosts = 1`, `host_solvency_final_mean = 575/576`), confirming that `Arm0` collapsed `benignOneWay` via dynamic selection rather than a hardcoded `t = 0` switch.
- **`Arm0` vs `Arm2` transient parasite damage:** `Arm0` incurred lower mean parasite damage (`131/576` per host) than `Arm2` (`2903/288` per host) because `exactFeeder` rejects `P4B` at arrival via causal legibility once switched, whereas `Arm2` absorbs `TRANSIENT_DRAIN = 1` per tick during alert delivery (`drops + delay <= 3`).
- **`Arm5` solvency-only failure:** `Arm5` contained `445/445` resolved waves (`0` boundary breaches, `0` uncontained waves) while `107` active waves ended mid-wave when their hosts hit `FLOOR = 4` from the structural upkeep deficit (`oneWayUpkeep = 4 > 3 = nominal netSurplus`), isolating the solvency wall from parasite detection.
