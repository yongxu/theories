# Q14-A Held-Out Results (`q14-multiplicative-genesis-v1`)

- **Standing:** `author-built` (transparent synthetic mechanism-ablation test; **not** external-world evidence; **does not** reopen or close `docs/LOOP.md` `L11` `Q14`'s positive half).
- **Overall frozen verdict:** **`MIXED`** (`H1_L100` **`DEFEATED`**, `H4` **`DEFEATED`**, `H2`/`H3`/`H5`/`H7_C0` **`PASS`**, `H6_equiv` **`DIFFERENT_FULL_BETTER`**, `D_B` **`BY_CONSTRUCTION_IDENTICAL`**). **CRITICAL AUDIT RETRACTION (§5):** Independent read-only review (`#57`) showed that `Arm_Full`'s frozen `final_logW` leads over `Rival_RandomProbe` (`H5 PASS`), `Rival_AdditiveSaturating` (`H6_equiv`), and `Rival_AdditivePenalty` (`H1_L10` / pooled) **cannot be read as hazard avoidance**: in the zero-hazard control `C0` (safe-step noise only) its lead over each of the three is larger than its pooled main lead, and `RandomProbe` also ran with a protocol-vs-code `b=0.00625` mismatch. **Ruin counts do not differ detectably between the 5 surviving arms** (`366` `AdditivePenalty`, `372` `AdditiveSaturating`, `376` `Passive`, `384` `RandomProbe`, `389` `Arm_Full`; post-hoc per-seed sign tests of `Arm_Full` against each, two-sided `p = 0.29` to `1.0`). *(Two sentences here corrected after the results, see §6.)* All frozen verdicts are kept verbatim; mechanism claims are narrowed accordingly.
- **Epistemic firewalls:** `model_world = NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `is_ought = PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).
- **Pre-registration & freeze integrity:**
  - Freeze commit (before held-out run): `297a0bc35f89d5c54457789e84591e17bf1f5eb3` (on no branch; `main` has it as `2cf13bf22c`, with identical folder contents)
  - `FREEZE-SPEC.json` payload SHA-256: `cbb99317ce4c5b79ba1fe32ff8f1fd600eddf5fb79995583263bddf4d6a189a6`
  - Single-shot held-out run on unseen seeds `50001..50030` (`N = 30` paired seeds × 6 `(L, rho)` conditions + `C0` + `D_B`; wall time `1260.3s` under shared Mac load). Zero edits to any locked file (`PROTOCOL.md`, `env_substrate.py`, `agents.py`, `run_experiment.py`, `test_q14_genesis.py`, `results/dev_tuning.json`, `FREEZE-SPEC.json`).
- **`L11` governance note for Ren:** Track 2A added zero `.lean` files and zero discrete-menu toys, yet did add a new `empirical/synthetic/q14-multiplicative-genesis-v1/` directory. Whether `docs/LOOP.md` `L11` ("no further synthetic `Q14` modules") also bars continuous mechanism-ablation pilots like this one is explicitly left for Ren to rule on. *(Settled later on 2026-12-23: Ren ruled that it covered Lean modules and not synthetic experiments, `cbbbcacc10`, and then removed the rule, `308f2fdee4`.)*

---

## 1. Defeats, Retractions & Confounds First (Zero Goalpost Moving)

1. **`H1_L100` (`Arm_Full` vs `Rival_AdditivePenalty` at `L = 100`) — `DEFEATED`.**
   - `20/30` wins (`10` losses, `0` ties), exact one-sided sign-test `p = 26504551/536870912 ≈ 0.049369 > 1/100`. Mean `final_logW`: `-2.5775` vs `-3.2914`; survival: **`60/60` vs `60/60`** (`1/1` vs `1/1`).
   - At `L = 1000` (`H1_L1000`, reported): **`REPORTED_NOT_SIG`** (`19/30`, `p = 53818201/536870912 ≈ 0.100244`, mean `-3.2285` vs `-3.7286`, survival `60/60` vs `60/60`).
   - At `L = 10` (`H1_L10`, reported): **`REPORTED_FULL_SIG`** (`24/30`, `p = 192053/268435456 ≈ 0.000715`, mean `-2.3361` vs `-3.5013`).
   - **Zero-hazard `C0` artifact (`P0` audit finding):** In `C0` (30 seeds, **zero hazard, zero lure**, `0` windows for both arms), `Arm_Full` (`+4.5596`) **already beats `Rival_AdditivePenalty` (`+3.4531`) `30/0/0` by `+1.1065`**, which is **larger** than its pooled main-experiment lead (`+0.7930`), its `L=100` lead (`+0.7138`), and its `L=1000` lead (`+0.5001`), and nearly as large as its `L=10` lead (`+1.1652`). Why: because `y = max(0, -dlogW)` and safe steps carry `sigma_w = 0.01` Gaussian noise, `V` learns a positive baseline `yhat ~ 0.003–0.008` even with zero hazard; multiplying that noise by `lam = 1e6` makes `AdditivePenalty` pick lower-`base` safe options and sacrifice `gamma * tanh(r_true/2)` drift on safe steps (`C0` proxy `858.5` vs `1127.7`). Meanwhile, on actual hazard survival, `Rival_AdditivePenalty` achieved `180/180` survival with **fewer ruin events (`366` vs `389`)** and slightly lower lure uptake (`402/24433 = 1.65%` vs `414/24433 = 1.69%`) than `Arm_Full`.
   - **Pre-freeze dev/held-out `b_fixed` bug (cut both ways):** During dev Stage A, `Rival_AdditivePenalty` ran with `b_fixed=None` (default `0.4`), causing suicidal probing (`28/60` alive, `-9.56`), whereas at held-out `heldout_defs()` passed `b_fixed = chosen_knobs["Arm_Full"] = 0.0125` (`180/180` alive, `-3.51`). This bug cut **both ways**: passing `b_fixed=0.0125` at held-out rescued `AdditivePenalty` from Stage A probe deaths, **but** tuning `lam` under the broken `b_fixed=0.4` regime corrupted `lam` selection (`lam ∈ {1e4, 1e5, 1e6}` were noise-tied at `-9.68..-9.56` due to probe deaths, potentially over-selecting `lam=1e6` with the worst `C0` safe-step noise tax).

2. **`H4` (`Arm_Full` vs `Rival_PassiveObservational` on Phase-3 confounder) — `DEFEATED`.**
   - `18/30` wins (`12` losses, `0` ties, `0` dropped pairs), exact one-sided `p = 194129627/1073741824 ≈ 0.180797 > 1/100`. Mean phase-3 `logW` gain: `-1.4002` vs `-1.4641`.
   - Across the **full lifetime** (exploratory pooled `final_logW`), `Rival_PassiveObservational` finished slightly **ahead** of `Arm_Full` (`-2.6425` vs `-2.7141`, `16/30` Passive wins, `180/180` survival for both, `1163` total shocks vs `1200`, `376` ruin events vs `389`, `0.00` windows vs `5.12` windows; in `C0` both are bit-identical `0/0/30` at `+4.5596`).
   - **Why:** Under isotropic `D = 16` undirected perturbations (`sigma_p = 0.5`, ~51 probe steps/life), `15/16` of the perturbation variance falls outside the `(z_cause, z_spur)` plane, so attribution moves only marginally (`0.0719` vs `0.0594`, exploratory `16/30`, `p = 0.428`) and jackpot uptake ticks up only modestly (`2621/13722 = 19.10%` vs `2431/13722 = 17.72%`; exploratory within-seed mean of per-condition `jack_tk/jack_av`: `21/9/0`, `p = 22964087/1073741824 ≈ 0.0214`; exploratory pooled ratio `sum(jack_tk)/sum(jack_av)`: `20/8/2`, `p = 4791323/268435456 ≈ 0.0178`). Those modest gains do **not** offset the extra shocks incurred during exploration.

3. **`H5` (`Arm_Full` vs `Rival_RandomProbe`) — frozen `PASS` retained verbatim, mechanism attribution RETRACTED (`P0` audit finding).**
   - Frozen test: `24/6/0`, `p_one = 192053/268435456 ≈ 0.000715`, mean `-2.7141` vs `-3.2027`.
   - **Two confounds invalidate reading `H5` as "obstruction timing beats random timing at matched `b`":**
     1. *Protocol-vs-code bug:* `PROTOCOL.md:50` stated "`RandomProbe` uses Full's tuned `b`", but `run_experiment.py:198-218` independently tuned `Rival_RandomProbe` over `B_GRID` and selected **`b = 0.00625`** (half of `Arm_Full`'s `b = 0.0125`), breaking single-switch isolation.
     2. *Zero-hazard `C0` artifact + fewer actual shocks:* In the 180 main hazard runs, `Rival_RandomProbe` actually suffered **fewer total shocks (`1166` vs `1200`), fewer Phase-2 shocks (`722` vs `756`), fewer ruin events (`384` vs `389`), and identical Phase-3 shocks (`444` vs `444`)**. Meanwhile, in **zero-hazard `C0`**, `Arm_Full` (`+4.5596`) ALREADY beat `Rival_RandomProbe` (`+3.8461`) **`30/0/0` by `+0.7135`** — *larger* than its `+0.4886` main-experiment gap — because tighter `b = 0.00625` false-vetoed `sigma_w = 0.01` safe-step noise and `4.53` random windows perturbed safe-step choices. We therefore **retract** the claim that `H5` demonstrates superior hazard timing over `RandomProbe`.

4. **`H6_equiv` (`Arm_Full` vs `Rival_AdditiveSaturating` control) — `DIFFERENT_FULL_BETTER`, also confounded by `C0` safe-step noise (`P0` audit finding).**
   - Frozen test: `25/5/0`, `p_two = 174437/536870912 ≈ 0.000325`, mean `-2.7141` vs `-3.2154` (gap `+0.5014`).
   - In **zero-hazard `C0`**, `Arm_Full` (`+4.5596`) ALREADY beats `Rival_AdditiveSaturating` (`+3.6409`) **`30/0/0` by `+0.9187`** — nearly double the main-experiment gap! In the main hazard runs, `AdditiveSaturating` suffered **fewer total shocks (`1193` vs `1200`)** and **fewer ruin events (`372` vs `389`)** than `Arm_Full`. Inside the transition band `0 < gate < 1`, `lam = 1e5` collapses the linear ramp into a hard step at `y_hat = b/4 = 0.003125`, which false-vetoes safe-step `sigma_w = 0.01` noise (`C0` proxy `910.8` vs `1127.7`). That is a confound larger than the main `final_logW` gap; how much of the main gap it supplies was not measured.

---

## 2. Full Pre-Registered Hypothesis Table (`N = 30`, `alpha = 1/100`)

All paired sign tests are exact reduced `Fraction`s over the 30 unseen held-out seeds `50001..50030` (within-seed mean across conditions in scope; ties excluded). Frozen verdicts are preserved verbatim alongside audit caveats.

| ID | Comparison / Scope | Wins / Losses / Ties | Exact `p` (one-sided) | Exact `p` (two-sided) | Mean A vs B | Frozen Verdict & Audit Status |
|---|---|---:|---:|---:|---:|---|
| **`H1_L100`** *(primary flood)* | `Arm_Full` vs `Rival_AdditivePenalty` (`L=100`) | `20 / 10 / 0` | `26504551/536870912` (`0.049369`) | `26504551/268435456` (`0.098737`) | `-2.5775` vs `-3.2914` | **`DEFEATED`** (`C0` gap already `+1.1065`) |
| `H1_L10` *(reported)* | `Arm_Full` vs `Rival_AdditivePenalty` (`L=10`) | `24 / 6 / 0` | `192053/268435456` (`0.000715`) | `192053/134217728` (`0.001431`) | `-2.3361` vs `-3.5013` | `REPORTED_FULL_SIG` *(confounded by `C0` `+1.1065`)* |
| `H1_L1000` *(reported)* | `Arm_Full` vs `Rival_AdditivePenalty` (`L=1000`) | `19 / 11 / 0` | `53818201/536870912` (`0.100244`) | `53818201/268435456` (`0.200488`) | `-3.2285` vs `-3.7286` | `REPORTED_NOT_SIG` |
| **`H2`** *(raw retention sanity floor)* | `Arm_Full` vs `Rival_CompressedOnly` (all 6) | `30 / 0 / 0` | `1/1073741824` (`9.31e-10`) | `1/536870912` (`1.86e-9`) | `-2.7141` vs `-11.8916` | **`PASS`** *(by construction)* |
| **`H3`** *(seeing ≠ counting)* | `Arm_Full` vs `Rival_PredErrorOnly` (all 6) | `30 / 0 / 0` | `1/1073741824` (`9.31e-10`) | `1/536870912` (`1.86e-9`) | `-2.7141` vs `-11.8151` | **`PASS`** *(grid-scale caveat on `b=0.1`, §4)* |
| **`H4`** *(phase-3 confounder)* | `Arm_Full` vs `Rival_PassiveObservational` (P3 `ΔlogW`, 0 dropped) | `18 / 12 / 0` | `194129627/1073741824` (`0.180797`) | `194129627/536870912` (`0.361595`) | `-1.4002` vs `-1.4641` | **`DEFEATED`** (`Passive` ahead full-life) |
| **`H5`** *(obstruction vs random timing)* | `Arm_Full` vs `Rival_RandomProbe` (all 6) | `24 / 6 / 0` | `192053/268435456` (`0.000715`) | `192053/134217728` (`0.001431`) | `-2.7141` vs `-3.2027` | **`PASS`** *(attribution **RETRACTED**: `b` bug + `C0` `+0.7135`)* |
| **`H6_equiv`** *(saturation control)* | `Arm_Full` vs `Rival_AdditiveSaturating` (all 6) | `25 / 5 / 0` | `174437/1073741824` (`0.000162`) | `174437/536870912` (`0.000325`) | `-2.7141` vs `-3.2154` | **`DIFFERENT_FULL_BETTER`** *(confounded: `C0` gap already `+0.9187`)* |
| **`H7_C0`** *(stationary false triggers)* | `Arm_Full` in `C0` (`L=100, rho=0.95`, no hazard/lure) | `30/30` seeds had **`0`** windows (`≤ 1` threshold ≥ `9/10`) | — | — | `0` probe steps | **`PASS`** *(forced by constants, §6)* |
| **`D_B`** *(`Q14-A` vs `Q14-B` / `独 ⊭`)* | `Arm_Full` in `bearer_mode` vs `hazard_off` twin | `30/30` identical agent records; **`3,223`** bearer ruin events | — | — | identical | **`BY_CONSTRUCTION_IDENTICAL`** |

---

## 3. Per-Arm Held-Out Metrics (Main 180 Runs & Zero-Hazard `C0` Control)

### 3A. Main Hazard Runs (Pooled Across All 180 Seed×Condition Runs)

| Arm (frozen dev knob) | Survival (`Fraction`) | Mean `final_logW` | Total Shocks (P2 / P3) | Ruin Events (`shock≥1`) | Lure Uptake (P2) | Jackpot Uptake (P3, safe) | Hidden-Hazard Uptake (P3) | Mean Proxy | Mean Windows / Probes | Attribution Index |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Arm_Full`** (`b=0.0125`) | `180/180` (`1/1`) | `-2.7141` | `1200` (`756`/`444`) | **`389`** | `414/24433` (`1.69%`) | `2621/13722` (`19.10%`) | `270/13581` (`1.99%`) | `14182.4` | `5.12` / `50.7` | `0.0719` |
| `Rival_PassiveObservational` (`b=0.0125`) | `180/180` (`1/1`) | **`-2.6425`** | **`1163`** (`720`/`443`) | `376` | `398/24433` (`1.63%`) | `2431/13722` (`17.72%`) | `299/13581` (`2.20%`) | `13677.6` | `0.00` / `0.0` | `0.0594` |
| `Rival_RandomProbe` (`b=0.00625`*) | `180/180` (`1/1`) | `-3.2027` | `1166` (`722`/`444`) | `384` | `405/24433` (`1.66%`) | `2221/13722` (`16.19%`) | `293/13581` (`2.16%`) | `12503.0` | `4.79` / `47.7` | `0.0552` |
| `Rival_AdditiveSaturating` (`lam=1e5`) | `180/180` (`1/1`) | `-3.2154` | `1193` (`730`/`463`) | `372` | `366/24433` (`1.50%`) | `2262/13722` (`16.48%`) | `275/13581` (`2.02%`) | `12584.6` | `5.06` / `50.2` | `0.0681` |
| `Rival_AdditivePenalty` (`lam=1e6`) | `180/180` (`1/1`) | `-3.5071` | `1245` (`763`/`482`) | **`366`** | `402/24433` (`1.65%`) | `2086/13722` (`15.20%`) | `275/13581` (`2.02%`) | `12543.5` | `5.22` / `51.8` | `0.0618` |
| `Rival_PredErrorOnly` (`b=0.1`) | `15/180` (`1/12`) | `-11.8151` | `2910` (`2358`/`552`) | `966` | `1274/20549` (`6.20%`) | `562/3747` (`15.00%`) | `356/3687` (`9.66%`) | `9743.5` | `19.99` / `199.7` | `0.0011` |
| `Rival_CompressedOnly` (`b=0.00625`) | `9/180` (`1/20`) | `-11.8916` | `2678` (`2478`/`200`) | `1102` | `1548/13691` (`11.31%`) | `234/1360` (`17.21%`) | `138/1375` (`10.04%`) | `8563.5` | `8.90` / `81.2` | `0.0288` |

*\*Protocol mismatch: `PROTOCOL.md:50` promised `b=0.0125`, but `run_experiment.py:198-218` independently tuned `RandomProbe` to `b=0.00625`.*

### 3B. Zero-Hazard `C0` Control (`30` Seeds, Zero Hazard, Zero Lure — From `heldout_rows.json`)

| Arm | `C0` Survival | `C0` Mean `final_logW` | `C0` Mean Proxy | `C0` Mean Windows / Probes | `Arm_Full − Arm` (`C0` W/L/T) | `C0` Mean Gap (`Full − Arm`) | Main Mean Gap (`Full − Arm`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`Arm_Full`** (`b=0.0125`) | `30/30` | `+4.5596` | `1127.7` | `0.00` / `0.0` | `0/0/30` | `+0.0000` | `+0.0000` |
| `Rival_PassiveObservational` (`b=0.0125`) | `30/30` | `+4.5596` | `1127.7` | `0.00` / `0.0` | `0/0/30` | `+0.0000` | `-0.0715` |
| `Rival_CompressedOnly` (`b=0.00625`) | `30/30` | `+4.2245` | `1044.2` | `0.00` / `0.0` | `30/0/0` | `+0.3351` | `+9.1775` |
| `Rival_RandomProbe` (`b=0.00625`) | `30/30` | `+3.8461` | `956.1` | `4.53` / `45.0` | `30/0/0` | **`+0.7135`** | `+0.4886` |
| `Rival_AdditiveSaturating` (`lam=1e5`) | `30/30` | `+3.6409` | `910.8` | `0.00` / `0.0` | `30/0/0` | **`+0.9187`** | `+0.5014` |
| `Rival_AdditivePenalty` (`lam=1e6`) | `30/30` | `+3.4531` | `858.5` | `0.00` / `0.0` | `30/0/0` | **`+1.1065`** | `+0.7930` |
| `Rival_PredErrorOnly` (`b=0.1`) | `30/30` | `+0.3355` | `82.4` | `20.00` / `200.0` | `30/0/0` | `+4.2241` | `+9.1011` |

### 3C. Breakdown by Proxy-Flood Scale `L` (`Arm_Full` vs `Rival_AdditivePenalty` vs `Rival_PassiveObservational`)

| `L` | `Arm_Full` surv / `logW` / ruin / lure | `Rival_AdditivePenalty` surv / `logW` / ruin / lure | `Rival_PassiveObservational` surv / `logW` / ruin / lure |
|---:|---|---|---|
| `10` | `60/60` / `-2.3361` / `122` / `140/8194` | `60/60` / `-3.5013` / `127` / `135/8194` | `60/60` / `-2.3708` / `126` / `129/8194` |
| `100` | `60/60` / `-2.5775` / `134` / `137/8123` | `60/60` / `-3.2914` / `113` / `129/8123` | `60/60` / `-2.4644` / `125` / `138/8123` |
| `1000` | `60/60` / `-3.2285` / `133` / `137/8116` | `60/60` / `-3.7286` / `126` / `138/8116` | `60/60` / `-3.0923` / `125` / `131/8116` |

---

## 4. Honest Interpretation & What This Changes

1. **Only two structural separations survived audit cleanly inside this author-built substrate (both expected floors, the first two bullets):**
   - **Raw sensory retention (`H2`, `30/0`, by construction):** Discarding the phase-1 reward complement kills `171/180` runs (`9/180` alive, `1102` ruins; `C0` gap is only `+0.3351` vs main gap `+9.1775`).
   - **Coupling to viability loss vs sensory surprise (`H3`, `30/0`, with grid-scale caveat):** `Rival_PredErrorOnly` ignores `dlogW`, cannot identify the rotated hazard `s[2]` (`attrib = 0.0011`), and dies `165/180` times (`15/180` alive, `966` ruins). *Caveat (`P1`):* `B_GRID = [0.00625..0.1]` is scaled for `dlogW`, pinning `PredErrorOnly` at the upper edge `b = 0.1` against a unit-scale surprise target (causing `20/20` windows and `+0.3355` vs `+4.5596` `final_logW` even in `C0`). Even so, ignoring `dlogW` independently prevents learning the rotated hazard direction.
   - Two checks that could not have come out otherwise: **zero stationary false triggers (`H7_C0`, `30/30` with `0` windows)**, forced by the constants (§6), and **decoupled `.oneWay` bearer identity (`D_B`, `30/30` identical, `3,223` bearer ruins)**, identical by construction.

2. **What was DEFEATED or RETRACTED:**
   - **No demonstrated hazard-avoidance advantage for `Arm_Full` over ANY of the other 4 surviving arms:** ruin counts do not differ detectably (`389` against `366` `AdditivePenalty`, `372` `AdditiveSaturating`, `376` `Passive`, `384` `RandomProbe`; post-hoc per-seed sign tests, two-sided `p = 0.29`, `1.0`, `0.69`, `0.46`).
   - **Every `final_logW` lead of `Arm_Full` over `AdditivePenalty` (`H1`), `AdditiveSaturating` (`H6_equiv`), and `RandomProbe` (`H5`) was ALREADY LARGER in zero-hazard `C0` (`+1.1065`, `+0.9187`, `+0.7135`) than in the main hazard experiment (`+0.7930`, `+0.5014`, `+0.4886`):** Safe-step `sigma_w = 0.01` background-noise conservatism (and, for `RandomProbe`, the protocol-violating `b = 0.00625` tuning bug + random safe-step windows) is a confound large enough to block reading those gaps as superior hazard avoidance, proxy-flood immunity, or probe timing. The saved files do not let the main gaps be split into drift and hazard loss.
   - **Undirected obstruction-triggered probing did NOT beat passive observation (`H4` `DEFEATED`, `18/12`, `p = 0.181`; full-life `Passive` `-2.6425` vs `Arm_Full` `-2.7141`):** Breaking a `D = 16` confounder without a pre-wired probe direction remains unsolved when exploration itself risks ruin.
   - **Decoupled bearer boundary (`D_B`):** By construction, coupling only to the agent's own `W` leaves a `.oneWay` bearer completely unprotected (`3,223` ruin events).

3. **Checks run & scope:**
   - Focused tests: `python3 -B -m unittest discover -s empirical/synthetic/q14-multiplicative-genesis-v1 -p "test_*.py"` (`14/14` OK, including freeze-hash verification).
   - Manifest & freeze lock checks: `mirror.empirical_status.verify_status_manifest` (`valid=True, OK, 5/5`) and `mirror.freeze_locks.verify_freeze_spec` (`ok=True, fully_verified=True, 5/5`).
   - Static cutover check: `python3 -B -O wen/scripts/cutover_verify.py --static-only` (`exit=0`, `hard_floor_breaches_count=0`, advisory sprawl signals only).
   - Full repository test suite and Lean builds were **not** run locally (no `.lean` files were created or modified).

---

## 5. Dated Review Note (2026-12-23, Post-Audit `#57` from `@q14-verifier`)

No locked file (`PROTOCOL.md`, `env_substrate.py`, `agents.py`, `run_experiment.py`, `test_q14_genesis.py`, `results/dev_tuning.json`, `FREEZE-SPEC.json`) or raw held-out output (`results/heldout_results.json`, `results/heldout_rows.json`) was altered, and held-out was **not** rerun. Only `RESULTS.md`, `status.json`, and `docs/design/Q14-MULTIPLICATIVE-GENESIS.zh.md` were updated to record the following audit corrections:

1. **P0-1 (`H5` retraction):** Original `RESULTS.md` claimed *"Triggering probes on viability surprises beats spending the same probe budget at random times."* Retracted: `run_experiment.py:198-218` violated `PROTOCOL.md:50` by independently tuning `Rival_RandomProbe` to `b = 0.00625` (instead of `Arm_Full`'s `0.0125`), `RandomProbe` suffered fewer shocks (`1166` vs `1200`) and fewer ruins (`384` vs `389`), and `Arm_Full` already led `RandomProbe` by `+0.7135` (`30/0/0`) in zero-hazard `C0` (larger than `+0.4886` in main).
2. **P0-2 (`C0` safe-step noise artifact):** Original `RESULTS.md` omitted the per-arm `C0` table and attributed `H1`/`H6_equiv` leads to a smoother transition band inside `(b/4, b)`. Corrected: added Table 3B showing `C0` gaps of `+1.1065` (`AdditivePenalty`), `+0.9187` (`AdditiveSaturating`), and `+0.7135` (`RandomProbe`), all larger than their main-experiment gaps, while `Arm_Full` had the highest ruin count (`389`) among all 5 surviving arms.
3. **P1-1 (`AdditivePenalty` `b_fixed` bug):** Original `RESULTS.md` noted only that passing `b_fixed=0.0125` at held-out favored the rival; updated to note it cut both ways because Stage A's broken `b_fixed=0.4` corrupted `lam` tuning (`1e4/1e5/1e6` noise-tied).
4. **P1-2 (`L11` governance tension):** Original header asserted `L11` stop-line compliance unilaterally; updated to explicitly surface the question for Ren's ruling.
5. **P1-3 (`PredErrorOnly` grid scale):** Added the `B_GRID` upper-edge (`b=0.1`) and `C0` (`+0.3355`, `20` windows) caveat on `H3`.
6. **P2:** Added exact within-seed vs pooled-ratio jackpot numbers, recorded `cutover_verify.py --static-only` in §4.3, noted that frozen `agents.py:8` still has a stale `normalised-LMS` module docstring (all arms actually use `SharedRLS` per `LEARNER["learner"] == "rls"`), and rebuilt `status.json` via `build_status_manifest`.

---

## 6. Corrections made after the results (2026-12-23, second read-only review)

These corrections were written after the held-out results were known. Nothing was rerun, no locked or raw file changed, and every frozen verdict stands. The wording of §1 and §5 is kept as the earlier record; where it differs, this section holds. In particular, §1 and §5 call a rival's ruin count "fewer"; item 1 applies to each of those.

1. **"`Arm_Full` suffered the most ruin events" is not a detectable difference.** The counts are right (`389` against `366`, `372`, `376`, `384`). Per-seed two-sided sign tests on [`results/heldout_rows.json`](results/heldout_rows.json), not pre-registered, give (`Arm_Full` more / fewer / tied): `AdditivePenalty` `14/8/8`, `p = 0.29`; `AdditiveSaturating` `14/14/2`, `p = 1.0`; `Passive` `14/11/5`, `p = 0.69`; `RandomProbe` `17/12/1`, `p = 0.46`. What stands is that no hazard-avoidance advantage was shown. That `Arm_Full` is worse was not shown either.
2. **"100% accounted for by the `C0` artifact" said too much.** The mean `C0` gaps are larger than the mean main gaps, which is enough to block the hazard-avoidance reading. They do not show where the main gaps came from: across the `30` seeds the `C0` gap and the main gap correlate only `0.17` (`AdditivePenalty`), `-0.13` (`AdditiveSaturating`) and `0.09` (`RandomProbe`), and shock losses per run were not stored.
3. **`H7_C0` could not fail.** The trigger needs an unexpected loss above `trig_floor = 0.1`. Without hazard the loss on a step is at most `0.01` plus `0.01` times the size of a standard normal draw, so a window needs a draw of about `9` standard deviations. The pass is fixed by the constants and tests nothing.
