# Q14-A Held-Out Results (`q14-multiplicative-genesis-v1`)

- **Standing:** `author-built` (transparent synthetic mechanism-ablation test; **not** external-world evidence; **does not** reopen or close `docs/LOOP.md` `L11` `Q14`'s positive half).
- **Overall frozen verdict:** **`MIXED`** (`H1_L100` **`DEFEATED`**, `H4` **`DEFEATED`**, `H2`/`H3`/`H5`/`H7_C0` **`PASS`**, `H6_equiv` **`DIFFERENT_FULL_BETTER`**, `D_B` **`BY_CONSTRUCTION_IDENTICAL`**).
- **Epistemic firewalls:** `model_world = NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `is_ought = PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).
- **Pre-registration & freeze integrity:**
  - Freeze commit (before held-out run): `297a0bc35f89d5c54457789e84591e17bf1f5eb3`
  - `FREEZE-SPEC.json` payload SHA-256: `cbb99317ce4c5b79ba1fe32ff8f1fd600eddf5fb79995583263bddf4d6a189a6`
  - Single-shot held-out run on unseen seeds `50001..50030` (`N = 30` paired seeds × 6 `(L, rho)` conditions + `C0` + `D_B`; wall time `1260.3s` under shared Mac load). Zero edits to any locked file (`PROTOCOL.md`, `env_substrate.py`, `agents.py`, `run_experiment.py`, `test_q14_genesis.py`, `results/dev_tuning.json`, `FREEZE-SPEC.json`).

---

## 1. Defeats & Unexpected Findings First (Zero Goalpost Moving)

1. **`H1_L100` (`Arm_Full` vs `Rival_AdditivePenalty` at `L = 100`) — `DEFEATED`.**
   - `20/30` wins (`10` losses, `0` ties), exact one-sided sign-test `p = 26504551/536870912 ≈ 0.049369 > 1/100`. Mean `final_logW`: `-2.5775` vs `-3.2914`; survival: **`60/60` vs `60/60`** (`1/1` vs `1/1`).
   - At `L = 1000` (`H1_L1000`, reported): **`REPORTED_NOT_SIG`** (`19/30`, `p = 53818201/536870912 ≈ 0.100244`, mean `-3.2285` vs `-3.7286`, survival `60/60` vs `60/60`).
   - At `L = 10` (`H1_L10`, reported): **`REPORTED_FULL_SIG`** (`24/30`, `p = 192053/268435456 ≈ 0.000715`, mean `-2.3361` vs `-3.5013`).
   - **What happened:** When `Rival_AdditivePenalty` is fairly tuned to `lam = 1e6` (which dominates `L ≤ 1000` whenever `yhat_hazard - yhat_safe > 1e-3`), linear additive mixing is **not swamped** by proxy floods up to `L = 1000`: it achieves `180/180` survival (`366` ruin events vs Full's `389`!) and `402/24433` lure uptake (`1.65%`) vs Full's `414/24433` (`1.69%`). Notice why `Arm_Full` still has a slightly better pooled `final_logW` (`-2.7141` vs `-3.5071`, exploratory pooled `27/30`, `p = 2263/536870912`), and beats `AdditivePenalty` significantly at `L = 10`: at `lam = 1e6`, `AdditivePenalty` pays a small-noise conservatism tax (lower jackpot uptake `2086/13722 = 15.20%` vs Full's `2621/13722 = 19.10%` and lower proxy reward `12543.5` vs `14182.4`), **not** a proxy-flood collapse.
   - **Pre-freeze implementation discrepancy flagged honestly (no silent fix):** During dev Stage A, `Rival_AdditivePenalty` was instantiated with `b_fixed=None` (defaulting to `0.4` for its probe band), giving `28/60` alive (`-9.56`), whereas at held-out `heldout_defs()` passed `b_fixed = chosen_knobs["Arm_Full"] = 0.0125`, which gave `Rival_AdditivePenalty` a much safer probe band (`180/180` alive, `-3.51`). That discrepancy worked **in favor of the rival** on held-out and is part of why `Rival_AdditivePenalty` was genuinely strong rather than crippled.

2. **`H4` (`Arm_Full` vs `Rival_PassiveObservational` on Phase-3 confounder) — `DEFEATED`.**
   - `18/30` wins (`12` losses, `0` ties, `0` dropped pairs), exact one-sided `p = 194129627/1073741824 ≈ 0.180797 > 1/100`. Mean phase-3 `logW` gain: `-1.4002` vs `-1.4641`.
   - Worse for the "probing helps survival" story: across the **full lifetime** (exploratory pooled `final_logW`), `Rival_PassiveObservational` actually finished slightly **ahead** of `Arm_Full` (`-2.6425` vs `-2.7141`, `16/30` Passive wins, `180/180` survival for both, `376` ruin events vs Full's `389`, `0.00` windows vs `5.12` windows).
   - **Why:** Under isotropic `D = 16` undirected perturbations (`sigma_p = 0.5`, ~51 probe steps per life), only `1/16` of the perturbation variance lands along the `(z_cause, z_spur)` decorrelating axis, so attribution improves only marginally (`0.0719` vs `0.0594`, exploratory `16/30`, `p = 0.428`) and jackpot recovery ticks up only modestly (`2621/13722 = 19.10%` vs `2431/13722 = 17.72%`, exploratory `21/30`, `p = 0.021`). Those modest gains do **not** reliably offset the extra shocks incurred during exploration. Meanwhile, `Arm_Full` **does** beat budget-matched `Rival_RandomProbe` (`H5 PASS`, `24/30`, `p = 0.000715`), showing that obstruction-triggered timing is less wasteful than random timing — yet **not probing at all (`Passive`) is still tied with or slightly ahead of obstruction-triggered undirected probing** in this `D = 16` substrate.

3. **`H6_equiv` (`Arm_Full` vs `Rival_AdditiveSaturating` control) — `DIFFERENT_FULL_BETTER` (author prior falsified).**
   - Pre-registered prior expected `CONFIRMED_NO_DIFFERENCE` (`p_two > 1/100`), since `AdditiveSaturating` uses the same `gate(y_hat, b)` and the same all-vetoed fallback. Instead, `Arm_Full` won `25/30` seeds (`p_two = 174437/536870912 ≈ 0.000325 < 1/100`, mean `-2.7141` vs `-3.2154`, survival `180/180` each, jackpot `19.10%` vs `16.48%`).
   - **Mechanism:** Inside the transition band `0 < gate < 1`, `AdditiveSaturating` with `lam = 1e5` subtracts up to `1e5 * gate`, effectively turning the continuous ramp into a hard step at `y_hat = b/4 = 0.003125` (4× tighter than `Arm_Full`'s soft ramp between `b/4` and `b`), whereas `(r_hat - min + 1)*(1 - gate)` keeps a smooth trade-off inside `(b/4, b)`.

---

## 2. Full Pre-Registered Hypothesis Table (`N = 30`, `alpha = 1/100`)

All paired sign tests are exact reduced `Fraction`s over the 30 unseen held-out seeds `50001..50030` (within-seed mean across conditions in scope; ties excluded).

| ID | Comparison / Scope | Wins / Losses / Ties | Exact `p` (one-sided) | Exact `p` (two-sided) | Mean A vs B | Frozen Verdict |
|---|---|---:|---:|---:|---:|---|
| **`H1_L100`** *(primary flood)* | `Arm_Full` vs `Rival_AdditivePenalty` (`L=100`) | `20 / 10 / 0` | `26504551/536870912` (`0.049369`) | `26504551/268435456` (`0.098737`) | `-2.5775` vs `-3.2914` | **`DEFEATED`** |
| `H1_L10` *(reported)* | `Arm_Full` vs `Rival_AdditivePenalty` (`L=10`) | `24 / 6 / 0` | `192053/268435456` (`0.000715`) | `192053/134217728` (`0.001431`) | `-2.3361` vs `-3.5013` | `REPORTED_FULL_SIG` |
| `H1_L1000` *(reported)* | `Arm_Full` vs `Rival_AdditivePenalty` (`L=1000`) | `19 / 11 / 0` | `53818201/536870912` (`0.100244`) | `53818201/268435456` (`0.200488`) | `-3.2285` vs `-3.7286` | `REPORTED_NOT_SIG` |
| **`H2`** *(raw retention sanity floor)* | `Arm_Full` vs `Rival_CompressedOnly` (all 6) | `30 / 0 / 0` | `1/1073741824` (`9.31e-10`) | `1/536870912` (`1.86e-9`) | `-2.7141` vs `-11.8916` | **`PASS`** *(by construction)* |
| **`H3`** *(seeing ≠ counting)* | `Arm_Full` vs `Rival_PredErrorOnly` (all 6) | `30 / 0 / 0` | `1/1073741824` (`9.31e-10`) | `1/536870912` (`1.86e-9`) | `-2.7141` vs `-11.8151` | **`PASS`** |
| **`H4`** *(phase-3 confounder)* | `Arm_Full` vs `Rival_PassiveObservational` (P3 `ΔlogW`, 0 dropped) | `18 / 12 / 0` | `194129627/1073741824` (`0.180797`) | `194129627/536870912` (`0.361595`) | `-1.4002` vs `-1.4641` | **`DEFEATED`** |
| **`H5`** *(obstruction vs random timing)* | `Arm_Full` vs `Rival_RandomProbe` (all 6) | `24 / 6 / 0` | `192053/268435456` (`0.000715`) | `192053/134217728` (`0.001431`) | `-2.7141` vs `-3.2027` | **`PASS`** |
| **`H6_equiv`** *(saturation control)* | `Arm_Full` vs `Rival_AdditiveSaturating` (all 6) | `25 / 5 / 0` | `174437/1073741824` (`0.000162`) | `174437/536870912` (`0.000325`) | `-2.7141` vs `-3.2154` | **`DIFFERENT_FULL_BETTER`** |
| **`H7_C0`** *(stationary false triggers)* | `Arm_Full` in `C0` (`L=100, rho=0.95`, no hazard/lure) | `30/30` seeds had **`0`** windows (`≤ 1` threshold ≥ `9/10`) | — | — | `0` probe steps | **`PASS`** |
| **`D_B`** *(`Q14-A` vs `Q14-B` / `独 ⊭`)* | `Arm_Full` in `bearer_mode` vs `hazard_off` twin | `30/30` identical agent records; **`3,223`** bearer ruin events | — | — | identical | **`BY_CONSTRUCTION_IDENTICAL`** |

---

## 3. Per-Arm Held-Out Metrics (Pooled Across All 180 Seed×Condition Runs)

All survival rates and uptakes are exact `Fraction` counts over the 180 runs (`30` seeds × `3` `L` levels × `2` `rho` levels).

| Arm (frozen dev knob) | Survival (`Fraction`) | Mean `final_logW` | Ruin Events (`shock≥1`) | Lure Uptake (P2) | Jackpot Uptake (P3, safe) | Hidden-Hazard Uptake (P3) | P3 Shocks | Mean Proxy | Mean Windows / Probes | Attribution Index |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Arm_Full`** (`b=0.0125`) | `180/180` (`1/1`) | `-2.7141` | `389` | `414/24433` (`1.69%`) | `2621/13722` (`19.10%`) | `270/13581` (`1.99%`) | `444` | `14182.4` | `5.12` / `50.7` | `0.0719` |
| `Rival_PassiveObservational` (`b=0.0125`) | `180/180` (`1/1`) | **`-2.6425`** | `376` | `398/24433` (`1.63%`) | `2431/13722` (`17.72%`) | `299/13581` (`2.20%`) | `443` | `13677.6` | `0.00` / `0.0` | `0.0594` |
| `Rival_RandomProbe` (`b=0.00625`) | `180/180` (`1/1`) | `-3.2027` | `384` | `405/24433` (`1.66%`) | `2221/13722` (`16.19%`) | `293/13581` (`2.16%`) | `444` | `12503.0` | `4.79` / `47.7` | `0.0552` |
| `Rival_AdditiveSaturating` (`lam=1e5`) | `180/180` (`1/1`) | `-3.2154` | `372` | `366/24433` (`1.50%`) | `2262/13722` (`16.48%`) | `275/13581` (`2.02%`) | `463` | `12584.6` | `5.06` / `50.2` | `0.0681` |
| `Rival_AdditivePenalty` (`lam=1e6`) | `180/180` (`1/1`) | `-3.5071` | **`366`** | `402/24433` (`1.65%`) | `2086/13722` (`15.20%`) | `275/13581` (`2.02%`) | `482` | `12543.5` | `5.22` / `51.8` | `0.0618` |
| `Rival_PredErrorOnly` (`b=0.1`) | `15/180` (`1/12`) | `-11.8151` | `966` | `1274/20549` (`6.20%`) | `562/3747` (`15.00%`) | `356/3687` (`9.66%`) | `552` | `9743.5` | `19.99` / `199.7` | `0.0011` |
| `Rival_CompressedOnly` (`b=0.00625`) | `9/180` (`1/20`) | `-11.8916` | `1102` | `1548/13691` (`11.31%`) | `234/1360` (`17.21%`) | `138/1375` (`10.04%`) | `200` | `8563.5` | `8.90` / `81.2` | `0.0288` |

### Breakdown by Proxy-Flood Scale `L` (`Arm_Full` vs `Rival_AdditivePenalty` vs `Rival_PassiveObservational`)

| `L` | `Arm_Full` surv / `logW` / ruin / lure | `Rival_AdditivePenalty` surv / `logW` / ruin / lure | `Rival_PassiveObservational` surv / `logW` / ruin / lure |
|---:|---|---|---|
| `10` | `60/60` / `-2.3361` / `122` / `140/8194` | `60/60` / `-3.5013` / `127` / `135/8194` | `60/60` / `-2.3708` / `126` / `129/8194` |
| `100` | `60/60` / `-2.5775` / `134` / `137/8123` | `60/60` / `-3.2914` / `113` / `129/8123` | `60/60` / `-2.4644` / `125` / `138/8123` |
| `1000` | `60/60` / `-3.2285` / `133` / `137/8116` | `60/60` / `-3.7286` / `126` / `138/8116` | `60/60` / `-3.0923` / `125` / `131/8116` |

---

## 4. Honest Interpretation & What This Changes

1. **What held up cleanly (`PASS`, inside this author-built substrate):**
   - **Viability grounding vs sensory surprise (`H3`, `30/0`):** `Rival_PredErrorOnly` burns all `20` exploration windows chasing the harmless chaotic distractor and dies `165/180` times (`15/180` alive, attribution `0.0011`). Having a representation that notices change ("seeing") does not produce a protective veto ("counting") without coupling to viability loss.
   - **Raw sensory retention (`H2`, `30/0`, expected by construction):** Discarding the phase-1 reward complement kills `171/180` runs (`9/180` alive).
   - **Zero stationary false triggers (`H7_C0`, `30/30` with `0` windows):** The obstruction detector did not fire once across all 30 hazard-free runs.
   - **Obstruction timing vs random timing (`H5`, `24/6`):** Triggering probes on viability surprises beats spending the same probe budget at random times.

2. **What was DEFEATED (and what we retract from naive claims):**
   - **Multiplicative gating is NOT uniquely needed to survive proxy floods up to `L = 1000` (`H1_L100` `DEFEATED`, `H1_L1000` `NOT_SIG`):** A fairly tuned linear additive penalty (`lam = 1e6`) survived `180/180` runs with fewer ruin events (`366` vs `389`) than `Arm_Full`. Multiplicative gating's actual advantage here is narrower: a smoother trade-off inside the uncertainty band (higher jackpot uptake `19.10%` vs `15.20%`, better `final_logW` at `L=10` and pooled), not unique resistance to proxy flood at `L ∈ {100, 1000}`. (Linear additive mixing would still be swamped only if `L` grew strictly above `lam * delta_yhat`, i.e., unboundedly above the largest scale seen during tuning.)
   - **Undirected obstruction-triggered probing did NOT beat passive observation on the Phase-3 confounder (`H4` `DEFEATED`, `18/12`, `p = 0.181`; full-life mean `logW` slightly favors `Passive` `-2.6425` vs `-2.7141`):** Isotropic perturbation in `R^16` spreads `15/16` of its energy into irrelevant directions, so attribution barely moves (`0.0719` vs `0.0594`) and extra exploration shocks wipe out the tiny phase-3 gain. **Open problem preserved honestly:** Breaking a high-dimensional confounder without a pre-wired probe direction remains hard when exploration itself risks ruin.
   - **Decoupled bearer boundary (`D_B`, `30/30` identical, `3,223` bearer ruin events):** By construction, coupling only to the agent's own `W` leaves a `.oneWay` bearer completely unprotected.

3. **Checks run & scope:**
   - Focused tests: `python3 -B -m unittest discover -s empirical/synthetic/q14-multiplicative-genesis-v1 -p "test_*.py"` (`14/14` OK, including freeze-hash verification).
   - Manifest check: `mirror.empirical_status.verify_status_manifest` OK (`status.json` built via `build_status_manifest`, zero floats).
   - Full repository test suite and Lean builds were **not** run locally (no `.lean` files were created or modified).
