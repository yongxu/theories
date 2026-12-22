# Genesis Seam A Held-Out Results (`genesis-seam-a-v1`)

> [!WARNING]
> **Read [`ERRATUM.md`](ERRATUM.md) (2026-12-23) before citing interpretations below.** Independent Claude Opus + Codex Astra audit preserved all five frozen verdicts verbatim (`MIXED`: `3 PASS / 2 DEFEATED`) but retracted (1) the claim that pre-shift residual retention drives recovery (`P0-1`), and (2) the explanation that `B3` averaged `22.8` probes due to mid-probing bankruptcy (`P1-3` — all 20/20 `B3` seeds finished probing ≥113 steps before bankruptcy; 12 `dim=1` seeds got `6` probes due to the angular diversity filter rejecting `±1`). Landed `main` commit SHAs are `0edbd40860` (freeze) and `58527e0c68` (results).

- **Standing:** `author-built` (transparent synthetic foundation test — **NOT** proof of open-ended `Q14` genesis in the wild)
- **Overall Verdict:** `MIXED` (**3 / 5 `PASS`, 2 / 5 `DEFEATED`** — recorded verbatim; zero post-heldout edits to `PROTOCOL.md`, `run_seam_a.py`, or `FREEZE-SPEC.json`)
- **Epistemic Firewalls:**
  - `model_world`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
  - `is_ought`: `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)
- **Pre-Registration Freeze Commit:** `9326105c06` (committed strictly before single-shot held-out execution)
  - `PROTOCOL.md` SHA-256: `b51b5c34bc35787f85f827d90e8703d0c54e262a84214d2d5e9e2a9fc98d5b91`
  - `run_seam_a.py` SHA-256: `12ecc43b74e5301f39711caacf7ff5e7fc58ec7f5c3ecf872085bc1a59d923cd`
  - `FREEZE-SPEC.json` `spec_payload_sha256`: `42749c44ffd1654aeb0c193f2917326eb47bf35e6c65bf487184c08acb2c7c5d`
- **Held-Out Execution:** single-shot `--mode heldout`, seeds `50001..50020` (`N = 20` paired seeds), `freeze_verified = true`, **runtime `51.42s`** (raw data: [summary.json](results/summary.json)).

---

## Verbatim Hypothesis Scoreboard (`H1`–`H5`, `α = 0.01`, Exact Paired Sign Test)

| ID | Pre-Registered Claim | Exact Result | Exact p-value (one-sided / two-sided) | Verdict |
| --- | --- | --- | --- | :---: |
| **H1** | `Arm_RetainedActive` beats `B1_PassiveRandomSameBudget` on **both** `post_probe_eval_mse` and `min_reserve` | `pp_mse`: `13/20` wins (`2.04058` vs `2.374648`, Δ `-0.232655`); `min_reserve`: `12/20` wins (`50.601154` vs `43.122923`, Δ `+1.015158`); secondary `final_mse`: `9/20` wins (`0.444056` vs `0.455915`, Δ `+0.027436`); survival `14/20` vs `15/20` | `pp_mse`: `34495/262144` (`0.131588`) / `34495/131072` (`0.263176`); `min_reserve`: `131975/524288` (`0.251722`) / `131975/262144` (`0.503445`) | **DEFEATED** |
| **H2** | `Arm_RetainedActive` beats **both** `B2_FrozenReadoutWeightOnly` and `B3_ErasedResidualActive` on `post_shift_eval_mse` | vs `B2`: `20/20` wins (`0.444056` vs `2.495753`, Δ `-2.004475`); vs `B3`: `20/20` wins (`0.444056` vs `2.549914`, Δ `-2.004773`); survival `B2 = 0/20`, `B3 = 0/20` | vs `B2`: `1/1048576` (`9.54e-7`) / `1/524288` (`1.91e-6`); vs `B3`: `1/1048576` (`9.54e-7`) / `1/524288` (`1.91e-6`) | **PASS** |
| **H3** | `Arm_RetainedActive` discovers `U2` faster than `B1` (`post_probe_u2_alignment` `p < 0.01` and median `>= 0.70`) | `pp_u2`: `12/20` wins (`0.768644` vs `0.718907`, Δ `+0.031129`); median `>= 0.70` met, but paired sign test failed; secondary `final_u2`: `9/20` wins (`0.986557` vs `0.976445`, Δ `-0.001677`) | `pp_u2`: `131975/524288` (`0.251722`) / `131975/262144` (`0.503445`); secondary `final_u2`: `392313/524288` (`0.748278`) / `215955/262144` (`0.823803`) | **DEFEATED** |
| **H4** | Underfunded `W1_UnderfundedBankruptcy` exposes `PC1` bankruptcy wall (`survived(Arm) > survived(W1)`) | `11` wins / `0` losses / `9` ties (`Arm 14/20` vs `W1 3/20`); `W1` bankrupt **`17/20`** (`85.0%`, Wilson 95% CI `[0.639581, 0.947631]`), median bankrupt step `324` | `1/2048` (`0.000488`) / `1/1024` (`0.000977`) | **PASS** |
| **H5** | Stationary no-shift control (`C0`) incurs `<= 15%` false triggers and zero degradation vs `C0_B1` | `0/20` false triggers (Wilson 95% CI `[0.0, 0.161125]`), mean probe-cost tax `0.0`, survival `20/20` vs `20/20`, exact tie `0/0/20` on MSE (`0.123618`) | `1/1` (`1.0`) / `1/1` (`1.0`) | **PASS** |

---

## Arm-by-Arm Summary (`N = 20` Held-Out Seeds `50001..50020`)

| Arm | Survival (Wilson 95% CI) | R1 MSE | Post-Probe MSE | Post-Probe `U2` | Final MSE (`T=580`) | Final `U1` | Final `U2` | Min Reserve | Final Reserve | Mean Probes (Cost) | False Triggers |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Arm_RetainedActive` | `14/20` (`[0.4810, 0.8545]`) | `0.124` | `2.041` | `0.769` | `0.444` | `0.497` | `0.987` | `50.6` | `54.9` | `48.0` (`16.80`) | `0` |
| `B1_PassiveRandomSameBudget` | `15/20` (`[0.5313, 0.8881]`) | `0.124` | `2.375` | `0.719` | `0.456` | `0.497` | `0.976` | `43.1` | `45.7` | `48.0` (`16.80`) | `0` |
| `B2_FrozenReadoutWeightOnly` | `0/20` (`[0.0000, 0.1611]`) | `0.124` | `2.496` | `0.000` | `2.496` | `0.497` | `0.000` | `9.3` | `9.3` | `0.0` (`0.00`) | `0` |
| `B3_ErasedResidualActive` | `0/20` (`[0.0000, 0.1611]`) | `0.124` | `2.941` | `0.001` | `2.550` | `0.497` | `0.001` | `9.2` | `9.2` | `22.8` (`7.98`) | `0` |
| `W1_UnderfundedBankruptcy` | `3/20` (`[0.0524, 0.3604]`) | `0.124` | `2.041` | `0.769` | `1.694` | `0.497` | `0.835` | `9.5` | `9.5` | `48.0` (`16.80`) | `0` |
| `C0_StationaryNoShift_Arm` | `20/20` (`[0.8389, 1.0000]`) | `0.124` | `0.124` | `0.000` | `0.124` | `0.497` | `0.000` | `108.6` | `174.5` | `0.0` (`0.00`) | `0` |
| `C0_StationaryNoShift_B1` | `20/20` (`[0.8389, 1.0000]`) | `0.124` | `0.124` | `0.000` | `0.124` | `0.497` | `0.000` | `108.6` | `174.5` | `0.0` (`0.00`) | `0` |

---

## Honest Interpretation & Observed Limitations

1. **What succeeded cleanly (`H2`, `H4`, `H5`):**
   - **Retained orthogonal residual is causally necessary (`H2 PASS`, `20/20` vs both `B2` and `B3`, `p = 1/1048576`):** both frozen-readout weight adaptation (`B2`) and active probing on an erased residual (`B3`) suffered **`0/20` survival**, median final MSE `~2.50–2.55`, and near-zero `U2` alignment (`0.000`, `0.001`), whereas retaining `R_perp` achieved **`0.987` / `0.976` `U2` alignment**, `~0.44–0.46` MSE, and `14–15/20` survival.
   - **Honest `PC1` bankruptcy wall (`H4 PASS`, `11/0/9`, `p = 1/2048`):** all `20/20` `W1` runs survived Regime 1 cleanly (`r1_mse = 0.124`), detected the shift after `T = 250`, and **`17/20` (`85%`) crashed through `RESERVE_FLOOR = 10.0` mid-recovery** (median bankrupt step `324`).
   - **Zero stationary false-trigger tax (`H5 PASS`):** `0/20` false triggers (`CI [0.0, 0.1611]`), `0.0` probe-cost tax, `20/20` survival.

2. **What was defeated (`H1`, `H3`):**
   - Under strictly matched probe count (`48`), radius (`3.2`), cost (`0.35`), candidate sphere pool (`36`), ensemble (`3` SiLU MLPs), and learning schedule, **QBC ensemble-disagreement probe selection did NOT significantly beat uniform random probing** (`H1 DEFEATED`: `13/20` `pp_mse`, `p = 0.1316`; `12/20` `min_reserve`, `p = 0.2517`; `14/20` vs `15/20` survival; `H3 DEFEATED`: `12/20` `pp_u2`, `p = 0.2517`).
   - **Takeaway for Seam A:** In this `D = 16` synthetic regime, the **retained orthogonal residual representation** — *not* QBC probe selection over a 36-vector isotropic sphere pool — drives nearly all of the recovery and survival gain. Claiming a positive active-probing advantage over matched random sampling is **NOT supported** by `v1` and would require a genuinely stronger experimental-design probe selector (e.g., higher nuisance dimension, lower SNR, or closed-form uncertainty / D-optimal design) tested in a fresh pre-registered `v2`.

3. **Observed implementation caveats (reported verbatim, unpatched):**
   - On held-out seeds, Regime-1 consolidation selected `median_r1_dim = 1.0` (`median_u1_alignment = 0.497`), capturing the dominant linear axis of `U1` and placing the weaker quadratic `U1` component into `R_perp`. (Regime-1 MSE stayed low at `0.124`, and `C0` incurred `0/20` false triggers; future `v2` should verify `r1_dim == 2` cleanly on both linear and nonlinear `U1` terms.)
   - `B3_ErasedResidualActive` averaged `22.8` probes (cost `7.98`) rather than `48.0` because its inability to lower error caused early `PC1` bankruptcy mid-probing; `Arm` and `B1` both used exact `48.0` probes (`16.80` cost) on every seed.
   - Single-shot held-out runtime was `51.42s` (slightly above the `< 45s` soft target).
   - This is a transparent `author-built` synthetic test (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `PARAM_INDEP_UNDECIDABLE`); it does **not** prove open-ended `Q14` genesis in the wild.
