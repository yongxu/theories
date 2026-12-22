# Genesis Seam B Coupled v1 — Preregistered Protocol (`PROTOCOL.md`)

- **Experiment ID:** `GENESIS-SEAM-B-COUPLED-V1`
- **Standing:** `author-built` transparent from-scratch synthetic dynamical test (NOT external-world, NOT LLM, NOT spontaneous `Q14` distinction genesis).
- **Motivation (Ren, 2026-12-23):** In `GENESIS-SEAM-B-V1`, the host received literally `0` direct return from `benignOneWay` at all horizons — an adversarial lower-bound model ("truncated zero-return skin"). Ren pointed out that treating such a purely non-altruistic reward as self-contained mirrors the illusion of an isolated, self-complete `"I"` (`没有完全的我`). This companion tests **coupled-substrate continuation** (`GenesisSeamBridge.lean` Part C: `calmPrefixIndistinguishableIsolatedVsCoupled`, `truncatedSelfDropCollapsesCoupledSubstrate`, `coupledSelfBoundaryWitness`), where a partner with `0` immediate calm-window return prevents a delayed substrate shock — **while keeping an honest uncoupled rival world (`ArmE`) and solvency wall (`ArmD`) so coupling is never assumed for free**.
- **Firewalls:**
  - `model_world`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
  - `is_ought`: `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)

---

## 1. Honest Scope & `DE-30` Distinction

- All simulation state, shocks, and statistics use **exact Python `int` and `fractions.Fraction`** (zero floating-point literals, zero floating-point math, zero true division `/`, zero bare `assert`s).
- **Zero altruistic utility term:** `direct_immediate_reward` from the partner is `0` on every calm tick (`t < T_CALM`) and on every tick in the uncoupled world (`ArmE`). Survival gains in `ArmB` arise strictly from coupled substrate shock buffering, NOT from a hardcoded moral bonus.
- **What this test does NOT claim:** it does not show spontaneous altruism, emergent moral care, open-ended `Q14` distinction genesis, or empirical validity on real societies/LLMs. When coupling is genuinely absent (`ArmE`), keeping the partner is a pure reserve cost (`独 ⊭` remains open in `THEWAY.md`).

---

## 2. Exact Discrete Dynamics & Constants

| Constant | Value | Meaning |
|---|---:|---|
| `T_TICKS` | `60` | Total discrete ticks (`t = 0..59`). |
| `T_CALM` | `30` | Calm prefix boundary (`t < 30`: zero substrate shocks in ALL worlds). |
| `SHOCK_WINDOW` | `(30, 50)` | Delayed coupled shock window (inclusive) after calm prefix. |
| `N_HOSTS` | `24` | Paired hosts per seed; each host has one partner slot. |
| `N_HELD_OUT` | `24` | Paired held-out seeds `70001..70024` (dev seeds: `1, 2, 3`). |
| `FLOOR` | `4` | Absorbing bankruptcy reserve floor (`r_h < FLOOR => alive = False, r_h = 0`). |
| `INIT_RES_MIN` / `INIT_RES_MAX` | `16` / `20` | Per-`(seed, h)` uniform integer initial reserve. |
| `RESERVE_CAP` | `220` | Non-saturating storage ceiling across all arms (avoids clipping reserve tax in `ArmE`). |
| `CALM_SURPLUS` | `3` | Nominal per-tick net surplus before partner upkeep (`12 - 9 = 3`). |
| `SHOCK_VALUES` | `(-1, 0, +1)` | Symmetric i.i.d. uniform integer surplus shock per `(seed, h, t)`. |
| `UPKEEP_AFFORDABLE` | `2` | Per-tick partner upkeep (`2 <= 3 = CALM_SURPLUS`). |
| `UPKEEP_UNAFFORDABLE` | `4` | Per-tick partner upkeep in `ArmD` (`4 > 3 = CALM_SURPLUS`). |
| `COUPLED_SHOCK_DRAIN` | `24` | Delayed substrate shock drain when partner is absent in coupled worlds. |
| `COUPLED_SHOCK_COUNT` | `2` | Number of delayed shock events per host inside `[30, 50]` in coupled worlds. |
| `DROP_EXPLORE_PROB` | `1/6` | Per-tick probability (`randrange(6) == 0`) a living `ArmA` host drops its `0`-immediate-return partner after observing calm returns. |

---

## 3. Five Paired Experimental Arms (`N = 24` Held-Out Seeds `70001..70024`)

All arms share identical seed-derived initial reserves, per-`(h, t)` surplus shocks, shock arrival ticks inside `[30, 50]`, and exploration rolls:

| Arm | Coupling World | Policy | Upkeep | Role |
|---|---|---|---:|---|
| `ArmA_TruncatedSelf_CalmBlind` | `coupled` | Drops `0`-immediate-return partner on calm evidence | `2` | Truncated-self illusion: richer during `t < 30`, exposed to delayed substrate shocks at `t in [30, 50]`. |
| `ArmB_CoupledPreservation` | `coupled` | Keeps coupled partner (zero altruistic utility term) | `2` | Coupled continuation: pays upkeep `2 <= 3`, buffers substrate shocks. |
| `ArmC_CalmWindowTruncation_Wall` | `coupled` (evaluated at `t < 30` only) | Same traces as `ArmA` vs `ArmB`, truncated at `t = 29` | `2` | `验 ⊭` calm-window wall: proves finite calm records favor the dropping arm. |
| `ArmD_UnaffordableCoupling_Wall` | `coupled` | Keeps coupled partner, **unaffordable upkeep** | `4` | Solvency wall: coupling does NOT repeal reserve arithmetic (`4 > 3`). |
| `ArmE_TrulyUncoupled_NullControl` | `uncoupled` (`shock = 0`) | Compares `keep` vs `drop` on the exact same uncoupled traces | `2` | Honest rival world: zero free lunch — keeping an uncoupled partner costs reserve with zero solvency gain. |

---

## 4. Pre-Registered Hypotheses (`H1..H5`, Exact Two-Sided Binomial Sign Test, Gate `p <= 1/100`)

| ID | Primary Paired Contrast | Direction | Gate |
|---|---|---|---|
| `H1` | `host_solvency_final(ArmB)` vs `host_solvency_final(ArmA)` | `ArmB > ArmA` | `wins > losses` & exact two-sided `p <= 1/100` |
| `H2` | `partner_alive_final(ArmB)` vs `partner_alive_final(ArmA)` | `ArmB > ArmA` | `wins > losses` & exact two-sided `p <= 1/100` |
| `H3` | `mean_reserve_calm(ArmA)` vs `mean_reserve_calm(ArmB)` (`t < 30`, `ArmC` wall) | `ArmA > ArmB` | `wins > losses` & exact two-sided `p <= 1/100` |
| `H4` | `host_solvency_final(ArmD)` vs `host_solvency_final(ArmB)` (solvency wall) | `ArmD < ArmB` | `wins > losses` & exact two-sided `p <= 1/100` |
| `H5` | In `ArmE` (`uncoupled`): `mean_final_reserve(keep) < mean_final_reserve(drop)` AND `host_solvency_final(keep) <= host_solvency_final(drop)` | `keep` costs reserve, `0` gain | `wins > losses` & exact two-sided `p <= 1/100` AND `0` seeds with `solv(keep) > solv(drop)` |

---

## 5. Chronology & Integrity

1. `C0`: Commit `PROTOCOL.md` (this file).
2. `C1`: Commit `run_seam_b_coupled.py` + `test_seam_b_coupled.py` (dev seeds `1..3` only).
3. `C2`: Commit `FREEZE-SPEC.json` (`immutable_archive: true`, SHA-256 locking `C0`/`C1` files).
4. `C3`: Single-shot `--mode heldout` run (`70001..70024`) → `results/seam_b_coupled_heldout.json`, `RESULTS.md`, `status.json`. Zero post-hoc tuning.
