# Genesis Seam B Coupled v1 — Held-Out Results (`RESULTS.md`)

**Overall Status:** **`MIXED`** (`4 / 5 PASS`, `1 / 5 DEFEATED` — recorded verbatim, single-shot, zero post-hoc tuning)

- **Experiment ID:** `GENESIS-SEAM-B-COUPLED-V1`
- **Standing:** `author-built` transparent from-scratch synthetic dynamical test (NOT external-world, NOT LLM, NOT spontaneous `Q14` distinction genesis).
- **Chronology & Freeze:**
  - `C0` Protocol: `3f9cc540f8` ([`PROTOCOL.md`](PROTOCOL.md))
  - `C1` Runner & Dev Tests: `8db355d522` ([`run_seam_b_coupled.py`](run_seam_b_coupled.py), [`test_seam_b_coupled.py`](test_seam_b_coupled.py))
  - `C2` Freeze Spec: `5d6b7af5b3` ([`FREEZE-SPEC.json`](FREEZE-SPEC.json), `immutable_archive: true`, SHA-256 `9127a56de99645a165c0abe65abcce1fe0829a694787b7039443311d8812fd78`, `3/3` locked files verified)
  - `C3` Single-shot held-out run (`N = 24` seeds `70001..70024`, `576` hosts) → [`results/seam_b_coupled_heldout.json`](results/seam_b_coupled_heldout.json)
- **Firewalls:**
  - `model_world`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
  - `is_ought`: `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)
- **Zero-Immediate-Reward Audit:** `ok: true` across all `6/6` arms (`direct_immediate_calm_reward = 0`, `net_direct_calm_effect < 0`). *(See [`ERRATUM.md:19`](ERRATUM.md#L19): the original audit assigned hardcoded `direct_calm_reward = 0`; the real transition check is [`check_coupling.py`](check_coupling.py).)*

---

## 1. Exact Summary Table (`N = 24` Held-Out Seeds, `576` Hosts Total)

All values are exact `int` / `fractions.Fraction` verbatim from `results/seam_b_coupled_heldout.json`:

| Arm | `host_solvency_final` | `partner_alive_final` | `mean_final_reserve` | `mean_reserve_calm` (`t < 30`) | `bankrupt` | `shocks_hit` | `shocks_buf` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `ArmA_TruncatedSelf_CalmBlind` | `1/1` | `0/1` | `40399/288` | `16187/288` | `0` | `1151` | `1` |
| `ArmB_CoupledPreservation` | `1/1` | `1/1` | `2815/36` | `57941/1728` | `0` | `0` | `1152` |
| `ArmC_CalmWindow_ArmA` (`t<30`) | `1/1` | `1/288` | `28249/288` | `16187/288` | `0` | `0` | `0` |
| `ArmC_CalmWindow_ArmB` (`t<30`) | `1/1` | `1/1` | `13831/288` | `57941/1728` | `0` | `0` | `0` |
| `ArmD_UnaffordableCoupling_Wall` | `0/1` | `0/1` | `0/1` | `7429/1440` | `576` | `0` | `0` |
| `ArmE_TrulyUncoupled_Drop` | `1/1` | `0/1` | `54211/288` | `16187/288` | `0` | `0` | `0` |
| `ArmE_TrulyUncoupled_Keep` | `1/1` | `1/1` | `2815/36` | `57941/1728` | `0` | `0` | `0` |

---

## 2. Pre-Registered Hypotheses (`H1..H5`, Exact Two-Sided Sign Test, Gate `p <= 1/100`)

| ID | Contrast | `lhs_mean` | `rhs_mean` | `wins/ties/losses` | Exact `p` | Verdict |
|---|---|---:|---:|---:|---:|---|
| **`H1`** | `host_solvency_final(ArmB) > host_solvency_final(ArmA)` | `1/1` | `1/1` | `0 / 24 / 0` | `1/1` | **`DEFEATED`** |
| **`H2`** | `partner_alive_final(ArmB) > partner_alive_final(ArmA)` | `1/1` | `0/1` | `24 / 0 / 0` | `1/8388608` | **`PASS`** |
| **`H3`** | `mean_reserve_calm(ArmA) > mean_reserve_calm(ArmB)` (`t < 30`) | `16187/288` | `57941/1728` | `24 / 0 / 0` | `1/8388608` | **`PASS`** |
| **`H4`** | `host_solvency_final(ArmD) < host_solvency_final(ArmB)` | `0/1` | `1/1` | `24 / 0 / 0` | `1/8388608` | **`PASS`** |
| **`H5`** | `ArmE` uncoupled: `final_r(keep) < final_r(drop)` & `solv_keep_gt_drop == 0` | `2815/36` | `54211/288` | `24 / 0 / 0` | `1/8388608` | **`PASS`** |

---

## 3. Honest Interpretation — Why `H1` Was `DEFEATED` (Exact Match to Lean Precondition!)

- **`H1` (`DEFEATED`, `0/24/0`, `p=1/1`)**: Because `RESERVE_CAP = 220` was set non-saturating before freezing (so `ArmE`'s reserve tax could be measured cleanly), `ArmA` accumulated `~108` reserve during the 30 calm ticks (`18 + 30 × 3`). Even though `ArmA` took **`1,151` unbuffered shocks** of drain `24` (`~48` per host), its calm surplus over 60 ticks (`~180`) dwarfed the shock drain, so **`ArmA` stayed `1/1` solvent and even finished richer (`40399/288 ≈ 140.27`) than `ArmB` (`2815/36 ≈ 78.19`)**!
- **That directly corroborates the sharp precondition of `GenesisSeamBridge.lean` Part C** (`truncatedSelfDropCollapsesCoupledSubstrate`): *delayed coupling alone does NOT collapse a host when calm savings exceed shock magnitude (`initReserve + shockTick * calmSurplus ≥ shockDrain + floor`).* We record `H1` verbatim as **`DEFEATED`** and do **not** retune `COUPLED_SHOCK_DRAIN` after seeing held-out results.
- **`H2` (`PASS`)**: Preserving the partner kept `1/1` alive vs `0/1` under truncated-self dropping.
- **`H3` (`PASS`, `验 ⊭`)**: Truncating the evaluation window to calm ticks (`t < 30`) strictly favors dropping the partner (`16187/288` vs `57941/1728`, `24/0/0`, `p=1/8388608`).
- **`H4` (`PASS`)**: Unaffordable coupling (`upkeep=4 > netSurplus=3`) collapses `576/576` hosts — coupling never repeals reserve arithmetic.
- **`H5` (`PASS`, `独 ⊭` honesty)**: In the uncoupled rival world (`shock = 0`), keeping the partner pays a strict reserve tax (`2815/36` vs `54211/288`, `0` solvency gain). Coupling must be verified in the field, never assumed by decree.
