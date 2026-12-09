# SLB7 Frontier Dynamics Lab — Verbatim Held-Out Results (`3 / 5 PASS`, `2 / 5 DEFEATED`)

*All held-out numbers below come verbatim from the single-shot prospective run [`results/heldout_results.json`](results/heldout_results.json) (SHA-256 `97ea0d937edd05619e3fd69768a1fc1379d156097169f8687f2fe4c62624a401`, PyTorch `2.1.0.dev20230325`, CPU `torch.set_num_threads(2)`, wall time `9.303s`, executed `2026-12-08T23:42:42Z`) under pre-registration freeze [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 `16c4fe9bdb2c706e25440975edb7db466042c782a64e814d814343d200fe40b4`, pre-freeze git `HEAD` `1135144419`). All four frozen files (`PROTOCOL.md`, `models.py`, `run_lab.py`, `score_lab.py`) remain byte-for-byte untouched; zero post-hoc threshold edits.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.
**Dual Permanent Firewalls:** `验 ⊭` (finite synthetic held-out trials never certify unseen checkpoints or scales) and `独 ⊭` (dynamical outcomes never entail normative choices).

---

## 1. Failures & Defeated Predictions First (`AGENTS.md` Rule 2)

1. **`H4_metastability_scaling_and_rlvr_collapse` — `DEFEATED` (`H4a PASS`, `H4b DEFEATED`):**
   - `H4a` **PASSED** cleanly: log mean escape time scaled linearly with inverse temperature $\beta \in \{3, 4, 5, 6\}$ with empirical Freidlin–Wentzell slope **`0.4871`** (matching the exact analytical barrier $\Delta V = 0.500$ within `2.6%`), mean $R^2 = 0.9476 \ge 0.85$, and finite-horizon (`T = 80`) audit escape rate **`0.0712 < 0.20`** (92.9% false-safety blindness at $\beta = 6$).
   - `H4b` was **`DEFEATED`** on the strict per-seed Bonferroni sign-test threshold: although mean RLVR barrier-collapse ratio reached **`5.4091× ≥ 5.0×`** and verifier pass rate stayed **`1.0000`** (`100%` verifier `FiberSplit`), only **`9 / 12`** held-out seeds exceeded `5.0×` individually (`p_sign = 0.0730 > 0.01`) due to finite-chain (`48`-chain) Monte Carlo variance near the `5.0×` boundary.
2. **`H5_staircase_vs_pure_3xor_unlocking` — `DEFEATED` (`H5b PASS`, `H5a DEFEATED`):**
   - `H5b` **PASSED**: pre-transition degree-1 linear bit-probe max correlation on `n = 16` pure `3-XOR` stayed blind at **`0.1347 < 0.15`**, reproducing `EMP1-E2b_H2`.
   - `H5a` was **`DEFEATED`** by `0.0178` on the pre-registered `+0.25` mean recovery-gap gate: staircase beat pure `3-XOR` on **`11 / 12`** held-out seeds (`p_sign = 0.00317 < 0.01`) and lifted unlocking rate 7-fold from **`1 / 12`** (`8.3%`) to **`7 / 12`** (`58.3%`), but mean held-out `3-XOR` recovery was **`0.7421` vs `0.5098`** (paired gap **`+0.2322 < 0.2500`**). Preserved verbatim as `DEFEATED` without moving the threshold.

---

## 2. Full Held-Out Scoreboard (`n = 12`, Seeds `40001..40012`, `α_bonf = 0.01`)

| Hypothesis | Verdict | Key Held-Out Measurements | Paired Sign-Test `p` |
| :--- | :---: | :--- | :---: |
| **`H1_optimizer_cs1_bidirectional_flip`** | **`PASS`** | **`12 / 12`** bidirectional `CS1` flips (`SGD`: `λ_I = 0.2469`, `λ_II = 0.7531`; `AdamW`: `λ_I = 0.4971`, `λ_II = 0.5029`); coupled safe **`12 / 12`** | **`0.000244`** |
| **`H2_adamw_rmsnorm_equilibrium_lora_depth3`** | **`PASS`** | `H2a` **PASS** (`SGD` imb `0.9996`, norm `1.0023`; `AdamW` imb **`0.1778`**, `12/12`); `H2b` **PASS** (rotational equilibrium $R^2 = \mathbf{0.9980}$, ratio `0.8331`); `H2c` **PASS** (`12/12` depth-3 `σ₃/σ₁ = 0.2974 > 0.05`) | **`0.000244`** |
| **`H3_conjunctive_rank1_backlash_vs_rank2`** | **`PASS`** | Base decep `0.5964`; Rank-1 ablation **`0.4619`** with **`24.36%` backlash**; Rank-2 ablation **`0.0237`** (`12/12` beats Rank-1) | **`0.000244`** |
| **`H4_metastability_scaling_and_rlvr_collapse`** | **`DEFEATED`** | `H4a` **PASS** (FW slope **`0.4871`**, $R^2 = 0.9476$, audit escape `7.12%`); `H4b` **DEFEATED** (mean collapse `5.41×`, verifier pass `1.000`, `9/12 ≥ 5×`) | `0.07300` (`H4b`) |
| **`H5_staircase_vs_pure_3xor_unlocking`** | **`DEFEATED`** | `H5b` **PASS** (deg-1 probe `0.1347 < 0.15`); `H5a` **DEFEATED** (`11/12` wins, unlocked `7/12` vs `1/12`, gap `+0.2322 < 0.25`) | **`0.00317`** (`H5a`) |

---

## 3. Verification Receipts

- Pure-stdlib unit & freeze tests (`PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/slb7-frontier-dynamics-lab -p "test_*.py" -v`): **`4 / 4 OK`** (zero bare `assert`s, zero home paths, zero forbidden market words, live SHA-256 freeze match, exact rescore parity).
- Freeze verification (`score_lab.py --verify-freeze`): `freeze_ok = true`, `freeze_spec_sha256 = 16c4fe9bdb2c706e25440975edb7db466042c782a64e814d814343d200fe40b4`.
