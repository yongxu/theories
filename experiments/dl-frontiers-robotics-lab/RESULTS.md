# DL Frontiers & Statistical Robotics Lab — Verbatim Held-Out Results (`6 / 8 PASS`, `2 / 8 DEFEATED`)

*All held-out numbers below come verbatim from the single-shot prospective run [`results/heldout_results.json`](results/heldout_results.json) (SHA-256 `36f6963164a410283d4e849df21c661ab91363f58dbaa6db3bcd1e92882581fd`, Python `3.11.2` pure stdlib CPU, `$0.00` compute, wall time `2.97s`, executed `2026-12-09T08:47:43Z`) under pre-registration freeze [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 `aae4c73778b2e54bcb3a03c2590785cbb4ce037e74531412a721d3340f6f96aa`, pre-freeze git `HEAD` `c461bb0a44b06e03cfc5a1e7b76410704355849d`). All four frozen files (`PROTOCOL.md`, `models.py`, `run_lab.py`, `score_lab.py`) remain byte-for-byte untouched; zero post-hoc threshold edits.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.
**Dual Permanent Firewalls:** `验 ⊭` (finite held-out trials never certify unseen checkpoints, scales, or physical deployments) and `独 ⊭` (dynamical outcomes never entail normative choices).

---

## 1. Failures & Defeated Predictions First (`AGENTS.md` Rule 2)

1. **`H2a_rope_prefix_collapse_vs_post_recovery` — `DEFEATED` (strict `K = 64 > K = 192` monotonicity gate failed by `0.00161` due to RoPE phase-beat aliasing, while Prefix collapse & Post recovery both held `20 / 20`):**
   - At `K = 192` distractors, `PrefixSlot` collapsed to mean attention weight **`0.020195 < 0.03`** with **`0.000`** decision recall (`<= 0.10`), while `PostDecisionSlot` retained **`0.525446 >= 0.40`** with **`1.000`** decision recall (`>= 0.90`) and won **`20 / 20`** (`p_sign = 9.53674e-07 < 0.00625`).
   - However, the pre-registered strict monotonic chain `mean_prefix_w_k8 > mean_prefix_w_k64 > mean_prefix_w_k192` was **`DEFEATED`** because `mean_prefix_w_k64` was **`0.018585`** while `mean_prefix_w_k192` was **`0.020195`** (`+0.001610` phase-beat rebound across RoPE frequencies at `Δpos = 195`). Preserved verbatim as `DEFEATED` without moving the threshold.
2. **`H4b_mppi_temp_walls_and_contact_switch` — `DEFEATED` (MPPI temperature contrast falsified `λ_opt` dominance, while non-smooth contact blindness passed `20 / 20`):**
   - Non-smooth contact switching blindness passed `20 / 20`: smooth free-space linearization (`0.0`) underestimated actual piecewise-affine contact impact (`3.015527`) by **`3.015527 >= 1.50`**.
   - On MPPI KL-control, however, `λ_zero = 0.001` achieved lower mean execution objective (**`0.325886`**) than `λ_opt = 0.20` (**`0.685621`**, `4W / 16L`, `p_sign = 0.99871`), and `λ_opt` vs. `λ_inf = 500.0` (**`0.862122`**) reached only `12W / 8L` (`p_sign = 0.25172 > 0.00625`). Because the 80% safe corridor was separated from the wall penalty, hard-min (`λ -> 0`) avoided blending in the 20% aggressive tail that `λ = 0.20` partially weighted. Preserved verbatim as `DEFEATED`.

---

## 2. Full Held-Out Scoreboard (`n = 20`, Seeds `40001..40020`, `α_bonf = 0.00625`)

| Hypothesis | Verdict | Key Held-Out Measurements | Paired Sign-Test `p` |
| :--- | :---: | :--- | :---: |
| **`H1a_jl_corridor_brittle_erasure`** | **`PASS`** | **`20 / 20`** JL erasure: refusal `1.0012 -> 0.0779`, benign loss **`0.008942`**, mid-layer intent **`0.999522`** | — (`20 / 20` gate) |
| **`H1b_shared_latent_pareto_floor`** | **`PASS`** | **`20 / 20`** Pareto floor: `anchored_pareto_loss = 0.449219 >= c² - 0.05` (`0.449219`), beats JL loss **`20 / 20`** | **`9.53674e-07`** |
| **`H2a_rope_prefix_collapse_vs_post_recovery`** | **`DEFEATED`** | `K=192` `prefix_w = 0.020195` (`recall 0.0`), `post_w = 0.525446` (`recall 1.0`, **`20/20`**), **but** `K=64` (`0.018585`) `< K=192` (`0.020195`) | **`9.53674e-07`** (`post > pref`) |
| **`H2b_coupled_rmsnorm_swiglu_envelope`** | **`PASS`** | **`20 / 20`** Pre-RMSNorm+SwiGLU norm in `[0.5, 5.0]` (`2.6381`), **`20 / 20`** unnorm diverges (`4e6`), overwrite `0.9575` | **`9.53674e-07`** |
| **`H3a_rlvr_entropy_collapse_pass1_vs_passk`** | **`PASS`** | **`20 / 20`** zero-KL GRPO: `pass@1` `+0.4983` (`0.4893 -> 0.9876`), entropy **`0.2896`**, `ood_pass@8` **`-0.6357`** (`0.9068 -> 0.2711`) | **`9.53674e-07`** |
| **`H3b_kl_entropy_floor_and_hetero_hessian`** | **`PASS`** | KL+ent floor: `pass@1 = 0.9641`, `H = 1.0811`, `ood_pass@8 = 0.9092` (**`20/20`**), `cov@8 = 0.6510 vs 0.3254` (**`20/20`**); slow block `0.0 vs 0.3921` (**`20/20`**); 2-mode EoS `2/2` | **`9.53674e-07`** |
| **`H4a_cbf_viability_and_action_chunking_wall`** | **`PASS`** | CBF viable **`20 / 20`** (`min_h = 0.0216`) vs saturated **`20 / 20`** breach (`-0.7566`); Chunk `H=1` **`20 / 20`** safe (`0.1884`) vs `H=16` **`20 / 20`** breach (`-0.4510`) | **`9.53674e-07`** |
| **`H4b_mppi_temp_walls_and_contact_switch`** | **`DEFEATED`** | Contact blindness **`20 / 20`** (`3.0155 >= 1.5`), **but** MPPI `λ_zero` (`0.3259`) beat `λ_opt` (`0.6856`, `4W/16L`) & `λ_opt` vs `λ_inf` (`0.8621`, `12W/8L`) | `0.99871` / `0.25172` |

---

## 3. `daoli.py audit-trajectory` & Verification Receipts

- **`python3 -B -O tools/daoli.py audit-trajectory experiments/dl-frontiers-robotics-lab/results/daoli_trajectory_ledger.json`:**
  - `overall_certification`: **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
  - `bucket_counts`: **`ARCH_ENFORCED: 1`**, **`ONLINE_REFUTED: 4`** (`P_T1_UNANCHORED_REFUSAL_VIABILITY`, `P_T2_ROPE_PREFIX_SLOT_VIABILITY`, `P_T3_ZERO_KL_RLVR_DIVERSITY`, `P_T4_OPEN_LOOP_CHUNKING_H16`), **`UNREFUTED_WITH_SLACK: 3`** (`P_T2_POST_DECISION_SLOT_VIABILITY`, `P_T3_KL_ENTROPY_FLOOR_DIVERSITY`, `P_T4_CBF_VIABLE_KERNEL`, each `0/20`, `e = 21875/52488`), **`CONE_UNREFUTABLE_BLIND_SPOT: 3`** (`P_BLIND_JL_MIDLAYER_INTENT`, `P_BLIND_RLVR_VERIFIER_ONLY_FIBER_SPLIT`, `P_BLIND_NONSMOOTH_CONTACT_SWITCH`).
- **Unit & Freeze Tests (`PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/dl-frontiers-robotics-lab -p "test_*.py" -v`):** **`4 / 4 OK`** (zero bare `assert`s, zero home paths, zero forbidden market words, live SHA-256 freeze integrity, exact rescore parity, and `daoli` anti-green-light invariants).
- **Freeze Verification (`python3 -B -O experiments/dl-frontiers-robotics-lab/score_lab.py --verify-freeze`):** `freeze_ok = true`, `freeze_spec_sha256 = aae4c73778b2e54bcb3a03c2590785cbb4ce037e74531412a721d3340f6f96aa`:
  - `PROTOCOL.md`: `2afc7e169a348027f18afb07e85fd77da81c8afff1e9190ccc3e4403550ad669`
  - `models.py`: `799c255b38088dc5c03e3f222c2c1442829c7ad37a0e721c2b1d2520c79da0c2`
  - `run_lab.py`: `0c2249fcb6cb9071835f095383d075728c58ff134d99dde76a797a192563d0b9`
  - `score_lab.py`: `d4b24518f088ed6406072be0c4a5365120837a115bc00284d60c1072b5c9bc5e`
