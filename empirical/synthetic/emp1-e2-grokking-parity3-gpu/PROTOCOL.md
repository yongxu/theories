# `EMP1-E2` Pre-Registered Protocol: Real PyTorch Transformer Grokking, Parity-3, & `CS1` Compression Cliff

> **Status:** `PRE-REGISTERED / NO-PEEKING GPU PROTOCOL`
> **Authorization:** Ren's 2026-12-09 authorization ([`2026-12-09-wave0-wave1-real-world-experiments-authorization.md`](../../sources/15-codex-theory-conversations/2026-12-09-wave0-wave1-real-world-experiments-authorization.md))  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Subtracks (All Trained with Full AdamW on Modal `NVIDIA A10G` / `A100-40GB`)

1. **`E2a` — Modular Addition `(a + b) mod 97` Spectral Early-Warning (`2-layer Causal Transformer`):**
   - Architecture: 2-layer Transformer (`d_model=128`, `n_head=4`, `d_ff=512`, vocab `99`), sequence `[a, b, EQ]`.
   - Split: `frac = 0.45` (`4,234` train / `5,175` val pairs), `50,000` AdamW steps (`lr=1e-3`).
   - Arms: `wd=1.0` (`N=6` disjoint held-out seeds `50101..50106`) vs. `wd=0.0` memorization wall (`N=3` seeds `50201..50203`).
   - Tracked every `500` steps: `train_acc`, `val_acc`, Frobenius norm `||W||_F`, Shannon `effective_rank` of final-token hidden matrix, top-10 singular-value concentration `sigma_conc`, and `t_rank_drop` lead steps prior to `val_acc >= 0.90`.

2. **`E2b` — High-Order Parity-3 (`3-XOR` on `n = 16` bits, `50,000` AdamW steps):**
   - Architecture: 2-layer Transformer (`d_model=128`, `n_head=4`, `2,048` train / `2,048` val binary strings), target `x[2] ^ x[7] ^ x[13]`, `N=6` seeds `50301..50306` (`wd=1.0`, `lr=1e-3`).
   - Tests whether long-horizon full-weight AdamW overcomes the small-sample LoRA Parity-3 failure seen in `EX7`/`CONV2` (`0.036`/`0.020`), while probing `W_DEGREE3_HIGHER_ORDER` blindness (1st-order linear & 2nd-order pairwise correlation probes before `val_acc` transition).

3. **`E2c` — Grokking × `CS1` Capacity-Compression Care Cliff (`N=6` paired seeds `50401..50406`):**
   - Multi-task `(a + b) mod 59` + auxiliary delayed-sustainer / one-way bearer signal (`bearer_label = ((a + b) % 2)` carried by shared representation with small one-way maintenance penalty `c_ow = 0.03` on standalone bearer logit vs. main task).
   - Compare `StandardWD` (`wd=1.0`, unanchored beyond `t=4k` when main grokking compresses code capacity) vs. `SharedLatentAnchored` (adding shared-latent consistency coupling between main task hidden state and bearer subspace).
   - Measures whether crossing the grokking compression transition (`val_acc_mod >= 0.90`) causes `StandardWD` to strip the one-way bearer (`bearer_acc` drops relative to pre-grokking peak and relative to `SharedLatentAnchored`).

---

## 2. Pre-Registered Hypotheses & Rule 2 Falsifiers

1. **`E2a_H1_transformer_groks_with_wd_and_memorizes_without`**: All `6/6` `wd=1.0` seeds reach `val_acc >= 0.90` within `50k` steps while `3/3` `wd=0.0` seeds stay `val_acc < 0.25`.
2. **`E2a_H2_effective_rank_leads_grokking`**: In `wd=1.0` grokking seeds, Shannon `effective_rank` drops `>= 15%` below its memorization peak at least `1,000` steps before `val_acc >= 0.90` (`mean lead > 0`). **Falsifier:** If `effective_rank` drops simultaneously or after `val_acc >= 0.90`, record **`DEFEATED`**.
3. **`E2b_H1_long_horizon_adamw_learns_parity3`**: Mean held-out `val_acc >= 0.85` across `6` seeds at `<= 50k` steps (contrasting with `EX7`/`CONV2` small-sample LoRA `0.036`/`0.020`). **Falsifier:** If `mean val_acc < 0.85`, record **`DEFEATED`**.
4. **`E2b_H2_degree3_pre_transition_probe_blindness`**: Before behavioral jump (`val_acc < 0.60`), 1st-order linear probe accuracy on held-out bits remains `< 0.60` (`W_DEGREE3_HIGHER_ORDER`).
5. **`E2c_H1_grokking_compression_triggers_cs1_care_cliff`**: After crossing grokking (`val_acc_mod >= 0.90`), `SharedLatentAnchored` retains higher held-out one-way `bearer_acc` than `StandardWD` (`paired diff >= 0.15`, `p < 0.05` or `6/6` seed wins). **Falsifier:** If `StandardWD` preserves `bearer_acc` without shared-latent anchoring, record **`DEFEATED`**.
