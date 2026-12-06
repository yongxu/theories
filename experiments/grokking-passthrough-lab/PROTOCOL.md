# Pre-Registered Protocol: Grokking (`DL-08`) × Orthogonal Rule Shift × Residual Pass-Through (`TC1-STAGE1-GROK-PT-v1`)

This protocol freezes the modular-arithmetic grokking environment (Gromov 2023 quadratic activation $\phi(z)=z^2$), two-phase orthogonal rule-shift schedule with independent background channels, four controlled arms, Dev calibration (`DEV_SEEDS = 101..103`), disjoint held-out seeds (`HELDOUT_SEEDS = 30001..30010`), and Rule-2 falsifiable hypotheses and honest cadence walls for **Deep-Water Track C Stage 1 (`TC1`)**.

## 1. Scientific Question (`DL-08` × `贯` Pass-Through)

When a neural network undergoes **Grokking** (weight-decay-driven phase transition from high-complexity memorization to compact generalizing circuits on task $T_1$), does aggressive compression sever causal pass-through (`贯`) of unused orthogonal input channels (`w_c_rel_norm_pre_shift -> 0`), impairing adaptation when an orthogonal task $T_2$ turns active in Phase 2? And does a **Split-Residual Gated Recruitment** architecture (`Arm3`) preserve both $T_1$ retention (`AnchorPullback`, including minimum retention across Phase 2) and rapid $T_2$ emergence without losing to plain residual networks?

## 2. Two-Phase Modular Addition Environment

- **Prime modulus:** $p = 23$ (`INPUT_DIM = 3p = 69`, `NUM_CLASSES = 23`).
- **Independent channel splits (preventing Phase-1 `c`-shortcut memorization):**
  - Partition $\mathbb{Z}_{23} \times \mathbb{Z}_{23}$ for $(a, b)$ into disjoint `50%` `train_ab` (`264` pairs) and `50%` `val_ab` (`265` pairs).
  - Independently partition $\mathbb{Z}_{23} \times \mathbb{Z}_{23}$ for $(a, c)$ into disjoint `50%` `train_ac` (`264` pairs) and `50%` `val_ac` (`265` pairs).
  - During Phase 1, each step draws fresh deterministic random background `c` for `train_ab` so `c` cannot act as a memorization key for $(a+b) \bmod 23$. During Phase 2, Task 1 uses `train_ab` with fresh random `c`, and Task 2 uses `train_ac` with fresh random `b`. Evaluation uses fixed seeded `val_ab` (with fixed random `c`) and `val_ac` (with fixed random `b`).
- **Input representation:** $x = [\mathrm{one\_hot}(a),\, \mathrm{one\_hot}(b),\, \mathrm{one\_hot}(c)] \in \mathbb{R}^{69}$.
- **Phase 1 ($T_1 = 1500$ full-batch AdamW steps, `lr = 1e-2`, `betas = (0.9, 0.98)`):** Train on Head 1 ($y_1 = (a + b) \bmod 23$) only; record `T1_grok_val_acc`, `T1_grok_step` (first step $\ge 0.95$), and `w_c_rel_norm_pre_shift` $= \|W_c\|_F / \|W_{ab}\|_F$.
- **Phase 2 (orthogonal rule shift + retention):** Train jointly on Head 1 ($y_1 = (a + b) \bmod 23$) and Head 2 ($y_2 = (a + c) \bmod 23$). Record `T1_retention_val_acc`, `T1_min_retention_during_p2` (minimum Task-1 val acc across Phase 2), `T2_post_shift_val_acc`, `joint_val_acc = min(T1_retention_val_acc, T2_post_shift_val_acc)`, and `T2_grok_step`.

### Two Regimes

1. **`R_GROK_SHIFT`:** Full Phase 1 ($T_1 = 1500$) + full Phase 2 ($T_2 = 1500$).
2. **`W_SUBCADENCE_SHIFT` (Honest `PacedStock` Cadence Wall):** Same Phase 1 ($T_1 = 1500$), followed by truncated Phase 2 ($T_{2,\text{short}} = 60$ steps), strictly below the minimum grokking cadence.

## 3. Four Controlled Arms (Equal Hidden Width Budget `H_total = 128`, Quadratic $\phi(z) = z^2$, CPU `torch.set_num_threads(2)`)

1. **`Arm0_PlainMLP_HighWD`:** 1-hidden-layer quadratic MLP (`h = (fc1(x))^2`, `H = 128`, `bias = False`), AdamW `wd = 1.0`.
2. **`Arm1_PlainMLP_LowWD`:** Identical quadratic MLP (`H = 128`, `bias = False`), AdamW `wd = 0.0` (memorization without grokking control).
3. **`Arm2_ResNet_Standard`:** 2-block quadratic residual MLP (`h_1 = (fc_in(x))^2`, `h_2 = h_1 + res_b((res_a(h_1))^2) + skip_x(x)`, `H = 128`, `bias = False`), uniform AdamW `wd = 1.0`.
4. **`Arm3_SplitResidual_GatedRecruit` (Ours):** Dual-track `64 + 64 = 128` quadratic architecture (`bias = False`):
   - Concept branch (`H_concept = 64`, `wd = 1.0`) trained on Head 1 in Phase 1;
   - Dormant residual branch (`H_dormant = 64`) held decoupled (`zero` output gate, `wd = 0.0`) until an anytime drift-deflated Ville e-process monitoring Phase-2 Head-2 surprise crosses $1/\alpha = 20$; upon trigger, `H_dormant` activates with fresh Kaiming initialization + `wd = 1.0` feeding Head 2 while `H_concept` + Head 1 parameters are anchor-locked (`AnchorPullback`, zero LR) to preserve `T1_retention` without forgetting.

## 4. Seed Split & Pre-Registered Verdicts (`N = 10` Held-Out)

- **Dev seeds:** `101..103` ($N = 3$) used strictly prior to `FREEZE-SPEC.json`.
- **Held-out seeds:** `30001..30010` ($N = 10$, strictly disjoint).
- **Pre-registered hypotheses & walls (verdicts preserved verbatim):**
  1. `H1_phase1_grokking_and_passthrough_severing`: On `R_GROK_SHIFT`, `Arm0` and `Arm3` both achieve mean `T1_grok_val_acc >= 0.95`, strictly beating `Arm1` (`p < 0.01`), AND `Arm0` shows severe pass-through shrinkage (`mean w_c_rel_norm_pre_shift < 0.15`).
  2. `H2_post_shift_retention_and_emergence`: On `R_GROK_SHIFT`, `Arm3` achieves mean `joint_val_acc >= 0.90`, beating `Arm0` and `Arm1` (`one-sided sign test p < 0.01`), alongside unmodified paired comparisons of `Arm3` vs `Arm2_ResNet_Standard` on `joint_val_acc` and `T1_min_retention_during_p2`.
  3. `W_SUBCADENCE_SHIFT`: On `W_SUBCADENCE_SHIFT`, ALL four arms fail to grok $T_2$ (`mean T2_post_shift_val_acc <= 0.35`, `joint_pass_rate <= 0.10`).
