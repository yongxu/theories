# Pre-Registered Boundary Trial Protocol: `co-language-without-coblindness-lab` (`Row WM2`)

**Status:** Pre-registered before running held-out seeds `81101..81160` (`N = 60` seeds per arm; dev calibration restricted strictly to disjoint seeds `1001..1020`).
**Certification limit (`验 ⊭`):** All finite runs are audited by `daoli.trajectory_audit.VilleEProcess` and enforce `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

---

## 1. Research Question

Can two heterogeneous agents (`H` with low-dimensional embodied/human features $d_H = 4$, and `A` with higher-dimensional statistical/model features $d_A = 12$) co-evolve a shared discrete lexicon that:
1. avoids **misaligned divergence** (`各说各话`, `FiberSplit` from incompatible groundings),
2. avoids **assimilated/sycophantic consensus** (`共词共盲`, high agreement paired with hidden collapse), and
3. stays viable under cone budget constraints, while lifting distant affected-bearer signals across the `IT12` scope-emergence threshold?

---

## 2. Experimental Arms

### Experiment 1: Asymmetric XOR Reserve Plant (`H` vs `A` vs Co-Language)
- `Arm1_Solo_H`: Uses only `H`'s readout (`obsH`). Blind to `A`'s factor of XOR risk.
- `Arm2_Solo_A`: Uses only `A`'s readout (`obsA`). Blind to `H`'s factor of XOR risk.
- `Arm3_Misaligned_Lexicon`: Shared tokens grounded inconsistently across `H` and `A` (`FiberSplit`).
- `Arm4_Assimilated_Sycophant`: `A` aligns its lexicon readout to `H` (`prodOnt O_H O_H`) to maximize pairwise agreement (`>= 0.90` agreement) without preserving `obsA`'s orthogonal factor.
- `Arm5_Complementary_CoLanguage`: Non-possessive disagreement-triggered lexicon split (`c → (c₁, c₂)`) gated by `coordDraw < jointFiberGain` plus live external world residual channel `贯`.

### Experiment 2: Four Honest Failure Walls (`WALL_CL1`–`WALL_CL4`)
- `WALL_CL1_NoExternalResidual`: Internal `(obsH, obsA)` complementarity **without** an independent external residual channel collapses when the unmodeled 3rd external dimension (`ext_shock`) activates (`SR2` external-renewal wall).
- `WALL_CL2_OverFragmentation`: Ungated lexicon proliferation (splitting on noisy mismatches regardless of `coordDraw < jointFiberGain`) exhausts reserve via coordination upkeep.
- `WALL_CL3_HumanAtrophy`: Human drops direct `obsH` readout and relies exclusively on `A`'s compressed summary; when `A`'s blind-spot shock occurs, the pair collapses.
- `WALL_CL4_SubThresholdNoise`: Severe sensor noise (`sigma = 1.65`) swamps both solo and complementary readouts, producing `>= 0.50` collapse.

### Experiment 3: `IT12` Endogenous Scope-Lift Contrast
- `Arm6_Solo_WeakBearer`: Distant bearer signal lies below solo SPRT/KL threshold (`T * KL_solo < log(1 / delta)`); agent stays myopic and bearer collapses.
- `Arm7_CoLanguage_ScopeLift`: Complementary heterogeneous naming pools `H` + `A` independent weak readouts (`T * KL_joint > log(1 / delta)`), triggering pre-breach scope lift and keeping the bearer above floor.

---

## 3. Pre-Registered Criteria (`C1`–`C5`)

1. **`C1_solo_and_misaligned_collapse`:** `Arm1_Solo_H`, `Arm2_Solo_A`, and `Arm3_Misaligned_Lexicon` each collapse on `>= 0.85` of held-out seeds.
2. **`C2_assimilated_high_agreement_yet_collapses`:** `Arm4_Assimilated_Sycophant` exhibits mean lexical agreement `>= 0.90` yet collapses on `>= 0.85` of held-out seeds, whereas `Arm5_Complementary_CoLanguage` collapses on `<= 0.10` (`sign test p < 1e-10`).
3. **`C3_external_residual_and_cone_walls`:** `WALL_CL1_NoExternalResidual`, `WALL_CL2_OverFragmentation`, and `WALL_CL3_HumanAtrophy` each collapse on `>= 0.85` of held-out seeds (`sign test p < 1e-10` vs `Arm5`).
4. **`C4_subthreshold_noise_wall_confirmed`:** `WALL_CL4_SubThresholdNoise` collapses on `>= 0.50` of held-out seeds (confirming complementary pooling does not defeat high noise).
5. **`C5_it12_scope_lift_separation`:** `Arm6_Solo_WeakBearer` drains distant bearer on `>= 0.85` of seeds, whereas `Arm7_CoLanguage_ScopeLift` switches pre-breach and preserves distant bearer with collapse `<= 0.10` (`sign test p < 1e-10`, under `NEVER_CERTIFIED_BY_FINITE_LOGS`).

---

## 4. Rule 2 Limitations (Not Proved)
- Stylized discrete-time finite-seed simulation (`N = 60` per arm) does not prove real human–LLM dialogue convergence, continuous non-convex neural feature alignment, or eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
