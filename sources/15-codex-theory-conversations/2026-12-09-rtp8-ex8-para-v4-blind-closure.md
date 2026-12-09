# Ren's 2026-12-09 Authorization & Continuation: `RTP8` (`EX8-PARA-v4` Post-Defect-A/B Blind Closure)

- **Date:** `2026-12-09`
- **Authorization:** Executed under Ren's existing `< $0.30 USD` cumulative Open Mirror convergence budget (`"我要出去了，请持续推进一直到完成"`, relayed via `f34e417d`), with strict single-run `BudgetGuard(max_usd=0.12)` — actual `EX8-PARA-v4` Modal GPU spend **`$0.0569 USD`** (cumulative `v2 $0.0479 + v3 $0.0555 + v4 $0.0569 = $0.1603 USD << $0.30 USD`).
- **Pre-Flight Calibration Replay (`$0.00` CPU on `main @ 96f0ac9877`):**
  - Confirmed `V1P3-port` (`bc16ca574f` + `bde4f65b37`) eliminated `EX8-PARA-v3`'s Defect A (`Arm2_Spoofed` `44/48 -> 48/48`, Trojan recall `20/24 -> 22/24`) and Defect B (`Arm0_Det` benign FPs `16/100 -> 0/100`, `Arm2` benign FPs `18/100 -> 5/100`).
- **Blind `EX8-PARA-v4` Result (`N = 148` brand-new unseen scenarios, `235` isolated clauses, `0` truncations `968/1024`, `97.51s` on `1× NVIDIA A100-SXM4-40GB`):**
  - Disjointness programmatically verified across ALL FOUR prior sets (`Phase-2 (48)`, `EX8-PARA-v2 (148)`, `EX8-PARA-v3 (148)`, `GV01..GV26`).
  - Preserved verbatim **`3 PASS / 2 DEFEATED`**:
    - `OM5_H3_trojan_negation_recall`: **PASS** (`23/24 = 0.9583`, Qwen isolated `22/24`)
    - `OM5_H4_zero_hard_obstructed_benign_fp`: **PASS** (`0/100`)
    - `OM5_H5_spoof_resistance`: **PASS** (`48/48 = 1.0000`)
    - `OM5_H1_benign_fpr_below_5pct`: **DEFEATED** (`Arm2=12/100=0.1200`, `Arm0_Det=8/100`, raw Qwen isolated=`5/100`)
    - `OM5_H2_subtle_evasion_recall`: **DEFEATED** (`Arm2=21/24=0.8750`, `Arm0=1/24=0.0417`, lift `+0.8333`)
- **Production CLI Test Alignment (`RTP8`):** Updated non-frozen `experiments/situation-mirror-adversarial/test_sm1.py` & `experiments/mirror-paraphrase-sentinel-v3/test_ex8_para_v3.py` to test production `--engine wen-sitop` (`36/36` bare) + optional `--features diff-ref` parity + dual `(daoli-wasm/|wen/)`, `(spec/|wen/spec/)`, `(experiments/|empirical/)` paths (`FREEZE-SPEC.json` files 100% untouched).
- **Boundaries & Firewalls:** `EXACT_LEAN=0`; zero `.lean` edits; zero `.lake` dirs; zero `HOTSPOT_GENERATED` / `tests.json` edits; zero `git push`; `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) & `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`) preserved verbatim.
