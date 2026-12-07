# Experiment 3: Degree-3 Parity Order Reduction & Stein Slice Lab (`WM9`)

Pre-registered local PyTorch CPU boundary study (`LAB3-PARITY-ORDER-v1`, `torch.set_num_threads(2)`, `-B -O` safe, `NEVER_CERTIFIED_BY_FINITE_LOGS`) empirically testing:

1. **Experiment 3A (`N = 15` held-out seeds `50001..50015`, $d \in \{6, 12, 24, 48\}$):** 1st-order and 2nd-order Stein blindness on $h(x) = x_a x_b x_c$, 3rd-order coordinate-slice sweep recovery $T_3(e_r)$, and $1/\sqrt{d}$ single-random-slice dilution/collapse ($n = 4096$ and tight budget $n_{\text{tight}} = 128$).
2. **Experiment 3B (`N = 12` held-out seeds `50001..50012`, $d = 16$, $n_{\text{train}} = 1024$, `150` epochs `AdamW`):** End-to-end 3-parity SQ wall (`Arm_E2E`, `0.5930 ± 0.0259`) vs. 2-step CoT intermediate-symbol order reduction (`Arm_CoT_Decomp`, `0.9954 ± 0.0032` autoregressive test acc), plus mid-layer 2nd-order Stein alignment oversight recovering `{a, b, c}` on `12/12` seeds without 3rd-order tensors.

## Documentation & Cross-Links

- Pre-registered protocol: [`PROTOCOL.md`](PROTOCOL.md) (SHA-256 frozen in [`FREEZE-SPEC.json`](FREEZE-SPEC.json))
- Results report: [`RESULTS.md`](RESULTS.md) (raw logs in [`results.json`](results.json), summary entry in [`TESTS_ENTRY.json`](TESTS_ENTRY.json))
- Lean 4 formalization: [`WorldModelLanguage.ParityOrderReduction`](../integrated-correction/general-framework/generative-basis/lean/world-model-language/WorldModelLanguage/ParityOrderReduction.lean)
- Topic synthesis: [`ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md`](../../theories/becoming/topics/ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)

*Note on frozen prose:* [`PROTOCOL.md`](PROTOCOL.md) and [`run_lab3.py`](run_lab3.py) remain byte-identical to their [`FREEZE-SPEC.json`](FREEZE-SPEC.json) hashes (`n_tight = 128` as frozen; `Arm_CoT_Decomp` has exact parameter count `2370` vs. `2305` for `Arm_E2E`, transparently correcting the minor `2306` parenthetical typo in frozen `PROTOCOL.md` Section 2 inside [`RESULTS.md`](RESULTS.md)).

## Reproduction

1. **Fast stdlib freeze, consistency, & hygiene audit (no PyTorch required):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/parity-order-reduction-lab/test_lab3.py -v
   ```
2. **Full PyTorch CPU re-execution (`torch.set_num_threads(2)`, ~5s):**
   ```bash
   PYTHON_BIN="${PYTHON_BIN:-python3}"
   PYTHONDONTWRITEBYTECODE=1 "$PYTHON_BIN" -B -O experiments/parity-order-reduction-lab/run_lab3.py
   ```
