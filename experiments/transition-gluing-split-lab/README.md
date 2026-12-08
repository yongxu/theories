# Transition-Gluing Split, Stabilization Illusion, Codimension Routing & Pinch-Off Lab (`LAB-TGS-v1`)

Pre-registered local NumPy/PyTorch CPU study (`torch.set_num_threads(2)`, `-B -O` safe, `$0` paid compute, `37.425s` total runtime, `NEVER_CERTIFIED_BY_FINITE_LOGS`) empirically grounding the structural mechanisms audited from SPC4:

1. **Experiment 1 — Transition-Gluing Split & Paired Commutator Probe (`N = 12` seeds `60001..60012`):** Two nonlinear flows on $\mathbb{R}^8$ sharing an exact state-level diffeomorphism and blind static/linear/abelian probes (`AUC = 0.503–0.517`) are cleanly separated by paired opposite-orientation commutator loops (`AUC = 0.9033 ± 0.0089`, `12/12` wins, `p = 0.000244`), with explicit collapse walls under high noise (`W1a`, `AUC = 0.5103`) and aliased axes (`W1b`, `AUC = 0.5136`).
2. **Experiment 2 — Stabilization Illusion vs. Embodied Scars & Codimension Routing (`N = 8` seeds `61001..61008`):**
   - **2a:** Finite embodied width (`W = 12`) retains an irreversible surface scar (`0.1888 ± 0.0659` excess MSE) under same-class clean fine-tuning, while stabilized width (`W = 128`) masks the scar on surface loss (`0.0438 ± 0.0111`) yet retains `2.54×` elevated conflict-coordinate sensitivity (`8/8`, `p = 0.003906`).
   - **2b:** At `W = 16`, `K = 3` codimension routing cuts the 1D linear barrier `24.8×` (`0.8904 -> 0.0360`, `peak = 0.0758`, `8/8` wins), while severe capacity crunch (`W = 2`) hits an honest routing wall (`peak = 0.3330`, `8/8` fail `<= 0.12`).
3. **Experiment 3 — Closed-Finite Unattained Optimum & Pinch-Off Wall (`N = 8` seeds `62001..62008`):** Driving nominal proxy defect toward zero (`min = 0.0441`) pinches off 5th-percentile headroom (`0.7003 -> 0.0430`), triggers an `84.85×` controller Jacobian blow-up, and produces an interior U-shaped perturbed optimum at `beta* = 8.0` (`0.1118` vs `0.1160` at `beta = 120.0`).

## Files

- [`DESIGN.md`](DESIGN.md): Frozen pre-registered protocol, quantitative hypotheses, statistical tests, and falsifier walls (`LAB-TGS-v1`).
- [`run_lab.py`](run_lab.py): Pure CPU NumPy/PyTorch runner (`-B -O` safe, `DESIGN.md` SHA-256 verified at runtime).
- [`RESULTS.json`](RESULTS.json): Held-out per-seed telemetry, aggregate metrics, SHA-256 digests, and verbatim verdicts.
- [`RESULTS.md`](RESULTS.md): Exact numerical report, tables, statistical tests, and open boundaries (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
- [`test_lab.py`](test_lab.py): Fast pure-stdlib unittest suite (`-B -O -W error` safe).

## Reproduction

1. **Fast pure-stdlib freeze, schema, consistency, & hygiene audit (no PyTorch required):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/transition-gluing-split-lab/test_lab.py -v
   ```
2. **Full NumPy/PyTorch CPU re-execution (`~37s`, `torch.set_num_threads(2)`):**
   ```bash
   PYTHON_BIN="${PYTHON_BIN:-python3}"
   PYTHONDONTWRITEBYTECODE=1 "$PYTHON_BIN" -B -O experiments/transition-gluing-split-lab/run_lab.py
   ```
