# SLB7 Frontier Dynamics Lab (`AdamW` + `Pre-RMSNorm`, Metastability + RLVR, & Abbe Staircase)

*Strictly local CPU PyTorch execution (`AGENTS.md` Rule 7, `torch.set_num_threads(2)`, `$0.00` compute, zero network calls).*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.

## What this directory tests

This pre-registered prospective lab confronts five counter-intuitive predictions derived from `StatisticalLearningBounds.AdamWLayerNormResidualDynamics`, `StatisticalLearningBounds.DiscreteMetastabilityAndStaircase`, `StatisticalLearningBounds.LoRATangentAndNonlinearAblation`, and `StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1` under SHA-256 freeze ([`FREEZE-SPEC.json`](FREEZE-SPEC.json), calibration seeds `301..305`, disjoint held-out seeds `40001..40012`, `n = 12` per arm):

- **Track 1 (`H1`):** Optimizer-driven `SGD` ($L_2$) vs `AdamW` ($L_\infty$) bidirectional `CS1` care-cliff reversal on an identical dataset (`d = 8`), plus shared-latent coupling immunity.
- **Track 2 (`H2`):** Decoupled `AdamW` + `Pre-RMSNorm` rotational equilibrium ($\eta_{\text{eff}} \propto \sqrt{\eta\lambda(2 - \eta\lambda)}$), exponential decay of LoRA Gram imbalance (`BᵀB - AAᵀ`) vs `SGD(wd=0)` conservation & norm inflation, and depth-3 rank-1 residual LoRA breaking the single-layer $2r = 2$ rank ceiling.
- **Track 3 (`H3`):** End-to-end AdamW-trained nonlinear ReLU conjunctive deception networks exhibiting Rank-1 mean-difference ablation backlash vs clean Rank-2 class-contrast subspace erasure.
- **Track 4 (`H4`):** Discrete Langevin-SGD Freidlin–Wentzell exponential barrier scaling across $\beta \in \{3, 4, 5, 6\}$, finite-horizon (`T = 80`) metastable false-safety blindness, and RLVR verifier-tilt barrier collapse under `100%` verifier `FiberSplit`.
- **Track 5 (`H5`):** Identical 2-layer ReLU MLPs (`n = 16` bits, matching `EMP1-E2b`) on pure `3-XOR` (`leap = 3`) vs staircase-augmented `3-XOR` (`leap = 1` per stage), plus pre-transition degree-1 linear probe blindness.

## Files

- [`PROTOCOL.md`](PROTOCOL.md): SHA-256 frozen pre-registered protocol (`H1`–`H5`, `α_bonf = 0.01`, falsifiers).
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): pre-run SHA-256 lock over `PROTOCOL.md`, `models.py`, `run_lab.py`, and `score_lab.py`.
- [`models.py`](models.py): PyTorch CPU models and trial runners (`torch.set_num_threads(2)`).
- [`run_lab.py`](run_lab.py): deterministic `calibrate`, `freeze`, and single-shot `heldout` runner.
- [`score_lab.py`](score_lab.py): pure-stdlib `-B -O -W error` freeze verifier and deterministic scorer (no PyTorch import).
- [`test_lab.py`](test_lab.py): pure-stdlib `-B -O -W error` AST/hygiene/scorer/freeze-integrity unit tests.
- [`RESULTS.md`](RESULTS.md): failures-first verbatim held-out results (`3 / 5 PASS`, `2 / 5 DEFEATED`).
- [`results/heldout_results.json`](results/heldout_results.json): raw held-out cohort outputs (`12` seeds × `5` tracks).

## Reproduce

1. **Pure-stdlib verification & re-scoring (no PyTorch required):**
   ```sh
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/slb7-frontier-dynamics-lab -p "test_*.py" -v
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/slb7-frontier-dynamics-lab/score_lab.py --verify-freeze
   ```
2. **Full held-out PyTorch CPU re-execution (`torch.set_num_threads(2)`):**
   ```sh
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/slb7-frontier-dynamics-lab/run_lab.py heldout
   ```
