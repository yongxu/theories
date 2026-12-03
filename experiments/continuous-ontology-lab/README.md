# Continuous $\mathbb{R}^{32}$ Neural Ontology Discovery Without Prestated Catalogs (`FB3`, `v2`)

Pre-registered empirical companion (`FB3-CONT-ONTO-v2`) to **FB3 (`FrontierB.ContinuousOntologyDiscovery`, B3 Deep-Water Track C)** testing whether endogenous Gram–Schmidt orthogonal rank-1 feature birth (`birthFeature`) gated by a **drift-deflated Ville e-process** and viability-cone variance threshold (`var_draw`) discovers freshly sampled continuous hidden confounders $v_{\text{hidden}} \in \ker(\Phi_0) \subset \mathbb{R}^{32}$ without any prestated discrete catalog, beats frozen-frame (`Arm0`), fixed-width `m = 4` continual-SGD (`Arm1`), and symmetric ungated blind-expansion (`Arm2`) baselines at equal compute, preserves zero interference on `InFrameSpan Φ_0`, and honestly exposes both uncoupled (`W_UNCOUPLED_ZERO_CORR`) and low-SNR (`W_SUBTHRESHOLD_SNR`) kill walls.

## Files

- `PROTOCOL.md` — pre-registered `FB3-CONT-ONTO-v2` design (with archived `v1` `60001..60050` revision history), continuous $\mathbb{R}^{32}$ environment, viability cone (`ViabilityConeState`), Dev/Held-Out seed split (`1001..1025` vs fresh unseen `80001..80050`), symmetric `Arm2`/`Arm3` non-gating specification, widened fixed-width `m = 4` `Arm1` LR grid, and 4 falsifiable hypotheses/walls.
- `lab.py` — pure Python 3 stdlib simulation kernel (`DIM = 32`, `INIT_DIM = 4`, `T_HORIZON = 60`, `BATCH_SIZE = 32`), zero-leakage `StepObservation` interface, Gram–Schmidt `birth_feature` geometry, shared `_perform_orthogonal_birth` / projected Oja refinement for `Arm2` and `Arm3`, and 4 controlled arms (`Arm0_frozen_frame`, fixed-width `m = 4` `Arm1_unconstrained_sgd`, `Arm2_always_expand`, `Arm3_ville_orthogonal_birth`).
- `run_lab.py` — `-O`-safe deterministic CRN runner supporting `--mode dev`, `--freeze`, and `--mode heldout`.
- `FREEZE-SPEC.json` — pre-registered SHA-256 digests (`PROTOCOL.md`, `lab.py`, `run_lab.py`), model constants, and Dev-calibrated constants (`eta_def = 0.04`, interior optimum `arm1_lr = 0.14`) sealed prior to held-out execution.
- `RESULTS.json` & `RESULTS.md` — single-shot `v2` held-out results (`N = 50` fresh unseen paired seeds `80001..80050` × `4` regimes × `4` arms = `800` episodes, `32.16s` single-threaded) including discovered-feature `Feature Cos`, `Off-Span Ctrl Cos`, and `Frame Capture`, with unmodified verdicts.
- `trace_ville_audit.json` — exported held-out seed `80001` trajectory audit verified via `tools/daoli.py audit-trajectory` (`NEVER_CERTIFIED_BY_FINITE_LOGS`, all 4 Rule-2 buckets exercised, `refuted_before_collapse = True`, exact dyadic `ville_bound_holds = True`).
- `test_continuous_ontology_lab.py` — `-O`-safe unit tests (including live altered-`SeedBaseStream` `test_no_hidden_direction_leakage`, `test_arm2_arm3_non_gating_symmetry`, `test_orthogonal_zero_interference`, finite-difference gradient check, exact `VilleEProcess` algebraic identity, and `--jobs` parity).
- `check_continuous_ontology_lab.py` — independent `-O`-safe verifier checking SHA-256 freeze integrity, `model_constants` parity, zero threshold leakage via Dev re-calibration, full 50-seed (`jobs=1`) 800-row held-out replay + `dev_summary` replay, exact `RESULTS.md`/`trace_ville_audit.json` parity, worktree Lean declaration existence for every cited `lean_ref`, and Rule-2 trajectory audit certification (`ville_bound_holds` and `refuted_before_collapse`).

## Reproduction (`-O`, Pure Python 3 Stdlib)

```bash
python3 -B -O -m unittest discover -s experiments/continuous-ontology-lab -p "test_*.py" -v
python3 -B -O experiments/continuous-ontology-lab/check_continuous_ontology_lab.py
python3 -B -O tools/daoli.py audit-trajectory experiments/continuous-ontology-lab/trace_ville_audit.json
```
