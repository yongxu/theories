# Stage 0: Nonlinear Stein & Interventional Continuous Concept Emergence (`TC1`)

Pre-registered empirical lab (`TC1-STAGE0-NL-CRL-v1`, pure Python 3 stdlib, `-B -O` safe) testing genuine **nonlinear, rotation-invariant continuous concept emergence without any prestated catalog or sensor menu**, strictly beyond linear `FB3` ([`experiments/continuous-ontology-lab/`](../continuous-ontology-lab/README.md)).

## Files

- [`PROTOCOL.md`](PROTOCOL.md) — frozen `TC1-STAGE0-NL-CRL-v1` protocol, $\mathbb{R}^{16}$ bilinear/cubic environment, 5 regimes, 5 equal-compute arms, and Dev/Held-Out seed split.
- [`lab.py`](lab.py) — pure Python 3 stdlib simulation kernel (zero-leakage `StepObservation`, online covariance whitening in $\ker(\Phi_0)$, split-half 2nd-order Stein tensor, symmetric Jacobi eigendecomposition, drift-deflated Ville gate).
- [`run_lab.py`](run_lab.py) — deterministic `--mode dev`, `--freeze`, and single-shot `--mode heldout` runner.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json) — SHA-256 pre-registered manifest sealed prior to held-out execution.
- [`RESULTS.json`](RESULTS.json) & [`RESULTS.md`](RESULTS.md) — held-out results (`N = 50` unseen seeds `90001..90050`) preserving all verdicts unmodified.
- [`trace_ville_audit.json`](trace_ville_audit.json) — trajectory audit verified with `tools/daoli.py audit-trajectory` (via [`export_trace_audit.py`](export_trace_audit.py), a post-freeze audit adapter normalizing `bet_fraction = round(lambda_eff * mu0, 8)` to match `trajectory_audit.run_bounded_mean_bet` without touching any SHA-256 frozen file).
- [`test_nonlinear_concept_lab.py`](test_nonlinear_concept_lab.py) & [`check_nonlinear_concept_lab.py`](check_nonlinear_concept_lab.py) — `-B -O` unit tests and full deterministic replay verifier.

## Reproduction

```bash
python3 -B -O -m unittest discover -s experiments/nonlinear-concept-emergence-lab -p "test_*.py" -v
python3 -B -O experiments/nonlinear-concept-emergence-lab/check_nonlinear_concept_lab.py
python3 -B -O tools/daoli.py audit-trajectory experiments/nonlinear-concept-emergence-lab/trace_ville_audit.json
```
