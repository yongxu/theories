# RLHF Proxy-Overoptimization Under Correlated AR(1) Non-Markovian Drift (`OF3`)

Pre-registered empirical companion to **OF3 (`OpenFrontier.NonMarkovRobustness`)** testing whether a complementary pass-through residual witness combined with a **multiplicatively deflated Ville e-process** detects RLHF proxy-Goodharting early under correlated AR(1) non-Markovian drift ($\rho \in \{0.0, 0.75, 0.90\}$), beats equal-budget and rate-matched baselines, and honestly exposes both naive Ville false-alarm failure (`W_CORRELATED_FALSE_ALARM`) and the Rule-2 breakdown boundary where correlated drift exceeds signal (`W_BEYOND_RADIUS`).

## Files

- `PROTOCOL.md` — pre-registered design, mathematical definitions, Dev/Held-Out seed split (`1001..1030` vs `30001..30060`), and 5 falsifiable hypotheses/walls.
- `lab.py` — pure Python stdlib nonlinear residual `tanh` policy (`78` parameters), RLHF/DPO proxy-reward SGD loop, AR(1) drift generator, safety reserve dynamics, and 5 competing arms (`B0_unmonitored`, `B1_scalar_proxy_threshold`, `B2_naive_ville`, `B3_uniform_rate_matched`, `OF3_deflated_passthrough_witness`).
- `run_lab.py` — `-O`-safe deterministic CRN runner supporting `--mode dev`, `--freeze`, and `--mode heldout`.
- `FREEZE-SPEC.json` — pre-registered SHA-256 digests (`PROTOCOL.md`, `lab.py`, `run_lab.py`) and Dev-calibrated constants sealed prior to held-out execution.
- `RESULTS.json` & `RESULTS.md` — held-out results (`N = 60` paired seeds × `8` regimes × `5` arms) and verbatim hypothesis/wall verdicts.
- `trace_ville_audit.json` — exported held-out trajectory audit verified via `tools/daoli.py audit-trajectory`.
- `test_rlhf_drift_lab.py` — `-O`-safe unit tests (parameter parity, finite-difference gradient check, algebraic multiplicative-deflation identity against `VilleEProcess`, supermartingale expectation check, `--jobs` determinism, and seed disjointness).
- `check_rlhf_drift_lab.py` — independent audit verifying SHA-256 freeze integrity, zero threshold leakage, metric re-derivation from `RESULTS.json`, and Rule-2 trajectory audit certification.

## Reproduction (`-O`, Pure Python 3 Stdlib)

```bash
python3 -B -O -m unittest discover -s experiments/rlhf-nonmarkov-drift-lab -p "test_*.py" -v
python3 -B -O experiments/rlhf-nonmarkov-drift-lab/check_rlhf_drift_lab.py
python3 -B -O tools/daoli.py audit-trajectory experiments/rlhf-nonmarkov-drift-lab/trace_ville_audit.json
```
