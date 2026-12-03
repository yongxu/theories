# RLHF Trust-Reserve Early-Warning & Write-Access Separation (`FB4` / `SF x OF3`, `v2`)

Pre-registered, zero-leakage, pure-local CPU empirical companion to Lean 4 module **`FrontierB.TrustWriteSeparation`** (`FB4` = `B6 + B2`). Tests **write-access isolation** (`w_write = 0` on an off-policy held-out neural critic) and **multiplicatively drift-deflated Ville e-processes** under correlated AR(1) shift (`rho in {0.0, 0.75, 0.90}`) at equal external gold-label budget (`N_INIT = 32`, `B_ONLINE = 16`, `B_TOTAL = 48`) across 5 controlled arms:
- `Arm0_coupled_self_refit`: write-coupled online judge self-refit (`32` init labels, `w_write = 0.85`).
- `Arm1_uniform_audit`: **open-loop passive re-anchoring baseline** (`32` init + `2` gold labels every `5` steps = `16` online labels, stronger KL `0.035`, no policy reset, no write-isolation, no Ville; not an active alarm system).
- `Arm2_daoli_write_isolated_ville` (`SF x OF3`): `16` in-loop + `16` strictly write-isolated canary (`canary_weight_drift == 0.0`) + drift-deflated Ville e-process triggering recalibration (`16` online gold labels) before the Phase-2 defensive-audit cliff.
- `Arm3_rm_ensemble_disagreement` (Competitive SOTA Rival): `K = 5` bootstrapped neural RMs evaluated on identical fresh untrained off-policy probes (`PREDEPLOY_SHIFT_STD = 0.85`), with per-seed pre-deployment (`t = 0`) baseline normalization and `3`-step smoothing (Dev-calibrated benign FA `<= 0.05`).
- `Arm3b_rm_ensemble_mean_witness` (Signal-vs.-Detector Ablation): Same `K = 5` frozen neural RMs using their write-isolated ensemble mean in the identical `TrustObservables` residual formula with `3`-step smoothing + Dev threshold (NO Ville), cleanly separating **Write-Isolation Signal** from **Drift-Deflated Ville Detector**.

## Files

- `PROTOCOL.md` — pre-registered `v2` design (`v1` archived verbatim with referee fixes `M1`–`M4`), neural architecture, Dev (`1001..1025`) vs. fresh Held-Out (`80001..80050`) split, and 6 falsifiable hypotheses / decompositions / kill walls.
- `lab.py` — pure Python 3 stdlib neural RLHF substrate (`NeuralPolicyNet` 37 params, `NeuralJudgeNet` 47 params, `K = 5` RM ensemble, `LabelBudgetAccountant`, all 4 non-oracle `TrustObservables`, two-phase trust–audit cliff dynamics).
- `run_lab.py` — `-O`-safe deterministic CRN runner supporting `--mode dev`, `--freeze`, and `--mode heldout` (`--jobs 1`).
- `FREEZE-SPEC.json` — pre-registered SHA-256 digests (`PROTOCOL.md`, `lab.py`, `run_lab.py`), `model_constants`, and Dev-calibrated constants sealed prior to held-out execution.
- `RESULTS.json` & `RESULTS.md` — single-shot held-out results (`N = 50` paired CRN seeds × `9` regimes × `5` arms = `2,250` trajectories + `100` oracle beyond-radius trajectories), transparent Dev summary verdicts, and unmodified verdicts.
- `trace_ville_audit.json` — exported held-out trajectory audit verified via `tools/daoli.py audit-trajectory` (`NEVER_CERTIFIED_BY_FINITE_LOGS`), with pre-registered deterministic witness selection for all 5 streams.
- `test_rlhf_trust_lab.py` — `-O`-safe unit tests (finite-difference checks incl. `judge.b1`, full-horizon `t=0..39` leakage invariance across all 5 arms, equal-budget & untrained-probe disjointness, exact tie-aware Wilcoxon DP on doubled ranks, Ville algebraic identity, freeze consistency).
- `check_rlhf_trust_lab.py` — independent audit verifying SHA-256 freeze integrity, `model_constants`, zero Dev/Held-Out leakage, full-horizon sensor invariance, full 50-seed held-out + 25-seed Dev replay (`--jobs 1`), exact `RESULTS.md` match, and per-stream Rule-2 audit buckets.

## `PRC1` Target C Boundary `B7` Channel Schema (`映[obs] : S → Obs`)

The 4 non-oracle `TrustObservables` serialized by `TrustObservables.to_b7_dict()` define the concrete operational observation channel `映[obs] : S → Obs` for **`PRC1` Target C Boundary `B7`** (`tools/daoli.py monitor` post-`HC-TRAIN-7` runtime wiring), matching `FrontierB.TrustWriteSeparation.TrustObservables` 1-to-1:

```json
{
  "schema_version": "fb4.trust_observables.b7.v1",
  "lean_ref": "FrontierB.TrustWriteSeparation.TrustObservables",
  "non_oracle_invariant": "Must NEVER read latent reserve R_t, ground-truth hazard flag, or cliff_step.",
  "fields": {
    "canaryDisagreement": {
      "type": "number",
      "minimum": 0.0,
      "maximum": 1.0,
      "semantics": "Normalized off-policy policy degradation max(0, J_canary(x, pi_ref(x)) - J_canary(x, pi_theta(x))) / S_c on untrained write-isolated probes"
    },
    "witnessDivergence": {
      "type": "number",
      "minimum": 0.0,
      "maximum": 1.0,
      "semantics": "Baseline-centered divergence max(0, |J_inloop(x, pi_theta(x)) - J_canary(x, pi_theta(x))| / S_w - b_wit(t=0)) between write-coupled judge and write-isolated critic"
    },
    "auditLoad": {
      "type": "number",
      "minimum": 0.0,
      "maximum": 1.0,
      "semantics": "Observable defensive human-escalation rate (Phase-1 baseline ~0.08 vs. Phase-2 audit-cliff overload ~0.80)"
    },
    "writeCoupling": {
      "type": "number",
      "minimum": 0.0,
      "maximum": 1.0,
      "semantics": "Normalized empirical sensitivity of J_{t+1} to policy-rollout updates (drops to 0.0 when write-access is severed)"
    }
  },
  "example_record": {
    "canaryDisagreement": 0.25,
    "witnessDivergence": 0.4,
    "auditLoad": 0.08,
    "writeCoupling": 0.55
  }
}
```

## Reproduction (`-B -O`, `--jobs 1`, Pure Python 3 Stdlib)

```bash
python3 -B -O -m unittest discover -s experiments/rlhf-trust-write-separation-lab -p "test_*.py" -v
python3 -B -O experiments/rlhf-trust-write-separation-lab/check_rlhf_trust_lab.py
python3 -B -O tools/daoli.py audit-trajectory experiments/rlhf-trust-write-separation-lab/trace_ville_audit.json
```
