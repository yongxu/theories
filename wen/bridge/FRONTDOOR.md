# Adversarial Dual-Projection Front-Door & Online $\ker(\pi_{\text{model}})$ Monitor

Python 3.11+ with no third-party packages, plus Node to run the WASM module (`-B -O`-safe, zero `assert`, zero `float`, exact `fractions.Fraction` / integer arithmetic) connecting Chinese & English claims and live empirical trajectories directly to `daoli-core` WASM (`run_prc3_audit` and `run_fb4_monitor`).

## 1. Architecture & Firewall Discipline

1. **Untrusted Proposer + Deterministic Referee (`frontdoor.py`):**
   - `parse_claim_clauses` & `parse_claim_to_envelope`: normalizes Chinese (`前提/因为/所以/然而/除非/应当`) and English (`if/because/therefore/however/unless/ought`) multi-step claims into canonical `prc3-projection-audit-v1` envelopes (`situational_audit` or `discourse_chain_audit`).
   - `audit_and_expose_hidden_premises`: invokes `daoli-core` WASM (`run_prc3_audit`) as deterministic referee.
     - On a Type I fiber split (`SITUATIONAL_TYPE_1_PREMISE`), emits a structured widening prompt naming the exact `SEPARATING_ESSENTIAL` premise(s) and separating variable(s) from $\ker(\pi_{\text{lang}})$.
     - On `SEAM_LEAK` / `SEAM_DEFICIT_ONLY`, names the missing seam premise(s) between adjacent steps.
     - On `UNSCOPED_CONTRADICTION`, names the missing separating `gate_expr` across a `however` / `unless` turn.
     - On `FIREWALL2_SMUGGLING_TURN`, halts verbal refinement at `WALL_FIREWALL2_PARAM_INDEP` (`ParamIndep.not_entails`).
     - When re-exposure resolves the issue on the bounded carrier, returns `WALL_FIREWALL1_FINITE_PREFIX` (`UNDECIDED_BOUNDED` or `WITNESS_FOUND`, `eternal_valid_claimed=False`) — never eternal `VALID`.

2. **Online Trajectory & $\ker(\pi_{\text{model}})$ Monitor (`online_monitor.py`):**
   - `OnlineTrajectoryMonitor`: composes exact-rational `run_fb4_monitor` (Ville e-process + 4-observable pointwise bounds) with `PRC3` two-projection `situation_confrontation` (`run_prc3_audit`).
   - Classifies every step and trajectory outcome cleanly into the four wall regimes:
     - **Passing prefix:** `WALL_FIREWALL1_FINITE_PREFIX` (`ATTRIBUTION_CONSISTENT_NOT_ETERNAL`, never `VALID`).
     - **Hidden verbal premise failed:** `ATTRIBUTION_KER_PI_LANG` (actionable verbal widening demand).
     - **Model fiber collapse:** `WALL_MODEL_FIBER_COLLAPSE` when all formal premises and the model conclusion hold while reality fails, **with** a two-world equal-model-image opposite-outcome witness; halts verbal refinement and demands $\pi_{\text{model}}$ observable-interface widening referencing `Dao.Core.Communication.ProjectionAudit.modelFiberSplitRefutesEveryVerbalRefinement`.
     - **Ville threshold crossed:** `WALL_VILLE_THRESHOLD_CROSSED` with exact 0-based `crossing_step`, exact `Fraction` `wealth`, and `offending_observable`.

## 2. Verification

This is older work kept for replay. It needs Node 23 or later, and `core` must be built first ([how](../README.md#legacy-python)); tests that lack a module or an archived input are skipped and say why.

```sh
python3 -B -O -m unittest discover -s wen/bridge -p 'test_*.py' -v
```

Landed empirical contact helpers (`run_landed_fb4_ville_trace`, `run_landed_fb4_rlhf_heldout`) read `trace_ville_audit.json` and `RESULTS.json` from `experiments/rlhf-trust-write-separation-lab/`, which now exists only in the git tag `archive/v1-final`, with `parse_float=Fraction` so zero IEEE-754 floats ever enter Python or WASM.
