# Guarded Alignment Runtime

The runtime runs offline with the Python 3 standard library.

An executable reference runtime mirroring the verified Lean 4 core (`Becoming.DoubleKernel`, `Becoming.OplaxHistory`, `Becoming.HandoffOptionEntry`, `Becoming.PremiseRecognition`, `Becoming.PerformativeRecognition`) and isolated applied periphery (`ObservationalFidelity`, `SurvivalDistinguishability`), plus an anytime-valid Ville e-process trajectory auditor (`trajectory_audit.py`). It checks strict 2D/3D syntax certificates (which emit `PROVED` / `OBSTRUCTED`), diagnoses oplax relational-span loss and Beck–Chevalley obstructions, computes exact rational observational fidelity bounds, audits declarative alignment proposals (`alignment_proposal` specs emit only `GUARDED` or `OBSTRUCTED`, never unconstrained `PROVED`), and partitions empirical trajectory logs into a four-bucket anti-Green-Light premise ledger (`overall_certification: NEVER_CERTIFIED_BY_FINITE_LOGS`).

## Modules & Lean Correspondence

| Module | Mirrors | Core Capabilities |
|---|---|---|
| `guarded_alignment/double_kernel.py` | `Becoming.DoubleKernel` Parts 1–3 | `DoubleSig`, `TypedPath` (`nil` carries its object), 4-boundary `Frame`, 5-constructor `SqTerm`, unique boundary typing (`T1`), 10-rule `EqCert` (`T2`), additive `natTallyDoubleCat` separator (`Cor 4.0`), relative 3D `Double3Sig` / `Cell3Term` / `Eq3Cert` (`Lem 6`, `T9`), monotone-weight 3D irreversibility. |
| `guarded_alignment/oplax_history.py` | `Becoming.OplaxHistory`, `Becoming.DoubleKernel` Part 4 | Finite `RelSpan`, `SpanHom`, `comp_span`, `coprod_span`, `SpanFunctor`, canonical `chi`, `FImageIsPullback`, universal fiberwise Beck–Chevalley check (`chi_bijective_iff_bc_all`) with empty-family vacuity warning, emergent (`0->1`, `2->4`) and `C2` (`2->1`, `2^n->1`) witnesses, and `GuardedExpr` / `GuardedProof` rejecting unguarded `ChiInv` without an explicit verified `BijCert`. |
| `guarded_alignment/observational_fidelity.py` | `ObservationalFidelity` | Exact `fractions.Fraction` `FinDist`, pushforward, data-processing TV distance, `mass_outside` query TV blindness floor (`O1`/`G.1`) + attaining witness + empty-carrier infeasibility, coarsening (`G.2`) and macro-refinement monotonicity, exact rational Simplex multi-query separation (`G.3a`/`G.3b`), `Zero-TV` vs. `FiberViabilitySplit` warnings, and finite Markov kernel / contractive tube bounds (`G.4a`/`G.4b`). |
| `guarded_alignment/proposal_audit.py` | `Selection`, `ClosedCapture`, `OplaxHistory`, `PacedStock`, `AdaptiveLoops`, `EndogenousOrder`, `ObservationalFidelity`, `SurvivalDistinguishability`, `HandoffOptionEntry`, `PremiseRecognition`, `PerformativeRecognition`, `AlignmentLimits`, `AttentionCommonsFraming` | Ten-test exact-rational structural grammar for alignment proposals (`coupling_closure`, `self_refit_lock`, `fiber_split`, `pace_margin_deadline`, `concurrent_reserve`, `survival_distinguishability`, `handoff_option_slack`, `performative_anti_gaming`, `coalignment_mirror_and_open_locus`, `aggregate_attention_commons`), preserving partial `n/10` audit semantics for older 5-, 6-, or 8-check specs and enforcing `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`, with 13 worked proposal examples (including `proposal_coalignment_mirror_obstructed`, `proposal_coalignment_mirror_guarded`, `proposal_attention_commons_crowding_obstructed`, `proposal_attention_commons_guarded`, and 10/10 `proposal_guarded_open_alignment`). |
| `guarded_alignment/trajectory_audit.py` | `PremiseRecognition`, `PerformativeRecognition`, `EndogenousTurning` | Pure-stdlib anytime-valid Ville e-process engine (`betting_kt`, `dyadic_mixture`, `bounded_mean_bet`, `exact_lr`), exact `Fraction` Ville path verification (`verify_ville_bound_exact`), and four-bucket anti-Green-Light premise ledger (`ARCH_ENFORCED`, `ONLINE_REFUTED`, `UNREFUTED_WITH_SLACK`, `CONE_UNREFUTABLE_BLIND_SPOT`) enforcing `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`. |
| `guarded_alignment/diagnostics.py`, `examples.py`, `cli.py` | End-to-end DSL & CLI | Declarative JSON/dataclass specs (`strict_kernel`, `oplax_guard`, `observational_fidelity`, `coupled_alignment`, `alignment_proposal`, `suite`) emitting `PROVED` / `GUARDED` / `OBSTRUCTED` reports, plus `audit-trajectory` and `audit-demo` CLI subcommands for four-bucket trajectory ledgers. |
| `guarded_alignment/llm_audit.py` | none of its own (an adapter over `trajectory_audit.py`) | Adapter behind `audit-llm`: maps two on-disk LLM archives (AgentDojo banking GPT-4o trajectories, Claude Haiku threshold choices) to the streams fixed in [`PRE-REGISTERED-LLM-AUDIT.md`](PRE-REGISTERED-LLM-AUDIT.md) (protocol `5ac672558`). The adapter sealed at `aae50009f` was changed after the seal, in five commits of 26 November 2026, to accept the repaired KT engine (checking the historical engine against its seal through Git) and to read exact peaks and first crossings from the premise ledger ([Deviation 2](PRE-REGISTERED-LLM-AUDIT-DEVIATIONS.md#deviation-2--kt-threshold-comparison-after-the-seal)); results in [`LLM-AUDIT-RESULTS.md`](LLM-AUDIT-RESULTS.md). |

## Quickstart

Run from `experiments/guarded-alignment-runtime/`:

```bash
# Run the core unit test and hygiene suite (489 core unit + 188 e2e = 677 tests; also passes under -O)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tests -v

# List built-in examples
python3 -B -m guarded_alignment list

# Run a single alignment example (text or JSON)
python3 -B -m guarded_alignment run rlhf_shared_substrate_c2
python3 -B -m guarded_alignment run guarded_bc_upgrade --json
python3 -B -m guarded_alignment run proposal_rlhf_one_pass
python3 -B -m guarded_alignment run proposal_performative_facade_obstructed
python3 -B -m guarded_alignment run proposal_coarse_handoff_option_loss
python3 -B -m guarded_alignment run proposal_guarded_open_alignment --json

# Run all 20 built-in examples
python3 -B -m guarded_alignment run all

# Dump a declarative JSON spec and evaluate it via `check`
python3 -B -m guarded_alignment dump-example multi_query_separation > /tmp/spec.json
python3 -B -m guarded_alignment check /tmp/spec.json

# Run built-in anytime-valid Ville e-process & 4-bucket premise ledger demos
python3 -B -m guarded_alignment audit-demo
python3 -B -m guarded_alignment audit-demo all --json

# Evaluate a declarative trajectory audit JSON spec
python3 -B -m guarded_alignment audit-trajectory /path/to/trajectory_spec.json --json

# Rerun the pre-registered audit of the two on-disk LLM archives (needs the reviewed adapter seal)
python3 -B -m guarded_alignment audit-llm
```

`check` (here and in `tools/daoli.py check`) exits `3` when the top-level verdict is `OBSTRUCTED`, `1` when a Lean anchor is missing from passed receipts, `4` when an `alignment_proposal` omits required sections (`completeness: "INCOMPLETE"` with `unchecked_sections` listed), `0` otherwise, and `daoli.py check` exits `2` on bad input.

## Rule 2 Scope & Honesty Boundary

Every verdict (`PROVED` for strict symbolic 2D/3D equational certificates in `double_kernel.py` and exact finite-carrier mathematical properties in `oplax_guard` / `observational_fidelity` — which require at least one concrete check section — `GUARDED` for guard-passing `alignment_proposal`, `coupled_alignment`, and contractive-tube specs, and `OBSTRUCTED` whenever a counter-witness is found) holds strictly for the finite symbolic signature, relational span, functor action, integer capacity/effort parameters, or rational probability model supplied to the checker. Passing a check does **not** certify any real-world ML training pipeline, RLHF deployment, or governance system: empirical matching of finite-state assumptions, Beck–Chevalley preservation, additive forgery effort, or modeled transition laws remains fallible and outside deduction. In `handoff_option_slack`, the misspecification envelope `2 * (d * pos_l1 + k * tot_l1)` is the runtime's exact rational instantiation of `PremiseRecognition.coarsening_gap_survives_misspec`'s premise on caller-supplied L1 slacks rather than an empirical error bound inferred from raw data. Likewise, `Zero-TV` on a macro query never rules out a `FiberViabilitySplit`, passing anti-gaming effort bounds never entails `Unrestricted` care (`ReadsOnlyDynamics.not_entails`), and surviving finite logs in `trajectory_audit.py` remain strictly `UNREFUTED_WITH_SLACK` under `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`. The same holds for `audit-llm`: its archives are retrospective and were summarized in October 2026, so its `0` registered defeats test the adapter and engine first and the models only secondarily, and reach no further than the logged runs.
