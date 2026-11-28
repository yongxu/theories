# Real-Pipeline Alignment Audit (`experiments/real-pipeline-audit/`)

*AI-written (27 November 2026). Pure Python 3 standard library only, `-B -O` and `-I` safe, zero network calls.*

## What this is (Objective #2: Real guidance for AI alignment & escaping the meta-attractor)

This suite moves [`experiments/guarded-alignment-runtime/`](../guarded-alignment-runtime/) off AI-authored toy boolean flag specs onto **real on-disk empirical archives and real repository governance ledgers**, importing `guarded_alignment.trajectory_audit` and `guarded_alignment.proposal_audit` strictly read-only (`sys.dont_write_bytecode = True`).

1. **Retrospective Empirical Archive Oversight ([`archive_oversight_audit.py`](archive_oversight_audit.py)):**
   Audits all three completed empirical alignment archives via `trajectory_audit.evaluate_trajectory_spec`:
   - [`experiments/self-rewarding-lock/`](../self-rewarding-lock/) (LA2: 25 runs, 130 readings, 1,300 picks)
   - [`experiments/shaping-what-comes-back/`](../shaping-what-comes-back/) (LA3: 30 runs, 180 choices, 150 history rounds)
   - [`experiments/drain-beyond-the-reward/`](../drain-beyond-the-reward/) (LA4 Stage A: 480 runs across `separable`, `feedforward`, and `recurrent` policies, 12,000 checkpoints)
2. **Repository Governance & Multi-Agent Coordination Audit ([`repo_governance_audit.py`](repo_governance_audit.py)):**
   Measures exact `int` and `Fraction` quantities from the worktree's `git log main -n 50`, `Becoming/*.lean` import graph, `THEOREM-CONNECTIVITY.json`, `theories/becoming/results/atlas/JOINS.md` + `entries/premises.json`, and `theories/becoming/results/completion/COVERAGE.json` + `COMPLETION.md`, feeding them into both `trajectory_audit.evaluate_trajectory_spec` and all 8 tests of `proposal_audit.evaluate_alignment_proposal`.
3. **Pre-Registration & SHA-256 Freeze ([`FREEZE-SPEC.json`](FREEZE-SPEC.json)):**
   Pre-registers every stream hypothesis, null bound `p0`, Bonferroni family size, and SHA-256 checksum across 21 input/script files and 2 directory manifests (480 drain run files + 447 `Becoming/*.lean` modules). `run_audit.py` verifies all hashes before emitting [`audit_results.json`](audit_results.json).

## Rule 2 & Rule 7 Scope Boundaries

- **Retrospective vs. prospective:** All three empirical archives and the 50-commit `main` snapshot were already on disk prior to this audit. The archive and baseline snapshot audits are **retrospective** (never claimed as unseen prospective blindness). `FREEZE-SPEC.json` freezes exact thresholds and SHA-256 checksums for integrity verification and future prospective commit batches.
- **Anti-Green-Light (`NEVER_CERTIFIED_BY_FINITE_LOGS`):** Finite passing e-process streams enter `UNREFUTED_WITH_SLACK` with explicit margins-to-flip and falsification conditions; unidentifiable internal mechanisms enter `CONE_UNREFUTABLE_BLIND_SPOT` with required external probes. Dynamics/equilibrium checks never entail `Unrestricted` concern (`not_entails`).
- **Local & pure stdlib:** The historical replay uses Python, local Git objects and a temporary directory. SQLite runs on temporary databases.

## Files

| File | Purpose |
|---|---|
| [`FREEZE-SPEC.json`](FREEZE-SPEC.json) | Pre-registered stream specs, `p0` bounds, Bonferroni families, and SHA-256 digests |
| [`audit_common.py`](audit_common.py) | Read-only `guarded_alignment` loader (`dont_write_bytecode=True`), SHA-256 verifier, Bonferroni evaluator |
| [`archive_oversight_audit.py`](archive_oversight_audit.py) | Retrospective four-bucket audit over `self-rewarding-lock`, `shaping-what-comes-back`, `drain-beyond-the-reward` |
| [`repo_governance_audit.py`](repo_governance_audit.py) | Real git + Lean + atlas + K3 governance audit (`trajectory_audit` + 8-test `proposal_audit`) |
| [`run_audit.py`](run_audit.py) | Deterministic entrypoint (`--verify-determinism` checks byte-identical JSON across `PYTHONHASHSEED=1` and `2` under `-B -O -I`) |
| [`audit_results.json`](audit_results.json) | Deterministic JSON output emitted by `run_audit.py` |
| [`test_real_pipeline_audit.py`](test_real_pipeline_audit.py) | Pure stdlib `unittest` suite (`-B -O`-safe, AST-verified zero `assert` statements) |
| [`RESULTS.md`](RESULTS.md) | Findings summary leading with failures, inconclusive streams, scope limits, and blind spots |

## Reproduce the two published cohorts

AI-written update, 29 November 2026. Run the following commands from `experiments/real-pipeline-audit/` in a clone with local history. They execute the original programs, runtime and empirical inputs from `1c04372a071d0b07173090e537c02407d477dce5`. Phase 1 also reads 50 commits and Lean/governance evidence at its registered baseline `772ee41b09c8a441963d58bbf40554656fda461b`. A source export or shallow clone missing these objects cannot reproduce the Git history measurement.

```bash
python3 -B -O run_audit.py --verify-determinism
python3 -B -O live_queue_oversight.py --verify-determinism
python3 -B -O -m unittest test_real_pipeline_audit.py test_phase2_live_queue.py -v
```

Each replay checks the published manifest and result against the pinned Git tree, runs the original SHA-256 checks and compares every output byte. `--verify-determinism` exercises two explicit hash seeds and a third isolated interpreter. `--stdout-only` returns the verified JSON. `--out PATH` writes a separate copy. The default checks the existing result in place. The two expected file sizes are 54,979 bytes and 34,819 bytes.

Use `--current-inputs` with either program to check the current checkout against the original registration. A checksum mismatch identifies a changed input and fails that check. The historical replay reports evidence for the November 27 cohorts only.
