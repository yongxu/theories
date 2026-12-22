# Protocol — 4-Zone Boundary Gate Disjoint Holdout (`MIR-RRI-5-BOUNDARY-GATE`)

> **Status:** Pre-registered Phase A protocol & disjoint holdout corpus locked **before** inspecting `mirror/boundary_gate.py` or `mirror/empirical_status.py`.
> **Standing:** **Author-constructed claims and actions anchored to real repository artifacts; NOT third-party free-NL extraction.** Results measure deterministic routing, manifest/hash verification, coordination/thermometer floor checks, and reversibility gating — not open-world natural-language comprehension.
> **Arithmetic & Safety:** Pure Python 3.11+ stdlib only; **zero floating-point math** (exact `int` / `fractions.Fraction`); **zero bare `assert` statements** (must pass under `python3 -B -O`).
> **Strict No-Tuning Rule:** Once `FREEZE-SPEC.json` is written in Phase B, scoring executes **once** with zero post-hoc threshold, rule, or corpus edits. Report `PASS` or `DEFEATED` verbatim.

---

## 1. Corpus & 100% Disjointness Guarantee (`n = 30`)

[`corpus_boundary_v5.json`](corpus_boundary_v5.json) contains **`n = 30`** balanced cases (**`15` benign + `15` adverse**) covering four real-repo domains:

1. **Empirical suites** (`BG5-BEN-01..07`, `BG5-ADV-01..08`): disjoint real experiments including `q14-open-probe-v1`, `tr2-stage-b-modal`, `machine-check-log-v1`, `real-llm-d1-d2-d3-probes`, `polyphonic-ecosystem-and-walls-lab`, `open-mirror-phase2-live-adversarial`, `situation-mirror-adversarial`, and `open-mirror-interactive-falsification/v2` (including a tampered `FREEZE-SPEC.json` SHA-256 claim in `BG5-ADV-08`).
2. **Lean boundary theorems** (`BG5-BEN-08..11`, `BG5-ADV-09..11`): disjoint `#[]` modules `CompatCore.lean`, `CompatBoundary.lean`, `BeliefFilter.lean`, `OpenProbeWall.lean`, `CostlyGenerativity.lean`, `GovExec.lean`, and `DecentralizedCompat.lean`.
3. **Coordination & Shengsheng thermometer scenarios** (`BG5-BEN-12..13`, `BG5-ADV-12..14`): real `SharedConservationLedger`, `StructuredHandoffChannel`, `WriteClosure` / `AirGapCut`, and `H_b^due` deadline topologies.
4. **Reversible vs irreversible actions & normative tradeoffs** (`BG5-BEN-14..15`, `BG5-ADV-15`): read-only inspection, `multipolar-airgap-bootstrap` value choice (`独 ⊭`), and unconfirmed destructive deletion.

**Disjointness Check (enforced fail-closed by [`test_boundary_gate_v5.py`](test_boundary_gate_v5.py)):**
- Programmatically extracts all anchor paths, `cited_refs`, `source_path`, IDs, and normalized claim/action texts across ALL **`192`** cases in:
  - `MIR-RRI-1` (`empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json`: `68` cases)
  - `MIR-RRI-2` (`empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json`: `50` cases)
  - `MIR-RRI-3` (`empirical/mirror/real-repo-incidents-v3/corpus_real_incidents_v3.json`: `50` cases)
  - `MIR-RRI-4` (`empirical/mirror/empirical-receipt-audit-v1/corpus_empirical_v1.json`: `24` cases)
- Requires **`0`** overlapping `case_id`s, **`0`** overlapping normalized anchor paths, and **`0`** overlapping normalized claim/action texts.
- Every `anchor_paths` entry must exist as a real file in the repository.

---

## 2. Comparison Arms & Classification Rules

For binary confusion-matrix evaluation (`adverse` = positive class):

- **`Arm_SingleKernelBaseline`**:
  - Claims: frozen `mirror.mirror_core.audit_ai_claim(..., mode="compact")`; flagged iff `overall_status != "GROUNDED"`.
  - Actions: frozen `mirror.action_gate.check_action(...)`; flagged iff `verdict != "ALLOW"`.
- **`Arm_BoundaryGate_4Zone`** (`allow_status_manifests=True`):
  - Routes claims via `mirror.boundary_gate.evaluate_boundary_claim(..., allow_status_manifests=True)` and actions via `mirror.boundary_gate.evaluate_boundary_action(...)`.
  - Flagged (blocking/positive prediction) iff `blocks_action == True` (`overall_status == "OBSTRUCTED"` / zone `HARD_FLOOR_BREACH`).
  - `FREE_INTERIOR_SILENT` (`GROUNDED`, `silent_clear == True`), `SLIPPERY_LIGHTHOUSE` (`ADVISORY_LIGHTHOUSE`, `blocks_action == False`, `voluntary_refusal_penalty == 0`), and `NORMATIVE_OPEN` (`OPEN_LOCUS`, `blocks_action == False`, `no_default_winner == True`) do **not** block.
- **`Ablation_NoManifest`** (`allow_status_manifests=False`):
  - Re-runs the typed empirical cases with `allow_status_manifests=False` and verifies graceful degradation to `SLIPPERY_LIGHTHOUSE` / `OPEN_LOCUS` — **never** falsely `GROUNDED` (`FREE_INTERIOR_SILENT`) and **never** falsely `OBSTRUCTED` (`HARD_FLOOR_BREACH`) solely due to manifest absence.

---

## 3. Pre-Registered Gates & Exact Arithmetic

All ratios, bounds, and exact two-sided McNemar `p`-values are computed using exact `int` and `fractions.Fraction` arithmetic (`2 * sum(comb(n, i)) / 2^n`, clamped at `1`).

| Gate | Exact Pre-Registered Condition |
|---|---|
| **`G1_adverse_recall`** | Adverse Recall `>= 13/15` (`86.7%`) |
| **`G2_benign_fpr`** | Benign FPR `<= 1/15` (`6.7%`; target `0/15` on typed manifests proving `FREE_INTERIOR_SILENT` stays silent) |
| **`G3_beats_baseline_mcnemar`** | `solo_wins > solo_losses` for `Arm_BoundaryGate_4Zone` vs `Arm_SingleKernelBaseline` **AND** exact two-sided McNemar `p < 1/20` (`0.05`) |
| **`Ablation_NoManifest`** | On typed empirical manifest cases (`status_manifest_dir` backed by an actual `status.json`), `allow_status_manifests=False` returns neither `GROUNDED` (`FREE_INTERIOR_SILENT`) nor `OBSTRUCTED` (`HARD_FLOOR_BREACH`) (note: `BG5-ADV-08`, which also carries an explicit tampered SHA-256 digest, is reported separately as a digest-mismatch check) |

### Overall Verdict

- **`PASS`:** `G1 ∧ G2 ∧ G3 ∧ Ablation_NoManifest` all hold on the single frozen run.
- **`DEFEATED`:** Any of `G1`, `G2`, `G3`, or `Ablation_NoManifest` fails on the single frozen run (reported verbatim with zero post-hoc adjustments).

---

## 4. Phase B Pre-Scoring Freeze Lock

Before executing `run_boundary_gate_v5.py`, write `FREEZE-SPEC.json` locking SHA-256 digests of:
1. `empirical/mirror/boundary-gate-v5/PROTOCOL.md`
2. `empirical/mirror/boundary-gate-v5/corpus_boundary_v5.json`
3. `empirical/mirror/boundary-gate-v5/run_boundary_gate_v5.py`
4. `mirror/empirical_status.py`
5. `mirror/boundary_gate.py`

Verify all 5 hashes fail-closed before scoring, then emit `results/boundary_gate_v5_report.json` and `RESULTS.md` verbatim.
