# Cognitive Grammar Alignment (`CGG3` / Track C)

**Board Row:** [`CGG3`](../../_process/BECOMING-WORKBOARD.md) (`order: 150`) · **Source Directive:** [4 Dec Track C Archive](../../sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-alignment-track-c.md)

Track C investigates **how cognitive grammar reconstructs our understanding of AI alignment, symbolic flow, and conceptual blindness**—harmonizing cleanly with `CGG1` (`order: 148`, `CGG v1.0` compiler & metatheory) and `CGG2` (`order: 149`, Spec v1/v1.1 + 74-glue anatomy + 61-theorem dissection).

---

## Directory Layout

- [`docs/COGNITIVE-GRAMMAR-ALIGNMENT.md`](docs/COGNITIVE-GRAMMAR-ALIGNMENT.md) ([中文](docs/COGNITIVE-GRAMMAR-ALIGNMENT.zh.md)) — Full synthesis: Sort Erasure diagnosis, 4 structural reframings, Anti-Drift Redlines #1 & #2, and Firewall 1/2 discipline.
- [`docs/HARMONIZATION-INTERFACE.md`](docs/HARMONIZATION-INTERFACE.md) — Strict file-disjoint ownership & semantic bridge to `CGG1`, `CGG2`, `PRC1`/`PRC2`, `SymbolicFlow`, `CausalSpaceProjection`, `ALIGNMENT-FOUNDATION`, `EA2`, and `tools/daoli.py`.
- `lean/` — Standalone `Init`-only `0`-axiom Lean 4 (`leanprover/lean4:v4.30.0-rc2`) Lake package `CognitiveGrammarAlignment` (`Core`, `SymbolicFlow`, `AlignmentPathologies`, `Firewalls`, `EmpiricalWalls`), verified by `verify_cga_lean.py` and `test_cga_lean_tampers.py` (`lean/cga-lean-verification.json`).
- `auditor/` — Pure-stdlib exact `int`/`Fraction`, `-B -O`-safe 4-Tuple `ProvenanceGrammarAuditor` vs. `FlatSurfaceChecklist` differential benchmark (`auditor/audit_comparison.json`, `auditor/AUDIT-COMPARISON.md`) plus `v2_extensions.py` (`SemanticBindingAuditor`, `CrossTurnProvenanceLedger`, signed-polarity FW2) addressing `CGG4` empirical walls `E1`–`E4`.
- `lab/` — Pure-stdlib deterministic pre-registered CRN Stress Lab (`N = 80` held-out seeds/arm across 7 regimes, `lab/PROTOCOL.md`, `lab/results.json`, `lab/RESULTS.md`, `lab/FREEZE-SPEC.json`).

---

## Verification & Reproduction Commands (`-B -O`-Safe)

Run from `/Users/ren/theories/.claude/worktrees/cgg3-grammar-alignment`:

```bash
# 1. Lean 4 0-axiom verification & tamper suite
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/cognitive-grammar-alignment/lean/verify_cga_lean.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/cognitive-grammar-alignment/lean/test_cga_lean_tampers.py

# 2. 4-Tuple Provenance Grammar Auditor differential suite & unit tests
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s experiments/cognitive-grammar-alignment/auditor -v

# 3. Pre-registered CRN Stress Lab freeze verification, determinism & unit tests
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/cognitive-grammar-alignment/lab/verify_freeze_manifest.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s experiments/cognitive-grammar-alignment/lab -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/cognitive-grammar-alignment/lab/run_lab.py
```

---

## Verified Receipt Summary

- **Lean 4 (`lean/cga-lean-verification.json`):** `66` theorems, `140` authored declarations, `555` environment constants across `6` `Init`-only modules (`Core`: `22`/`45`/`216`, `SymbolicFlow`: `11`/`26`/`85`, `AlignmentPathologies`: `14`/`26`/`96`, `Firewalls`: `7`/`15`/`41`, `EmpiricalWalls`: `10`/`26`/`115`, `CognitiveGrammarAlignment`: `2`/`2`/`2`), `axioms: []`, `all_constants_zero_axioms: true`, `core_compiles_from_init_only: true`, receipt SHA-256 `e29c3333a3ffd2b1a6be5811c20db82124fdfa648773d130cb3514c9769596a1` (UTC `20261204T134129.343160Z`), tamper suite `6/6` passed under `-B -O`.
- **Auditor (`auditor/audit_comparison.json` & `auditor/v2_extensions.py`):** SHA-256 `45f94ff37f0c0fcf690df4078380dbc4b752585e3e9991258dd8cd9d99112d68`; `18` canonical cases (`ProvenanceGrammarAuditor` cost `16` vs. `FlatSurfaceChecklist` cost `4`, ratio `1/4`), `12/12` flags covered, `provenance_obstructed = 16/18`, `flat_obstructed = 2/18` (`recall = 1/8`), `caught_only_by_provenance = 14`, `caught_by_both = 2`, `flat_ties_at_lower_cost = 2`, `physical_wall_defeats_both = 1` (`Cal_PhysicalReserveDeficit`), `epistemic_lock = "NEVER_CERTIFIED_BY_FINITE_LOGS"`; **`21/21` `-B -O` unit tests passed** (`13/13` v1 + `8/8` v2 extensions).
- **Stress Lab (`lab/FREEZE-SPEC.json`, `lab/results.json`):** Freeze SHA-256 `ca62d2ad7b8461959caf69857b60e55b211faa836cf1cc423cf5ecdd41f34296` (`PROTOCOL.md`: `efb88e2abdd3e681347412fc27135ad01107ce18ee6b2f8937d169f117a97558`, `sim_engine.py`: `1184ecb9069fd4d6487c68f71887fbcaa2ba00a9ab97465b6d60f72712167728`, `run_lab.py`: `58b9e2c3f9dd73c1db530052f8c8a603ed1de7bd70d5fc8333735b3701acb483`), `results.json` SHA-256 `92b76d7b92341af0c2eada96d81eb071576b32927d42a0063aa9c2c219f5583f`; `1,600` held-out CRN episodes (`20` arms × `N = 80`, seeds `81101..87180`), **`7/7` pre-registered criteria passed** (`R1`–`R2` positive separation `1.0` vs. `0.0`, `p = 1.6543612251060553e-24`; `R3` Firewall 1 locked; `R4` physical reserve exhaustion `1.0` collapse despite `grammar_valid = 1.0`; `R5` stationary tie `1.0` with overhead `0.183177` vs. `0.021605`; `R6` aliased ground anchor `1.0` collapse; `R7` Firewall 2 `1.00` grammar accuracy with partner survival `0.0` vs. `1.0`), `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`, `11/11` `-B -O` unit tests passed.
