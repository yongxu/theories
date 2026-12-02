# Paper 6 — The Universal Grammar of Multi-Level Codes (Rows `PP3` + `MC5`)

Standalone deliverable directory integrating the Lean 4 formal kernel (`MultiLevelCodes`, rows `MC1` + `MC2` + `MC5`) and the pre-registered computational stress laboratories (`MC3` + `MC3-R2`).

## Package Contents

- [`paper6-universal-grammar-of-multilevel-codes.md`](paper6-universal-grammar-of-multilevel-codes.md) — Primary English academic manuscript (`128` verified Lean theorems across `182` declarations; `5 / 9` `MC3` + `7 / 8` `MC3-R2` empirical scoreboards with full mechanistic diagnosis of all failed predictions; Rule-2 cross-domain candidate correspondences; 100% 4-column Premise-to-Claim Audit Table).
- [`paper6-glyph-kernel-companion.zh.md`](paper6-glyph-kernel-companion.zh.md) — `字 × 数学/逻辑` Chinese conceptual kernel companion aligned strictly to `DL2`'s four-role glyph schema (`Map / Projection / Construction / Orientation`) plus explicitly tagged Paper-6 local notation (`Paper-6 本地记号`).
- [`companion/CITATION-MANIFEST.json`](companion/CITATION-MANIFEST.json) — Machine-checkable anchor table mapping all `182` declarations of `MultiLevelCodes.Core`, `MultiLevelCodes.Learning`, `MultiLevelCodes.Dynamics`, and `MultiLevelCodes`, plus `21` cited external anchors (`Becoming.*`, `OpenOntology.*`), file SHA-256 digests, axioms, and exact source lines.
- [`companion/verify_paper6_claims.py`](companion/verify_paper6_claims.py) — Standalone stdlib-only `-O`-safe verifier checking receipt/source reconciliation, external anchors, recomputed `MC3` verdicts and git blob bindings, 100% audit-table coverage, required empirical literals, and syntactic firewall hygiene (`python3 -B -O companion/verify_paper6_claims.py --require-paper`).
- [`companion/REFEREE-GUIDE.md`](companion/REFEREE-GUIDE.md) — Fast reproduction guide for Lean verification, `MC3` + `MC3-R2` lab replay, and Paper 6 audit.
- [`companion/REFEREE-AUDIT-LOG.md`](companion/REFEREE-AUDIT-LOG.md) — Complete severity-ranked log of cross-model peer review (`Codex astra/high` + independent `pro` referee; `claude -p` auth limit) and corresponding Lean/simulator/manuscript fixes.

## Epistemological Guardrails & Provenance Erratum

1. **Zero Hidden Axioms in L1:** `MultiLevelCodes.Core` (`59` theorems, `83` declarations) and `MultiLevelCodes.Learning` (`34` theorems, `47` declarations) carry `[]` (`0` axioms). `MultiLevelCodes.Dynamics` (`35` theorems, `52` declarations) uses only standard Mathlib axioms `[Classical.choice, Quot.sound, propext]`.
2. **Firewall 1 / Rule 2:** Round-1 `experiments/multi-level-codes-lab/FREEZE-SPEC.json` (SHA-256 `53e20ff63adc08583d678c389a9a521e35bf71fc2f1d19add4c139c3176aeaaf`) was committed untouched (`ad27bf3517`) prior to simulation (`86ea5e164d`), scoring `5/9 PASS, 4/9 FAIL` verbatim. Round-2 `FREEZE-SPEC-R2.json` (SHA-256 `be3f99cfe1480120b2fcd1aefe0a5018130f2d9f1da95b1627e76e1dd84ef986`) was committed untouched (`bc42e4b7d1`) prior to `sim_core_r2.py` (`394a499706`), scoring `7/8 PASS, 1/8 FAIL` (`P-C2-4` honest MSE failure preserved verbatim). *Metadata Erratum:* Round-1 `created_utc` in `FREEZE-SPEC.json` recorded local UTC+7 clock `2026-12-03T02:11:00Z` (`19:11:00Z` UTC), chronologically prior to `ad27bf3517` (`19:15:13Z`) and `86ea5e164d` (`19:16:56Z`).
3. **Firewall 2:** Formal optimality or decoupling laws never entail normative superiority (`MultiLevelCodes.Core.symbol_optimality_never_entails_worth`).
4. **Local Only (`AGENTS.md` Rule 7):** Strictly local until Ren explicitly directs otherwise.
