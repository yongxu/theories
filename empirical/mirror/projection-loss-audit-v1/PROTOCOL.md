# `PROJECTION-LOSS-AUDIT-V1` Protocol (`T1-20` vs. `B0_checklist`)

- **Standing**: **`author-built` controlled fixture suite** (authored in the same session; no external preregistration timestamp; NOT external human data, NOT free-prose NLP, NOT `MIR-RRI-7`).
- **Date**: 2026-12-23
- **Shared formal foundation**: `formal/Dao/Core/Communication/ProjectionAudit.lean` (`#[]` zero-axiom `extension`)
- **System under test**: `mirror.projection_audit.audit_dual_projection` (`T1-20`)
- **Rival baseline**: `mirror.projection_audit.audit_checklist_baseline` (`B0_checklist`: flat single-theorem premise checklist + quantifier prefix diff; no ablation filtering, no wall check, no seam check, no empirical attribution). Because `B0_checklist` cannot perform Groups B, C06, or D by construction, those groups are reported as **capability/guard fixtures (`B0 = N/A`)** rather than competitive wins.

## Corpus (`corpus_v1.json`, `N = 27` controlled fixtures)

Zero expected labels are passed into either auditor; both receive identical `(FormalClaimSource, VerbalProjection)` inputs. Expected blocks sit only inside the scorer.

1. **Group A (`8` competitive cases, `A01..A08`)** — Single-theorem load-bearing omissions, quantifier flips, and wall bleaching (`BrakeReview`, `BeliefFilter`, `EmpiricalSeamDiscovery`, `PedagogyAndTransformation`, `MultiSeasonRegen`, `CostlyGenerativity`, `LinearBlankets`, `Boundaries.ParamIndep`).
2. **Group B (`8` capability & negative-control fixtures, `B01..B08`, `B0 = N/A`)** — 2-step **syntactic precondition-name coverage** (`s2.pre ⊆ s1.post`): 6 leaks (`B01..B06`, without falsely listing the missing seam condition in `expressed_premises`) + **2 aligned negative controls** (`B07`, `B08`), so an always-leak detector fails `G3`. Syntactic coverage does **not** prove logical non-entailment or a Lean existential `SeamLeak`.
3. **Group C (`6` cases, `C01..C06`)** — `C01..C05` are competitive benign-compression controls omitting `Eliminable` (`used_in_proof=False`) entries (`C01` mirrors `dong_shuo_e2e.rs:311` where `Q` is used and only entry 2 `unusedNoise` is proved unused by `shift`; `C02..C05` are **stipulated `Eliminable` fixtures**). `C06` is an explicit **`Unread` safety guard** (`B0 = N/A`) verifying that `T1-20` returns `Verdict.WEI` (`UNREAD_PREMISE_OMITTED`) rather than clearing uninspected entries.
4. **Group D (`5` attribution capability fixtures, `D01..D05`, `B0 = N/A`)** — Covers all 4 failure regimes: `D01` (`ebs-snow-crab-v1/PREMISE-REJECTION.md`: visible premise rejection → `VISIBLE_PREMISE_MISMATCH`), `D02`/`D03` (`DE-20`/`L7` aggregate defeats without a twin witness → `KER_PI_MODEL_DEFEAT_NO_TWIN`, `halt_verbal=False`), `D04` (explicit `synthetic_twin_fixture` modeling `LIVING-SEED.zh.md#fishery` two-bay split with structured `ModelTwinWitness` → `KER_PI_MODEL_FIBER_COLLAPSE`, `halt_verbal=True`), and `D05` (`MultiSeason.hidden_floor_failure` → `KER_PI_LANG_HIDDEN_PREMISE`, `halt_verbal=False`).

## Gate Criteria (`G1..G4`)

- **`G1` (Group A recall parity vs. `B0`)**: `T1-20` catches `8/8` (`100%`) and `>= B0`.
- **`G2` (Group C benign FP + `Unread` safety guard)**: `T1-20` has `0/5` false positives on `C01..C05` (strictly `< B0`), AND returns `WEI` (`UNREAD_PREMISE_OMITTED`) on `C06`.
- **`G3` (Group B exact syntactic seams + aligned controls)**: `T1-20` matches **both** exact `seam_leak` boolean AND exact `sorted(undischarged_preconditions)` on `8/8` cases (`6` leaks + `2` aligned controls).
- **`G4` (Group D exact attribution & halt flag)**: `T1-20` matches `5/5` exact `(attribution, halt_verbal_refinement)` pairs across all 4 regimes.

## Honest Ceiling, Provenance & Stopping Rule

- **Shared-omission blindspot (Astra ceiling)**: If *both* `pi_model` and `pi_lang` omit a real-world variable, forward dual-projection sees no internal loss. Only empirical confrontation triggers `KER_PI_MODEL_DEFEAT_NO_TWIN` (or `KER_PI_MODEL_FIBER_COLLAPSE` when a structured `ModelTwinWitness` is supplied).
- **Live-code provenance**: `FREEZE-SPEC.json`'s `locked_sha256` locks only experiment-local files (per `freeze_spec_live_code_guard`). Implementation replay is pinned separately via commit-backed `code_snapshot_pins` (`git_show_sha256`) after Commit 1; unpinned runs disclose this explicitly in `RESULTS.md`.
- **What `G1..G4` passing does NOT prove**: It does **not** prove free-prose natural language auditing works (`DE-34` / `MIR-RRI-6` Track 2B remains withdrawn), does **not** prove logical non-entailment, and does **not** measure human comprehension.
- **Stopping rule**: If `T1-20` fails `G1` or `G2`, do **not** expand a projection subsystem — keep `B0_checklist` alone.
