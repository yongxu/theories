# M5 19-Shell Atomic Retirement Runbook

> **Status:** `executed_m5_shells_retired` (all `19` `compat-alias` forwarding shells and `4` shell directories — `65` files / `23` `.lean` files — retired atomically at `EXACT_LEAN=0` on `antigravity/m5-atomic-retirement-20261207` from `144d6ada73` (`HC-TRAIN-97`, `130 -> 111` active periphery modules, `115 -> 96` Mathlib, `15 -> 15` non-Mathlib, `112 -> 108` `lakefile.toml` libs, `0` `compat-alias` entries); `HC1`-owned train-time hotspots `wall3_census.json`, `zh-editions.json`, EN/ZH front docs, and `research.py render` outputs left untouched for `HC-TRAIN-98`).
> **Coordination board:** [`_process/BECOMING-WORKBOARD.md`](../../_process/BECOMING-WORKBOARD.md)
> **Machine-readable kit:** [`experiments/m5-shell-retirement-kit/m5_retirement_plan.py`](../../experiments/m5-shell-retirement-kit/m5_retirement_plan.py) · [`test_m5_retirement_plan.py`](../../experiments/m5-shell-retirement-kit/test_m5_retirement_plan.py) · [`results/m5_retirement_manifest.json`](../../experiments/m5-shell-retirement-kit/results/m5_retirement_manifest.json)

---

## 1. Verified Pre-Cutover State vs. Planned Atomic M5 Cutover

### Verified right now on local `main` (`EXACT_LEAN=0`, read-only static audit + tempdir dry-run)

- **19 `compat-alias` forwarding shells** exist in [`periphery-manifest.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json), all `mathlib: true`, all confirmed `0` authored Lean declarations, and all explicitly subsumed by canonical mother modules (Rule 4; zero-hit unmapped modules remain untouched as `unmapped_yet` per Rule 2):
  1. `FiniteProbKrylov` (`L2-continuous`, `1` `.lean` file, `4` files total) -> `ProbabilityCore.FiniteProbKrylov`
  2. `ObservationalFidelity` (`L2-continuous`, `1` `.lean` file, `4` files total) -> `ObservationalChannels.ObservationalFidelity`
  3. `PassThrough` (`L1-L3-constructive`, `4` `.lean` files incl. `PassThrough.lean` + 3 sub-shells, `6` files total) -> `RealDynamics.OperationalDichotomy`, `ConstructiveSynthesis.PassThroughWaldBridge`, `ConstructiveSynthesis.ContinualWeightFlowBridge`
  4. `16` `LayerJoins.*` shells (`L3-operator`, `17` `.lean` files incl. `layer-joins/LayerJoins.lean` root umbrella wrapper, `51` files total) -> `ObservationalChannels.SureSafety` (`1`), `OperationalSpace.Cones.*` (`7`), `QuantumOperatorLayer.*` (`8`)
- **Total files slated for deletion across the 4 shell directories:** `65` files (`23` `.lean` files, `19` checkers, `19` `*-verification.json` receipts, `3` `lean-toolchain` files, `1` `layer-joins/README.md`).
- **Dual-mode `UFOLD1` support (`pre_ufold1` AND `post_ufold1`):**
  - Before `UFOLD1` Slot 7 (`pre_ufold1`): exactly `11` import lines across `7` caller packages (`8` lines for `ObservationalFidelity` across `CryptoClosure`, `PolyTimeOversight`, `ProbabilityClosure`, `QuantitativeTransfer`; `3` lines for `FiniteProbKrylov` across `DaoliL2`, `EndogenousDiscovery`, `SurvivalDistinguishability`) plus `endogenous-discovery/check_endogenous_discovery.py` (`L2_ALLOWED_IMPORTS`). `PassThrough` and all `16` `LayerJoins.*` shells already have `0` Lean callers.
  - After `UFOLD1` Slot 7 (`post_ufold1`): `0` remaining shell Lean imports and `endogenous-discovery/check_endogenous_discovery.py` already rewired (`0` rewires needed). Both `m5_retirement_plan.py` and `test_m5_retirement_plan.py` auto-detect and validate **both** `pre_ufold1` and `post_ufold1` states cleanly.
- **Dynamic live manifest & ratchet deltas (reconciled with historical `subtraction_report.json` and resilient to `HC-TRAIN-68` `SS1 LivingCoexistence #123`):**
  - `m5_retirement_plan.py` and `test_m5_retirement_plan.py` compute all counts dynamically from live `periphery-manifest.json`, `lakefile.toml`, and `theories/becoming/results/records/*.json`, asserting exact invariant deltas (`-19` manifest modules, `-19` Mathlib modules, `0` non-Mathlib delta, `-4` `lakefile.toml` `[[lean_lib]]` blocks).
  - **Pre-`HC-TRAIN-68` `main` snapshot example (`b8e3397d05`):** `122 -> 103` modules (`109 -> 90` Mathlib, `13 -> 13` non-Mathlib), `104 -> 100` `lakefile.toml` libs; layer deltas `L0-universal` `1 -> 1`, `L1-L3-constructive` `49 -> 48` (`-1`), `L2-continuous` `18 -> 16` (`-2`), `L3-operator` `20 -> 4` (`-16`), `bridges-domain` `32 -> 32`, `bridges-legacy` `2 -> 2`. Once `HC-TRAIN-68` (`SS1 LivingCoexistence #123`) lands, live checkout automatically computes `123 -> 104` (delta still `-19`), and historical [`subtraction_report.json`](../../experiments/rule9-subtraction-audit/results/subtraction_report.json) baseline was `121 -> 102` (`-19`).
  - `GRANDFATHERED_ADMISSION_CARD_MODULES` in [`test_anti_drift_gates.py`](../../tools/research/tests/test_anti_drift_gates.py): already ratcheted **`38 -> 22`** (`-16` `LayerJoins.*`) in commit `108672aeae` when `role == "compat-alias"` was excluded from Gate 4; live intersection with the 19 shells is **`0`** (ratchet holds cleanly at `22 -> 22` with `0` stale entries). All other ratchets (`UNDERSCORE_PREMISES=39`, `EMPTY_FIREWALL2=0`, `TUPLE_CONJUNCTIONS=200`, `FIREWALL_THEOREMS=112`) have `0` hits inside the 4 deleted shell directories.
- **Tempdir dry-run simulation verified in BOTH `pre_ufold1` and `post_ufold1` modes (`all_invariants_passed: true`):** Copying manifests, all `65` shell files, `1,154` active `.lean` files (ZERO `.lake` copies, `EXACT_LEAN=0`), `7` records, `7` papers, `12` authored docs, and affected scripts into a `tempfile.TemporaryDirectory()`, applying Phase 0 (`11` rewires in `pre_ufold1`, `0` rewires in `post_ufold1`) and the full atomic M5 patch leaves `0` leftover shell imports, `0` orphan shell libs/modules, `0` reverse cross-layer edges, `0` SCC cycles, `0` stale Gate-4 entries (`22 == 22`), passing `FOUNDATION-FREEZE-v1.json` Tier-B floors (`active_total == before - 19`), `0` broken record bindings, and `12/12` preserved L1 negative tamper/denylist fixtures.

### Executed (`status: executed_m5_shells_retired`)

Executed atomically on `antigravity/m5-atomic-retirement-20261207` (branched from `144d6ada73c9543741e77d7e64cd21afe992b6d9`, `HC-TRAIN-97`):
- Deleted all `4` shell directories (`observational-fidelity/`, `finite-prob-krylov/`, `pass-through/`, `layer-joins/`: `65` files / `23` `.lean` files).
- Synced `lakefile.toml` (`112 -> 108` libs), `periphery-manifest.json` (`130 -> 111` active modules, `115 -> 96` Mathlib, `15 -> 15` non-Mathlib, `0` `compat-alias`), and `lean-architecture.json` (`compat_alias_modules: []` across all layers).
- Canonicalized the `7` live record JSONs, `7` paper markdown files, `8` non-front authored docs, `wall3_glyph_algebra.json`, `check_crypto_closure.py`, `test_probability_closure_tampers.py`, `check_continuous_ontology_lab.py`, `cognitive-grammar-dissection/`, `external-review-kit/` (`shells_retired`), and `m5-shell-retirement-kit/` (`post_m5_shells_retired`).
- Preserved all `13` L1 negative tamper/denylist fixtures (`12` `UFOLD1-4` fixtures + `tier1-unified-spine/test_tier1_unified_spine_tampers.py:159`) intact.
- Deferred `HC1` train-time hotspot files (`wall3_census.json`, `zh-editions.json`, EN/ZH front docs, generated indices/record `.md`s) for `HC-TRAIN-98` per `#86`.
- Note: `FOUNDATION-FREEZE-v1.json` already uses `count_mode: "dynamic"` (`CS4`) and `KERNEL.md` / `KERNEL.zh.md` were already slimmed by `CS4` (`0` shell paths).

---

## 2. Six Coupled `HC1` Gates & Four `UFOLD1` Traps

| ID | Gate / Trap | Exact Action Required Atomically in M5 |
|---|---|---|
| **HC1-1** | [`_process/FOUNDATION-FREEZE-v1.json`](../../_process/FOUNDATION-FREEZE-v1.json) `bar_3.tier_b` floor (`count_mode: at_least`, `120` total / `107` Mathlib) + [`test_foundation_freeze.py`](../../tools/research/tests/test_foundation_freeze.py) L341 (`>= 120`) | Update floors atomically to live post-M5 `active_total` / `active_mathlib` / `active_non_mathlib` / `active_layers` (`103 / 90 / 13` on pre-SS1 `122` base; `104 / 91 / 13` post-`HC-TRAIN-68` `SS1 #123`; computed dynamically by `m5_retirement_plan.py`), and update `test_foundation_freeze.py:341` in lockstep. |
| **HC1-2** | 4-way manifest sync ([`lakefile.toml`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml), [`periphery-manifest.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json), [`lean-architecture.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json), active `lean/` dirs) | Delete all `4` shell dirs (`65` files), remove `4` `[[lean_lib]]` blocks, remove `19` `compat-alias` manifest entries, remove `4` `lake_libs` + `19` `modules`, and clear `compat_alias_modules: []` across `L2-continuous`, `L3-operator`, `L1-L3-constructive` in one commit. |
| **HC1-3** | `GRANDFATHERED_ADMISSION_CARD_MODULES` (`22` live) | Already cleared `38 -> 22` in `108672aeae`; live intersection with the 19 shells is `0`. Confirm `test_anti_drift_gates.py` passes with `0` stale entries. |
| **HC1-4** | All live records under [`theories/becoming/results/records/`](../../theories/becoming/results/records/) (`--strict-fresh`, `767` on `b8e3397d05`) | Canonicalize exactly **7** records citing shell paths (Section 3 below); `11` other records cite preserved Lean namespaces/prose only and need no path change. Re-render record `.md` views and generated indices via `tools/research/research.py` (never hand-edit generated pages per Rule 6). |
| **HC1-5** | Authored EN/ZH fronts + [`_process/navigation/zh-editions.json`](../../_process/navigation/zh-editions.json) | Update `12` shell-path authored docs (`9` under `theories/becoming/` incl. `DAOLI-WEN-FULL-MAP{.md,.zh.md}` + `3` Lean READMEs) plus `4` stale pre-M5 count/prose fronts (`HUMAN-AUDIT-GUIDE{.md,.zh.md}`, `CANONICAL-MAP{.md,.zh.md}`); run `zh_fronts.py --revised` on all `4` tracked ZH fronts (`ALIGNMENT-FOUNDATION.zh.md`, `KERNEL.zh.md`, `CANONICAL-MAP.zh.md`, `HUMAN-AUDIT-GUIDE.zh.md`). |
| **HC1-6** | [`experiments/wall3-fixed-point/`](../../experiments/wall3-fixed-point/verify_wall3_fixed_point.py) (`PRC10`-owned) | Coordinate with `HC1`/`PRC10`: repoint `wall3_glyph_algebra.json:1338` (`layer-joins/LayerJoins/Dephasing.lean` -> `quantum-operator-layer/QuantumOperatorLayer/Dephasing.lean`) and run `verify_wall3_fixed_point.py --write-census` because `lakefile.toml` drops `4` libs. |
| **UFOLD1-1** | [`crypto-closure/check_crypto_closure.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/check_crypto_closure.py) `FROZEN` list | Remove **both** `'observational-fidelity/ObservationalFidelity.lean'` (L70) **and** `'layer-joins/LayerJoins'` (L72) from `FROZEN`. |
| **UFOLD1-2** | `layer-joins/LayerJoins.lean` root umbrella wrapper (deleted in M5) | Deleted atomically when removing `layer-joins/` (`17` `.lean` files total including umbrella). |
| **UFOLD1-3** | [`experiments/external-review-kit/tier1_rewire_plan.py`](../../experiments/external-review-kit/tier1_rewire_plan.py) (`_scan_shell_metadata`) + [`test_tier1_rewire_plan.py`](../../experiments/external-review-kit/test_tier1_rewire_plan.py) | `_scan_shell_metadata` raises `RuntimeError` if `ObservationalFidelity.lean` or `FiniteProbKrylov.lean` is absent on disk; update both files to post-M5 `shells_retired` archival mode in the same commit. |
| **UFOLD1-4** | L1 negative tamper & denylist fixtures (`12` files) | **Keep intact** — never remove negative guards in `endogenous-discovery/test_endogenous_discovery_tampers.py:84`, `probability-closure/check_probability_closure.py:98`, `alignment-frontiers/check_alignment_frontiers.py:278`, `info-theory-closure/check_info_theory_closure.py:58,61`, `tools/research/tests/test_universal_kernel_tampers.py:145`, `tools/research/daoli_glyph_dag.py:473`, `scale-renormalization/check_scale_renormalization.py:70`, `frontier-b/check_frontier_b.py:84`, `open-frontier/check_open_frontier.py:66`, `symbolic-flow/check_symbolic_flow.py:82`, `transition-escape/check_transition_escape.py:64`, and `human-ai-colearning/check_human_ai_colearning.py:51`. |

---

## 3. Record Canonicalization Targets (`7` Live Records)

Every one of these `7` records already contains its canonical mother `proof_bindings` alongside the old shell `proof_bindings`. Canonicalization rewrites `canonical_source`, `counterexamples[].path`, `dependencies[].interface.evidence`, and `references[].path` (deduplicating repeated canonical paths) and drops the redundant shell `proof_bindings`:

1. [`dephasing-image-and-effect-compatibility.json`](../../theories/becoming/results/records/dephasing-image-and-effect-compatibility.json) (`4` shell bindings dropped -> `4` `QuantumOperatorLayer` bindings retained)
2. [`every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root.json`](../../theories/becoming/results/records/every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root.json) (`1` shell binding dropped -> `5` canonical bindings retained)
3. [`finite-probability-and-krylov-foundation.json`](../../theories/becoming/results/records/finite-probability-and-krylov-foundation.json) (`1` shell binding dropped -> `1` `ProbabilityCore` binding retained)
4. [`joins-between-the-layers.json`](../../theories/becoming/results/records/joins-between-the-layers.json) (`5` shell bindings dropped -> `6` `ObservationalChannels` + `QuantumOperatorLayer` bindings retained; historical `_process/research/.../layer-joins-2026-11-30/README.md` reference stays intact)
5. [`observational-fidelity-and-multi-regime-error.json`](../../theories/becoming/results/records/observational-fidelity-and-multi-regime-error.json) (`1` shell binding dropped -> `2` `ObservationalChannels` + `ProbabilityCore` bindings retained)
6. [`one-picture-across-contexts.json`](../../theories/becoming/results/records/one-picture-across-contexts.json) (`1` shell binding dropped -> `1` `QuantumOperatorLayer.GlobalTables` binding retained)
7. [`pairwise-tables-and-independent-generating-points.json`](../../theories/becoming/results/records/pairwise-tables-and-independent-generating-points.json) (`8` shell bindings dropped -> `8` `OperationalSpace.Cones.*` + `QuantumOperatorLayer.QuantumCone` bindings retained)

---

## 4. Papers, Authored EN/ZH Docs & Experiment Scripts

- **Papers (`7` markdown files; both `CITATION-MANIFEST.json` files already have `0` shell paths, and `verify_paper{,5}_claims.py` use preserved Lean namespaces):**
  - [`papers/beyond-prestated-frames/companion/DOSSIER-FORMAL-S1-PT-FS.md`](../../papers/beyond-prestated-frames/companion/DOSSIER-FORMAL-S1-PT-FS.md)
  - [`papers/beyond-prestated-frames/companion/REFEREE-GUIDE.md`](../../papers/beyond-prestated-frames/companion/REFEREE-GUIDE.md)
  - [`papers/compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md`](../../papers/compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md)
  - [`papers/knowing-from-within/companion/DOSSIER-EMPIRICAL-AND-COMPANIONS.md`](../../papers/knowing-from-within/companion/DOSSIER-EMPIRICAL-AND-COMPANIONS.md) (L191: `pass-through/pass-through-verification.json` + `test_pass_through_tampers.py`)
  - [`papers/knowing-from-within/companion/DOSSIER-FORMAL.md`](../../papers/knowing-from-within/companion/DOSSIER-FORMAL.md)
  - [`papers/knowing-from-within/companion/REFEREE-GUIDE.md`](../../papers/knowing-from-within/companion/REFEREE-GUIDE.md)
  - [`papers/knowing-from-within/paper1-immanent-modeling-and-monitors.md`](../../papers/knowing-from-within/paper1-immanent-modeling-and-monitors.md) (including bare `` `layer-joins/` `` -> `` `quantum-operator-layer/` `` at L27)
- **Authored shell-path docs (`12` files: `9` under `theories/becoming/` + `3` Lean READMEs):**
  - [`theories/becoming/ALIGNMENT-FOUNDATION.md`](../../theories/becoming/ALIGNMENT-FOUNDATION.md) & [`ALIGNMENT-FOUNDATION.zh.md`](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) (tracked in `zh-editions.json`)
  - [`theories/becoming/KERNEL.md`](../../theories/becoming/KERNEL.md) & [`KERNEL.zh.md`](../../theories/becoming/KERNEL.zh.md) (tracked in `zh-editions.json`)
  - [`theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md`](../../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md) (L90: `LayerJoins/Dephasing.lean`) & [`DAOLI-WEN-FULL-MAP.zh.md`](../../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.zh.md) (L84: `LayerJoins/Dephasing.lean`)
  - [`theories/becoming/topics/FLAGSHIP-SPINE-GUIDE.md`](../../theories/becoming/topics/FLAGSHIP-SPINE-GUIDE.md) & [`FLAGSHIP-SPINE-GUIDE.zh.md`](../../theories/becoming/topics/FLAGSHIP-SPINE-GUIDE.zh.md)
  - [`theories/becoming/review/ALIGNMENT-ADDENDUM-2026-11.md`](../../theories/becoming/review/ALIGNMENT-ADDENDUM-2026-11.md)
  - [`concern-emergence/README.md`](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/README.md), [`open-ontology/README.md`](../../experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/README.md), [`quantum-operator-layer/PAPER-ATTACK.md`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/PAPER-ATTACK.md)
- **Stale pre-M5 count & shell-list fronts (`4` files):**
  - [`theories/becoming/topics/HUMAN-AUDIT-GUIDE.md`](../../theories/becoming/topics/HUMAN-AUDIT-GUIDE.md) & [`HUMAN-AUDIT-GUIDE.zh.md`](../../theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md) (Step 2 periphery total, `PassThrough`, `16 LayerJoins.*`; `.zh.md` tracked in `zh-editions.json`)
  - [`theories/becoming/topics/CANONICAL-MAP.md`](../../theories/becoming/topics/CANONICAL-MAP.md) & [`CANONICAL-MAP.zh.md`](../../theories/becoming/topics/CANONICAL-MAP.zh.md) (L150 Tier-B table counts & shell list; `.zh.md` tracked in `zh-editions.json`)
- **Additional experiment scripts & checkers:**
  - [`experiments/continuous-ontology-lab/check_continuous_ontology_lab.py`](../../experiments/continuous-ontology-lab/check_continuous_ontology_lab.py) (L79: replace `"PassThrough": LEAN_ROOT / "pass-through"` -> `"RealDynamics": LEAN_ROOT / "real-dynamics"`).
  - [`experiments/cognitive-grammar-dissection/mathlib_host_bridge.py`](../../experiments/cognitive-grammar-dissection/mathlib_host_bridge.py) & [`test_mathlib_host_bridge.py`](../../experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py) (repoint `layer-joins/{pauli-compatibility,dephasing}-verification.json`, `pass-through/pass-through-verification.json`, and `layer-joins/LayerJoins/PauliCompatibility.lean` -> canonical `quantum-operator-layer` & `real-dynamics` paths; refresh sibling dissection JSON artifacts).
  - [`probability-closure/test_probability_closure_tampers.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-closure/test_probability_closure_tampers.py) (L143 mock string `AUDIT_IMPORT\tObservationalFidelity` -> `AUDIT_IMPORT\tObservationalChannels.ObservationalFidelity`).

---

## 5. Exact Execution & Verification Sequence (Post-`UFOLD1` Slot 7)

1. Confirm `UFOLD1` Slot 7 has landed on `main` and `0` non-shell `.lean` files match `^\s*import\s+(ObservationalFidelity|FiniteProbKrylov|PassThrough|LayerJoins)\b`.
2. Re-run this kit's dry-run gate (`EXACT_LEAN=0`; auto-detects `post_ufold1` with `0` rewires needed and computes exact live counts post-`HC-TRAIN-68`):
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/m5-shell-retirement-kit/test_m5_retirement_plan.py -v
   ```
3. Apply the atomic M5 patch (delete 4 shell dirs, update `lakefile.toml` / `periphery-manifest.json` / `lean-architecture.json` / `FOUNDATION-FREEZE-v1.json` / `test_foundation_freeze.py`, canonicalize the 7 records, update the 7 papers + 12 shell-path docs + 4 count/prose fronts + checkers/scripts while keeping all 12 negative tamper/denylist fixtures intact).
4. Run all coupled gates and regenerators in order:
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest \
     tools.research.tests.test_lean_manifest_sync \
     tools.research.tests.test_anti_drift_gates \
     tools.research.tests.test_foundation_freeze -v
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --check-stale --check-tampers
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/check_foundation_freeze.py
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.research.research render
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.research.research check --strict-fresh
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.research.research links
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/zh_fronts.py --revised \
     theories/becoming/ALIGNMENT-FOUNDATION.zh.md \
     theories/becoming/KERNEL.zh.md \
     theories/becoming/topics/CANONICAL-MAP.zh.md \
     theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wall3-fixed-point/verify_wall3_fixed_point.py --write-census
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest \
     experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py \
     experiments/external-review-kit/test_tier1_rewire_plan.py -v
   ```
