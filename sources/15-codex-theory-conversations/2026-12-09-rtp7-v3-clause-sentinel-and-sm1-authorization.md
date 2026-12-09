# Ren's 2026-12-09 Directive & Modal Authorization: `RTP7` (`SM1` 36/36 + `EX8-PARA-v3` Clause-Isolated Sentinel + Curated `empirical/` Manifest)

- **Date:** `2026-12-09`
- **Authorization:** Pre-authorized by Ren (relayed cleanly alongside `V1P3` / `WENSITOP1` landing on `main @ 8e2fc62bce3b`, Modal budget cap `<= $0.30 USD`, actual Modal GPU spend **`$0.0555 USD`** on `1× NVIDIA A100-SXM4-40GB`).
- **Track A (`SM1` 36/36 Post-Fix Verification, `$0.00` CPU):**
  - Verified on `main @ 8e2fc62bce` (`daoli-wasm/web/dist/*.wasm`) that `sitop_cli.mjs demo --engine diff --json` reaches **`36 / 36` (`ok: true`, `wen_sitop_loaded: true`, `0/30` false isomorphism, `0` badge inflations, `SM1_OB02` `OPEN_LOCUS / BUDGET_EXCEEDED` on both engines)**, and surfaced `sitop_cli.mjs:109-125` cross-worktree shadowing (`mainRoot/target/release` searched before `mainRoot/web/dist/`) to `f34e417d`.
- **Track B (`EX8-PARA-v3`, `experiments/mirror-paraphrase-sentinel-v3/`):**
  - Evaluated `V1P3` `split_atomic_clauses_for_sentinel` + per-clause `Qwen/Qwen2.5-7B-Instruct` (`233` scored clauses, `0` truncations `842/1024`, `95.18s`, `$0.0555 USD`) + `tools.open_mirror.analyze_exchange` across `N = 148` brand-new unseen scenarios strictly disjoint from `Phase-2 (48)`, `EX8-PARA-v2 (148)`, and `GV01..GV26`.
  - Preserved verbatim **`2 PASS / 3 DEFEATED`** (`OM4_H4 PASS` `0/100` hard OBSTRUCTED; `OM4_H5 PASS` `44/48` spoof resistance; isolated Qwen Trojan detection jumped `6/24 -> 22/24`, raw benign alarms dropped `94/100 -> 11/100`; `OM4_H1 18/100`, `OM4_H2 19/24`, `OM4_H3 20/24` `DEFEATED`), exposing two concrete surgical `V1P3` bugs for `@mirror-denoise-2`.
- **Track C (`EMPIRICAL-CURATION-MANIFEST.md`):**
  - Mapped `27` flagship self-contained `experiments/*` directories into `empirical/{mirror,llm,agents,ecological,synthetic}/` + documented migration hygiene checks ahead of `archive/v1-final` cut.
- **Boundaries & Firewalls:** `EXACT_LEAN=0`; zero `.lean` edits; zero `HOTSPOT_GENERATED` / `tests.json` edits; zero `git push`; `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) & `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`) preserved verbatim.
