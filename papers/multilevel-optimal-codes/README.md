# Paper 6 — The Universal Grammar of Multi-Level Codes (Row `PP3` / `MC1`–`MC4`)

Standalone deliverable directory integrating the Lean 4 formal kernel (`MultiLevelCodes`, rows `MC1` + `MC2` + `MC4`), the pre-registered computational stress laboratory (`MC3`: `5/9 PASS`), the pre-registered intervention & cross-domain benchmark suite (`MC4`: `4/8 PASS`), publication vector graphics (`figures/`), LaTeX source (`.tex`), and compiled PDF (`.pdf`).

## Package Contents

- [`paper6-universal-grammar-of-multilevel-codes.md`](paper6-universal-grammar-of-multilevel-codes.md) — Primary English academic manuscript (`114` verified Lean theorems across `164` declarations; `MC3` `5/9` + `MC4` `4/8` honest empirical synthesis; real-world benchmarks over the IUPAC 64-codon genetic code, official Unicode 18.0 `Unihan_Variants.txt` / ISO 639-3 / ISO 15924, and pure-Python REINFORCE agents; 100% 4-column Premise-to-Claim Audit Table).
- [`paper6-glyph-kernel-companion.zh.md`](paper6-glyph-kernel-companion.zh.md) — `字 × 数学/逻辑` Chinese conceptual kernel companion aligned strictly to `DL2`'s four-role glyph schema (`Map / Projection / Construction / Orientation`) plus tagged local mathematical notation.
- [`paper6-universal-grammar-of-multilevel-codes.tex`](paper6-universal-grammar-of-multilevel-codes.tex) & [`paper6-universal-grammar-of-multilevel-codes.pdf`](paper6-universal-grammar-of-multilevel-codes.pdf) — Self-contained LaTeX summary and compiled ReportLab PDF with native vector synthesis plots (full `114`-row audit ledger in `paper6-universal-grammar-of-multilevel-codes.md` §8).
- [`figures/`](figures/fig1_decoupling_phase_and_lockin.svg) — `fig1_decoupling_phase_and_lockin.svg`, `fig2_bottleneck_mc3_vs_mc4_coverage.svg`, and `fig3_crawford_sobel_probes_and_rl.svg` rendered directly from `results.json` and `mc4_results.json`.
- [`companion/CITATION-MANIFEST.json`](companion/CITATION-MANIFEST.json) — Machine-checkable anchor table covering all `164` declarations (`114` theorems), `21` cited external anchors (`Becoming.*`, `OpenOntology.*`), `MC3` & `MC4` freeze provenance, and publication artifacts.
- [`companion/verify_paper6_claims.py`](companion/verify_paper6_claims.py) — Standalone `-O`-safe verifier (`stdlib` + `pypdf` for strict PDF structural verification; `python3 -B -O companion/verify_paper6_claims.py --require-paper`).
- [`companion/build_paper6_figures_and_pdf.py`](companion/build_paper6_figures_and_pdf.py) — Live figure/LaTeX/PDF builder.
- [`companion/REFEREE-GUIDE.md`](companion/REFEREE-GUIDE.md) & [`companion/REFEREE-AUDIT-LOG.md`](companion/REFEREE-AUDIT-LOG.md).

## Epistemological Guardrails & Provenance Erratum

1. **Zero Hidden Axioms in L1:** `MultiLevelCodes.Core` (`61` theorems, `87` declarations) and `MultiLevelCodes.Learning` (`27` theorems, `39` declarations) carry `[]` (`0` axioms). `MultiLevelCodes.Dynamics` (`26` theorems, `38` declarations) uses only standard Mathlib axioms `[Classical.choice, Quot.sound, propext]`.
2. **Firewall 1 / Rule 2 (`MC3` + `MC4`):** Both [`FREEZE-SPEC.json`](../../experiments/multi-level-codes-lab/FREEZE-SPEC.json) (`ad27bf3517`) and [`MC4-FREEZE-SPEC.json`](../../experiments/multi-level-codes-lab/MC4-FREEZE-SPEC.json) (`a8571acdde`, SHA-256 `7303b5c27bb5994722778013278f95724822a0bac87dfb1204da86cd3c49353e`) were committed prior to code execution, and all failed predictions (`MC3`: `P-B1, P-B2, P-C2, P-C3`; `MC4`: `P-B5, P-C4, P-R1, P-R4`) are preserved verbatim. *MC3 Timezone Erratum:* `FREEZE-SPEC.json`'s `created_utc` recorded local UTC+7 clock `2026-12-03T02:11:00Z` (`19:11:00Z` UTC), strictly prior to freeze commit `ad27bf3517` (`19:15:13Z`) and simulation commit `86ea5e164d` (`19:16:56Z`).
3. **Firewall 2 (3-Premise Non-Entailment):** Conditional on `Becoming.Kernel.Modal.ParamIndep`, a satisfiability witness `optLaw p v`, and a same-dynamics counter-valuation failing `Worth v₀`, formal optimality never entails normative superiority (`MultiLevelCodes.Core.symbol_optimality_never_entails_worth`).
4. **Local Only (`AGENTS.md` Rule 7):** Strictly local until Ren directs otherwise.
