# `EV19` — Real Ecological System Freeze vs Equally Informed Rivals

[Becoming Workboard](../../_process/BECOMING-WORKBOARD.md) · [`v2` Protocol Freeze (`PROTOCOL-FREEZE-v2.md`)](PROTOCOL-FREEZE-v2.md) · [`v2` Blind Results (`RESULTS-v2.md`)](RESULTS-v2.md) · [`v1` Stage 1 Selection (`SCOUT-AND-SELECTION.md`)](SCOUT-AND-SELECTION.md) · [`v1` Stage 2 Freeze (`PROTOCOL-FREEZE.md`)](PROTOCOL-FREEZE.md) · [`v1` Stage 3 SI Audit (`STAGE3-DATA-AUDIT.md`)](STAGE3-DATA-AUDIT.md) · [Tests Ledger](../../TESTS.md)

> **Summary across `v1` and `v2` (`NEVER_CERTIFIED_BY_FINITE_LOGS` · `PARAM_INDEP_UNDECIDABLE`):**
> - **`v1` (Sanchez & Gore 2013, *PLOS Biology*, preserved verbatim for `CONV1`/`CONV2`):** Stage 1 + Stage 2 freeze (`FREEZE-SPEC.json` SHA-256 `59e11967c35b...`) audited all 6 public PLOS SI files (`STAGE3-DATA-AUDIT.md`); zero machine-readable CSV/XLS tables existed in SI (`stage3_no_raw_numeric_table_in_plos_si`), so scoring halted honestly without plot fabrication.
> - **`v2` (Figueiredo, Wagner & Kümmerli 2021, *Mol. Ecol.*, `CC0-1.0` Dryad `doi:10.5061/dryad.34tmpg4kw` / Zenodo `5165256`):** Stage 2 protocol (`FREEZE-SPEC-v2.json` SHA-256 `524d57e03aefeec994842116225c656dbf28a9daeb21729d3caf08fbbeeaff17`) was committed at `f4841d6b1fc5d5a7b94e73575afa3ae579865e8e` **before** opening outcomes, then scored in a single blind shot (`2,873` clones, `700` supernatant assays, `144` populations; `0` skipped rows) with `Op 14` WASM (`"DCERT\x01"`) + `tools/daoli.py audit-trajectory`:
>   - **`H3` (`PASS`, `p = 1/4001`):** Spatial viscosity protects `PVD/OD_rel` under `Low Iron` (`T7 = 1.2540` vs `T1 = 0.4730`, cheater share `13/80` vs `89/160`), and `High Iron` decouples/reverses it (`DiD = +1.5256`, `p = 1/4001`).
>   - **`H4` (`PASS`):** `2` mean-safe regimes (`T2`, `T4`) exhibit `>= 2/16` population collapses (`4/16` and `3/16` below `0.5`) despite regime grand means `>= 1.14`, refuting mean-field sufficiency.
>   - **`H2` (`DEFEATED`):** Out-of-regime `k=3` coupled ansatz `M_H` (`RMSE 1.2123`) lost to equal-budget additive `R2` (`RMSE 1.0710`, `32–32` population ties, `p = 0.5497`) because `T3` (`High Iron, Low Viscosity`) showed strong hyperproduction (`2.0695`).
>   - **`H1` (`REFUSED_VACUOUS_TARGET`):** `mean_change_OD >= 0.5` yielded `0` negatives (`[0.6078, 1.7921]` normalized to ancestral `1.0`).
>   - **`EV18` disjoint-donor plural loop:** `NOT` tested in this single-species public-good dataset (`ev18_plural_loop_tested: false`).

---

## Verify Locally (Zero External Data Required for Unit Tests)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/horizon-and-system/ev19_evaluator.py --verify-freeze
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/horizon-and-system/ev19_v2_evaluator.py --verify-freeze
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/horizon-and-system/ev19_v2_evaluator.py --dry-run
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/horizon-and-system -v
```
