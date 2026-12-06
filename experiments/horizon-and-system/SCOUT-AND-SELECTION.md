# `EV19` Stage 1 — Candidate System Scout & Pre-Selection Matrix (No Data Opened)

> **Rule 2 & Rule 7 Compliance (`data_opened: false`):** All candidate evaluations below rely exclusively on published problem formulations and the repository's existing [`BECOMING-WORKBOARD.md`](../../_process/BECOMING-WORKBOARD.md) (`EV19` row) brief. **Zero external data files were opened or downloaded.**
> **Context:** [`2026-11-30-no-toy-work-the-link-to-complete.md`](../../sources/15-codex-theory-conversations/2026-11-30-no-toy-work-the-link-to-complete.md) (Ren's critique against non-discriminating "agreement" tests against a lab system's own published ODE).

---

## 1. Pre-Stated Selection Criteria (Ranked Before Selection)

1. **Exact `EV17`/`EV18` Premise Mapping:** Every premise component (`shared condition`, `renewal`, `standing draw`, `drawing kind`, `conditions apart`) must map cleanly to pre-existing experimental controls before data inspection.
2. **Sharp Rival Discrimination on Identical Inputs:** The dataset must include factorial variation along at least two orthogonal axes (`total density N_0` and `cooperator fraction f_0`) so `M_H` can be scored blindly against genuinely weaker, equally parameterized rivals (`R1_PriceSelectionSign`, `R2_DensityOnlyAllee`) rather than testing only for vacuous agreement with a published 2D ODE (`R3`).
3. **Public Reuse License & Verifiable Trajectory Outcomes:** Open CC0/CC-BY supplementary time-series datasets (`< 25 MB`) without ambiguous censoring.
4. **Honest Non-Tested Scope (`EV18` Plural Loop):** Clearly state whether producer–consumer self-return violates `EV18`'s distinct-donor plural loop assumption.

---

## 2. Candidate Evaluation Across `_process/board/rows/EV19.md` Options

| Candidate System | `EV17`/`EV18` Premise Map | Orthogonal `(N_0, f_0)` / Rival Discrimination | Public Reuse & Trajectory Granularity | Decision |
|---|---|---|---|---|
| **1. Sanchez & Gore (2013)** *PLOS Biology* — Yeast `SUC2+` cooperators vs `suc2Δ` cheaters across `(N_0, f_0, D)` | **Exact:** Glucose pool (`shared`), invertase hydrolysis (`renewal`), serial dilution `D` (`draw`), `suc2Δ` (`drawers`), isolated vs mixed cultures (`apart`). | **Strong vs `R1` & `R2`:** Experiment directly exhibits *same positive cheater selection* in both persistent and collapsing groups (`R1` blind) and orthogonal `(N_0, f_0)` phase planes (`R2` blind), while predicting honest *equivalence* to `R3` ODE. | **CC-BY 4.0** (*PLOS Biology* supplementary datasets `s001–s004`, `< 5 MB`). Explicit trajectory time series to extinction or bistable attractor. | **SELECTED** (with honest `EV18` plural-loop disclaimer & `R3` equivalence control) |
| **2. Kerr, Neuhauser, Bohannan & Dean (2006)** *Nature* — Phage & *E. coli* under local vs global migration | Good spatial `conditions apart` map, weak scalar `margin / draw` parameterization (`N_0` vs `f_0` phase separation coarser). | Harder to separate `M_H` cleanly from `R2_DensityOnlyAllee` using identically shared initial scalars without spatial graph fitting. | Supplemental metadata fragmented / older format. | **NOT SELECTED** (deferred) |
| **3. Rainey & Rainey (2003)** *Nature* — *Pseudomonas fluorescens* wrinkly-spreader mats & cheats | Strong `mutual support / draw` biological story (`mat stability`). | Mostly endpoint / microcosm collapse proportions rather than fine `(N_0, f_0, D)` time-series grids for crossing-horizon bounds `T_cross`. | Limited high-resolution trajectory grids. | **NOT SELECTED** (deferred) |

---

## 3. Explicit Scope Boundary of Selected System (`Sanchez & Gore 2013`)

- **Why this answers Ren's 30 Nov warning:** We explicitly **do not** claim superiority over Sanchez & Gore's own published 2D ODE (`R3`), which captures the same `(f_0 * N_0)` feedback (`P4_EQUIV` predicts statistical agreement within `±1/20`). Instead, the sharp falsifiable test is whether `(M_H)` quantitatively separates real microbial fates where **both `R1` (cheater selection sign alone) and `R2` (density-only Allee threshold with identical 1-scalar parameter budget)** break on the exact same inputs.
- **Explicit non-tested claim:** Because `SUC2+` cooperators consume part of the hydrolyzed glucose they generate, **`EV18`'s disjoint-donor plural loop premise is NOT tested here.**
