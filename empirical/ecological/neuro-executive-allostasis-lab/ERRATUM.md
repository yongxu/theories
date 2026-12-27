# Erratum: `DE-31` Standing Disclosure (`neuro-executive-allostasis-n8-n10-v1`)

- **Date:** 2026-12-27
- **Scope:** Standing clarification only — **all original frozen files and recorded outputs are preserved untouched.**
- **Rule anchor:** [`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) (synthetic self-tests must be separated from external-world empirical falsification); contrast [`DE-21`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md).

---

## 1. Disclosure: `author-built` Synthetic Simulation, Not External-World Neuroscience

Despite residing under `empirical/ecological/` and carrying the header **`Row: NCD3 (10/10 Neuroscience Crosswalk Closure)`** in [`RESULTS.md`](RESULTS.md) (and `10/10 empirical-boundary coverage` in [`README.md`](README.md)), **`neuro-executive-allostasis-n8-n10-v1` is an `author-built` pure-stdlib CPU synthetic simulation, NOT external-world biological or human neuroscience data.**

Key facts verified from [`RESULTS.md`](RESULTS.md) and [`FREEZE-SPEC.json`](FREEZE-SPEC.json):

| Field | Value |
| :--- | :--- |
| Study ID | `neuro-executive-allostasis-n8-n10-v1` |
| `FREEZE-SPEC.json` SHA-256 | `4e154fe29c4e051c9517c27bae2a6be7417c08cda822b3ba6c2c2708e7eaff87` |
| `results/heldout_results.json` SHA-256 | `60615efca04ec739587e8e6f8282a9f9b3d89d540dbbe02e05001d2774773ccb` |
| Held-out cohort | `n = 50` unseen synthetic seeds (`60001..60050`), `15` arms = `750` trajectories |
| Wall time | `0.0841s` (single-process CPU simulation) |
| Paired contrasts (`H1–H6`) | All 8 paired contrasts recorded **`50/0/0`** (`50 wins, 0 losses, 0 ties`; `one_sided_p = 2^-50 < 0.008333333333`) |
| Recorded boundaries | `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`) |

Under `DE-31`, `50/0/0` wins over hand-coded dynamical equations in `0.0841s` measure behavior of the authors' own stipulated model (`models.py`) under synthetic seeds; they **do not** constitute biological, clinical, or human experimental evidence, and must not be cited as an external-world validation of neuroscience claims.

## 2. Contrast with External-World Blind Human Data (`EMP1-E3`)

For actual public human data testing in the same `empirical/ecological/` tree, see [`../emp1-e3-neuro-public-blind/RESULTS.md`](../emp1-e3-neuro-public-blind/RESULTS.md) (`EMP1-E3`, Zenodo `5648055` SCR with `N = 61` subjects and `Adalearn_Pupil` with `N = 28` subjects), which returned **`0/5 DEFEATED`** (`0 PASS`, `5 DEFEATED`) under single-shot blind evaluation and is logged under **`DE-21`**.

## 3. Archive & Tooling Note

- `RESULTS.md` and `FREEZE-SPEC.json` reference the legacy auditor `tools/daoli.py` (no longer present at the repository root in this checkout).
- All frozen files listed in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`PROTOCOL.md`, `models.py`, `run_trial.py`, `score_and_audit.py`), plus [`RESULTS.md`](RESULTS.md), [`README.md`](README.md), [`TESTS_ENTRY.json`](TESTS_ENTRY.json), and `results/`, remain unmodified.
