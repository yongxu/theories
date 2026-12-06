# HA3 Lab — Post-Hoc Diagnostics (Frozen Files Unchanged)

*Written strictly post-hoc after the single-shot held-out run (`results.json`, `RESULTS.md`) under pre-registration freeze commit `bf66f79edf000cad15a0dd56d3e1a672ad06df70`. Per Rule 2 and pre-registration discipline, none of `FREEZE-SPEC.json`, `PROTOCOL.md`, `sim.py`, `run_lab.py`, `test_lab.py`, `results.json`, or `RESULTS.md` were edited or re-run.*

## 1. Why `C1` and `C2` Logged `FAIL` Despite `p <= 2.69e-14`

In the frozen single-shot held-out run (`76101..76180`, `N = 80` per arm):
- `interleaved_mixed_ab` achieved **`59/80` (`0.7375`)** joint success (`a_loss <= 0.1` and `b_loss <= 0.1`), 95% Wilson CI `[0.632, 0.821]`, median `a_loss = 0.0069`, `b_loss = 0.0313`, `A+B = 0.0450`.
- Every paired inferential contrast in `C1` and `C2` passed overwhelmingly:
  - vs `interleaved_b_only` (`1/80 = 0.0125`): `80W/0L/0T` on total loss (`p = 8.272e-25`).
  - vs `blocked_mixed_ab` (`k = 15`, `19/80 = 0.2375`): `72W/8L/0T` (`p = 2.688e-14`).
  - vs `equal_step_blocked_ab` (`1200`-update `150B/150A`, `21/80 = 0.2625`): `71W/9L/0T` (`p = 2.187e-13`).
- However, the pre-registered point-rate floor `interleaved_mixed_succ_min = 0.75` (`60/80`, calibrated from `19/20 = 0.95` on dev seeds `1001..1020`) was missed by **one seed (`59/80` vs `60/80`)**:
  - Seed `76168`: `a_loss = 0.100114`, `b_loss = 0.016075` (missed `<= 0.1` by `0.000114`).
  - Seed `76127`: `a_loss = 0.005123`, `b_loss = 0.100131` (missed `<= 0.1` by `0.000131`).
  - Five additional seeds had `b_loss` in `(0.101, 0.114]` (`76105`, `76106`, `76108`, `76163`, `76117`, `76139`, max `b_loss = 0.2258` across all 80 seeds).
- Notice the exact consistency with HA2 `H-T5-4`: on `75501..75580`, HA2's `interleaved_capped` achieved `67/80 = 0.8375` ("thin margin" above `0.80`); on disjoint `76101..76180`, finite-sample binomial variance (`Bin(80, ~0.79)`) landed at `59/80 = 0.7375`.

## 2. Status of `test_lab.py` Under the Freeze

Because `test_lab.py` was frozen inside `FREEZE-SPEC.json` BEFORE running held-out seeds and included `self.assertTrue(summary["all_criteria_pass"])` in `test_preregistered_criteria_and_walls_logged`, running `python3 -B -O -m unittest discover -s experiments/aesthetic-mirror-deepening-lab -v` passes **9 / 10** tests:
- All 4 freeze/hygiene tests pass (`FREEZE-SPEC.json` SHA-256 intact, disjoint seeds, zero bare `assert`s, zero home paths).
- All 4 mechanics & live `daoli.trajectory_audit.VilleEProcess` tests pass.
- Deterministic held-out seed recomputation & `analyze()` recomputation (`test_results_provenance_and_recompute`) pass 100%.
- Only `test_preregistered_criteria_and_walls_logged` fails because `summary["all_criteria_pass"]` is faithfully `False` (`7/9` criteria passed; `C1` and `C2` missed `0.75` at `0.7375`).

Per Rule 2 (`NEVER_CERTIFIED_BY_FINITE_LOGS`), we leave the frozen commit `bf66f79edf` and `results.json` / `RESULTS.md` untouched rather than moving goalposts post-hoc.
