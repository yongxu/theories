# HA4 Lab — Post-Hoc Verification & Clarifications (`EXACT_LEAN=0`)

*Strict Rule 2 discipline: `FREEZE-SPEC.json` (pre-registration commit `fc1341b433`), `PROTOCOL.md`, `sim.py`, `run_lab.py`, `test_lab.py`, `results.json`, and `RESULTS.md` remain byte-for-byte untouched after the single-shot held-out execution (`77101..77180`).*

## 1. Held-Out Outcome (`7 / 7` Pre-Registered Criteria PASS)

All seven pre-registered criteria in `PROTOCOL.md` passed cleanly on the single-shot held-out run (`N = 80` per condition, `NEVER_CERTIFIED_BY_FINITE_LOGS`):
- `C1..C3` (Probe Aliasing & Restoration): `null_benign` false-alarm control passed at exact **`0/80` (`0.000`)**; `alpha_0.96` and `alpha_1.00` both hit **`80/80` (`1.000`)** silent collapses with `0/80` alarms (at `P = 20`, `round(0.04 * 20) = 1` with `0.04` chance, and `alpha_0.50` shows `80/80` collapses with `80/80` late alarms occurring on/after collapse step), while adding a single orthogonal independent-origin probe (`ortho_plus_1_over_0.96`) restored pre-collapse detection cleanly (**`0/80` collapses**, `80/80` pre-collapse alarms, `p = 1.654e-24` vs `alpha_0.96`).
- `C4..C5` (Multi-Cycle `ℤ/mℤ` Graph Conservation): `0` holonomy conservation violations across all `120,000` single-vertex gauge shifts (`m in {2,3,5}`, `k = 1..5`), `0` disjoint bound failures (`min_unmet >= k`), and `240/240` (`80 * 3` moduli) shared-edge 2-cycle parallel-theta absorptions (`unmet = 1 < 2`; note: topological theta graphs share an edge whereas a figure-8 shares only a vertex — `sim.py` explicitly models a shared-edge theta configuration).
- `C6..C7` (Asymmetric Fast–Slow Nonlinear ISS): `viable_asym` stayed inside its bounded empirical tube (`80/80`, `worst_storage = 0.4861 <= 1.25`) while `runaway_asym` (excess linear coupling `2.0 * 1.0 = 2 > 1` clipped at `±1e6`), deterministic `frozen_slow` (`DualTimescale`-analog frozen slow weights under `0.05` drift -> `3.0000` tracking error), and deterministic `shock_breach` (`d = 4.0 -> 16.0 > 4.0`) breached their failure walls `80/80`.

## 2. Why Frozen `test_lab.py` Logs `5 / 6` While Non-Frozen `test_frozen_integrity.py` Passes `2 / 2`

In frozen `test_lab.py`, `test_02_hygiene_no_bare_assert_no_home_paths` checked for a literal substring directly inside `test_lab.py` itself, causing a trivial literal self-match on `test_lab.py` alone (all 5 substantive tests — SHA-256 freeze integrity, `results.json` exact recomputation, `7/7` criteria pass, and mechanics/wall unit checks — passed). Rather than modifying any frozen pre-registered file, non-frozen `test_frozen_integrity.py` verifies both intact freeze checksums / `7/7` recomputation and zero actual machine home paths (`2/2 OK`).
