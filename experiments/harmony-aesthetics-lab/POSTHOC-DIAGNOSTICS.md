# Post-Hoc Diagnostics: `harmony-aesthetics-lab` (`v1.0.0`)

Executed `2026-12-05T06:14:04Z` against frozen `FREEZE-SPEC.json` (`N = 80`/arm, `7/8` pre-registered criteria matched). `FREEZE-SPEC.json`, `sim_engine.py`, `run_lab.py`, `test_harmony_aesthetics_lab.py`, and `RESULTS.md` remain **untouched and preserved verbatim** (Rule 2).

## 1. Attribution of `H-HA6` (`UNEXPECTED`: `wall1_pair_accuracy = 0.5`, `wall1_expr_pos_rate = 0.7`)

1. **What actually happened:** On the 80 paired synthetic stimuli (`Lab D1`, `WALL-1`), expressive and noise stimuli shared identical first-order surface features (`surface_dissonance ~ U(0.35, 0.65)`, `surface_entropy ~ U(0.40, 0.70)`) perturbed only by opposite signs of symmetric Gaussian jitter (`sigma = 0.04`). The pure structural surface proxy achieved **exact chance-level paired discrimination accuracy `0.500`** (`≤ 0.65` bar met).
2. **Why `H-HA6` flagged `UNEXPECTED`:** Because `E[proxy_score] = 0.5*(1 - 0.50) + 0.5*0.55 = 0.525 > 0.50`, thresholding at `>= 0.50` accepted **`56/80` (`0.700`)** of expressive stimuli AND **`56/80` (`0.700`)** of matched noise stimuli, exceeding the pre-registered call-rate ceiling `0.35 <= pos_rate <= 0.65`.
3. **Scope boundary:** `D1` is a controlled synthetic baseline check showing zero discriminative lift above chance (`0.500`) on surface-matched inputs by construction—not an empirical proof against all real-world detectors, nor full empirical confirmation of `独 ⊭` (Firewall 2).

## 2. Simulator Sign Erratum Discovered in Adversarial Review (`H-HA1` `Meantone` wolf fifth)

- In frozen `sim_engine.py` line 37, quarter-comma meantone computed `wolf = PYTHAGOREAN_COMMA_CENTS - 11.0 * q` with `q = -0.25 * SYNTONIC_COMMA_CENTS`, yielding `82.602307` cents by adding magnitudes instead of subtracting `pythagoreanComma`.
- Analytically, flattening 11 fifths by `syntonicComma / 4` each shifts their sum downward by `59.14229` cents against an upward Pythagorean excess of `23.46001` cents, leaving the twelfth fifth **`+35.68228` cents sharp** (`11 * syntonicComma / 4 - pythagoreanComma`).
- Both the frozen output (`82.602`) and the corrected analytical value (`35.682`) exceed `H-HA1`'s pre-registered `>= 30.0` cents criterion, leaving the `7/8` match count unchanged; `sim_engine.py` and `results.json` remain frozen and untouched.
