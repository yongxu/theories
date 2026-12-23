# T1-15 + N1-06 Controlled Exact-Rational Results

> **Corrected on 2026-12-23: read [`ERRATUM.md`](ERRATUM.md) first.** H3 is an identity check and H5 was not met as first written; the overall verdict is `MIXED`. The table below prints what the program computed.

- **Experiment ID**: `T1-15-CONSTRAINED-AUTHORITY-V1`
- **Standing**: `author-built-controlled` (deterministic exact-rational study; NOT external-world evidence)
- **Overall Verdict**: `PASS`
- **Arithmetic**: `int` + `fractions.Fraction` only (zero floats, zero bare `assert`)
- **Firewalls**: `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) · `独 ⊭` (`PARAM_INDEP_UNDECIDABLE`)

## Verdict Summary

| Hypothesis | Verdict | Key Exact Witness |
|---|---|---|
| H1 `rB` thresholds & exclusion | `PASS` | direct `0/1`, mono `0/1024` at 10 vs ok at 11, rev `0/500` at 3 vs ok at 4; excluded `2`/9r |
| H2 Symmetric 3-mode grid | `PASS` | expand_sunset `6/13`, maintain `30/91`, contract `12/91`, expand_permanent `1/13` |
| H3 Astra info-equalized null | `PASS` | all privileged gaps > 0 (`True`), all equalized gaps == 0 (`True`), same-game restricted-action coord residual > 0 (`True`) |
| H4 Overstay & recall trap | `PASS` | overstay failure cells `60`, short-horizon trap cells `14` |
| H5 Rival baselines | `PASS` | sunset delay ties maintain at slip `12` rounds (`160 == 160`) and strictly loses at slip `13` rounds; budget-matched credit flips winner across recall costs |

## H1 Details (`rB` Quota Transition)

- Direct `1 -> 5`: stock `48` ends at `0`; stock `49` finishes at `steady(5, 1)` with min stock `1`.
- Monotone step (no return to `1`): all `1024` five-step prefixes in `{2..5}^5` collapse at stock `10` (min deficit `10`); `1 -> 2 (x24) -> 5` at stock `11` finishes at `steady(5, 55)` with min stock `1`.
- Reversible step-and-return: all `500` tested prefixes collapse at stock `3`; the 9-round cycle (`2`, then `1`x8) x 12 + `5` at stock `4` finishes at `steady(5, 4)` with min stock `1`.
- **Entrant-exclusion cost (`独 ⊭`)**: `34` vs `36` untaught entrants per 9-round cycle (`2` excluded/cycle; `24` excluded across 108 buildup rounds).

## H3 Details (Astra Info-Equalized Null Control)

| Prior | Privileged Auth | Privileged Dec | Priv Gap | Equalized Gap |
|---|---|---|---|---|
| `uniform` | `0/1` | `6/1` | `6/1` | `0/1` |
| `skewed` | `0/1` | `24/5` | `24/5` | `0/1` |
| `bimodal` | `0/1` | `12/5` | `12/5` | `0/1` |

## Scope and Honest Limits

- Author-built controlled model: confirms exact logical implications and boundary flips inside the stated discrete dynamics.
- Does NOT calibrate real-world governance overhead, exclusion harm, or crisis demand (`验 ⊭`).
- Does NOT settle whether reaching quota `5` justifies excluding `2` untaught entrants per 9-round cycle (`独 ⊭`).
