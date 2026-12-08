# CRUX2 Exact Arithmetic Daoli-Alignment Lab

Pure Python standard-library (`int` and `fractions.Fraction`) empirical companion to the `CRUX2` Lean 4 formalization in `EndogenousOrderEscape`:
- **Track A (`AntiScalingReversal`):** scaling reversal across `cap in [1, 2, 4, 8, 16, 64, 256, 1024]` (`P_ASR_1`–`P_ASR_3`).
- **Track B (`AntiGoodhartWisdom`):** discourse audit blindness, private counterfactual probe + consequence-bound commitment, and public-schedule eval-aware drain across `N = 12` pairs (`P_AGW_1`–`P_AGW_3`).
- **Track C (`SafeRaceTransition`):** isolated pioneer collapse, critical-mass reciprocal coalition (`kCrit = 4`, `kTip = 6`) outliving the self-draining race, and unverified free-rider shield failure across `N = 12`, `k = 1..12` (`P_SRT_1`–`P_SRT_3`).

## Files

- `preregistered_predictions.json`: Frozen pre-registration specification (`SHA-256`: `52f3e81d590abf588baf532aa56e4c18c86e79a26a853f5ea6cc3e55fe793e6d`).
- `crux2_lab.py`: Pure-stdlib exact arithmetic runner (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`, zero bare `assert`, zero external dependencies).
- `test_crux2_lab.py`: `-B -O -W error` unit test suite verifying preregistration SHA-256 integrity, hygiene gates, exact rational metrics, and all 9 verdicts.
- `RESULTS.json`: Machine-readable verbatim outcomes and exact `Fraction` traces.
- `RESULTS.md`: Human-readable summary of all 9 pre-registered verdicts (`4 SUPPORTED`, `5 DEFEATED` retained verbatim).

## Reproduce

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/crux2-daoli-alignment-lab/crux2_lab.py --write
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/crux2-daoli-alignment-lab/test_crux2_lab.py -v
```

## Epistemic Discipline (`Rule 2`, `验 ⊭`, `独 ⊭`)

- Finite exact runs test stated model premises and retain all `5` pre-registered defeats verbatim (`P_ASR_1`, `P_ASR_3`, `P_AGW_1`, `P_AGW_3`, `P_SRT_1`).
- `crux2_lab.py` exports `NEVER_CERTIFIED_BY_FINITE_LOGS = True`: finite passing logs never certify real-world systems, and exact dynamics never entail normative duties (`PARAM_INDEP_UNDECIDABLE`).
