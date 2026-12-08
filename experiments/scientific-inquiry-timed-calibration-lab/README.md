# Scientific Inquiry Timed & Calibration Lab

Closes `scientific-inquiry-foundation` `next_delta` Part 2 (`Becoming.TimedResponse` §16, `Becoming.FallibleInquiry`, and `theories/becoming/history/SCIENTIFIC-PHILOSOPHY.md` §3.2, §3.4, §7 & §14).

## Structure

- [`PROTOCOL.md`](PROTOCOL.md): Pre-registered protocol, disjoint dev/held-out seed ranges, parameters, and 8 criteria (`C1..C8`).
- [`timed_calibration_lab.py`](timed_calibration_lab.py): Pure-stdlib Track A paired CRN co-shift / calibration probe simulator, Track B real-clock SQLite WAL 3-stage execution (`assigned -> delivered -> executed` vs physical deadline `D = 18.0 ms`) inside `tempfile.TemporaryDirectory()`, and live `daoli.trajectory_audit.VilleEProcess` four-bucket audit.
- [`freeze_spec.py`](freeze_spec.py): Locks SHA-256 hashes of frozen protocol and runner files into [`FREEZE-SPEC.json`](FREEZE-SPEC.json) before held-out execution.
- [`run_lab.py`](run_lab.py): Verifies freeze SHA-256s and runs dev (`--dev`) or held-out (`N = 80` Track A, `N = 64` Track B) evaluations, writing [`RESULTS.json`](RESULTS.json) and [`RESULTS.md`](RESULTS.md).
- [`TESTS_ENTRY.json`](TESTS_ENTRY.json): Registry entry matching the `TESTS_ENTRY.json` schema.
- [`test_timed_calibration_lab.py`](test_timed_calibration_lab.py): Integrity, SQLite WAL timing, Ville e-process, and four-wall verification suite.

## Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/scientific-inquiry-timed-calibration-lab -v
```

## Boundaries

- `EXACT_LEAN=0`: zero `.lean` files modified.
- `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) and `独 ⊭`: finite passing trials never certify universal safety or entail normative claims.
