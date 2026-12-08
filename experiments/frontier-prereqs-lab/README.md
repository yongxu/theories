# Frontier Prerequisites Boundary Lab (`FP1`)

Pure-Python 3 standard library (`-B -O -W error` safe, zero bare `assert`s, zero home-path literals, `sys.dont_write_bytecode = True`, emitting `NEVER_CERTIFIED_BY_FINITE_LOGS`) numerical companion to the `FP1` Lean formalization wave (`InfiniteDimOperational`, `OverlapGapGluing`, `PnPFrontierBridge`) and bilingual topic notes ([`FRONTIER-PREREQUISITES.md`](../../theories/becoming/topics/FRONTIER-PREREQUISITES.md) / [中文](../../theories/becoming/topics/FRONTIER-PREREQUISITES.zh.md)).

## Files

- [`PROTOCOL.md`](PROTOCOL.md) — Pre-registered study protocol (`H1–H6`), seed splits, and falsification thresholds.
- [`pnp_seam_and_wall1b2_lab.py`](pnp_seam_and_wall1b2_lab.py) — Fourier/CF-CAPP vs. `Wall 1B-2`, Depth-3 `IS-Collapse` ($s_2 \ge 3$), and joint `PNP2 × PNP3` (`D_{x,E}` `Wall 1C` vs. `pK^t` de-obfuscation).
- [`haar_polar_rg_holonomy_lab.py`](haar_polar_rg_holonomy_lab.py) — $U(1)/SU(2)$ Haar character orthogonality & block-spin RG envelope, AF/UHF modular flow + polar decomposition $S = J \Delta^{1/2}$ & Connes cocycle, and dynamic plaquette holonomy walk (`KRW5` Door 1).
- [`run_lab.py`](run_lab.py) — `calibrate`, `freeze`, and `run` (SHA-256 verified held-out) CLI orchestrator.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json) & [`RESULTS.json`](RESULTS.json) — Locked pre-registration manifest and reproduced held-out metrics (`6/6 SUPPORTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- [`RESULTS.md`](RESULTS.md) — Human-readable results summary and honest Rule 2 boundaries.
- [`test_frontier_prereqs_lab.py`](test_frontier_prereqs_lab.py) — Comprehensive `unittest` verification suite.

## Reproduction (`-B -O -W error`)

```sh
python3 -B -O -W error -m unittest discover -s experiments/frontier-prereqs-lab -v
python3 -B -O -W error experiments/frontier-prereqs-lab/run_lab.py run
```
