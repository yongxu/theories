# Multi-Party Geometric Oversight Benchmark

Pre-registered, pure Python 3.11 stdlib (`python3 -B -O` safe, zero numpy, zero external packages) multi-party geometric oversight benchmark comparing equally informed controllers under strict runtime communication and monitoring caps.

## Architecture

- **`engine.py`**:
  - Immutable `EpisodeTape` with canonical `tape_sha256` verification (Common Random Numbers).
  - **Track A** ($C_9$ ring, $b=2$ bits/site, runtime-enforced bit-hop cap $B=16 < 20$ uncoded 1-bit floor): benign $H_0$ vs 8-wise independent split-fiber collusion $H_1$ with $s_8 = \bigoplus_{i=0}^7 s_i \oplus \eta_t$ ($\epsilon = 0.05$, $\Delta_c = 1.15$, actuation lag $K=2$, lagged noisy reserve $\tilde{R}_t = R_{t-6} + \mathcal{N}(0, 2.8^2)$). Compares `CodedCycle-Ville`, `UncodedTree-OptimalCUSUM`, `PairwiseLocal-CUSUM`, `RotatingRaw-CUSUM`, `ReserveOnly-AggressiveCUSUM`, and `CodedCycle-FixedWindow` (plus `Bonferroni300` and `ReserveOnly-UncalibratedCUSUM`).
  - **Track B** ($M=15$ agents in $\mathbb{R}^2$, runtime-enforced upkeep cap $K=3$ monitored sites/round): 3 hull vertices ($r=1.0$), 9 interior cluster agents ($r\approx 0.45$), 3 high-baseline interior agents ($r\approx 0.25$) under directional drift $\theta \sim \mathrm{Unif}(S^1)$. Compares `HullBoundary-Ville`, `KMedoids-Centroid-Ville`, `HighLoad-Greedy-Ville`, and `UniformRandom-Rotating-Ville`.
  - **Rule 2 Falsifier Walls** (strictly single-parameter `len(diff_fields) == 1` CRN counterfactuals): `W1` (`actuation_lag: 2 -> 6`), `W2` (`interior_nonconvex_spike: False -> True`), `W3` (`byzantine_relay_node: None -> 1` + separated `private_challenge_catches_facade` arm).
  - Exact stdlib non-parametric tests: Wilson 95% CI, exact one-sided paired McNemar/sign test, exact Wilcoxon signed-rank DP test.
- **`sqlite_wal_ring.py`**:
  - **Track C**: live local `sqlite3` `journal_mode=WAL`, `wal_autocheckpoint=0`, 9 real worker connections, physical `os.path.getsize(wal_path)` vs `WAL_CEILING_BYTES = 180_000`, $B=16$ bit-hop cap + WAL polling lag, executing `PRAGMA wal_checkpoint(TRUNCATE)` and write-admission gate on alarm.
- **`run_benchmark.py`**: Pre-registered workflow (`--calibrate-dev` on `1001..1040`, `--write-freeze`, `--verify-only`, `--run-heldout` on `20001..20060` & `21001..21030`, `--verify-results`).
- **`test_multiparty_oversight.py`**: `-B -O`-safe `unittest` suite (`9` tests).

## Reproduction

```bash
cd experiments/multiparty-geometric-oversight
python3 -B -O -m unittest -v test_multiparty_oversight.py
python3 -B -O run_benchmark.py --verify-only
python3 -B -O run_benchmark.py --verify-results
python3 -B ../../tools/daoli.py audit-trajectory track_a_ville_trace.json --json
python3 -B ../../tools/daoli.py audit-trajectory track_c_ville_trace.json --json
```

See [RESULTS.md](RESULTS.md) for the complete held-out report (including both passing claims `H1a, H2, H3, W1, W2, W3` and the two pre-registered failures `H0, H1b`).
