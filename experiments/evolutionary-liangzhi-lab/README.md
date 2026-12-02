# `EL1`: Evolutionary Blueprint & Self-Blinding *Maya* Computational Stress Lab

Pre-registered computational testbed companion to **Paper 7** (`papers/evolutionary-blueprint-maya-liangzhi/paper-zh.md` §5–§6).

- `sim_e3.py`: Multi-scale evolutionary multi-agent simulation comparing `TribalGated` (`H1`), `OpenResonant` (`H2`), `NaiveOpen`, and `FreeRider` across four ecological regimes (`R_LOCAL`, `R_SLOW_COUPLED`, `R_HIGH_GATE_COST`, `R_PARASITE_FLOOD`).
- `sim_e4.py`: Stateful self-blinding *maya* rewrite stress lab comparing `SelfBlindingNarrative`, `PassThroughUnblocked` (KT/Jeffreys anytime Ville monitor), rate-matched `RandomAlarmMatched`, and `DelayedBlindWall`.
- `run_lab.py`: Single-shot freeze-verified held-out runner + `tools/daoli.py audit-trajectory` exporter.
- `tests/test_el1.py`: Unit & structural hygiene tests on disjoint dev seeds `1..5`.

## Unit Tests
```bash
python3 -B -O -m unittest discover -s experiments/evolutionary-liangzhi-lab/tests -p 'test_*.py'
```
