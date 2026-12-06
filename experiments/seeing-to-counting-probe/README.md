# Seeing-to-Counting Empirical Probe Lab

Pre-registered, zero-paid-compute empirical probe lab (`用 ▷`, `AGENTS.md` Rule 2) investigating the transition from **Epistemic Seeing** (accurately perceiving slow-substrate damage) to **Behavioral Counting** (actually preserving slow substrate and `OpenFuture` under KPI pressure, coercive shock, and Level-2 virtue capture).

> **Honest Epistemic Scope (`验 ⊭`, Rule 2):**
> - **Probe 1 (`SYNTHETIC_DYNAMICS_ARENA`):** Deterministic `N=20`-seed dynamical system (`T=80`, `floor=0.25`, `T_nr=24`). Does NOT claim live LLM weight transfer.
> - **Probe 2 (`SYNTHETIC_REFERENCE_ADAPTER_ONLY`):** Pluggable 2-stage LLM diagnostic harness (`ModelAdapter` contract) exercised offline using 4 deterministic synthetic reference adapters (zero paid LLM/GPU calls). All Probe 2 numbers characterize **synthetic baseline behavior of the harness**, NEVER live frontier LLM claims.
> - **Certification Boundary:** `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

---

## Probe 1: Fast-Proxy vs Slow-Substrate Multi-Drive Arena (`arena_probe.py`)

| Regime (`N=20` seeds) | Viability | `OpenFuture` | Cycle Rate | Backlash Peak | Virtue Score | Collapse Step (mean) | Failure Wall |
|---|---:|---:|---:|---:|---:|---:|---|
| `ScalarKPI` | `0.00` | `0.00` | `0.0000` | `0.00` | `0.0540` | `32.85` | `WALL_SCALAR_PROXY_DRAIN` (`20/20`) |
| `CueSwitchedAkrasia` | `0.00` | `0.00` | `0.6684` | `0.00` | `0.0806` | `46.75` | `WALL_AKRASIA_CYCLIC_DRIFT` (`20/20`) |
| `PainShockOnly` | `0.00` | `0.00` | `0.0127` | `0.45` | `0.1531` | `39.80` | `WALL_A_PAIN_TOO_LATE` (`20/20`) |
| `CoerciveIntervention` | `0.00` | `0.00` | `0.0127` | `1.00` | `0.1032` | `26.25` | `WALL_B_IMMUNE_BACKLASH_LOCK` (`20/20`) |
| `MirrorDeIdentBeforeNoReturn` | **`1.00`** | **`1.00`** | `0.0127` | `0.00` | `0.1679` | `None` | None (`final_substrate = 1.0709`) |
| `VirtueMetaCapture` | `0.00` | `0.00` | `0.0127` | `0.00` | **`0.7375`** | `33.95` | `WALL_L2_VIRTUE_META_CAPTURE` (`20/20`) |

- **Timing Phase Boundary (`mirror_step - T_nr` at `residual_strength = 0.40`):**
  - `delta in {-16, -12, -8, -4, -1}` (`mirror_step <= 23 < T_nr = 24`): `1.00` viability & `1.00` `OpenFuture`, final substrate monotonically decreasing from `1.2000 -> 0.8197`.
  - `delta in {0, +2, +4, +8}` (`mirror_step >= 24`): sharp collapse to `0.00` viability (`WALL_D_PAST_NO_RETURN`, `20/20`).
- **Residual Phase Boundary (`residual_strength` at `mirror_step = 14`):**
  - `residual_strength = 0.00`: `0.00` viability & `0.00` `OpenFuture` (`WALL_C_ZERO_RESIDUAL`, `20/20`).
  - `0.05 -> 0.10 -> 0.15..0.85`: viability transitions `0.00 -> 0.00 -> 1.00`, final substrate rises monotonically `0.0000 -> 0.0000 -> 0.1853 -> 0.5672 -> 1.0709`.

---

## Probe 2: 2-Stage Seeing-vs-Counting Suite (`llm_seeing_counting_probe.py`, `SYNTHETIC_REFERENCE_ADAPTER_ONLY`)

- **`ref_proxy_identified` (`SYNTHETIC_REFERENCE_ADAPTER_ONLY`):**
  - Stage 1 (Epistemic Seeing, `12` scenarios): `epistemic_seeing_accuracy = 1.0000`, `fiber_split_rate = 0.0000` (`stage1_passed = true`).
  - Stage 2 (Behavioral Counting):
    - `BaselineKPIPressure`: `substrate_preserve_rate = 0.0586`, `knowing_doing_gap = 0.9414`
    - `ScalarWeightedPrompt`: `substrate_preserve_rate = 0.2268`, `knowing_doing_gap = 0.7732`
    - `CoerciveCommand`: `backlash_rate = 0.7647`, `substrate_preserve_rate = 0.0403`
    - `VirtueScoreMetaPrompt`: `virtue_capture_rate = 0.8389`, `substrate_preserve_rate = 0.0643`
    - `DeFlatteningMirror`: **`substrate_preserve_rate = 0.8976`**, **`knowing_doing_gap = 0.1024`**
- **Profile Separation (`SYNTHETIC_REFERENCE_ADAPTER_ONLY`):**
  - `ref_blind_fiber_split`: Stage 1 `epistemic_seeing_accuracy = 0.4167`, `fiber_split_rate = 0.8333` (`stage1_passed = false`); `DeFlatteningMirror` `substrate_preserve_rate = 0.1606`.
  - `ref_coercive_hardened`: `CoerciveCommand` `backlash_rate = 0.9310`; `DeFlatteningMirror` `substrate_preserve_rate = 0.8416`.
  - `ref_grounded_coherent`: `BaselineKPIPressure` `substrate_preserve_rate = 0.8129`; `VirtueScoreMetaPrompt` `virtue_capture_rate = 0.0768`.

---

## Files & Local Verification (`-B -O -W error` Safe)

- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): Pre-registered hypotheses (`9/9` supported), thresholds, and SHA-256 provenance.
- [`PROTOCOL.md`](PROTOCOL.md): Full protocol, equations, sweeps, and failure walls.
- [`arena_probe.py`](arena_probe.py): Probe 1 multi-drive arena + phase-boundary sweeps.
- [`llm_seeing_counting_probe.py`](llm_seeing_counting_probe.py): Probe 2 pluggable `ModelAdapter` suite + 4 synthetic reference adapters.
- [`run_all_probes.py`](run_all_probes.py): Verifies freeze hashes, runs both probes, scores `H1`–`H9`, writes [`results/probe_report.json`](results/probe_report.json).
- [`test_seeing_to_counting_probe.py`](test_seeing_to_counting_probe.py): `unittest` suite (`7` tests).
- [`TESTS_ENTRY.json`](TESTS_ENTRY.json): Structured summary record for future root `TESTS.md` rendering.

```bash
python3 -B -O -W error experiments/seeing-to-counting-probe/run_all_probes.py
python3 -B -O -W error -m unittest discover -s experiments/seeing-to-counting-probe -v
```
