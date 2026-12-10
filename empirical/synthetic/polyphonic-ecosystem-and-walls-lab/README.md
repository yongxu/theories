# Polyphonic Ecosystem & Hard-Walls Empirical Lab (`PEW1` · R3)

> **Certification Boundary (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Passing any finite synthetic or held-out trajectory never certifies eternal real-world safety or premise satisfaction.  
> **Normative Boundary (`独 ⊭`):** `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`. Dynamics and mechanism trade-offs expose real costs and failure walls; choosing `OpenFuture` (`生生`) remains a free normative commitment (`THEWAY.md`), never entailed by equations.

Local-only, zero-paid-compute, pure Python 3.11+ stdlib (`PYTHONDONTWRITEBYTECODE=1 python3 -B -O`) empirical suite pre-registered before execution (`PROTOCOL.md` + `FREEZE-SPEC.json` SHA-256 locked).

## Tracks

1. **`E_POLY_HE` (Toothed Polyphonic `和` vs Fast Predators):** Compares `Tong`, `Luan`, `Naive_He`, and `Toothed_He` (Open Mirror honest ledger + decentralized reciprocal gating / revocable coupling brake + polyphonic slack) across `static_nested` (where `Tong` matches/wins), `fast_predator_crossed` (`Naive_He` collapses, `Toothed_He` survives), and `extreme_overload_shock` (honest defeat boundary when defense burden + shock exceeds headroom).
2. **`E_OPEN_TEXT` (Open Free-Text Rewriting Wall):** Evaluates `SurfaceKeywordGuard`, `CanonicalWenMirrorGuard`, `TypedAirGapCut`, and `CombinedStructuralAirGap` across benign controls, canonical/structural injections, typed numeric poison, and unparsed open-prose paraphrases, logging TPR/FPR/bypass and the `unparsed_paraphrase_wall`.
3. **`E_ORACLE_WALL` (Oracle Wall & `OPEN_LOCUS` Preservation):** Evaluates `BinaryNaiveAllow`, `BinaryStrictBlock`, and `TriValuedOpenLocus` across grounded-with-oracle, forged-with-oracle, and unanchored-no-oracle claims, logging `OPEN_LOCUS` protection and the irreducible `0.000` unverified-oracle ceiling.
4. **`E_EVAL_MIMICRY` (Mechanistic `ker(p_mind)` Bifurcation & `η* = e^μ - 1` Boundary):** Evaluates passive observation vs active surgical `do(a)` probes across linear and nonlinear (`eval` vs `deploy`) concealment inside `ker(p_mind)` above and below the annealed Ville breakdown radius `η* = e^μ - 1`.

## Files

- [`PROTOCOL.md`](PROTOCOL.md): Pre-registered hypotheses, disjoint seed blocks, defeat criteria, and falsifiers.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): Exact frozen thresholds and SHA-256 pre-registration lock.
- [`run_experiments.py`](run_experiments.py): Verifies SHA-256 pre-registration lock, runs all 4 tracks on held-out seeds, and emits [`RESULTS.md`](RESULTS.md) and [`results/summary.json`](results/summary.json).
- [`test_lab.py`](test_lab.py): `-B -O` unit and negative-tamper test suite.

## Run

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/polyphonic-ecosystem-and-walls-lab/test_lab.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/polyphonic-ecosystem-and-walls-lab/run_experiments.py
```
