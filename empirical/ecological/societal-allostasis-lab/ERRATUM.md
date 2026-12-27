# Erratum: `DE-31` Standing Disclosure (`SA1` / `societal-allostasis-lab`)

- **Date:** 2026-12-27
- **Scope:** Standing clarification only — **all original frozen files and recorded outputs are preserved untouched.**
- **Rule anchor:** [`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) (synthetic self-tests must be separated from external-world empirical falsification).

---

## 1. Disclosure: `author-built` Synthetic Toy Simulation, Not External-World Societal Data

Despite residing under `empirical/ecological/`, **`SA1` (`societal-allostasis-lab`) is an `author-built` synthetic toy simulation, NOT external-world societal, institutional, or ecological data.**

Key facts verified from [`RESULTS.md`](RESULTS.md), [`PROTOCOL.md`](PROTOCOL.md), and [`FREEZE-SPEC.json`](FREEZE-SPEC.json):

| Field | Value |
| :--- | :--- |
| Protocol | `SA1-v1` |
| `FREEZE-SPEC.json` SHA-256 | `979598ca9772f9f61fdeed11221bccc0fcb7b6ecfd58a3d171909adc870fa6e1` |
| Inventory | `19` arms across `4` synthetic regimes (`S1`: 6, `S2`: 4, `S3`: 5, `S4`: 4), `320` held-out seeds (`1,520` stress episodes + `320` paired benign `S4` controls) |
| Headline outputs | `10/10` criteria marked `PASS` with **`1.0000`** survival and survival gaps across `H-S1-1`, `H-S2-1`, `H-S3-1`, `H-S4-1`, and `H-S4-2` |
| Firewall 2 pair | **Stipulated evaluative countermodel** (`S4_DistributedPublicWitnesses_ShengSheng` vs `S4_DistributedPublicWitnesses_NeutralFirewall2`) |

As [`RESULTS.md`](RESULTS.md) itself notes, "The Firewall 2 pair is a stipulated evaluative countermodel. These finite synthetic runs measure behavior under the frozen model." Under `DE-31`, `1.0000` survival gaps inside the authors' own stylized equations (`sim_engine.py`) must not be cited as external-world empirical evidence for societal or ecological claims.

## 2. Frozen Test Suite & Retired `tools/daoli.py` Note

- The legacy auditor `tools/daoli.py` is no longer present at the repository root in this checkout (`verify_freeze_manifest.py` lists `"tools/daoli.py"` in `AUDITOR`, and `run_lab.py` points to `HERE.parents[1] / "tools" / "daoli.py"`). Consequently, the frozen unittest suite fails on the retired `tools/daoli.py` dependency.
- The non-intrusive archive harness [`test_archive_integrity.py`](test_archive_integrity.py) checks only the `6` local frozen SHA-256 hashes, the archived `auditor_sha256` key inventory (`3` entries), `results.json`/`RESULTS.md` consistency and Firewall 2 wording, and AST hygiene; it passes **`3/3`** (not re-executed when authoring this erratum).

## 3. Freeze Preservation

All original frozen files (`FREEZE-SPEC.json`, `PROTOCOL.md`, `RESULTS.md`, `results.json`, `run_lab.py`, `sim_engine.py`, `verify_freeze_manifest.py`, `test_verify_freeze_manifest.py`, `test_societal_allostasis_lab.py`, and `test_archive_integrity.py`) remain unmodified.
