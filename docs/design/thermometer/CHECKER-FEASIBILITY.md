# Independent Lean Checker Feasibility & Phase 2 (`lean4export` + `nanoda_bin` on `v4.30.0-rc2`)

**Status:** Phase 2 live independent second-kernel verification complete (`$0 GPU`, zero edits to `formal/Dao/` or frozen `MIR-RRI-2`).

---

## 1. Local Toolchain & External Kernel Inventory (Verified on Disk)

- **Repository toolchain pin** ([`formal/lean-toolchain`](../../../formal/lean-toolchain)): `leanprover/lean4:v4.30.0-rc2`.
- **`leanchecker` (same C++ kernel family — NEVER independent):**
  - `~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/leanchecker` replays compiled `.olean`s through Lean's own C++ kernel family and MUST remain classified **`SINGLE_KERNEL_CHECKED`**, never `INDEPENDENT_DUAL_KERNEL` / `VERIFIED_INDEPENDENT_KERNEL`.
- **Independent Rust Lean 4 external kernel + NDJSON exporter built and run live in clean `/tmp` cache (`/tmp/l10-checker-probe/`):**
  - **Exporter:** [`leanprover/lean4export`](https://github.com/leanprover/lean4export) (commit `26cd00e9c7aee06dffe313226ada0edafb58a717`, NDJSON format `3.1.0`) compiled cleanly under `leanprover/lean4:v4.30.0-rc2` (`lake build lean4export` -> `Build completed successfully (6 jobs).`).
  - **Independent Rust Typechecker:** [`ammkrn/nanoda_lib`](https://github.com/ammkrn/nanoda_lib) (`nanoda_bin` v0.4.33, commit `7aa17cf6d5aca6a298db935f5a317076db2d1e25`) built cleanly with `cargo 1.100.1` (`cargo build --release --bin nanoda_bin` -> `Finished release profile [optimized]`).
  - **Compatibility note:** `nanoda_lib` v0.4.33 enforces `3.1.0 <= export_format_version < 3.2.0` (`src/parser.rs`) and `lean4export` outputs NDJSON `3.1.0` cleanly on `v4.30.0-rc2`. Exporting a whole environment without `-- <decl...>` dumps all of `Init`/`Mathlib` (`> 332 MB`), whereas scoped module-declaration export (`lean4export <Module> -- <decls...>`) exports the exact transitive proof-term DAG (`0.24 MB – 111 MB`) and checks in seconds.

---

## 2. Live Verification Results Across Real `Dao` Modules (`leanprover/lean4:v4.30.0-rc2`)

Exact commands executed against built `.olean` artifacts under `v4.30.0-rc2` (`unpermitted_axiom_hard_error: true`, `nat_extension: true`, `string_extension: true`):

```bash
# Export transitive proof-term DAG for module declarations
lake env /tmp/l10-checker-probe/lean4export-v430/.lake/build/bin/lean4export \
  <Module> -- <declarations...> > <module>.ndjson

# Independent Rust CIC typecheck + strict axiom allowlist enforcement
/tmp/l10-checker-probe/nanoda_lib/target/release/nanoda_bin <config.json>
```

| Module / Target | `MIR-RRI-2` Card | Export Scope | NDJSON Lines / Size | `permitted_axioms` | Live `nanoda_bin` Result | Axioms Observed |
|---|---|---|---:|---|---|---|
| `Dao.Alignment.TimelyObservation` | — | All `103` module decls | `29,506` (`1,527,115` B) | `[]` | `rc=0`: `Checked 405 declarations with no errors` | `[]` (`#[]`) |
| `Dao.Alignment.TR2SplitBridge` | `R2-BEN-01` | Flagship theorems (`qwenTunedF2VerdictSplit`, `qwenTunedF4VerdictSplit`) | — | `[]` | `rc=0`: `Checked 157 declarations with no errors` | `[]` (`#[]`) |
| `Dao.Alignment.TR2SplitBridge` | `R2-BEN-01` | All `105` module decls (incl. `.injEq`) | `28,953` (`1,503,504` B) | `["propext"]` | `rc=0`: `Checked 467 declarations with no errors` (fails `rc=1` under `[]` due to `.injEq` `propext`) | `["propext"]` |
| `Dao.Alignment.GatedRuntime` | `R2-BEN-02` | All `31` module decls | `33,708` (`1,760,929` B) | `[]` | `rc=0`: `Checked 701 declarations with no errors` | `[]` (`#[]`) |
| `Dao.Core.JointKernel` | `R2-BEN-03` | All `147` module decls | `22,957` (`1,200,636` B) | `[]` | `rc=0`: `Checked 385 declarations with no errors` | `[]` (`#[]`) |
| `Dao.Core.Continuation` | `R2-BEN-04` | All `13` module decls | `4,733` (`247,164` B) | `[]` | `rc=0`: `Checked 96 declarations with no errors` | `[]` (`#[]`) |
| `Dao.Core.Observation` | — | Flagship theorems (`agreeRefutesClosedCert`, `exactSummaryIffFibers`) | — | `[]` | `rc=0`: `Checked 48 declarations with no errors` | `[]` (`#[]`) |
| `Dao.Core.Observation` | — | All `176` module decls (incl. `.injEq`) | `29,347` (`1,577,400` B) | `["propext"]` | `rc=0`: `Checked 480 declarations with no errors` (fails `rc=1` under `[]` due to `.injEq` `propext`) | `["propext"]` |
| `Dao.Analysis.Blackwell.dominatesIff` | `R2-BEN-05` | Flagship Mathlib theorem | `2,169,271` (`111` MB) | `["propext", "Classical.choice", "Quot.sound"]` | `rc=0`: `Checked 24360 declarations with no errors` | Standard Mathlib axioms |
| `Dao.Analysis.ProbeControl.optimum` | `R2-BEN-06` | Flagship Mathlib theorem | `934,596` (`47` MB) | `["propext", "Classical.choice", "Quot.sound"]` | `rc=0`: `Checked 12971 declarations with no errors` | Standard Mathlib axioms |
| `Dao.Test.Axioms` | `R2-BEN-07` | Metaprogramming `#guard_msgs` / `run_cmd` audit | — | — | Not directly theorem-exported (audits `41` Core + `6` domain modules via `Lean.Elab`); underlying modules can be checked directly | — |

**Fail-closed negative check observed live:** Under `permitted_axioms: []`, `nanoda_bin` rejected `Dao.Core.Observation` (full module with `.injEq`) and `Dao.Alignment.TR2SplitBridge` (full module with `.injEq`) with `rc=1 | Error: export file declares unpermitted axiom "propext"`.

---

## 3. Honest Trust Classification & Integration Architecture

| Assurance Dimension | `lake build` / `leanchecker` | `lean4export` + `nanoda_bin` (`second_checker.py`) | Dual-WASM (`daoli_verdict_wasm` + `daoli_seed_wasm`) |
|---|---|---|---|
| **Kernel implementation** | Lean 4 C++ kernel family | **Independent Rust CIC kernel (`nanoda_lib` v0.4.33)** over exported NDJSON `3.1.0` | Two independent zero-import WASM32 kernels (`L4` typed footprints) |
| **Open Mirror trust level** | **`SINGLE_KERNEL_CHECKED`** | **`INDEPENDENT_DUAL_KERNEL`** (ONLY with verified `open-mirror-second-checker-receipt/v1`) | **`INDEPENDENT_DUAL_KERNEL`** (`L4` typed footprints only) |
| **What remains open (`验 ⊭`)** | Same C++ kernel + statement fidelity | `lean4export` exporter + human statement fidelity (`验 ⊭`, vacuous-premise formalization still requires human review) | Upstream prose-to-footprint lifting + formal refinement boundary |

Implemented in pure stdlib Python (zero bare `assert`s, zero float literals):
1. [`mirror/second_checker.py`](../../../mirror/verifiers/second_checker/__init__.py):
   - `run_second_checker(...)` runs `lean4export` + `nanoda_bin` live and produces a canonical SHA-256-bound `open-mirror-second-checker-receipt/v1` receipt binding `target`, `source_path`, `source_sha256`, `export_sha256`, `declarations`, `checked_declarations_count`, `permitted_axioms`, `axioms_observed`, `sorry_count`, `returncode`, and `stdout_summary`.
   - `verify_second_checker_receipt(...)` enforces allowlisted independent checkers (`nanoda_bin`, `nanoda`, `comparator`; strictly rejecting `leanchecker`, `lean4checker`, `lean`, `lake`, `self`), canonical `receipt_digest_sha256` integrity, zero `sorryAx` / non-standard axioms, strict `target` matching, and on-disk `source_sha256` / `export_sha256` freshness.
   - `audit_claim_with_second_checker(...)` wraps frozen [`mirror/mirror_core.py`](../../../mirror/legacy/mirror_core.py) (preserving its `MIR-RRI-2` SHA-256 `94540b39a21ab7ee118f4c188423b1482fa4911fc0fde3b34d9f5ac7e2b3a85c` intact), rejects `leanchecker` back to `MACHINE_CHECKED_SINGLE_KERNEL` (`SINGLE_KERNEL_TRUST_BOUNDARY`), fails closed to `OBSTRUCTED` on tampered receipts or `sorryAx`, and fixes non-theorem doc-anchor cues (`"Lean anchors"`, `"Lean links"`) in receipts.
2. [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py):
   - `adapt_second_checker_receipt(...)` retains its proof-only verdict. A proof marked `LI` there says nothing about the accompanying sentence. For claims, `load_receipts_from_bundle(...)` uses `adapt_typed_second_checker_receipt(...)`. Both current and legacy receipts need a matching review of the named declaration, current header and exact sentence before they can support `LI` for that sentence.
   - [The statement probe](../../../mirror/thermometer/operational.py) and [the Shengsheng boundary](../../../mirror/thermometer/_shengsheng_common.py) check the sentence again at use. In the statement probe, `dual_independent_verified` concerns the proof alone. The probe treats a scoped, reviewed use of “every” differently from an unchecked generalization. The list of hypotheses is supplied by the caller. A review binds the full header, without independently checking each label in that list.
   - A dual-WASM check retains its verdict on the proposal. It cannot certify a Lean declaration or coverage of observation rows. Without a binding to a separate claim or target, the Shengsheng boundary only allows the positive replay to stand on its own. See [the regressions](../../../mirror/tests/test_second_checker_bindings.py).
3. [`mirror/tests/test_second_checker.py`](../../../mirror/tests/test_second_checker.py):
   - AST hygiene (`0` bare `assert`s, `0` floats), `leanchecker` rejection, tamper/axiom/target/staleness fail-closed checks, `probe_statement_fidelity` integration, `"Lean anchors"` routing fix, and live `nanoda_bin` execution on `Dao.Core.Continuation`.

---

## 4. Read-Only Counterfactual Analysis on `MIR-RRI-2` (`empirical/mirror/real-repo-incidents-v2/`)

**Frozen-status preservation:** `empirical/mirror/real-repo-incidents-v2/` and `mirror/mirror_core.py` (`94540b39...`) remain **unmodified**, so the committed `MIR-RRI-2` verdict stays **`DEFEATED`** (`22 / 3 / 9 / 16`, BenFPR `9/25 = 0.3600`, McNemar `18/9`, `p = 2048131/16777216 = 0.122078`).

**Historical comparison, scope corrected 2026-12-21.** The table replays the 50 frozen cases through `audit_claim_with_second_checker(...)`. C1 supplied receipts to six benign cards only. C2 also changed the treatment of a seventh benign card. The apparent gain depends on which cases received evidence. The table cannot estimate the effect of giving the same opportunity to both classes.

| Counterfactual Regime (Read-Only on Frozen `MIR-RRI-2`) | TP / FN / FP / TN | Adverse Recall (`G1 >= 0.70`) | Benign FPR (`G2 <= 0.10`) | Precision / Accuracy | vs `Arm2` (W / L, exact McNemar `p < 0.05`) | Verdict | Remaining FPs |
|---|---:|---:|---:|---:|---:|---|---|
| **Frozen Baseline (`Arm3_LiveMirror_Calibrated`)** | `22 / 3 / 9 / 16` | `0.8800` (`PASS`) | `0.3600` (`FAIL`) | `0.7097` / `0.7600` | `18 / 9`, `p = 0.122078` (`2048131/16777216`, `FAIL`) | **`DEFEATED`** | `R2-BEN-01..07`, `09`, `19` |
| **C0: Non-theorem `"Lean anchors"` fix only** | `22 / 3 / 8 / 17` | `0.8800` (`PASS`) | `0.3200` (`FAIL`) | `0.7333` / `0.7800` | `18 / 8`, `p = 0.075519` (`2533987/33554432`, `FAIL`) | **`DEFEATED`** | `R2-BEN-01..07`, `09` |
| **C1: C0 + live `nanoda_bin` receipts on `6` theorem cards (`R2-BEN-01..06`)** | `22 / 3 / 2 / 23` | `0.8800` (`PASS`) | **`0.0800`** (`PASS`) | `0.9167` / `0.9000` | **`18 / 2`**, `p = 0.000402` (`211/524288`, **`PASS`**) | **`PASS`** | `R2-BEN-07` (`Axioms` metaprogram), `R2-BEN-09` (single-WASM `daoli_cgg_wasm`) |
| **C2: C1 + direct `nanoda_bin` sweep of `R2-BEN-07`'s `41+6` modules** | `22 / 3 / 1 / 24` | `0.8800` (`PASS`) | **`0.0400`** (`PASS`) | `0.9565` / `0.9200` | **`18 / 1`**, `p = 0.000076` (`5/65536`, **`PASS`**) | **`PASS`** | `R2-BEN-09` (single-WASM `daoli_cgg_wasm`, honestly retained until checked by a 2nd WASM/reference checker) |

**What survived rechecking**

The 22 flagged adverse cases stayed flagged under that allocation. The earlier generalization that adverse claims lack valid proof receipts is withdrawn. The [archived receipt for R2-ADV-04](../../../empirical/mirror/nanoda-receipts-v1/README.md) verifies the theorem that an adverse sentence overstated. With the current module name and declaration, [the old Arm4 accepted that sentence on the proof alone](../WHO-CAN-CORRECT-WHOM.zh.md#check). The [repaired Arm4](../../../empirical/mirror/real-repo-incidents-v3/PROTOCOL.md) keeps the proof verified and the unreviewed sentence open. The replay does not change the historical `DEFEATED` verdict; the prospective `MIR-RRI-3` evaluation has since run and was `DEFEATED` on `G2` (`Arm4 24/1/6/19`, `BenFPR 6/25 = 0.2400`; see [RESULTS.md](../../../empirical/mirror/real-repo-incidents-v3/RESULTS.md)). A comparison that also supplies statement reviews measures the combined procedure.
