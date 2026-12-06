# `UFOLD1` — Rule-9 Tier-1 `7`-Caller Rewire & Rank-4/Rank-6 Mother-Law Folding (`Phase 2 Lean 4.30.0-rc2 Verified`)

> **Epistemic Status (`理 ⊢`):**
> - **Phase 2 Lean 4.30.0-rc2 Kernel Verification:** **`status: passed`** under Solo `-j 1` **Slot 7** (`LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1`, `python3 -B -O`), merged cleanly atop latest `main` (`0` conflicts).
> - **All Refreshed Receipts Verified (0 Stale, 0 Tampers Owed):** `check_periphery.py --check-stale --check-tampers` passes across all active periphery modules (`stale_count: 0`, `tampers_owed: []`), and all `4` standalone `consequence-duality/` receipts (`consequence-duality-verification.json`, `duality-bridges-verification.json`, `duality-lifting-verification.json`, `trackb-krylov-bridge-verification.json`) are compiled with `-DwarningAsError=true` and `Lean.collectAxioms`-audited with `sorry_ax_count: 0`.

---

## 1. Tier-1 Caller Rewire (`7` Packages, `11` `.lean` Import Lines + `1` Checker Allowlist)

Every live `.lean` caller of the two referenced `0`-declaration forwarding shells (`ObservationalFidelity` and `FiniteProbKrylov`) has been rewired directly onto its canonical mother hub, leaving **`0` manifest-package inbound callers** across all `19/19` `compat-alias` entries in `periphery-manifest.json` (`audit_subtraction_candidates.py`: `compat_alias_shell_unreferenced: 19`, `compat_alias_shell_referenced: 0`, and `0` `.lean` callers on `ObservationalFidelity`, `FiniteProbKrylov`, and `PassThrough`; `layer-joins/LayerJoins.lean` umbrella still aggregates the `16` `LayerJoins.*` files until atomic M5 retirement by `HC1`):

| Shell Module (`0` decls, untouched until M5) | Canonical Mother Import | Rewired Caller Packages (`7`) | Rewired Files (`11` `.lean` + `1` `.py`) | Phase 2 Slot 7 Lean Verification |
|---|---|---|---|---|
| `ObservationalFidelity` | `ObservationalChannels.ObservationalFidelity` | `CryptoClosure` | `crypto-closure/CryptoClosure/{ComputationalIndistinguishability,ThresholdAndAPSBridge}.lean` | `passed` (`98` thms, `44` defs, `3` types, `17/17` tampers, `frozen_paths_checked_untouched: true`) |
| `ObservationalFidelity` | `ObservationalChannels.ObservationalFidelity` | `PolyTimeOversight` | `polytime-oversight/PolyTimeOversight/{AsymptoticIndistinguishability,OversightBlindnessAndDelegation}.lean` | `passed` (`4` mods, `153` thms, `97` defs, `37` contracts, `l1_axioms: []`, `--with-tampers` `23/23` OK) |
| `ObservationalFidelity` | `ObservationalChannels.ObservationalFidelity` | `ProbabilityClosure` | `probability-closure/ProbabilityClosure/{CausalSCM,DriftCoupling,SequentialDetection}.lean` | `passed` (`5` mods, `81` thms = `15` L1 `0`-ax + `66` L2 Std-3, `97` defs/types, tampers `8/8` OK) |
| `ObservationalFidelity` | `ObservationalChannels.ObservationalFidelity` | `QuantitativeTransfer` | `quantitative-transfer/QuantitativeTransfer.lean` | `passed` (`83` thms, `106` decl audits, Std-3) |
| `FiniteProbKrylov` | `ProbabilityCore.FiniteProbKrylov` | `DaoliL2` | `daoli-l2/DaoliL2HostBridge.lean` | `lake build DaoliL2` OK (`3,936` jobs) + `-DwarningAsError=true` & axiom check (`HostBridge.*` `Std 3` / `[]` for `host_bridge_preserves_firewall2`) |
| `FiniteProbKrylov` | `ProbabilityCore.FiniteProbKrylov` | `EndogenousDiscovery` | `endogenous-discovery/EndogenousDiscovery/DistributionalWall.lean`, `endogenous-discovery/check_endogenous_discovery.py` (`L2_ALLOWED_IMPORTS`) | `passed` (`8` mods, `200` decls, `71` thms, `512` consts, `l1_axioms: []`, `l2_axioms: Std 3`, `7/7` tampers OK) |
| `FiniteProbKrylov` | `ProbabilityCore.FiniteProbKrylov` | `SurvivalDistinguishability` | `survival-distinguishability/SurvivalDistinguishability.lean` | `passed` (`16` thms, `24` decl audits, Std-3) |

### Preserved Negative Controls & Fulfilled Plan Verification
- `observational-fidelity/ObservationalFidelity.lean` and `finite-prob-krylov/FiniteProbKrylov.lean` remain untouched (and listed in `crypto-closure/check_crypto_closure.py` `FROZEN`) until atomic M5 retirement by `HC1`.
- `probability-closure/check_probability_closure.py` keeps both `ObservationalFidelity` and `ObservationalChannels` in `L1_FORBIDDEN_IMPORTS`.
- `endogenous-discovery/test_endogenous_discovery_tampers.py` keeps its L1 negative import test for `import ObservationalFidelity`.
- `experiments/external-review-kit/tier1_rewire_plan.py`, `test_tier1_rewire_plan.py`, and `results/tier1_rewire_plan.json` are updated to verify the fulfilled post-rewire state (`status: fulfilled_zero_remaining_callers`, `remaining_import_lines: 0`, `canonical_verified_files: 11`, `5/5` tests passing).

---

## 2. Rank-4 & Rank-6 Mother-Law Folding in `consequence-duality/`

1. **`DualGluing.lean`** (`check_dual_gluing.py` **`status: passed`**, `8` theorems, `10` declaration audits, Std-3): contains pure additive / Fredholm obstruction theorems — zero `FinDist`, `diracDist`, `krylovSub`, or `pushKernel` code.
2. **`ConsequenceDuality.lean`** & **`DualityBridges.lean`**: already `abbrev`-forward `FinDist`, `diracDist`, `pushforward`, `tvDist`, `massOutside`, `stepOp`, `stepLinearMap`, `wordVec`, `survVec`, and `krylovSub` onto `ProbabilityCore.FiniteProbKrylov`, while preserving `16` public 1-line forwarding `theorem`s (`FinDist.ext`, `pushforward_comp`, `tvDist_*`, `massOutside_nonneg`, `optimal_query_tv_floor`, `empty_source_infeasible`, `krylovSub_mono`, `stepLinearMap_mem_krylovSub_succ`, `krylovSub_step_eq_of_eq`, `krylovSub_stabilizes_from`, `krylovSub_stabilizes_before_card`, `wordVec_mem_krylovSub_pred`). Fixed one Lean 4.30 `linter.unnecessarySeqFocus` `<;>` at `DualityBridges.lean:324` so `-DwarningAsError=true` succeeds cleanly.
3. **Remaining genuine duplicate `def`s folded by `UFOLD1` (`7` non-`abbrev` definitions + `1` proof delegation):**
   - **Rank 4 (`DualityLifting.lean` -> `ProbabilityCore.FiniteProbKrylov`):** Folded `noncomputable def pushKernel` into `noncomputable abbrev pushKernel := FiniteProb.pushKernel P.row μ`, updating `sum_stepOp_eq_pushKernel` to unfold `FiniteProb.pushKernel`.
   - **Rank 6 (`ConsequenceDuality.lean` -> `ObservationalChannels.ObservationalFidelity`):** Added `import ObservationalChannels.ObservationalFidelity` (scanned under `DualGluing` `bridges-domain` rank `6` -> `L2-continuous` rank `3`, `0` cycles) and folded all `6` duplicated `Bool` / `Bool × Bool` definitions (`diagSupport`, `fourFifthsBool`, `oneFifthBool`, `diagLift`, `uniformPairBool`, `fairBool`) into `abbrev` aliases of `ObservationalFidelity.*`, delegated `diagSupport_fst_eq_snd` directly to `ObservationalFidelity.diagSupport_fst_eq_snd h`, and updated `unfold`/`simp` lists in `two_query_diagonal_three_fifths_witness` and `joint_distribution_one_half_witness`.
4. **Standalone `.olean` & `Lean.collectAxioms` Verification (`-DwarningAsError=true`, `sorry_ax_count: 0`, Std-3):**
   - `ConsequenceDuality.lean`: `62` decls (`42` thms / `20` defs), `consequence-duality-verification.json` refreshed.
   - `DualityBridges.lean`: `36` decls (`25` thms / `11` defs), `duality-bridges-verification.json` refreshed.
   - `DualityLifting.lean`: `40` decls (`30` thms / `9` defs / `1` struct), `duality-lifting-verification.json` refreshed.
   - `TrackBKrylovBridge.lean`: `5` decls (`5` thms), `trackb-krylov-bridge-verification.json` refreshed.
