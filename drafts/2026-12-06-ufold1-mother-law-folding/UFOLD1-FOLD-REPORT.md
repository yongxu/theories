# `UFOLD1` — Rule-9 Tier-1 `7`-Caller Rewire & Rank-4/Rank-6 Mother-Law Folding (`EXACT_LEAN=0` Phase 1)

> **Epistemic Status (`理 ⊢`):**
> - **Static / Non-Lean Audit (`Phase 1`, `EXACT_LEAN=0`):** Executed and verified on local worktree `theories-fork-20261206-1304-1475a5ae` (branched from `main` `c12d97090a`). Zero `lean`/`lake` calls were made during Phase 1 (`ZERO_LEAN_PROCS`).
> - **Lean 4.30.0-rc2 Kernel Rebuild (`Phase 2`):** **`status: pending_slot7_lean_build`** — queued for `CC2` (`44cfe6c9`) Solo `-j 1` **Slot 7** (`swap < 24 GiB`, strictly after Slots 0–6 clear). Do not claim kernel compilation until Slot 7 completes cleanly.
> - **Owed Stale Receipts (until Slot 7 completes):** `crypto-closure/crypto-closure-verification.json`, `polytime-oversight/polytime-oversight-verification.json`, `probability-closure/probability-closure-verification.json`, `quantitative-transfer/quantitative-transfer-verification.json`, `daoli-l2/daoli-native-verification.json`, `endogenous-discovery/endogenous-discovery-verification.json`, `survival-distinguishability/survival-distinguishability-verification.json`, plus standalone `consequence-duality/` receipts (`consequence-duality-verification.json`, `duality-bridges-verification.json`, `duality-lifting-verification.json`, `trackb-krylov-bridge-verification.json`).

---

## 1. Tier-1 Caller Rewire (`7` Packages, `11` `.lean` Import Lines + `1` Checker Allowlist)

Every live `.lean` caller of the two referenced `0`-declaration forwarding shells (`ObservationalFidelity` and `FiniteProbKrylov`) has been rewired directly onto its canonical mother hub, leaving **`0` manifest-package inbound callers** across all `19/19` `compat-alias` entries in `periphery-manifest.json` (`audit_subtraction_candidates.py`: `compat_alias_shell_unreferenced: 19`, `compat_alias_shell_referenced: 0`, and `0` `.lean` callers on `ObservationalFidelity`, `FiniteProbKrylov`, and `PassThrough`; `layer-joins/LayerJoins.lean` umbrella still aggregates the `16` `LayerJoins.*` files until atomic M5 retirement by `HC1`):

| Shell Module (`0` decls, untouched until M5) | Canonical Mother Import | Rewired Caller Packages (`7`) | Rewired Files (`11` `.lean` + `1` `.py`) |
|---|---|---|---|
| `ObservationalFidelity` | `ObservationalChannels.ObservationalFidelity` | `CryptoClosure` | `crypto-closure/CryptoClosure/ComputationalIndistinguishability.lean`, `crypto-closure/CryptoClosure/ThresholdAndAPSBridge.lean` |
| `ObservationalFidelity` | `ObservationalChannels.ObservationalFidelity` | `PolyTimeOversight` | `polytime-oversight/PolyTimeOversight/AsymptoticIndistinguishability.lean`, `polytime-oversight/PolyTimeOversight/OversightBlindnessAndDelegation.lean` |
| `ObservationalFidelity` | `ObservationalChannels.ObservationalFidelity` | `ProbabilityClosure` | `probability-closure/ProbabilityClosure/CausalSCM.lean`, `probability-closure/ProbabilityClosure/DriftCoupling.lean`, `probability-closure/ProbabilityClosure/SequentialDetection.lean` |
| `ObservationalFidelity` | `ObservationalChannels.ObservationalFidelity` | `QuantitativeTransfer` | `quantitative-transfer/QuantitativeTransfer.lean` |
| `FiniteProbKrylov` | `ProbabilityCore.FiniteProbKrylov` | `DaoliL2` | `daoli-l2/DaoliL2HostBridge.lean` |
| `FiniteProbKrylov` | `ProbabilityCore.FiniteProbKrylov` | `EndogenousDiscovery` | `endogenous-discovery/EndogenousDiscovery/DistributionalWall.lean`, `endogenous-discovery/check_endogenous_discovery.py` (`L2_ALLOWED_IMPORTS`) |
| `FiniteProbKrylov` | `ProbabilityCore.FiniteProbKrylov` | `SurvivalDistinguishability` | `survival-distinguishability/SurvivalDistinguishability.lean` |

### Preserved Negative Controls & Fulfilled Plan Verification
- `observational-fidelity/ObservationalFidelity.lean` and `finite-prob-krylov/FiniteProbKrylov.lean` remain untouched (and listed in `crypto-closure/check_crypto_closure.py` `FROZEN`) until atomic M5 retirement by `HC1`.
- `probability-closure/check_probability_closure.py` keeps both `ObservationalFidelity` and `ObservationalChannels` in `L1_FORBIDDEN_IMPORTS`.
- `endogenous-discovery/test_endogenous_discovery_tampers.py` keeps its L1 negative import test for `import ObservationalFidelity`.
- `experiments/external-review-kit/tier1_rewire_plan.py`, `test_tier1_rewire_plan.py`, and `results/tier1_rewire_plan.json` are updated to verify the fulfilled post-rewire state (`status: fulfilled_zero_remaining_callers`, `remaining_import_lines: 0`, `canonical_verified_files: 11`, `5/5` tests passing).

---

## 2. Rank-4 & Rank-6 Mother-Law Folding in `consequence-duality/`

### Audit Discovery (`RULE4-RULE9-SUBTRACTION-ROADMAP.md` Ranks 4 & 6)
In `periphery-manifest.json` and `experiments/rule9-subtraction-audit/audit_subtraction_candidates.py`, `DualGluing` (`bridges-domain`) maps all `.lean` files under `consequence-duality/`:
1. **`DualGluing.lean`** itself contains pure additive / Fredholm obstruction theorems over commutative monoids, fields, and `ZMod p` — zero `FinDist`, `diracDist`, `krylovSub`, or `pushKernel` code.
2. **`ConsequenceDuality.lean`** and **`DualityBridges.lean`** ALREADY import `ProbabilityCore.FiniteProbKrylov` and ALREADY use `abbrev` for `FinDist`, `diracDist`, `pushforward`, `tvDist`, `massOutside`, `stepOp`, `stepLinearMap`, `wordVec`, `survVec`, and `krylovSub`, while preserving `16` public 1-line forwarding `theorem`s (`FinDist.ext`, `pushforward_comp`, `tvDist_*`, `massOutside_nonneg`, `optimal_query_tv_floor`, `empty_source_infeasible`, `krylovSub_mono`, `stepLinearMap_mem_krylovSub_succ`, `krylovSub_step_eq_of_eq`, `krylovSub_stabilizes_from`, `krylovSub_stabilizes_before_card`, `wordVec_mem_krylovSub_pred`). Keeping those theorem names intact preserves all `ConsequenceDuality.*` and `DualityBridges.*` APIs.
3. **Remaining genuine duplicate `def`s folded by `UFOLD1` (`7` non-`abbrev` definitions + `1` proof delegation):**
   - **Rank 4 (`DualityLifting.lean` -> `ProbabilityCore.FiniteProbKrylov`):** Folded `noncomputable def pushKernel` into `noncomputable abbrev pushKernel := FiniteProb.pushKernel P.row μ`, updating `sum_stepOp_eq_pushKernel` to unfold `FiniteProb.pushKernel`.
   - **Rank 6 (`ConsequenceDuality.lean` -> `ObservationalChannels.ObservationalFidelity`):** Added `import ObservationalChannels.ObservationalFidelity` and folded all `6` duplicated `Bool` / `Bool × Bool` definitions (`diagSupport`, `fourFifthsBool`, `oneFifthBool`, `diagLift`, `uniformPairBool`, `fairBool`) into `abbrev` aliases of `ObservationalFidelity.*`, delegated `diagSupport_fst_eq_snd` directly to `ObservationalFidelity.diagSupport_fst_eq_snd h`, and updated `unfold`/`simp` lists in `two_query_diagonal_three_fifths_witness` and `joint_distribution_one_half_witness` to expose `ObservationalFidelity.*` cleanly. (In `test_lean_manifest_sync.py`, `ConsequenceDuality.lean` is scanned under `consequence-duality/` = `DualGluing` `bridges-domain` rank `6`, so importing `ObservationalChannels` rank `3` is strictly downward with `0` cycles.)

---

## 3. Opus Adversarial Blind Audit (`claude -p --model opus`)

Ran read-only `claude -p --model opus --effort high --permission-mode plan --no-session-persistence` against the full Phase 1 diff:
- Verified Lean 4.30 soundness of all `ConsequenceDuality.lean` & `DualityLifting.lean` edits (`unfold` on `abbrev`s, `simp` arguments under warning-as-error, `⟨rfl, rfl⟩`, `FiniteProb.pushKernel P.row μ` signature/body equality, zero import cycles or L1 tamper regressions).
- Surfaced `1` P0 (`tier1_rewire_plan` suite expecting pre-rewire callers), `5` P1 (standalone `consequence-duality/` Phase 2 `.olean` recipe, owed stale receipts list, `LayerJoins.*` umbrella nuance, `ConsequenceDuality.lean` `"self-contained"` wording & layering note, dynamic verifier counts), and `3` P2 (trailing-comment regex, home-path sweep scope, absent-`def` check). All P0/P1/P2 findings resolved below.

---

## 4. Ordered Solo `-j 1` Slot 7 Verification Commands (`Phase 2`)

Run strictly one process at a time (`LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1`) only after `CC2` releases Slot 7:

1. Build & check all `7` Tier-1 rewired packages (treating warnings as errors and regenerating each receipt):
   - `CryptoClosure` (`lake build CryptoClosure` + `python3 -B -O .../crypto-closure/check_crypto_closure.py`)
   - `PolyTimeOversight` (`lake build PolyTimeOversight` + `python3 -B -O .../polytime-oversight/check_polytime_oversight.py`)
   - `ProbabilityClosure` (`lake build ProbabilityClosure` + `python3 -B -O .../probability-closure/check_probability_closure.py`)
   - `QuantitativeTransfer` (`lake build QuantitativeTransfer` + `python3 -B -O .../quantitative-transfer/check_quantitative_transfer.py`)
   - `DaoliL2` (`lake build DaoliL2` + `python3 -B -O .../daoli-l2/check_daoli_native.py`)
   - `EndogenousDiscovery` (`lake build EndogenousDiscovery` + `python3 -B -O .../endogenous-discovery/check_endogenous_discovery.py`)
   - `SurvivalDistinguishability` (`lake build SurvivalDistinguishability` + `python3 -B -O .../survival-distinguishability/check_survival_distinguishability.py`)
2. Build `ObservationalChannels`, `ProbabilityCore`, and `DualGluing` (`check_dual_gluing.py`), **and** compile the `4` standalone `.lean` files in `consequence-duality/` (not listed in `lakefile.toml` `roots = ["DualGluing"]`) sequentially into a temporary build dir `-o <tmpdir>/<Mod>.olean` with `LEAN_PATH="$tmpdir:$(lake env printenv LEAN_PATH)"` and `-DwarningAsError=true`:
   - `ConsequenceDuality.lean` -> `$tmpdir/ConsequenceDuality.olean`
   - `DualityBridges.lean` -> `$tmpdir/DualityBridges.olean`
   - `DualityLifting.lean` -> `$tmpdir/DualityLifting.olean`
   - `TrackBKrylovBridge.lean` -> `$tmpdir/TrackBKrylovBridge.olean`
   plus axiom audit & receipt refresh for `consequence-duality`, `duality-bridges`, `duality-lifting`, `trackb-krylov-bridge`.
3. Run `check_periphery.py --check-stale --check-tampers` (`0` stale) and `python3 -B -O -m unittest tools.research.tests.test_lean_manifest_sync tools.research.tests.test_anti_drift_gates -v`.
