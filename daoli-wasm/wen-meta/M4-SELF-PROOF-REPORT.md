# Milestone M4 Report: Wall-4 Stratified Self-Verification (`文` proves `文`)

**Date:** 2026-12-08  
**Branch / Worktree:** `swarm-w3-meta-deep-m4-fde1d88a` (branched from `main @ ff2d94b6eb`)  
**Verification Command:** `EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-meta/verify_m4.py --no-lean`

---

## 1. Wall-4 Stratification Architecture (`Sort (u + 1)` verifies `Sort u`)

In compliance with Wall 4 (`层内可闭，层间不封`), no layer proves its own global consistency inside the same universe `Sort u`. Instead, each of the 6 `daoli-wasm/wen-meta/` Classical Wen modules:

1. Formulates the target metatheory object domain and inference judgments at `Sort u` / `Type 0`;
2. Introduces a higher-universe carrier `StratifiedLayer.{u} : Sort (u + 1)` with projection `StratifiedLayer.obj.{u} : StratifiedLayer.{u} → Sort u` (`StratifiedLayer.rec.{u, u + 1}`) and semantic soundness predicate evaluated at `Sort 0` (`StratifiedLayer.rec.{u, 1}`);
3. Proves a universe-polymorphic `wall4_*_stratified.{u}` theorem establishing that any metatheoretic guarantee on the `Sort u` layer holds strictly alongside the `Sort (u + 1)` meta-layer invariant without collapsing `u + 1` into `u` or assuming any logical axioms.

Every module achieves independent goal verification (`goal_origin === "daoli-goal"`) with **0 logical axioms**, **0 `sorry`**, and **clean `S1` root stratum**.

---

## 2. Module Inventory & Triangle Verification Matrix

- **Frozen Rust kernel (`daoli_kernel_wasm.wasm`):** `178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`
- **Self-hosted Wen kernel (`wen-kernel.wasm`):** compiled from `daoli-wasm/wen-kernel/bundle.mjs` via `wen-stage2.wasm` (`194,449 B`, SHA-256 `7a785413e29753c8...`, `0` WASM imports, `WebAssembly.validate === true`)

| Module (`daoli-wasm/wen-meta/`) | Root Symbol | `goal_origin` | Source `律` / Exported Lean Thms | DCERT (B) | Goal (B) | Rust `op 1` | Wen `op 1` | Steps | `op 2` Lean 4 Export (`WenMetaExport/`) |
|---|---|---|---|---:|---:|---|---|---:|---|
| `层次代数.wen` | `层次代数总束` | `daoli-goal` | 59 / 59 | 128,123 | 21,913 | `true (S1)` | `true (S1)` | 25,244 | `LevelAlgebraExport.lean` (99,322 B, byte-identical, 0 axioms) |
| `污点不干涉.wen` | `污点不干涉总束` | `daoli-goal` | 54 / 51 | 123,845 | 15,330 | `true (S1)` | `true (S1)` | 21,926 | `TaintNonInterferenceExport.lean` (105,154 B, byte-identical, 0 axioms) |
| `受限可靠.wen` | `wall4_soundness_stratified` | `daoli-goal` | 32 / 32 | 85,596 | 26,485 | `true (S1)` | `true (S1)` | 29,301 | `BoundedSoundnessExport.lean` (63,550 B, byte-identical, 0 axioms) |
| `擦除保义.wen` | `擦除保义总束` | `daoli-goal` | 30 / 29 | 65,431 | 19,495 | `true (S1)` | `true (S1)` | 14,314 | `ErasurePreservationExport.lean` (52,896 B, byte-identical, 0 axioms) |
| `文核规约.wen` | `文核规约总束` | `daoli-goal` | 37 / 37 | 112,450 | 23,423 | `true (S1)` | `true (S1)` | 23,122 | `WenKernelSpecExport.lean` (93,880 B, byte-identical, 0 axioms) |
| `解码归约规约.wen` | `解码归约规约总束` | `daoli-goal` | 86 / 85 | 262,412 | 43,018 | `true (S1)` | `true (S1)` | 47,776 | `CodecReductionSpecExport.lean` (206,878 B, byte-identical, 0 axioms) |
| **Total** | — | 6/6 `daoli-goal` | **298 / 293** | 777,857 | 149,664 | **6/6 S1** | **6/6 S1** | 161,683 | **621,680 B (100% byte-identical)** |

### Compression Metrics (`compress-v2` Classical Wen vs. Exported Lean 4)

Measured using the exact token counter (`countTokens`) from `daoli-wasm/tests/test_wen6_w2_compress.mjs`:

| Module | Wen UTF-8 (B) | Wen LOC | Wen Tokens | Lean 4 UTF-8 (B) | Lean 4 LOC | Lean 4 Tokens | Token Ratio (Lean/Wen) | Byte Ratio (Lean/Wen) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `层次代数.wen` | 36,475 | 510 | 10,838 | 99,322 | 314 | 37,605 | 3.47x | 2.72x |
| `污点不干涉.wen` | 40,919 | 514 | 10,061 | 105,154 | 297 | 36,158 | 3.59x | 2.57x |
| `受限可靠.wen` | 29,702 | 413 | 9,077 | 63,550 | 236 | 24,674 | 2.72x | 2.14x |
| `擦除保义.wen` | 32,191 | 436 | 8,074 | 52,896 | 220 | 17,717 | 2.19x | 1.64x |
| `文核规约.wen` | 49,330 | 609 | 12,003 | 93,880 | 269 | 32,432 | 2.70x | 1.90x |
| `解码归约规约.wen` | 51,910 | 790 | 16,374 | 206,878 | 535 | 77,980 | 4.76x | 3.99x |
| **Total** | **240,527** | **3,272** | **66,427** | **621,680** | **1,871** | **226,566** | **3.41x** | **2.58x** |

### Highlights by Module

1. **`层次代数.wen`**: Symbolic 5-constructor `Level` AST (`lZero/lSucc/lMax/lIMax/lParam`), valuation semantics `eval`, soundness of `levelEq` (`levelEq_sound`) and `levelNorm` (`levelNorm_sound`), `K-ATK-1` cycle refutations (`katk1_u_ne_succ_u`, `katk1_max_u_1_ne_1`), strict cycle unsatisfiability (`strict_cycle_unsat`), and constructive bounded acyclic satisfaction (`acyclic_sat`), bundled with `@wall4_level_stratified.{0, 1}`.
2. **`污点不干涉.wen`**: FW2 4-stratum lattice (`S1 <= S2 <= S3`, isolated `U`), offer/effect-var inclusion & join monotonicity (`join_le_left`, `join_le_right`), `U` import boundary (`forbid_reading_u`), and typed context non-interference (`s1_judgment_independent_of_s2`, `s1_judgment_independent_of_s3`), bundled with `@wall4_noninterference_stratified.{0, 1}`.
3. **`受限可靠.wen`**: Full 7-constructor μCIC AST (`tSort/tVar/tConst/tPi/tLam/tApp/tLet`), structural De Bruijn shift/substitution with cancellation (`subst_shift1_id`), stratified semantic model `evalProp` with generalized shifting (`eval_shift_gen`, `eval_shift0_cons`, `eval_shiftN`), 7-rule `HasType` judgment, `bounded_soundness`, `bounded_consistency` (`¬ Exists Term (fun t => HasType env nil t (tConst cEmpty))` for `ValidCleanS1Env`), and `wall4_soundness_stratified.{u}`.
4. **`擦除保义.wen`**: STEP6B proof-erasure ANF lowering (`SrcExpr` → `AnfExpr` via `lowerToAnf`) proving exact taint preservation (`erasure_effect_exact`, `erasure_preserves_taint`), dual-branch preservation for erased dead `let` (`erasure_dead_let_preserves_both`) and erased proof args (`erasure_proof_arg_preserves_both`), clean-`S1` preservation (`erasure_clean_s1_preserved`), explicit witness `dead_let_witness_retains_offer`, and the `K-ATK-14` value/redex boundary theorem `katk14_partial_app_value_boundary` proving trailing proof-arg partial application lowers to `anfVal vkClosure` rather than `anfRedex`.
5. **`文核规约.wen`**: Specification-correspondence theorems bridging `wen-kernel`'s decidable checkers to formal inductive rules: `taint_le_iff_spec` (`↔ TaintLeInd`), `taint_join_sound` & `taint_join_forbids_u` (`JoinSpec` + `U` rejection), `level_eq_dec_sound` & `level_eq_dec_refl` (valuation semantics), and `root_eff_clean_s1_iff` & `root_eff_clean_s1_rejects_offer` (`↔ CleanS1Ind`).
6. **`解码归约规约.wen`**: Executable codec & reduction metatheory matching `wen-kernel/{dcert,check}.wen`:
   - **Canonical `DCERT\x01` header & strict-ascending set invariants:** `decodeHeaderOk_iff`, `decodeHeaderOk_unique`, `decodeHeaderOk_rejects_bad_magic`, `decodeHeaderOk_rejects_bad_ver`, `checkTaintSet_iff_strictAsc` (`↔ StrictAsc`), `checkTaintSet_rejects_dup`, `checkTaintSet_rejects_unsorted`, `strictAsc_ext_eq` (canonical uniqueness under mutual `SubList`), `insertAsc_preserves_strictAsc`, `setMerge_preserves_strictAsc`, `setMerge_idem` (`setMerge xs xs = xs`), and `taintMerge_preserves_canonical`.
   - **Finite-fragment `Term` (`tVar`/`tSort`/`tApp`/`tLam`/`tLet`) small-step `β`/`ζ` reduction & taint/type soundness:** `HeadStep` (`hs_beta`/`hs_zeta`), `Step` (`s_head`/`s_appL`), `MultiStep`, `headStep_det`, `step_det` (via `stepFn`/`appStep`/`step_implies_stepFn`), `multiStep_to_value_unique`, `shift1_preserves_taint_type`, `subst_preserves_taint_type`, `subst0_preserves_taint`, `hasType_sub`, `hasType_inv` (unified `HasTypeInv`), `subject_reduction_head`, `subject_reduction_step`, `subject_reduction_multi`, `subject_stratum_multi`, `progress_closed`, `normal_form_iff_value_closed`, and `@wall4_codec_reduction_stratified.{0, 1}`.

---

## 3. Negative Tamper Controls (Both Kernels Reject)

All 6 adversarial tamper probes were tested identically against **both** frozen Rust `daoli_kernel_wasm.wasm` (`op 1`) and self-hosted `wen-kernel.wasm` (`op 1`):

| Tamper Probe | Rust Kernel (`op 1`) | Self-Hosted `wen-kernel.wasm` (`op 1`) |
|---|---|---|
| `swapped_goal` (`层次代数` cert vs `污点不干涉` goal) | Rejected (`E-CERT-ROOT-MISMATCH`) | Rejected (`E-CERT-ROOT-MISMATCH`) |
| `bad_checksum` (tail payload byte flipped) | Rejected (`E-CERT-BAD-CHECKSUM`) | Rejected (`E-CERT-BAD-CHECKSUM`) |
| `injected_fw2_s2_offer` (checksum-valid S1 decl with S2 offer `777` in `Lam.dom_eff`) | Rejected (`E-FW2-TAINT-DROP`) | Rejected (`E-FW2-TAINT-DROP`) |
| `injected_fw2_s3_offer` (checksum-valid S1 decl with S3 offer `888` in `Lam.dom_eff`) | Rejected (`E-FW2-TAINT-DROP`) | Rejected (`E-FW2-TAINT-DROP`) |
| `injected_fw2_u_taint` (checksum-valid decl carrying `Stratum::U` reading taint) | Rejected (`E-READ-IMPORT`) | Rejected (`E-READ-IMPORT`) |
| `non_canonical_taint_set` (checksum-valid DCERT carrying unsorted offer set `[9, 5]`) | Rejected (`E-CERT-INVALID-TAG`) | Rejected (`E-CERT-INVALID-TAG`) |

---

## 4. Wall-4 Scope Note (Machine-Proved at `Sort (u + 1)` vs. Empirically Verified via WASM Differential Tests)

1. **Machine-proved at `Sort (u + 1)` (Wall 4 `StratifiedLayer.{u}`):**
   All `293` exported 0-axiom Lean 4 theorems across the 6 `daoli-wasm/wen-meta/*.wen` modules (`goal_origin === "daoli-goal"`, `S1`, verified by both `daoli_kernel_wasm.wasm` and `wen-kernel.wasm`) prove executable-spec soundness and metatheory over formal inductive models of `Level`, FW2 taint/non-interference, bounded μCIC semantic consistency, STEP6B erasure taint preservation, decidable kernel taint/level checkers, canonical `DCERT\x01` header & strict-ascending set invariants, and finite-fragment `Term` (`Var`/`Sort`/`App`/`Lam`/`Let`) `β`/`ζ` reduction determinism, substitution-preserves-taint, subject stratum/taint preservation, and closed progress/normal-form characterization.
2. **Empirically verified via WASM differential tests (not inside the `Sort (u + 1)` kernel proofs):**
   Actual WASM execution fidelity—byte-for-byte `"DCERT\x01"` binary wire decoding, SHA-256 trailer hashing, linear-memory arena/budget metering (`16 MiB` `alloc_bytes`, `200,000` steps), universe/taint checking inside `wen-kernel.wasm` vs. frozen `daoli_kernel_wasm.wasm`, and `wen-stage2.wasm` compilation of `daoli-wasm/wen-kernel/*.wen`—is empirically established by:
   - `daoli-wasm/wen-kernel/test_wen_kernel_diff.mjs` (`104 / 104` differential checks recorded in `daoli-wasm/wen-kernel/CORPUS-DIFF-REPORT.md`),
   - `daoli-wasm/wen-kernel/test_wen_kernel_corpus_diff.mjs` (`149 / 149` real-corpus & `K-ATK-1..15` / `A-1..A-7` differential checks recorded in `daoli-wasm/wen-kernel/CORPUS-DIFF-REPORT.md`), and
   - the `6 / 6` dual-kernel negative tamper probes and byte-identical `op 2` exports in `daoli-wasm/wen-meta/verify_m4.py`.

---

## 5. Replay Modes

- **Current environment (`EXACT_LEAN=0`, `--no-lean`):** Full triangle elaboration (`daoli_elab_wasm.wasm` + `daoli-goal`), dual-kernel `op 1` verification, dual-kernel `op 2` byte-identical Lean 4 export, `6 / 6` tamper rejections, and static 0-axiom/0-sorry/0-unsafe verification on all 6 exports pass 100%.
- **Live Lean 4 replay (`BO10` slot, integrator):** Run `PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-meta/verify_m4.py` (without `--no-lean`) to execute `lean -DwarningAsError=true` on all 6 `WenMetaExport/*.lean` artifacts and confirm `#print axioms` reports 0 axioms.
