# Read-Only Audit Findings on `PRC4` (`daoli-kernel`) from the 5-Plane Complete Invariant Matrix

> **Source**: Read-only code audit of `.claude/worktrees/prc4-wasm-bootstrap/daoli-wasm/crates/daoli-kernel/src/{level,taint,term,env,check,dcert,lean_export}.rs` performed on 3 December 2026 during `PRC5` (zero modifications made to `PRC4`'s worktree).
> **Why these surfaced systematically**: Every item below was located by walking the closed **5-Plane Complete Invariant Matrix** (rather than ad-hoc attack guessing) and checking each positive metatheory premise against the Rust implementation.

---

## Summary Table

| ID | Plane & Cell | File & Lines (in `PRC4` worktree) | Severity | Short Description |
|---|---|---|---|---|
| **A-1** | Plane 1 / P1.4 (Normalized strict positivity) | `env.rs:859-898` (`mentions_const_normalized`) | **High (Soundness)** | Descends into `Pi`/`Lam`/`Let` bodies without pushing local binders onto `ctx`, shifting de Bruijn lookup off-by-one during WHNF normalization |
| **A-2** | Plane 1 / P1.4 (Inductive head effect-var identity) | `env.rs:922-929` (`check_inductive_app`) | **High (Soundness / FW2)** | Checks `lvls[i] == Level::Param(i)` but **never** checks `effs[j] == TaintEffect::eff_var(S1, j)` on recursive/return inductive applications |
| **A-3** | Plane 1 / P1.3 + Plane 2 (Conversion & typed eta) | `check.rs:491-530` (`is_def_eq_inner`) | **Medium–High (Soundness / FW2)** | Untyped `eta` expansion compares `Lam { dom_eff, capture_eff }` with arbitrary `other` without verifying `other` has a `Pi` type or matching `dom_eff`/`latent_eff` |
| **A-4** | Plane 2 / P2.2 (`Lam` taint & `check_closed_term`) | `check.rs:883` (`FinishLam`), `check.rs:980-999` (`check_closed_term`) | **Medium–High (FW2)** | `FinishLam` computes `lam_eff = dom_infer_eff ⊔ capture_eff` without joining `dom_eff`; `check_closed_term` skips `scan_term_taint_and_scope` and `validate()` |
| **A-5** | Plane 1 / P1.5 + Plane 2 (`iota` subject reduction) | `check.rs:342-348` (`build_rec_ih_callback`) | **Medium (Subject Reduction)** | `iota` reduction synthesizes recursive IH `Lam` with hardcoded `capture_eff: clean_s1()` even when `I.rec` or `rec_prefix` carries `[S2@V]` taint |
| **A-6** | Plane 4 / P4.2 (Call-stack safety in exporter) | `lean_export.rs:94, 150-248` (`inductive_type`, `term`) | **Medium (DoS / Correctness)** | `term()` is natively recursive without `KernelBudget` (stack overflow on 5,000-deep skewed terms); `inductive_type` passes `&[]` to `whnf_with_ctx` at `depth > 0` |
| **A-7** | Plane 5 / P5.1–P5.2 (`.dcert` canonicality & root binding) | `dcert.rs:348-371, 725-737` (`decode_taint`, `verify_dcert`) | **Low–Medium (Boundary Contract)** | `decode_taint` accepts unsorted/duplicate `offers`/`eff_vars` (non-canonical bytes hashing differently); `verify_dcert` does not assert `root_decl.level_params == 0 && root_decl.eff_params == 0` or `expected_root_eff.forbid_reading_u()` |

---

## Detailed Findings & Exact Fixes

### A-1 — `mentions_const_normalized` fails to extend `ctx` under binders (`env.rs:859-898`)
- **What happens**: Inside `mentions_const_normalized`, the worklist pushes `*cod` (for `Pi`), `*body` (for `Lam`), and `*body` (for `Let`) onto `stack`, then runs `whnf_with_ctx(env, ctx, &node, budget)` with the **unchanged outer `ctx`**.
- **Impact**: Any local `let` binding inside `ctx` is read at the wrong de Bruijn index (`Var(0)` in `cod` resolves to an outer `let`, while `Let { val, body }` fails to expose `val` to `whnf_with_ctx` on `body`). A negative occurrence hidden under a binder + `let` can evade positivity checking, or an unrelated outer `let` can cause false rejections.
- **Fix**: Mirror `is_def_eq_inner`'s `PushCtx(LocalEntry)` / `PopCtx` frame discipline (with `val: Some(*val)` for `Let`) whenever descending into `Pi.cod`, `Lam.body`, or `Let.body`.

### A-2 — `check_inductive_app` omits effect-variable identity check (`env.rs:922-929`)
- **What happens**: `check_inductive_app` verifies `lvls[i] == Level::Param(i)` for every universe parameter `0..level_params`, but only checks `effs.len() == eff_params` without checking `effs[j] == TaintEffect::eff_var(Stratum::S1, j)`.
- **Impact**: A constructor of an effect-polymorphic inductive `I.{u}[e₀]` can return `I.{u}[S2@V]` while `synthesize_recursor_type` (`env.rs:965-967`) unconditionally synthesizes `I.rec` assuming `id_effs = [eff_var(S1, 0)..]`, breaking subject reduction and recursor type soundness.
- **Fix**: Enforce `effs[j] == TaintEffect::eff_var(Stratum::S1, j)` for `j in 0..eff_params`, matching `lvls[i] == Level::Param(i)`.

### A-3 — Untyped / effect-blind `eta` in `is_def_eq_inner` (`check.rs:491-530`)
- **What happens**: When comparing `Term::Lam { dom_eff, capture_eff, dom, body }` against an arbitrary non-`Lam` `other`, `is_def_eq_inner` unconditionally eta-expands `other` to `App(other.shift(1, 0), Var(0))` without checking that `other` has a `Pi` type whose `dom_eff` and `latent_eff` match the lambda's `dom_eff` and `capture_eff`.
- **Impact**: Breaks effect-preservation of definitional equality (`Lam` with `capture_eff = S1` can be equated to a function term carrying `latent_eff = S2@V` if their bodies agree), and violates type-directed `eta`.
- **Fix**: Infer `other`'s type `whnf(infer_type(other))` before firing `eta`, and require `Term::Pi { dom_eff: oe, latent_eff: ol, dom: od, .. }` with `oe == de1 && ol == ce1` and `is_def_eq(d1, od)`.

### A-4 — `FinishLam` drops `dom_eff` from `lam_eff`, and `check_closed_term` omits `scan_term_taint_and_scope` (`check.rs:883, 980-999`)
- **What happens**:
  1. In `infer_type_inner` for `Pi` (`check.rs:821-824`), `eff = dom_infer_eff ⊔ cod_infer_eff ⊔ dom_eff ⊔ latent_eff`. In `FinishLam` (`check.rs:883`), `lam_eff = dom_infer_eff.join(capture_eff)?` — omitting `dom_eff`! Thus `fun (x : Nat) [dom_eff = S2@V, capture_eff = S1] => 0` infers `lam_eff = S1` even though its inferred type `Pi [dom_eff = S2@V]` carries `S2@V`!
  2. `check_closed_term` calls `infer_type_with_ctx` directly without first running `scan_term_taint_and_scope` or `validate(0)`, so callers of `check_closed_term` (outside `add_def`/`add_thm`) can accept `TaintEffect { stratum: S1, offers: {1}, eff_vars: {} }`, out-of-scope `Param`/`EffVar`, or `[S2@V]` hidden in `Lam.dom_eff`!
  3. Similarly, in `AfterLetVal` (`check.rs:952-956`), `LocalEntry.eff` stores only `val_eff` rather than `dom_infer_eff ⊔ val_eff`; if `dom` is tainted and a nested `Lam` captures the `let`-bound variable, `outer_capture_eff` misses `dom_infer_eff`.
- **Fix**: Join `dom_eff` into `lam_eff` in `FinishLam`; set `LocalEntry.eff = prefix_eff` in `AfterLetVal`; run `scan_term_taint_and_scope` (with `level_params = 0, eff_params = 0`) and `expected_eff.validate(0)` + `forbid_reading_u()` in `check_closed_term`.

### A-5 — `build_rec_ih_callback` hardcodes `capture_eff: clean_s1()` (`check.rs:342-348`)
- **What happens**: During `iota` reduction of `I.rec`, `build_rec_ih_callback` wraps recursive field callbacks in `Term::Lam { capture_eff: TaintEffect::clean_s1(), .. }`, regardless of `I.rec`'s `declared_eff`, `rec_effs`, or the captured taint of `rec_prefix` and `ctor_args`.
- **Impact**: Breaks Subject Reduction (`whnf` of a well-typed tainted recursor term produces a `Lam` that fails `FinishLam`'s `outer_capture_eff / body_eff <= capture_eff` check!).
- **Fix**: Thread or compute the joined `capture_eff` of `rec_decl.declared_eff`, `rec_effs`, and captured prefix/ctor terms when synthesizing the IH `Lam`.

### A-6 — Native recursion & empty-context WHNF in `lean_export.rs` (`lean_export.rs:94, 150-248`)
- **What happens**: `term()` and `level()` use native Rust recursion without charging `KernelBudget`, violating `DESIGN.md §2.3` ("all depth-dependent traversals defunctionalized"); `inductive_type` calls `whnf_with_ctx(env, &[], cursor, budget)` with an empty context even at `depth > 0`.
- **Impact**: A 5,000-deep valid skewed term exported via `export_env_to_lean4_with_budget` can overflow the WASM/native call stack; a parameterized inductive whose parameter telescope unfolds a `let` referencing an earlier parameter may fail to normalize accurately.
- **Fix**: Defunctionalize `term()`/`level()` with explicit heap frames charged to `budget`, and maintain `ctx` across parameter binders in `inductive_type`.

### A-7 — `.dcert` canonical set encoding & root declaration constraints (`dcert.rs:348-371, 725-737`)
- **What happens**:
  1. `decode_taint` inserts `offers` and `eff_vars` into `BTreeSet`s without enforcing strictly ascending order (rejecting duplicates / out-of-order IDs), so multiple distinct byte strings decode to the same `CertBundle` with different SHA-256 hashes.
  2. `verify_dcert` checks `root_decl.ty ≡ expected_root_type` and `root_decl.declared_eff <= expected_root_eff`, but does not enforce `expected_root_eff.forbid_reading_u()`, `root_decl.level_params == 0`, `root_decl.eff_params == 0`, or reject `Inductive` type formers if the caller expects a closed value/theorem proof.
- **Fix**: Enforce strictly increasing `prev < cur` in `decode_taint`; validate `expected_root_eff.forbid_reading_u()` and `root_decl.level_params == 0 && root_decl.eff_params == 0` (or explicit expected param counts) in `verify_dcert`.

---

## Resolution Status (Multi-Agent Astra Fix Branch)

All 7 findings (`A-1` through `A-7`) plus two extra Plane-1 Matrix regression probes (`Box : Type 0` constructor universe predicativity and distinct-`Prop` proof irrelevance) have been **implemented and verified on isolated branch `antigravity/prc4-kernel-audit-fixes-20261203` @ `e19bf7ffa6`** (worktree `.claude/worktrees/prc4-kernel-fixes`, stacked cleanly on `PRC4` tip `8b2eafb958ea`, strictly modifying only `daoli-wasm/crates/daoli-kernel/` with zero conflict against `PRC4`'s concurrent `daoli-core/` work):

- **Sub-agents orchestrated**: 5 parallel Codex sub-agents (`env_fixes`, `checker_fixes`, `export_cert_fixes`, `regression_tests`, `wasm_size`).
- **Verification receipts**:
  - `cargo test -p daoli-kernel`: **28/28 passing** (`6` unit + `12` new `tests/audit_a1_a7_regressions.rs` + `10` existing `tests/k_atk_suite.rs`);
  - `daoli-kernel.wasm` (`wasm32-unknown-unknown --release`): **`153,478 bytes` (`149.88 KiB < 150 KiB`)**, zero WASI imports;
  - Node 23 + Lean `v4.30.0-rc2` replay gate: passing with `axioms == []` and all axiom-smuggling negative wrappers rejected.

*Note: All findings A-1 through A-7 are also formally prevented by construction in `PRC5`'s Lean 4 `DaoliUCIC` specification (`Typing.lean`, `NonInterference.lean`, `Soundness.lean`) and covered by automated regression probes in `FIVE-PLANE-INVARIANT-MATRIX.md` and `fuzz/`.*
