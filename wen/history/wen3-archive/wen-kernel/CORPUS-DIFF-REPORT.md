# Milestone M3: Pure-Wen Kernel Real-Corpus Differential & L3 Triangle Verification Report

- **Branch / Base:** `antigravity/wen6-w2-kernel-diff-20261208` from `refs/salvage/wen6-wave1-20261208` (`222de06ce7c116b8807829f96c82842119f04ea8`)
- **Mode:** Strictly `EXACT_LEAN=0` (zero `lean`/`lake` invocations; Lean 4 exports verified byte-for-byte against frozen `daoli_kernel_wasm.wasm` `op 2` plus static 0-axiom/0-sorry/0-`propext`/0-`Classical.choice`/0-`Mathlib` checks).

## 1. Kernel Artifacts & TCB Properties

| Component | Source / Builder | Size | SHA-256 | Imports / Floats |
|---|---|---:|---|---|
| **Frozen Rust Reference Kernel (`daoli-kernel` v1.1)** | `daoli-wasm/crates/daoli-kernel-wasm` | `178,251 B` | `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9` | `0` imports, `0` floats |
| **Stage 2 Wen Compiler (`wen-stage2.wasm`)** | `daoli-wasm/wen-compiler/*.wen` | `112,967 B` | `a2289b411366244a8ff0d0f0212dc55e3b22a5c5d1f6df93e9438bab155a6571` | `0` imports, `0` floats |
| **Pure-Wen Kernel (`wen-kernel.wasm`)** | `daoli-wasm/wen-kernel/*.wen` (`9` files, `4,933` lines) compiled via `wen-stage2.wasm` | `194,449 B` | `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4` | `0` imports, `0` floats |

No bugs, divergences, or stack/arena traps were uncovered in `daoli-wasm/wen-kernel/*.wen` across the entire real-corpus and adversarial matrix; `wen-kernel.wasm` achieved 100% parity with frozen `daoli_kernel_wasm.wasm` without requiring `.wen` source patches.

## 2. Differential Test Summary

| Harness | Checks | Breakdown | Parity Result |
|---|---:|---|---|
| `node --no-maglev daoli-wasm/wen-kernel/test_wen_kernel_diff.mjs` | **104** | SHA-256/info/ABI, 8 fixtures, 15 `step5b/*.dcert`, `K-ATK-1/2/3/5/7/8/10/11`, `(a)`–`(f)` v1.1 regression gates (`stage2` + `stage0` vs frozen) | **104 / 104 PASS** |
| `node --no-maglev daoli-wasm/wen-kernel/test_wen_kernel_corpus_diff.mjs` | **149** | `op 1=87`, `op 2=56`, `op 5=4`, `op 6=2` (`positive=96`, `negative=53`, `stage0_mem_skip=0`), plus `K-ATK-15` x2 source-mutation checks and `triangle_verify.mjs` CLI checks | **149 / 149 PASS** |

### 2.1 Group A: Becoming & Unified Wen `.wen` Corpus (`daoli_elab_wasm` + `daoli-goal`)

- **`daoli-wasm/wen-becoming/验界.wen`:** `goal_origin === "daoli-goal"`, `22,061 B` `.dcert` (`3,564 B` goal), `root_id = 54`, `stratum = S1`, `steps = 3,494` (exact match), `op 2` Lean 4 export `16,872 B` (`10` theorems, byte-identical to frozen).
- **`daoli-wasm/wen-becoming/观盲.wen`:** `goal_origin === "daoli-goal"`, `127,567 B` `.dcert` (`16,042 B` goal), `root_id = 143`, `stratum = S1`, `steps = 20,243` (exact match), `op 2` Lean 4 export `101,651 B` (`60` theorems, byte-identical to frozen).
- **Cross-swapped goal negative controls (`验界` ↔ `观盲`):** both reject identically with `E-CERT-ROOT-MISMATCH`.
- **`theories/becoming/daoli/DAOLI-WEN-FULL-MAP.wen` Vol 1 S1:** verified disk boundary markers (`归图`, `用@域二`, `[向×本] 愿 生生之向 :=`, `[公×影] 读 道可道之读 :=`, `称[1]`, `称[2]`), elaborated via `daoli-goal` (`11,212 B` `.dcert`), `op 1` (`S1`, `steps = 1,912`) & `op 2` (`1,253 B` Lean 4) 100% parity.
- **`daoli-wasm/examples/wen_living_canon/01..05.wen`:** all 5 files (`goal_origin === "daoli-goal"`, `op 1` & `op 2` 100% parity).
- **`daoli_elab_wasm` complex corpus:** all 4 `op=6` CGG hooks (`reify_unfold_universe_lift`, `quot_pack_blindness_witness`, `live_ctx_revocable_expand_retract`, `pragmatics_zhige_and_offer_s5_isolation`), M5.3 diamond module import, M5.3 honest `[S3@7]` module import, M5.3 `class`/`instance`/`struct`/`calc`/`have`/`simp`/`smt`, `fw2_tainted_s2` (`S2`, `op 2` rejects with `E-FW2-TAINT-DROP`), and Tri-Surface (`wen`/`zh`/`en`) `Flag` suite — all 100% parity.

### 2.2 Group B: Real Static & WASM-Generated `"DCERT\x01"` Corpus

- **`daoli-wasm/tests/fixtures/*.dcert`:** positive (`add_2_3_eq_5`) and 6 negative controls (`wrong_goal`, `different_vocabulary`, `partial`, `dead_let`, `u_leak`, `offer`).
- **`daoli-wasm/tests/fixtures/step5b/*.dcert`:** all 15 fixtures (14 positive + `fin_bad.dcert` negative `E-KERNEL-TYPE-MISMATCH`) on both `op 1` and `op 2`.
- **`daoli-wasm/target/phase4b-certs/` (generated via `daoli-wasm/scripts/phase4b_certificates.py`):**
  - `TaintPreservation`: `78,837 B` `.dcert`, `steps = 26,974`, `op 1` (good & `.wrong` `E-CERT-ROOT-MISMATCH`) + `op 2` (`71,917 B`) 100% parity.
  - `TriSurfaceRoundtrip`: `157,147 B` `.dcert`, `steps = 34,720`, `op 1` (good & `.wrong` `E-CERT-ROOT-MISMATCH`) + `op 2` (`191,861 B`) 100% parity.
  - `FiniteWitnessSoundness`: `254,998 B` `.dcert`, `steps = 60,368`, `op 1` (good & `.wrong` `E-CERT-ROOT-MISMATCH`) + `op 2` (`228,348 B`) 100% parity.
- **`daoli_core_wasm` Op 6 (dual referee handoff):** positive (`S1`, `steps = 898`) & swapped-goal negative (`E-CERT-ROOT-MISMATCH`) + `op 2` (`2,576 B`) 100% parity.
- **`daoli_smt_wasm` Op 1 (`iw_type1`) & Op 2 (`control_goal`):** positive (`steps = 3,365` / `2,905`) & wrong-goal negative (`E-CERT-ROOT-MISMATCH`) + `op 2` 100% parity.
- **`daoli_cgg_wasm` Op 9 (`si13_farkas`) & Op 14 (`goal_dcert` x4 theorems):** `si13_farkas` `op 1` (`S1`, `steps = 3,173`) & `op 2` (`6,481 B`) 100% parity; all 4 Op 14 `goal_dcert` bundles carry valid `DCERT\x01` framing and reject identically with `E-KERNEL-TYPE-MISMATCH` on `op 1` and `op 2`.

### 2.3 Group C & D: Adversarial `K-ATK-1..15` & `A-1..A-7` Matrix

- **`K-ATK-1..14`:** covered across `test_wen_kernel_diff.mjs` and `test_wen_kernel_corpus_diff.mjs`, including `K-ATK-3` wrapper-index Prop & polymorphic `Sort u` large elimination (`E-KERNEL-LEVEL-ARITY`), `K-ATK-6` disjoint `[S2]` offers & `[S2]` smuggling `[S3]` (`E-FW2-TAINT-DROP`), `K-ATK-12` static zero-axiom export enforcement, and `K-ATK-14` discarding `fun h : False => False.elim h` (`E-KERNEL-TYPE-MISMATCH`).
- **`A-1..A-7` & P1:** `A-1` normalized positivity under binder `let` (`neg=false` pass, `neg=true` `E-KERNEL-NON-POSITIVE`); `A-2` inductive application identity `eff_var` pass vs non-identity `E-KERNEL-IND-HEAD`; `A-3` eta effect/non-Pi rejections + tight traversal budget (`1, 5, 15, 25`) context restoration; `A-4` lambda `dom_eff` taint drop, hidden goal level scope, and let-capture domain effect; `A-5` iota callback preserving tainted `capture_eff` (`poly=false` & `poly=true`, both `S2`, `steps = 217`); `A-6` 5,000-deep `op 6` tight depth/traversal limits (`E-LIMIT:DEPTH` / `E-LIMIT:TRAVERSAL`) + parameter telescope `let`/alias expansion; `A-7` polymorphic root (`E-CERT-ROOT-MISMATCH`) & closed goal `eff_var` out of scope (`E-KERNEL-EFF-SCOPE`); P1 `Box` predicativity (`Type 0` `E-KERNEL-CTOR-TYPE` vs `Type 1` pass) and distinct `Prop` proof irrelevance rejection (`E-KERNEL-TYPE-MISMATCH`).
- **`K-ATK-15` source-mutation authenticity on `wen-kernel` itself:**
  1. Checksum bypass (`令 csumOk = 1;` in `dcert.wen`) compiled via `wen-stage2.wasm` (SHA-256 `7a785413e297...` → `e8fd4e0ac962...`): tampered `验界.wen` `.dcert` flips from `E-CERT-BAD-CHECKSUM` (`ok: false`) to `ok: true`.
  2. Root-type check bypass (`若(isDefEqWithCtx(env, NilCtx, rdTy, gTy, b),` → `若(1,` in `dcert.wen`) compiled via `wen-stage2.wasm` (SHA-256 `7a785413e297...` → `80cb781ee3d9...`): `add_2_3_eq_5` vs `wrong_goal` flips from `E-CERT-ROOT-MISMATCH` (`ok: false`) to `ok: true`.

## 3. L3 Triangle CLI (`triangle_verify.mjs`)

Reusable CLI at [`daoli-wasm/wen-kernel/triangle_verify.mjs`](triangle_verify.mjs):

```sh
node --no-maglev daoli-wasm/wen-kernel/triangle_verify.mjs <file.wen> [--out-lean <dir>]
```

For any `.wen` proof file, it runs `daoli_elab_wasm` (`daoli-goal`), verifies `op 1` on both `wen-kernel.wasm` and frozen `daoli_kernel_wasm.wasm`, cross-checks `op 2` Lean 4 export determinism + byte equality + static 0-axiom/0-sorry/0-`propext`/0-`Mathlib` cleanliness, optionally writes `<stem>.lean` to `--out-lean <dir>`, and prints a structured JSON receipt.
