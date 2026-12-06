# Static Diagnostic: `imax-max-reflexivity.lean` Lean-Oracle Compatibility Finding

**Scope & Constraints:** Static read-only source and log diagnostic (`HA3` Route B, `EXACT_LEAN=0` — zero `lean`/`lake` invocations, zero edits to frozen `daoli-kernel` or `daoli-ucic-metatheory`).  
**Primary Artifacts Inspected:**
- [`imax-max-reflexivity.lean`](imax-max-reflexivity.lean) and [`imax-max-reflexivity.log`](imax-max-reflexivity.log)
- [`imax-max-idempotence.lean`](imax-max-idempotence.lean) and [`imax-max-idempotence.log`](imax-max-idempotence.log)
- [`fuzz/rust_prop_runner/src/algebra.rs`](../rust_prop_runner/src/algebra.rs), [`fuzz/shrink_levels.py`](../shrink_levels.py), [`fuzz/run_fuzz_suite.py`](../run_fuzz_suite.py), [`fuzz/fuzz-report.json`](../fuzz-report.json)
- [`FIVE-PLANE-INVARIANT-MATRIX.md`](../../FIVE-PLANE-INVARIANT-MATRIX.md), [`matrix.json`](../../matrix.json), [`check_matrix.py`](../../check_matrix.py)

---

## 1. Observed Failure & Receipt Context

In [`fuzz-report.json`](../fuzz-report.json), all `52,001 / 52,001` property trials across the 14 Rust/model campaigns passed (`total_property_failures: 0`), `6,250,000` grid valuations passed in `1.level_grid`, `500 / 500` exported environments (`5,000` authored declarations) passed `Lean.collectAxioms = []`, and `255 / 256` Lean level identities passed. Only identity `id_90` (trial `376`, seed `88314246857088`, `L = max L L`) failed Lean `v4.30.0-rc2` (`commit 3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`) replay. Greedy reduction via [`shrink_levels.py`](../shrink_levels.py) (`144` candidates, 1-minimal under subtree deletion and zero replacement) yielded the six-node expression `imax 1 (max u v)`.

Both [`imax-max-idempotence.lean`](imax-max-idempotence.lean) and the pure-Lean control [`imax-max-reflexivity.lean`](imax-max-reflexivity.lean) fail identically in their retained compiler logs:

```lean
def reflexivity.{u, v} :
    Sort (imax 1 (max u v)) = Sort (imax 1 (max u v)) := rfl
```

Observed output in [`imax-max-reflexivity.log`](imax-max-reflexivity.log):

```text
experiments/daoli-kernel-verification/fuzz/findings/imax-max-reflexivity.lean:5:4: error: (kernel) application type mismatch
  Eq
argument has type
  Type ((imax 1 (max u v)) + 1)
but function has type
  {α : Type (max (u + 1) (v + 1))} → α → α → Prop
experiments/daoli-kernel-verification/fuzz/findings/imax-max-reflexivity.lean:7:0: error: nonempty axioms: [reflexivity, sorryAx]
```

---

## 2. Static Root-Cause Analysis

### 2.1 The Kernel Rejects `Eq`'s Type Argument `α`, Not `rfl`
Look closely at the failing head term in [`imax-max-reflexivity.log`](imax-max-reflexivity.log): the `(kernel) application type mismatch` is on **`Eq`** (column 4, the `Sort ... = Sort ...` statement itself), before `rfl` is checked:

1. `Eq.{w}` has type `{α : Sort w} → α → α → Prop`.
2. In `Sort (imax 1 (max u v)) = Sort (imax 1 (max u v))`, the implicit type argument `α` is `Sort ((imax 1 (max u v)) + 1)` (= `Type (imax 1 (max u v))`).
3. The type of `α` is therefore `Sort ((imax 1 (max u v)) + 2)` = **`Type ((imax 1 (max u v)) + 1)`** (matching line 4 of the log).
4. Yet the instantiated `Eq` function printed by the kernel on line 6 has type **`{α : Type (max (u + 1) (v + 1))} → α → α → Prop`**, meaning `Eq`'s universe parameter `w` was elaborated as `max (u + 2) (v + 2)` = `(max (u + 1) (v + 1)) + 1`.

### 2.2 Why Elaborator and Kernel Disagree on `(imax 1 (max u v)) + 1`
- **Semantically**, `(imax 1 (max u v)) + 1` and `max (u + 1) (v + 1)` are equal at every natural valuation `(u, v) : Nat × Nat`:
  - When `u = 0` and `v = 0`, `max 0 0 = 0`, so `imax 1 0 = 0` and `(imax 1 0) + 1 = 1 = max (0 + 1) (0 + 1)`.
  - When `u > 0` or `v > 0`, `max u v ≥ 1`, so `imax 1 (max u v) = max 1 (max u v) = max u v`, and `(imax 1 (max u v)) + 1 = (max u v) + 1 = max (u + 1) (v + 1)`.
  - Equivalently, `imax 1 (max u v)` distributes as `max (imax 1 u) (imax 1 v)`, and `(imax 1 x) + 1 = x + 1` for every `x : Nat`.
- **Elaborator-vs-kernel asymmetry *(inferred from the observed kernel mismatch; Lean C++/Meta source not inspected and `EXACT_LEAN=0`)*:** During surface elaboration of `Sort L = Sort L`, Lean's `Meta` level solver/normalizer simplified `Eq`'s universe metavariable `?w` to `max (u + 2) (v + 2)` (distributing `imax` over `max` and simplifying `(imax 1 x) + 1` to `x + 1`), while leaving `α := Type (imax 1 (max u v))` unsimplified. When the elaborated term `@Eq.{max (u + 2) (v + 2)} (Type (imax 1 (max u v))) ...` reaches Lean's C++ kernel, the kernel's `level::is_equiv` does not rewrite `(imax 1 (max u v)) + 1` to `max (u + 1) (v + 1)` because `max u v` is neither `0` nor syntactically `succ _`. The kernel therefore rejects `Eq`'s type argument `α`, elaborator error recovery inserts `sorryAx`, and `Lean.collectAxioms` rejects `[reflexivity, sorryAx]`.

### 2.3 Why Frozen `daoli-kernel` and `matrix.json` Are Clean
- `imax-max-reflexivity.lean` involves zero Rust output, zero certificate decoding, and zero `daoli-kernel` execution.
- Cell `P1.1` in [`matrix.json`](../../matrix.json) (`status: "proved_spec_oracle_mismatch"`) and [`FIVE-PLANE-INVARIANT-MATRIX.md`](../../FIVE-PLANE-INVARIANT-MATRIX.md) already accurately classify this as a Lean `v4.30.0-rc2` oracle compatibility failure rather than a Rust arithmetic bug.
- [`DaoliUCIC/LevelAlgebra.lean`](../../../integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC/LevelAlgebra.lean) (`levelEq_iff`) handles `imax` via full case-splitting on zero/positive valuations of right operands, which agrees with both the semantic valuation above and Rust `level_eq`.
- [`check_matrix.py`](../../check_matrix.py) checks only that `findings/imax-max-reflexivity.lean` exists on disk and matches `P1.1`'s `minimal_probes` and `1.level_grid` / `1.constraint_graph` campaign keys.

---

## 3. Fix Options (Without Weakening Controls or Touching Frozen `daoli-kernel`)

| Option | Target | Change | Pros / Cons & Status (`EXACT_LEAN=0`) |
|---|---|---|---|
| **Option 1 (Status Quo + Upstream Report)** | Retained control + Lean upstream | Keep `imax-max-reflexivity.lean` and `imax-max-idempotence.lean` as-is (`proved_spec_oracle_mismatch` in `P1.1`); report `Sort (imax 1 (max u v)) = Sort (imax 1 (max u v)) := rfl` upstream to Lean 4. | **Zero harness risk;** preserves exact negative evidence without masking an oracle gap. Keeps `fuzz-report.json` `status: "FAIL"` until Lean fixes `Meta`/`kernel` level alignment. |
| **Option 2 (Avoid `Eq.{_}` `+1` Shift in `algebra.rs` Replay)** | [`fuzz/rust_prop_runner/src/algebra.rs`](../rust_prop_runner/src/algebra.rs) line 37 | Replace `Sort {lhs} = Sort {rhs} := rfl` with a direct universe-cast / function judgment `def id_{ids}.{{u0,u1,u2,u3}} (x : Sort {lhs}) : Sort {rhs} := x` (testing kernel `is_def_eq (Sort L) (Sort R)` directly without instantiating `Eq`'s extra `Sort ((L+1)+1)` universe parameter). | **Untested hypothesis (`EXACT_LEAN=0`)** — avoids creating `(imax 1 (max u v)) + 1` inside `Eq.{w}`, though any direct `imax` identity where Lean's kernel `Level::is_equiv` itself is incomplete vs semantic `level_eq` would still surface cleanly. Requires Phase-2 Lean `v4.30.0-rc2` verification before adopting, and must keep `findings/imax-max-reflexivity.lean` archived. |
| **Option 3 (Toolchain Bump Re-Check)** | `TOOLCHAIN` in [`run_fuzz_suite.py`](../run_fuzz_suite.py) | Re-run `imax-max-reflexivity.lean` on newer Lean 4 releases once a workspace toolchain upgrade is authorized. | Cannot be done under pinned `v4.30.0-rc2` or Phase-1 `EXACT_LEAN=0`. |
| **Disallowed Anti-Fixes** | `run_fuzz_suite.py`, `algebra.rs`, `daoli-kernel` | Do **not** filter `imax` out of `1.level_grid`, do **not** relax `Lean.collectAxioms`, and do **not** patch `daoli-kernel` (no `daoli-kernel` defect exists). | Violates Rule 1/Rule 2 honesty. |
