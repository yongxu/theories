# `daoli-cgg` Integration Contract (`CGG v3.0`, Zero-Conflict Drop-In)

> **Owner:** `CGG1` (`order: 148`, `.claude/worktrees/cgg1-cognitive-grammar`)
> **Audience:** `daoli-compiler-walls`, `daoli-elab`, `PRC1` / `PRC2` (`zh_grammar.py`), `wen-compiler`, and `CGG2` (`CognitiveSubstrate` / Option B)
> **Status on `main`:** `daoli-cgg` compiles standalone (`#! [no_std]`, `#![forbid(unsafe_code)]`, zero floats, `0`-import `wasm32` at `394,753` bytes, Ops `1..8`, `10/10` Cargo tests, `92/92` Python/WASM differential parity cases).

This contract lets peer tracks consume the converged `CGG v3.0` WASM compiler **without editing `daoli-wasm/Cargo.toml` until active branches (`daoli-compiler-walls`, `tw/m1-prc12`) land on `main`**.

---

## 1. Two-Line Workspace Drop-In (Post-Merge)

Once `daoli-compiler-walls` / `tw/m1-prc12` land on `main`, add the two standalone workspace crates inside `daoli-wasm/Cargo.toml` (strictly preserving `daoli-kernel`'s frozen 7-constructor `Term` and 8-variant `RoleSlot`):

```toml
[workspace]
members = [
    # ... existing crates ...
    "cgg/daoli-cgg",
    "cgg/daoli-cgg-wasm",
]
```

No `Cargo.lock` or `daoli-kernel` API changes are required: `daoli-cgg` already compiles directly against `crates/daoli-kernel` via path dependency.

---

## 2. Zero-WASI `wasm32` ABI (`Ops 1..8`)

Exports from `daoli_cgg_wasm.wasm` (`0` host/WASI imports): `memory`, `daoli_alloc(len) -> ptr`, `daoli_reset()`, `daoli_invoke(op, ptr, len) -> (out_ptr << 32) | out_len`.

| `op` | Module | Purpose | Contract Summary |
|---:|---|---|---|
| `1` | `surface`, `checker` | Tri-surface parse, check, and round-trip (`Zh ⇄ Math ⇄ Ascii`) | Returns 4-axis report (`order_level`, `taint`, `loss`, `fiber`, `phase_flags`, `stage`, `provenance`, `obligations`, `blindness_obligations`) + `roundtrip_ok`. |
| `2` | `surface` | Lossless surface translation | `{from, to, source}` $\to$ `{ok, output}`. |
| `3` | `lower_ucic` | Real `daoli-kernel` verification + Lean 4 export | Emits `"DCERT\x01"` verified via `verify_dcert_against_goal_bundle` + `export_env_to_lean4`. |
| `4` | `prc2_bridge` | `PRC2` `AB/BA` asymmetry & 9-to-8 role migration | `蜜蜂`/`蜂蜜`, `牛奶`/`奶牛` (`|parses| = 1`); `mode: "migration_summary"` exposes `cgg-prc2-migration-v1`. |
| `5` | `checker` | Stratified order tower check | Verifies strictly ascending `order_levels` across stages (e.g. `[0, 1, 2, 3, 4]`). |
| `6` | `live_ctx` | Live Cognition `破界` & revocable rollback | `refine` (surprise witness splits blind fiber, preserves Firewalls 1–2, emits `cgg-rb-v1:` token) & `rollback`. |
| `7` | `pragmatics` | Shared-Context Pragmatics Engine (`CGG2` Objective #3) | Modes: `"step"` (7 `SpeechAct`s, `止戈` repair, `私探` challenge, `OfferS5` isolation), `"derive_offer"` (Firewall 2 block), `"vdpi"` (exact rational `Rat`), `"scenario_suite"` (`6/6`). |
| `8` | `lib` | Machine-readable compiler bridge manifest | Returns `cgg-v3.0` metadata: `ops`, all `9` fibers + `phase_flags`, `7` speech acts, firewall error codes, `prc2_migration`, `daoli_elab_hooks`. |

---

## 3. Nine-Fiber Alignment Matrix (`ValueBase V` × `CGG2` Option B)

`daoli-cgg` mirrors `CognitiveSubstrate.ValueBase V` phase splits and reserves exact phase profiles for `CGG2`'s active Option B (`W_OTHER`) Lean fiber expansion:

| `FiberKind` (`id`) | Zh Alias | `idempotent` | `cancellative` | `commutative` | `total` | Track Alignment |
|---|---|---:|---:|---:|---:|---|
| `bool_and` | — | `true` | `false` | `true` | `true` | $\mathcal{A}_0$ Base Boolean logic |
| `nat_add` | — | `false` | `true` | `true` | `true` | $\mathcal{A}_1$ Additive counting |
| `nat_max` | — | `true` | `false` | `true` | `true` | $\mathcal{A}_2$ Tropical horizon |
| `mat2_noncomm` | — | `false` | `false` | `false` | `false` | $\mathcal{A}_3$ Non-commutative coupling |
| `prod_multi` | — | `false` | `true` | `true` | `false` | Multi-fiber product join |
| `cost_cb` | — | `false` | `false` | `true` | `false` | `CB1–4` Cost/resource fibers |
| `metric_cfp` | — | `false` | `true` | `true` | `true` | `CFP4–6` Quasi-metric `VDPI` |
| `field_wother` | `域纤维` | `false` | `true` | `true` | `false` | `W_OTHER` Two-op ring/field (`CGG2` Option B) |
| `comp_wother` | `算纤维` | `false` | `false` | `false` | `false` | `W_OTHER` Computation / prefix codes (`CGG2` Option B) |

---

## 4. Hooks for Peer Compiler Crates

1. **`daoli-elab`:** Consume `Op 8` `daoli_elab_hooks` to elaborate `Reify`/`Unfold`/`MetaLift` into `daoli_kernel::Term` universe strata (`reify_unfold_universe_lift`), emit `BlindnessObligation` witnesses on `QuotPack`/`ContPack` (`quot_pack_blindness_witness`), preserve `OBL_FIREWALL1_NO_ETERNAL` / `OBL_FIREWALL2_NO_ENTAILS` across `Op 6` (`live_ctx_revocable_expand_retract`), and enforce Stratum-3 `OfferS5` isolation in `Op 7` (`pragmatics_zhige_and_offer_s5_isolation`).
2. **`PRC2` (`zh_grammar.py`):** Pull `Op 4` (`mode: "migration_summary"`) to upgrade static `RoleKind` tags to CGG's 8 orthogonal families while preserving `AB/BA` Construction Uniqueness (`|parses| = 1`).
3. **Firewall Error Codes Across `Op 1`, `Op 6`, `Op 7`:**
   - Firewall 1 (Finite horizon never certifies eternal): `E-CGG-FW1-ETERNAL`, `E-CGG-FIREWALL1-ETERNAL`.
   - Firewall 2 (`S1` never entails bodyless `S3`; `[U]` never enters logic): `E-CGG-FW2-TAINT`, `E-CGG-FW2-OFFER-BODY`, `E-CGG-FIREWALL2-OFFER`.
   - Anti-washout provenance: `E-CGG-SILENT-NOMINALIZATION`, `E-CGG-VALENCE-HIJACK`, `E-CGG-DIAGONAL-SELF`.
