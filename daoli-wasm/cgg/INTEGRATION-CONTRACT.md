# `daoli-cgg` Integration Contract (`CGG v3.1`, Converged 12-Crate Workspace)

> **Owner:** `CGG1` / `unify-cgg`
> **Audience:** `daoli-compiler-walls`, `daoli-elab`, `daoli-smt`, `PRC1` / `PRC2` (`zh_grammar.py`), `wen-compiler`, and `CGG2` (`CognitiveSubstrate` / Option B)
> **Status:** Converged inside `daoli-wasm/Cargo.toml` (12 workspace members, 1 shared `daoli-wasm/Cargo.lock`, 0 external crates, `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats, `0`-import `wasm32`, Ops `1..9`).

---

## 1. Single 12-Crate Workspace Build

`daoli-cgg` and `daoli-cgg-wasm` are workspace members of `daoli-wasm/Cargo.toml` alongside `daoli-kernel`, `daoli-core`, `daoli-stage0`, `daoli-smt`, and `daoli-elab`, building the release WASM binary to:

```text
daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm
```

---

## 2. Zero-WASI `wasm32` ABI (`Ops 1..9`)

Exports from `daoli_cgg_wasm.wasm` (`0` host/WASI imports): `memory`, `daoli_alloc(len) -> ptr`, `daoli_reset()`, `daoli_invoke(op, ptr, len) -> (out_ptr << 32) | out_len`.

| `op` | Module | Purpose | Contract Summary |
|---:|---|---|---|
| `1` | `surface`, `checker` | Tri-surface parse, check, and round-trip (`Zh ⇄ Math ⇄ Ascii`) | Returns 4-axis report (`order_level`, `taint`, `loss`, `fiber`, `phase_flags`, `stage`, `provenance`, `obligations`, `blindness_obligations`) + `roundtrip_ok`. |
| `2` | `surface` | Lossless surface translation | `{from, to, source}` $\to$ `{ok, output}`. |
| `3` | `lower_ucic` | Real `daoli-kernel` verification + Lean 4 export | Emits `"DCERT\x01"` verified via `verify_dcert_against_goal_bundle` + `export_env_to_lean4`. |
| `4` | `prc2_bridge` | `PRC2` `AB/BA` asymmetry & 9-to-8 role migration | `蜜蜂`/`蜂蜜`, `牛奶`/`奶牛` (`|parses| = 1`); `mode: "migration_summary"` exposes `cgg-prc2-migration-v1`. |
| `5` | `checker` | Stratified order tower check | Verifies strictly ascending `order_levels` across stages (e.g. `[0, 1, 2, 3, 4]`). |
| `6` | `live_ctx` | Live Cognition `破界` & revocable rollback | `refine` (surprise witness splits blind fiber, preserves Firewalls 1–2, emits `cgg-rb-v1:` token) & `rollback`. |
| `7` | `pragmatics` | Shared-Context Pragmatics Engine (`CGG2` Objective #3 + Wall E4) | Modes: `"step"` (7 `SpeechAct`s, `止戈` repair, `私探` challenge, `OfferS5` isolation, cross-turn `artifact_provenance` + `alias_edges` ledger catching `E-CGG-CROSS-TURN-PROVENANCE`), `"derive_offer"` (Firewall 2 block), `"vdpi"` (exact rational `Rat`), `"scenario_suite"` (`6/6`). |
| `8` | `lib` | Machine-readable compiler bridge manifest | Default `{}` returns `cgg-v3.0` (`G92` parity); `{"version":"3.1"}` returns `cgg-v3.1` (`ops: 1..=9`, `smt_bridge: "daoli-smt"`, `polarity_aware_fw2: true`, `cross_turn_provenance: true`, `classical_pluralism: true`). |
| `9` | `field_smt` | `daoli-smt` bridge over `field_wother` (Wall E5) | Dispatches rational threshold/ratio inequalities (`a*b < c*d` linearized, `r > g`, multi-premise situationality checks) to `daoli-smt`, returning exact rational witness / Farkas certificate + optional `DCERT\x01`, and `WALL_UNDECIDABLE_DELEGATE` on nonlinear/transcendental inputs. |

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
   - Firewall 2 (`S1` never entails bodyless `S3` in positive polarity, while negative meta-denials `非(若 律 则 愿[1, 端])` pass with `fw2_meta_denial: true`; `[U]` never enters logic): `E-CGG-FW2-TAINT`, `E-CGG-FW2-OFFER-BODY`, `E-CGG-FIREWALL2-OFFER`.
   - Anti-washout & cross-turn provenance: `E-CGG-SILENT-NOMINALIZATION`, `E-CGG-VALENCE-HIJACK`, `E-CGG-DIAGONAL-SELF`, `E-CGG-CROSS-TURN-PROVENANCE`.
