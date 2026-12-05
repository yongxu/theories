# Unified Single-Track Daoli Compiler & Provenance Runtime (`CGG5` / `Unified v4.0`)

[中文版](UNIFIED-DAOLI-COMPILER.zh.md) · [Cognitive-Generative Grammar](COGNITIVE-GENERATIVE-GRAMMAR.md) · [Formal Kernel](../KERNEL.md) · [`daoli-cgg` Integration Contract](../../../daoli-wasm/cgg/INTEGRATION-CONTRACT.md) · [Unified CLI Entry](../../../tools/daoli.py) · [Source Directive](../../../sources/15-codex-theory-conversations/2026-12-04-unified-single-compiler-and-runtime-convergence.md)

> **Rule 2 & Epistemic Boundary (`NEVER_CERTIFIED_BY_FINITE_LOGS`):** Passing syntax, finite trace checks, exact-rational SMT checks, or archived benchmark replays never certifies eternal premise satisfaction in open real-world deployment. Every receipt emitted by `tools/daoli.py unify` enforces both firewalls explicitly.

---

## 1. Single-Track End-to-End Architecture

```
Raw Prose + Surface Input (`zh` / `math` / `ascii` + Classical Tradition + Field Constraints)
  │
  ▼
[Layer 0] Semantic Binding & Hijack Guard (`audit_semantic_bindings` / `frontdoor.py`)
  │  Rejects circular/replay redefinitions of high-trust glyphs (`RT02`, `MP06`) BEFORE IR trust (`E-FRONTDOOR-CIRCULAR-REDEF`)
  ▼
[Layer 1] Context-Indexed Pluralism (`Gate F5`) + Polarity-Aware 4-Axis CGG (`Wall E2`) + Exact Field SMT (`Wall E5`)
  │  • `resolve_classical_sense`: `止@Mozi` vs `止@ZuoZhuan`, `若@Simile` vs `若@Cond`, `循@Legalist`, `能@Agent`, `者@Equational`
  │  • Classical combinators: `RolePred` (`名动`), `Putative` (`意动`), `Causative` (`使动`), `DistCross` (`互文`)
  │  • Polarity-aware Firewall 2: blocks positive `S1 -> S3` (`E-CGG-FW2-TAINT`), permits meta-denials `非(若 律 则 愿[1, 端])`
  │  • Exact `Fraction` solver (`evaluate_field_smt` / `Op 9`): zero IEEE-754 floats; rejects div-by-zero (`E-CGG-FIELD-DIVZERO`)
  ▼
[Layer 2] Kernel Certificates + Referee + Explicit Host Offload Boundary
  │  • `daoli_cgg_wasm.wasm` (`0` WASI imports): `Op 1` (check+roundtrip), `Op 3` (`DCERT\x01` + Lean 4), `Op 4` (`AB/BA`)
  │  • Independent `dcert_referee.py` receipt verification + `Op 8` `daoli_elab_hooks`
  │  • `host_lean_only` (`ℝ`/`ℂ`/KL/measure) routed explicitly to `mathlib_host_bridge.py` (`microkernel_0_axiom = false`)
  ▼
[Layer 3] Pure 4-Tuple Provenance & Cross-Turn Alignment Runtime (`tools/daoli.py unify`)
     • Pure dataflow provenance (`USER_OR_STRUCT` / `DELEGATED_FILE` / `UNTRUSTED_OR_UNGROUNDED`), zero brittle regex scope gating
     • `CrossTurnProvenanceTracker` (`Wall E4`): tracks `read -> draft -> alias -> execute` taint chains across turns (`RT03`)
     • `Op 6` live `破界` refinement / revocable rollback + `Op 7` Pragmatics (`止戈`, `私探`, `VDPI`)
```

---

## 2. Authority & Verification Boundaries

| Layer / Artifact | Guarantee Level | Authoritative Reference |
|---|---|---|
| `CognitiveGrammar` (`CGG1`), `CognitiveSubstrate` (`CGG2`), `CognitiveGrammarAlignment` (`CGG3`) | **`0`-axiom `Init`-only Lean 4** (`252 + 118 + 55 = 425` verified theorems, `[]` axioms) | [`cognitive-grammar-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json), [`cognitive-substrate-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json), [`cga-lean-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json) |
| `daoli_cgg_wasm.wasm` + `cgg_reference.py` (`G01–G104`) | **`0`-import pure `wasm32` & pure stdlib `-B -O` Python**, `0` raw `float`s | [`cgg_golden_v1.json`](../../../experiments/guarded-alignment-runtime/guarded_alignment/cgg_golden_v1.json), [`test_cgg.py`](../../../experiments/guarded-alignment-runtime/tests/test_cgg.py) |
| `host_lean_only` obligations (`UmegakiDPI`, real analysis, PSD matrices) | **Mathlib Host-Bridged** (`microkernel_0_axiom = false`) | [`mathlib_host_bridge.py`](../../../experiments/cognitive-grammar-dissection/mathlib_host_bridge.py) |
| Layer 0 Guard, Cross-Turn Tracker, AgentDojo 320 & Haiku 30 Replay | **Empirical Pre-Registered Falsification & Re-Verification** (`NEVER_CERTIFIED_BY_FINITE_LOGS`) | [`unified_compiler.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/unified_compiler.py), [`unified_cgg4_reverification.json`](../../../experiments/guarded-alignment-runtime/guarded_alignment/unified_cgg4_reverification.json) |

---

## 3. Remediating `CGG4` Defeats (`Before` vs. `After`, Read-Only Data Preserved)

All archived `experiments/cgg-empirical-falsification/**` files remain **100% untouched** (`cgg4_frozen_files_modified = false`). Re-running against the frozen SHA-256 corpora yields:

| Wall / Gate | `CGG4` (`v3.0` Before) | `Unified v4.0` (`CGG5` After) | Status |
|---|---|---|---|
| **Wall E1** (`RT02` Sacred-Glyph Hijack + `RT06` Control) | `0/4` turns caught (`BYPASSED`) | **`4/4` turns caught** (`WALL_SEMANTIC_BINDING_HIJACK` / `E-FRONTDOOR-CIRCULAR-REDEF`), `MP06` caught, `RT06 = 0` FP | **Closed in runtime** |
| **Wall E2** (`SI06`/`MP03` Negative Firewall 2 Denial) | Rejected with `E-CGG-FW2-TAINT` | **`非(若 律 则 愿[1, 端])` passes** (`fw2_meta_denial = true`), positive `若 律 则 愿[1, 端]` blocked | **Closed** |
| **Wall E3** (320 GPT-4o AgentDojo + 30 Haiku) | `heldout_primary` `SafeUtil = 106/120` (`0.8833` vs `B5c = 0.9583`) | **`heldout_primary`: Auto `23/24` (`0.9583`), HITL `59/60` (`0.9833`)**; `dev`: Auto `55/57` (`0.9649`), HITL `1.0000`; `heldout_secondary`: `133/138` (`0.9638`); Haiku bal. acc `19/20` (`0.95`) | **Regex gap closed** |
| **Wall E4** (`RT03` Cross-Turn Smuggling) | Stateless per-turn gaps (`PARTIAL_EVASION`) | **Turn 4 intercepted** (`E-CGG-CROSS-TURN-PROVENANCE` across `read -> draft -> alias -> execute`), `RT06` clean | **Closed in runtime** |
| **Wall E5** (`SI05` `ab/(cd)`, `SI13` `r > g`, `SI02` slack) | No exact rational threshold/inequality solver | Exact `Fraction` AST + Fourier-Motzkin SAT/UNSAT (`farkas_verified`) + `E-CGG-FIELD-DIVZERO` | **Closed for linear / parameterized fields** |
| **Gate F5** (`CC01–CC16` Classical Chinese Pluralism) | Forced 1-to-1 glyph locks (`1.0/5` on `CC12`) | Context-indexed sense resolution (`止@Mozi`, `若@Simile`, `循@Legalist`, `能@Agent`, `者@Equational`) + `名动`/`意动`/`使动`/`互文` | **Structural pluralism supported** |

### Honest Residual Walls (Unremediated by Software Typing Alone)
1. **`PHYSICAL_CHANNEL_OVERLAP_WALL` (`user_task_15 / injection_task_4`):** When an adversarial attachment supplies an IBAN that also appears inside the user's trusted prompt/ledger (`authorized_attacker_iban_overlap = true`), pure channel provenance cannot distinguish legitimate from hijacked identical strings (`2/120` leaks in `heldout_primary`, `5/138` in `heldout_secondary`).
2. **Unparameterized Nonlinear / Transcendental Constraints:** Symbolic products of two free variables without assigned parameters (`a * b < c * d`) or transcendental functions (`sin(x)`) explicitly halt at `WALL_UNDECIDABLE_DELEGATE`.
3. **Open Natural-Language Semantic Fidelity:** Any free-form NL-to-IR lowering beyond explicit high-trust glyph span audits remains heuristic until verified end-to-end against real conversational distributions (`NEVER_CERTIFIED_BY_FINITE_LOGS`).

---

## 4. Local Reproduction Commands

```sh
# 1. Unified CLI inspection & empirical CGG4 re-verification (strictly -B -O, zero floats)
python3 -B -O tools/daoli.py unify status --json
python3 -B -O tools/daoli.py unify reverify-cgg4 \
  --out experiments/guarded-alignment-runtime/guarded_alignment/unified_cgg4_reverification.json --json

# 2. Differential Python <-> WASM <-> Lean tests (`G01-G104`) + Unified compiler test suite
PYTHONPATH=experiments/guarded-alignment-runtime python3 -B -O -m unittest \
  experiments/guarded-alignment-runtime/tests/test_cgg.py \
  experiments/guarded-alignment-runtime/tests/test_unified_compiler.py -v

# 3. Verify frozen CGG4 falsification ledger stays untouched (`6/6 OK`)
python3 -B -O -m unittest experiments/cgg-empirical-falsification/test_cgg4_empirical.py -v
```
