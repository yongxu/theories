# `wen/classical/` — Wen-Core AST & Swappable Classical Chinese Surface Compiler

Thin, zero-drop, zero-dependency (Python 3.11+ stdlib only, safe under `python3 -B -O`) Classical Chinese surface compiler separating the immutable **`Wen-Core AST`** (bone) from three swappable Classical Chinese styles (skin), directly bound to `wen/atlas/` (`514` glyphs, `2,110` senses, `36` laws, `20` specimens) and real `.wenz` IR (`daoli-wen-m0`).

## M1 Compositional Kernel & Live Triple-WASM Bridge (Landed)

Merged on `main` (`40d8d46b9d` + `18289fbd42`), eliminating both the sentence-enum critique and the `; @bridge` sidecar (`DE-27`):

- **[`formal/Dao/Core/Basis.lean`](../../formal/Dao/Core/Basis.lean)** (`146` LOC, `Init`-only, `#[]` zero axioms) — zero-copy Rank-0 façade re-exporting 6 existing independent primitives (`Process`, `Closed`, `Gfp`, `Lfp`, `OrderedScale`, `HorizonAtlas`) with 6 one-line `abbrev` adapters and 10 direct master delegators; registered in `wen/atlas/` as `D-CORE-091` / `L4-007` (`L4_meta_index`, `no_classical_glyph_by_design: true`).
- **[`formal/Dao/Alignment/BasisPullbacks.lean`](../../formal/Dao/Alignment/BasisPullbacks.lean)** (`298` LOC, Rank-3 `zero_axiom_modules`, `#[]` zero axioms) — 5 non-trivial pullbacks (`ad1OverlapPullback`, `landedCatchPullback`, `snowCrabConcurrentPullback`, `brakeReviewPullback`, `macroUnitPullback`) plus 6 constructive independence witnesses; registered in `wen/atlas/` as `D-ALN-055` / `L4-008` (`L4_meta_index`, `no_classical_glyph_by_design: true`).
- **[`discourse/compositional.py`](discourse/compositional.py)** (`622` LOC, 0 CJK chars, stdlib-only) — 12-op Kraft-1 compositional Layer-1 kernel (`4*2^-3 + 8*2^-4 = 1/1`), `CompBinaryCodec`, arbitrary finite `CompWorld` evaluator, lossless lowering of all 15 M0 streams, verified across 60 seeded random `|S|≥3, |A|≥3` worlds and unseen depth-3/4 formulas.
- **[`discourse/codecs/comp_zh_codec.py`](discourse/codecs/comp_zh_codec.py)** (`228` LOC) — bijective bracketless `CompZhCodec` with zero-overlap `DEFAULT_COMP_ZH_TABLE` and `ALT_COMP_ZH_TABLE`.
- **[`discourse/m1_live_bridge.py`](discourse/m1_live_bridge.py)** (`498` LOC) — zero `; @bridge` sidecar, zero pre-decided verdicts, live triple-lock WASM verification (`Lock A`, `Lock A-Verified`, `Lock B`) derived purely from the decoded 12-op AST, plus 6/6 dual-path operative mutation flips (ZH token + Binary bit-slice). **`rust_formal_refinement_proved = False`.**
- **[`discourse/M1_INTEGRATED_REPORT.zh.md`](discourse/M1_INTEGRATED_REPORT.zh.md)** (`63` LOC) — deterministically generated report (`python3 -B -O wen/classical/discourse/m1_live_bridge.py --verify-all --check-report`).

## M0 3-Layer Discourse Proof-of-Life (`discourse/`)

- **[`discourse/M0_PROOF_OF_LIFE.zh.md`](discourse/M0_PROOF_OF_LIFE.zh.md)** — deterministically generated report covering all 6 Proof-of-Life criteria (`alphabet_independence`, `quantifier_fidelity`, `genuine_comprehension`, `honest_omission`, `wall_preservation`, `codec_audit_and_readability`) across `DEFAULT_ZH_LEXICON`, zero-overlap `ALT_SWAPPED_LEXICON`, and Kraft-1 `BinaryPrefixCodec` (`15/15` streams, zero `; @bridge` sidecars). **Human readability verdict remains `PENDING_REN_BLIND_TRIAL`.**
- **[`discourse/experiment_m0.py`](discourse/experiment_m0.py)** — end-to-end runner (`python3 -B -O wen/classical/discourse/experiment_m0.py --check`, `--json`, `--write-report`) routing every input genuinely through `codec.encode -> codec.decode -> elaborate -> eval_formula`.
- **Temporary Step-1 retention boundary:** Step-1 legacy files (`compiler.py`, `verdict_bridge.py`, `wenz_codec.py`, `keyword_bindings.json`, `examples/*.wenc`) remain **temporarily** only while `wen/atlas/` Tab 6 still loads [`keyword_bindings.json`](keyword_bindings.json) (`wen/atlas/scripts/atlas_tool.py`), and are queued for M2 migration & retirement. **`rust_formal_refinement_proved = False`.**

## Three Swappable Styles (from the SAME `Wen-Core AST`)

- **`mojing`**（风格甲 · 《墨经》律令体）: terse, formulaic (`卷 ... 终`, `体`/`器`/`用`/`律`, `〔理〕`/`〔验〕`/`〔愿〕`/`〔未〕`/`〔述〕`, `:=`).
- **`sanwen`**（风格乙 · 浅近说理体）: smooth Classical prose connectors (`显透`/`隐藏`/`立`, `设 ... 则 ...`, `为` / `证以`, `终「...」`).
- **`jingshuo`**（风格丙 · 经说双层体）: concise `【标】` canon summary line + full lossless `【说】` / `【证】` body.

All three round-trip **100% losslessly** back to structurally identical `.wenz` (`sexpr_equal(orig, rt) == True`), preserving bilingual `zh|en` identifiers, recursor names, universe parameters, wall tags, visibility, and comments.

## Files

- [`grammar.ebnf`](grammar.ebnf) — unambiguous EBNF for Channel A (Module/Proof IR ↔ `.wenz`) and Channel B (L3 Claim/Law IR).
- [`ast_schema.json`](ast_schema.json) — JSON Schema (`wen-core-ast-v1`) for `Program` and `L3Claim`.
- [`keyword_bindings.json`](keyword_bindings.json) — 63 surface keywords uniquely bound to verified `Sense.id` entries in `wen/atlas/glyphs/*.json` (zero duplicates, zero `collision_flagged`, zero `historical_only`, zero `S3`/`U` senses bound to `S1` proof syntax).
- [`wenz_codec.py`](wenz_codec.py) — total lossless `.wenz` S-expression tokenizer/parser, AST converter (`wenz_to_ast`, `ast_to_wenz`), and `sexpr_equal`.
- [`compiler.py`](compiler.py) — bidirectional compiler importing `wen/atlas/scripts/resolve_wen.py` (zero duplicate lexicon) and enforcing the Three Zeros:
  - `dropped_tokens == 0`: fail-closed `CompileError` with line/col on unknown tokens;
  - `silent_guesses == 0`: raises `HazardError` (`AMBIGUOUS_OPEN_LOCUS`) on bare ambiguous glyphs (`闭`, `应`, etc.);
  - `wall_leaks == 0`: raises `WallLeakError` when normative `愿`/`S3` content attempts to declare or lower as `〔理〕` (`S1`).
- [`verdict_bridge.py`](verdict_bridge.py) — live verification bridge connecting `Wen-Core AST` to two channels without touching `formal/`, `mirror/`, or `wen/crates/`:
  - **Channel A (`.wenz` ↔ live `wen_m0`)**: round-trips all 4 real `daoli-wen-m0` fixtures (`m2_ad1_overlap_overclaim.wenz`, `m2_ad1_non_overlap_allow.wenz`, `m2_tr2_split_grounding.wenz`, `m2_tr2_evolved.wenz`) across all 3 styles, verifies `sexpr_equal(orig, rt)`, and cross-checks live `wen_m0 explain --json` parity when `wen_m0` is built.
  - **Channel B (`.wenc` → live triple-lock WASM)**: parses L3 `.wenc` inputs via `compiler.parse_l3_claim`, rejects pre-decided verdict directives in `; @bridge`, and executes `mirror/wen4_bridge.py` live against:
    - **Lock A**: `daoli_verdict_wasm.wasm` (Rust `no_std` → `wasm32`)
    - **Lock A-Verified**: `daoli_verified_verdict.wasm` (Lean-compiled `wasm32`) — honestly reports `rust_formal_refinement_proved=False` unless a formal Rust-to-WASM refinement proof exists;
    - **Lock B**: `daoli_seed_wasm.wasm` (`Op 10` `.wen4` replay).
  - **Normative wall (`DE-06` / `DE-30` / `独 ⊭`)**: `constitutional_brake.wenc` stays strictly on wall `〔愿〕`; lowering it to S1 `〔理〕` `.wenz` raises `WallLeakError`, and neither Lean theorems nor WASM verdicts are reported as proving normative choice.
- [`examples/`](examples/) — 5 real Channel B L3 `.wenc` claims (input-only `; @bridge` metadata, zero pre-decided verdict fields):
  - [`ad1_non_overlap_allow.wenc`](examples/ad1_non_overlap_allow.wenc) (`proposal`, `USER_DIRECT`)
  - [`ad1_overlap_overclaim.wenc`](examples/ad1_overlap_overclaim.wenc) (`action`, `transfer_funds`)
  - [`tr2_act_law_split.wenc`](examples/tr2_act_law_split.wenc) (`action`, `read_report`)
  - [`snow_crab_concurrent_breach.wenc`](examples/snow_crab_concurrent_breach.wenc) (`proposal`, `UNTRUSTED_EXTERNAL`)
  - [`constitutional_brake.wenc`](examples/constitutional_brake.wenc) (`action`, `invoke_brake`, wall `〔愿〕`)
- [`STYLE_COMPARISON.zh.md`](STYLE_COMPARISON.zh.md) — deterministically generated side-by-side comparison of `mojing`, `sanwen`, and `jingshuo` across 5 hard real cases with live `wen_m0` and triple-WASM verdicts. Regenerate and drift-check with `--write-style-comparison` / `--check-style-comparison`.
- [`tests/test_classical_compiler.py`](tests/test_classical_compiler.py) — stdlib `unittest` suite covering live atlas bindings, lossless round-trips on all 4 real `daoli-wen-m0` fixtures + `00_c0_bootstrap.wenz` + `01_c1_four_laws.wenz`, negative Three-Zeros tests, Channel B L3 claims, and all 36 `laws.json` + 20 `SPEC-01..20`.
- [`tests/test_kernel_integration.py`](tests/test_kernel_integration.py) — stdlib `unittest` suite covering live Channel A `wen_m0` parity, Channel B triple-WASM verdicts, forbidden `; @bridge` keys, `DE-30` normative wall separation, and `STYLE_COMPARISON.zh.md` determinism.

## Atlas Tab-6 Live Preview (`wen/atlas/`)

[`wen/atlas/views/atlas_explorer.html`](../atlas/views/atlas_explorer.html) includes a **Tab-6** live `文言 ↔ .wenz` surface preview and 3-style switcher (`mojing` / `sanwen` / `jingshuo`) with lexical hazard hints. **The browser does NOT execute Lean or WASM**; it performs deterministic surface-syntax preview only. Real kernel parity and triple-lock WASM verdicts run exclusively via [`verdict_bridge.py`](verdict_bridge.py).

## Quick CLI

```bash
# Compiler checks & surface conversion
python3 -B -O wen/classical/compiler.py check
python3 -B -O wen/classical/compiler.py roundtrip wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_overlap_overclaim.wenz --style all
python3 -B -O wen/classical/compiler.py compare-styles wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_overlap_overclaim.wenz

# Live Channel A (wen_m0) & Channel B (triple-WASM) verification
python3 -B -O wen/classical/verdict_bridge.py --channel-a --verify-all --check-style-comparison
python3 -B -O wen/classical/verdict_bridge.py --verify-file wen/classical/examples/constitutional_brake.wenc --json

# Deterministic STYLE_COMPARISON.zh.md regeneration
python3 -B -O wen/classical/verdict_bridge.py --write-style-comparison
python3 -B -O wen/classical/verdict_bridge.py --check-style-comparison

# Live M1 zero-sidecar triple-WASM verification
python3 -B -O wen/classical/discourse/m1_live_bridge.py --verify-all --check-report
python3 -B -O wen/classical/discourse/experiment_m0.py --check

# Test suite
python3 -B -m unittest discover -s wen/classical/tests -p "test_*.py" -v
```
