# `wen/classical/` — Wen-Core AST & Swappable Classical Chinese Surface Compiler

Thin, zero-drop, zero-dependency (Python 3.11+ stdlib only, safe under `python3 -B -O`) Classical Chinese surface compiler separating the immutable **`Wen-Core AST`** (bone) from three swappable Classical Chinese styles (skin), directly bound to `wen/atlas/` (`514` glyphs, `2,110` senses, `36` laws, `20` specimens) and real `.wenz` IR (`daoli-wen-m0`).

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
- [`tests/test_classical_compiler.py`](tests/test_classical_compiler.py) — stdlib `unittest` suite covering live atlas bindings, lossless round-trips on all 4 real `daoli-wen-m0` fixtures + `00_c0_bootstrap.wenz` + `01_c1_four_laws.wenz`, negative Three-Zeros tests, Channel B L3 claims, and all 36 `laws.json` + 20 `SPEC-01..20`.

## Quick CLI

```bash
python3 -B -O wen/classical/compiler.py check
python3 -B -O wen/classical/compiler.py roundtrip wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_overlap_overclaim.wenz --style all
python3 -B -O wen/classical/compiler.py compare-styles wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_overlap_overclaim.wenz
python3 -B -m unittest discover -s wen/classical/tests -p "test_*.py" -v
```
