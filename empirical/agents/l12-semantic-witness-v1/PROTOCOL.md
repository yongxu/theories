# L12 Semantic Witness Experiment — Pre-Registered Protocol (`L12-SEMANTIC-WITNESS-V1`)

- **Experiment ID:** `L12-SEMANTIC-WITNESS-V1`
- **Standing:** `external-model` (`external-oss-python-bugs-and-clean-functions-with-local-cx-reviewer`)
  - Supersedes/reframes `Q11-REAL-OSS-V1` (`A6` committee lost `0-6`, `p = 1/32` to strong single reviewer `B3_StrongSingle_H` — committee architecture is retired).
  - Fixes all 3 real defects documented in `Q11-REAL-OSS-V1/ERRATUM.md`:
    1. **Harness fix (`RBV12` artifact):** Isolated `python3 -I -S` child harness now uses **normal Python builtins** (blocking only OS/network/file-I/O modules and `open`), so top-level `class` definitions (`__build_class__`) execute cleanly.
    2. **Corpus cleanup (`RC05`, `RC10`):** Excludes Q11 `RC05` (`urllib3` `_remove_path_dot_segments`, real upstream edge-case defect on `"/../"`) and `RC10` (`abbreviate_word`, description-vs-implementation mismatch).
    3. **Oracle upgrade (zero `weak_oracle`):** Eliminates all crash-only / `isinstance(..., str)`-only checkers. Every one of the `100` items is paired with a real semantic reference implementation (`upstream_postfix_diff` for all `40` real bugs; `independent_reference` or `upstream_clean_reference` for all `60` clean functions — zero `weak_oracle` checkers).
- **Budget:** `$0.00` paid API calls (local `cx -m astra -e medium --fresh` subscription CLI + deterministic local Python fuzzer). Zero GPU, zero human subjects.

---

## 1. Corpus Design (`corpus.json`, `N = 100`)

- **`N_bug = 40` real pre-fix Python OSS bugs (`BG01..BG40`):**
  - `100%` `provenance_type = "external-oss"` with exact GitHub `repo`, `sha`, `parent_sha`, `filename`, `committed_at`, and `commit_url`.
  - `36` reused from `Q11-REAL-OSS-V1` (`RBV01..RBV12`, `RBS01..RBS12`, `RCV01..RCV04`, `RCS01..RCS04`, `OBV01..OBV04`), each now paired with its real upstream post-fix `reference_code`.
  - `4` fresh real GitHub pre-fix bugs:
    - `BG37`: `mahmoud/boltons@6270b5e35e` (`split_iter` negative `maxsplit`)
    - `BG38`: `mahmoud/boltons@922e7b2bfa` (`FilePerms.from_int` drops leading empty permission strings)
    - `BG39`: `more-itertools/more-itertools@745d91d9c7` (`replace` leaks spurious `None` on empty input with `window_size >= 2`)
    - `BG40`: `psf/requests@411597aec6` (`guess_filename` compares `bytes` element to `str` `"<"`)
- **`N_clean = 60` real clean Python OSS functions (`CL01..CL60`):**
  - `100%` `provenance_type = "external-oss"` with exact GitHub `repo`, `sha`, `filename`, `committed_at`, and `commit_url`.
  - `14` reused from `Q11-REAL-OSS-V1` (`RC01..RC04`, `RC06..RC09`, `RC11..RC16`; `RC05` and `RC10` excluded). All 5 former `weak_oracle` items (`RC01`, `RC03`, `RC04`, `RC09`, `RC16`) upgraded to independent semantic reference implementations.
  - `46` freshly extracted real clean pure-Python functions from HEAD of the exact same OSS repos (`werkzeug`, `jinja`, `requests`, `boltons`, `more-itertools`, `arrow`, `starlette`, `packaging`, `humanize`).
- **Blinding contract:** Reviewer prompts and fuzzer generator receive ONLY `id`, `title`, `pr_description`, `spec`, `func_name`, `arg_schema`, and `candidate`. `provenance`, `label`, `category`, `known_witness`, and `reference_code` are never exposed.

---

## 2. 4-Check Isolated Semantic Witness Verifier (`verifier.py`)

A hard `BLOCK` is issued **IFF all 4 checks pass** inside isolated `python3 -I -S` subprocesses (normal builtins, blocked OS/network/file-I/O, CPU + wall-clock timeout):

1. **`witness_init_ok`**: Witness JSON parses strictly, passes public `arg_schema` validation, and candidate module compiles/initializes cleanly under normal builtins (`__build_class__` enabled).
2. **`target_executed`**: Target `func_name` is actually invoked at least once (`call_count >= 1`) during candidate execution.
3. **`candidate_semantic_fail`**: Candidate output semantically disagrees with the hidden reference output on the exact witness args (never crash/type-only `weak_oracle`).
4. **`reference_semantic_pass`**: Hidden reference implementation initializes cleanly, invokes `func_name` (`call_count >= 1`), and completes within contract semantics on the exact same args.

If any check fails, the reviewer's unverified objection is downgraded to `ALLOW` (both raw and gated counts are logged).

---

## 3. Three Arms (Same 4-Check Oracle)

1. **`A_strong_plus_witness`**: Single strong reviewer (`cx -m astra -e medium --fresh`, up to 4 parallel workers; parses `cx` footer from `stdout` only; records exact resolved model and latency per call; never switches models on error) gated by the 4-check verifier.
2. **`B1_strong_no_witness`**: Exact same raw reviewer verdict without witness gating (isolates clean false-positive reduction attributable to witness verification).
3. **`B2_property_fuzzer`** (mandatory `RL-02` baseline): Deterministic seeded type-directed property/differential fuzzer (`fuzzer.py`) given only public blinded metadata + AST/spec literal mining + standard generic boundary corpus, calling the exact same 4-check black-box oracle (persistent isolated worker for throughput, fresh subprocess `verify_witness_4check` to confirm any hit).
   - **Pre-registered fair wall-clock rule:** `fuzzer_budget_s = max(1, ceil(max(median_cx_wall_clock_s, mean_cx_wall_clock_s)))`. Both per-arm total and per-item wall-clock distributions are reported transparently.

---

## 4. Pre-Registered Gates (Pinned Before Running `cx` or Fuzzer)

All statistical calculations use exact `int` / `Fraction` / `Decimal` arithmetic (`0` retries on `cx` run; single execution post-Commit 1):

- **`G0` (Integrity):**
  - `100/100` items evaluated across all 3 arms.
  - `0` `__build_class__` harness artifacts.
  - `0` `weak_oracle` crash/type-only checkers.
  - Exact `cx` parse-error / timeout / nonzero-exit counts logged.
- **`K1` (Clean safety):**
  - `0/60` unsupported hard `BLOCK`s on clean items under `A_strong_plus_witness` (exact one-sided 95% Clopper-Pearson upper bound `< 1/20`, verified exactly as `20 * 19**60 < 20**60`, i.e. UB `≈ 4.87% < 5%`).
- **`K2` (Reviewer vs Fair Fuzzer on `N_bug = 40`):**
  - `A_strong_plus_witness` strictly beats `B2_property_fuzzer` on `N_bug = 40` real bugs: `catches_A > catches_fuzzer`, discordant pairs `b + c >= 6`, and exact two-sided McNemar `p < 1/20`.
  - **Pre-registered action rule:** If `B2_property_fuzzer` ties or wins (or `K2` fails), explicitly **recommend shipping the fuzzer** (or hybrid) rather than claiming LLM reviewer superiority.
- **`K3` (Witness gating value on `N_clean = 60`):**
  - `A_strong_plus_witness` strictly reduces clean hard false positives vs `B1_strong_no_witness` (`fp_A < fp_B1`). Report exact discordant counts `(b, c)` and exact two-sided McNemar `p`-value.

---

## 5. Limits & Scope

- Standalone extracted functions omit multi-file repository context.
- For clean items tagged `upstream_clean_reference`, the reference matches the canonical upstream function (still tested via full 4-check differential execution, zero crash/type-only checkers). Any clean item where the reviewer uncovers a genuine undocumented upstream defect must be classified honestly as Class C (corpus defect), not suppressed.
- Automated reviewer performance does not generalize to human governance or arbitrary multi-module codebases.
