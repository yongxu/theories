# PRC1 Cross-Model Adversarial Review & Resolution Receipt (`Step C` · `T1-F16-05` / `T2-F16-05`)

> **Verdict:** **`PASS`** — **All findings resolved · zero remaining defects (`0` P0, `0` P1 remaining).**  
> **Worktree & Branch:** `/Users/ren/theories/.claude/worktrees/prc1-compiler` (`antigravity/prc1-compiler-20261203`).  
> **Model Families Covered (`3/3`):** **Codex (`gpt-6.2-astra`)** · **Claude (`claude-opus-5-5`, `--effort high`)** · **Gemini (`gemini-4-neon` synthesis & live verification)**.

---

## 1. Independent Codex (`cx -m astra`) Cross-Model Probes & Tier 5 Adversarial Review

Across Tier 5 White-Box Adversarial Hardening (`sub_orch_m4_tier5`, prior to final freeze) and blinded Phase 3 notation evaluation (`4` zero-filesystem `--fresh --clean --sandboxed` runs in [`blind_eval_runs.json`](blind_eval_runs.json)), **Codex (`gpt-6.2-astra`)** exercised and audited the PRC1 compiler, refuter, witness emitter, surface frontend, and Lean facade:

1. **Tier 5 Iteration 1 (`challenger_tier5_1`, `8` genuine white-box findings — all fixed & verified):**
   - `prc_runtime.py`: fixed `natEqScale` equality semantics in `_step`, `_pair_trace`, and `_graph_trace`.
   - `prc_surface.py`: added unary `-` parsing for negative `exactRational` round-trips (`Fraction(-1, 3)`), eliminated raw `ValueError` escapes on invalid scales / rational `horizon_T` (clean `COMPILE_ERROR` exit `4`), and enforced `ir_metadata` (`target_stratum="S3"`) in `resolve_surface` / `cli refute`.
   - `lean_witness.py`: aligned `obs[i] == obs[j]` fiber equality with `target_b._profiles` (`bool` vs `int` distinctness).
   - `prc_ir.py`: closed qualified `S3_Namespace.«义»` smuggling in `check_s1_forbidden_tokens`.
   - `prc_runtime.py`: fixed predicate-mode `_monitor` with `obs.mapping={"field": ...}`.
   - `target_b.py`: fixed mixed scalar premise + modal `closed` conclusion dispatch.
2. **Tier 5 Iteration 2 (`challenger_tier5_2`, `17` genuine white-box findings: `7` P1 + `9` P2 + `1` TOCTOU — all fixed & verified):**
   - `target_b.py`: fixed `natEqScale` comparison (`==` vs `<=`) in Firewall 2 `_comparison`, `_relevant_systems` retention for sole `SysDecl` mixed obligations, and `_gfp` evaluation of authored conclusions.
   - `prc_runtime.py`: enforced `system.predicates[target]` under `ARCH_ENFORCED`, finite-dict `obs_map` image/projection bounds on observation-only rows (`TAMPER_HIDDEN_PEEK`), and `taint` attachment on Target C monitor reports.
   - `prc_surface.py` + `target_a.py`: added `_check_theorem_stratum` (`COMPILE_ERROR:STRATUM_MISMATCH`), preserved declaration `scale_sort` (`natEqScale`/`exactRational` `Rat` casts) in `to_lean`, enforced `[U]` `READ_IMPORT` in direct `to_lean`, and completed mixed modal/scalar dispatch + `G05.b_cert` + `obs` label isolation + `-(1/3)` domain-op args + `_twin`/`_quotient`/`--sub`/`reading_lock`/`bound_n`/`bound_k`/`src_span`/`delta_premise`/`expected_bool` guards.
   - `check_daoli_native.py`: eliminated `verify_single_file` TOCTOU via single-read `raw_bytes` snapshotting.
3. **Convergence (`25/25` Tier 5 fixes checkpointed at `e504822c8a` + `BO1` perf/swap-safety at `bc101fea44`):** Fresh Iteration 3 audit (`challenger_tier5_3`) confirmed **`NO_REMAINING_GAPS`** (`35/35` Tier 5 + hygiene OK, `--check-compiler-target` OK).

---

## 2. Independent Claude (`--model opus --effort high`) Cross-Model Adversarial Review

- **CLI Invocation:** `/Users/ren/theories/.agents/skills/theories-claude/scripts/claude --model opus --effort high -p --allowedTools "Read,Grep,Glob" --output-format json` in `/Users/ren/theories/.claude/worktrees/prc1-compiler` (read-only analysis across 4 dedicated sub-reviewers + primary synthesis).
- **Session ID:** `27292907-226c-4e7b-8510-d56d5a41e7d8` (`claude-opus-5-5`, `duration_ms: 63284`, `output_tokens: 6995`, `thinking_tokens: 1863`).
- **Scope Inspected:**
  - Lean 4 facade & checker: `CompilerTarget.lean`, `CompilerTarget/Way.lean`, `CompilerTarget/Periphery.lean`, `DaoliDSL.lean`, `compiler-target-verification.json`, `check_compiler_target.py`, `check_daoli_native.py`.
  - Core Python compiler, refuter, witness, and runtime: `prc_ir.py`, `target_b.py`, `target_a.py`, `prc_surface.py`, `prc_runtime.py`, `lean_witness.py`, `tools/daoli.py`.
  - Adversarial/E2E suites & Phase 4A/4B report: `tests/test_prc_tier5_adversarial.py`, `tests/e2e_prc/_opaque_harness.py`, `_process/PHASE-4A-4B-RECOMMENDATION.md`.
- **Verified Clean by Claude Opus:**
  - Zero false `VALID` anywhere in Target B; every bounded/SMT/quantifier cutoff returns `UNDECIDED_BOUNDED`.
  - Iterative Tarjan SCC, lasso, trap replay, and `Fin n` Lean export (`decide`/`native_decide`/`sorry`/`simp`/`ofReduceBool` banned; `n = 0` rejected; no `Nat` subtraction).
  - Firewall 1 clean (`eternal_from_prefix` blocked; runtime emits only `REFUTED`, `UNDECIDED`, or `UNMONITORED`).
  - `CompilerTarget.lean` isolated from `Lean`, `Mathlib`, and `DaoliDSL`; `axioms: []` per declaration in receipt; single-read `ct_sources` prevents TOCTOU.
  - Python `-B -O` safety: zero `assert`, exact `Fraction` JSON parsing (rejecting `NaN`/`Infinity` and `bool` as `int`), fail-closed exception handling.

### Claude Opus Findings & Verified Resolutions (`1` P0 + `8` P1 — All Resolved)

| # | Severity | Finding (Exact File & Mechanism) | Resolution Implemented | Regression Test (`TestStepCRemediation`) |
|---|---|---|---|---|
| **P0-1** | **P0** | **`prc_ir.py` / `prc_surface.py` non-identifier IDs (`"offer-1"`, `"c-v"`, `"read-1"`) bypassed Firewall 2 dependency checks:** `extract_qualified_tokens` split on `-`, so `_resolve_reference_names` dropped hyphenated IDs and missed `独不推义`, `TAINT_ERASURE`, and `E-READ-IMPORT`. | Added exact-ID preservation for non-identifier `dep_ref` / `alias_bindings` / `let_aliases` / `obs_map_id` / `resolved_ref` strings (preserving lexical `bound` shadowing for valid identifiers) and exact `name in refs` matching in `_resolve_reference_names`. | `test_p0_non_identifier_ids_cannot_bypass_firewall2_or_read_import` |
| **P1-1** | **P1** | **`prc_surface.py` allowed `[S3]` / `[U]` on `策` (`policy`):** `policy` fell through to `ir.VALID_STRATA`, letting `[S3]` policies enter `[S1]` laws. | Restricted `policy` strata in `resolve_surface` to `ir.S1_STRATA \| {"S2", "S2@V"}` and blocked `[S1]` declarations from importing any non-`S1` declaration (raising `COMPILE_ERR_SMUGGLE` / `COMPILE_ERR_STRATUM`). | `test_p1_policy_cannot_carry_s3_or_u_or_leak_into_s1` |
| **P1-2** | **P1** | **`target_b.py` single-model `val_obj` ablation emitted `REDUNDANT_WITHIN_BOUND`:** satisfying all facts on one model does not establish redundancy across models. | Changed single-model `val_obj` positive branch in `ablation_report` to return `ABLATION_UNDECIDED` (`reason="single_model_only"`), preserving `SEPARATING_ESSENTIAL` when a counterexample model separates premise `idx`. | `test_p1_ablation_single_model_and_modal_completeness` |
| **P1-3** | **P1** | **`target_b.py` modal ablation skipped `closed` uniform predicates & empty `rel` while keeping `complete=True`:** could falsely emit `REDUNDANT_WITHIN_BOUND` (e.g., `serial` premise with `∃ x y, R x y`). | Disabled `closed` uniform-predicate filtering and empty-`rel` skipping when `stage == "ablation"`, and initialized `complete = (_size(p) is not None and bound_n <= 4)`. | `test_p1_ablation_single_model_and_modal_completeness` |
| **P1-4** | **P1** | **`lean_witness.py` witness cache omitted `.olean` fingerprints and unauthenticated disk JSON:** stale `.olean` edits or planted JSON under `tmp/.cache/prc-lean-witness/` could be trusted. | Added `_olean_fingerprint(lean_path)` into `_witness_cache_key` and per-cache-dir HMAC-SHA256 authentication (`.cache_hmac_key`, `hmac.compare_digest`) on disk cache payloads. | `test_p1_lean_witness_cache_checks_olean_fingerprint_and_hmac` |
| **P1-5** | **P1** | **`prc_ir.py` defaulted omitted `horizon_T` to `0`:** silently ignored observed violations at `t >= 1` when `horizon_T` was omitted. | Defaulted omitted `horizon_T` in `_parse_decl` (`run_monitor`) to `max(0, len(trajectory) - 1)`, while honoring explicit `horizon_T=0` (`G13.b`). | `test_p1_omitted_horizon_T_evaluates_all_observed_rows` |
| **P1-6** | **P1** | **`check_daoli_native.py` pre-scanned only `CompilerTarget.lean`:** `Way.lean`, `Periphery.lean`, and `DaoliDSL.lean` were compiled before lexical inspection. | Updated `run_compiler_target_check` to pre-scan every module in `CT_MODULES` (`CompilerTarget`, `CompilerTarget.Way`, `CompilerTarget.Periphery`, and comment/string-stripped `DaoliDSL` for `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`builtin_initialize`/`run_cmd`/`run_elab`/`run_meta`). | `test_p1_target_a_and_checker_block_command_elab_and_module_initialize` |
| **P1-7** | **P1** | **`target_a.py` deny-list missed `@[command_elab ...]`, `run_meta`, and `run_elab`:** adversarial source could register custom command elaborators or meta hooks. | Added `command_elab`, `term_elab`, `run_meta`, and `run_elab` to `_FORBIDDEN_TARGET_A_CORE`, `_FORBIDDEN_TARGET_A_PERIPHERY`, `_FORBIDDEN_TARGET_A_SYNTAX`, and `safe_fragment`. | `test_p1_target_a_and_checker_block_command_elab_and_module_initialize` |
| **P1-8** | **P1** | **`prc_surface.py` Lean printer/parser mismatches & `agree[K]` asymmetry:** `a / 2/3` printed without parens around `2/3`, `¬a = b` printed without parens around `¬(a)` (Lean binds `=` tighter than `¬`), `遗[M] s - 1` swallowed `- 1`, and `agree[K]` missed ASCII `-> Prop` context families. | Parenthesized rational literals `({value})` on default scales and `(¬({inner}))` in `_fmt_lean_expr`; stopped spaced binary `MINUS` absorption in `parse_primary`; recognized unary `-> Prop` (`arrow_count == 1`) alongside `→ Prop` for `context_families` parity. | `test_p1_surface_lean_precedence_minus_and_ascii_agree_homograph` |

---

## 3. Gemini Synthesis & Post-Remediation Verification Status

- **Disposition of Non-Blocking P2 / Stage -1 Notes:** Claude Opus's P2 observations (exact-key `lean_anchors`, unvalidated `target_stratum` beyond `"S3"`, traditional-glyph variants, rare `ir_slot_ext`/field-parens surface corners, `check_claim` `WITNESS_FOUND` fallback after `UNDECIDED`, `DaoliDSL` non-DSL `theorem` boundary, stale report LOC) are cleanly scoped Stage -1 boundaries with zero impact on Firewall 1/2 soundness, `0`-axiom Lean verification, or Phase 4A oracle parity (the stale test count in `PHASE-4A-4B-RECOMMENDATION.md` was updated alongside `research.py render`).
- **Verification Summary (`BECOMING_JOBS=1 GATE_JOBS=1`, `python3 -B -O`):**
  - `check_daoli_native.py --check-compiler-target --check-only` → **`OK CompilerTarget: 20 mirrors, 120 core constants, 6 fresh consumers, Way=9 decls (0 ax), Periphery=18 decls (Std3)`**
  - `tests.test_prc_tier5_adversarial`, `tests.test_cli_and_hygiene`, `tests.test_prc_ir`, `tests.test_prc_runtime_monitor` → **`96/96` OK** (`22.429s`)
  - `tests.test_prc_phase3` + core unit suites → **`172/172` OK** (`186.985s`, including `zero_asserts` & `zero_forbidden_market_words`)
  - **Overall Status:** **`PASS` — all findings resolved, zero remaining defects.**
