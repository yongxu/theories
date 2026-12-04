# Ren: Formal Chinese v2 (`CGG7`) — Closing the Four Audited Gaps (`ExportedShowcases`, `【令】` Prose, General NL Translator & `daoli.py contract`)

4 December 2026, ~23:08–23:12 WIB. Ren's words in Antigravity Desktop chat in `/Users/ren/theories`, kept verbatim with his punctuation preserved; AI context separated.

## Context (not Ren's words)

Following the convergence of `CGG6` (`order: 154`) in `.claude/worktrees/cgg6-formal-chinese-language` and `PP6` (`order: 153`) / `PP7` (`LightweightRuntimeTheory`) in sibling sessions, Ren asked the session to compare sibling sessions' progress, examine where `CGG6` could still be made stronger, and explain why the current milestone had been called complete. An audit surfaced four concrete gaps in `CGG6`:
1. **`export_lean4` was not compile-checked against `Syntax.lean`:** `chinese_codec.export_lean4` emitted uncompiled prototype strings/tuples rather than exact `Syntax.lean` constructors and `0`-axiom `verifyTerm = true` proofs, and no exported showcase file was built inside `FormalChineseContract`.
2. **Deep Lisp-like nested parentheses in Chinese output:** `render_chinese` produced 4-deep nested parentheses in complex proofs rather than graceful `【令】`-hoisted readable Chinese clauses.
3. **Rule-table specificity & unseen generalization:** `xray_translator.py` relied on `BF1` passage tables without a zero-hardcoding general NL-to-Formal-Chinese translator (`general_translator.py`) or a pre-registered unseen held-out generalization corpus (`unseen_16_corpus.json`) probing both transfer and the honest rule-parser wall.
4. **Main CLI integration:** `tools/daoli.py` lacked a unified `contract` pass-through subcommand delegating to `experiments/formal-chinese-contract/lang/cli.py`.

Upon seeing those four gaps, Ren launched a `/swarm` ticket (`CGG7`, `order: 155`) in isolated worktree `.claude/worktrees/cgg7-formal-chinese-v2` to resolve all four cleanly and completely.

## Verbatim messages from Ren

### Message 1 (`2026-12-04T23:08:16+07:00`)

> 你看看其他 sessions 的进展，我们还有继续的去把它做得更好的空间吗？然后为什么现在你认为它已经足够好了？

### Message 2 (`2026-12-04T23:11:38+07:00`)

> /swarm 是的，这些都非常重要。请开一个 ticket 把它们都解决掉，我们要优雅完整的。

## AI reading (not Ren's words)

- Establishes Board Row `CGG7` (`_process/board/rows/CGG7.md`, `order: 155`) in isolated worktree `/Users/ren/theories/.claude/worktrees/cgg7-formal-chinese-v2`, building cleanly on `CGG6` (`order: 154`) without touching `CGG1`–`CGG5`, `PP6`/`PP7`, or frozen `experiments/cgg-empirical-falsification/**`, and strictly local per `AGENTS.md` Rule 7:
  1. **Compile-Checked Lean 4 Export (`FormalChineseContract.ExportedShowcases`):** Rewrite `lang.chinese_codec.export_lean4` to emit valid, compile-checked `Init`-only `0`-axiom Lean 4 code matching `Syntax.lean`'s exact 30 constructors (`symbolTable : List (Nat × String)`, `decode_encode_roundtrip`, `verifyTerm = true := rfl`, and `compiledEffect ≠ ProseEffect.selfReplay`), and build & audit the 5th Lean module `FormalChineseContract/ExportedShowcases.lean` (`6` showcases + `4` `BF1` Class 1 passages) under `lake build` and `verify_fcc_lean.py` (`axioms: []`).
  2. **Graceful `【令】`-Clause Prose Surface (`style="prose"` default & `style="compact"` preserved):** Upgrade `render_chinese` and `parse_chinese` so nested sub-terms hoist cleanly into numbered `【令】` definitions (`令 义一 := ...`), preserving 100% lossless `parse_chinese(render_chinese(doc, style=...)) == doc` round-trips across both styles.
  3. **Zero-Hardcoding General NL Translator & Pre-Registered 16-Passage Unseen Eval:** Add `lang/general_translator.py` (structural/lexical/rational/polysemy analysis with zero passage-ID lookup tables, aligned with `PP7` `LightweightRuntimeTheory` step-cost telemetry and `NEVER_CERTIFIED_BY_FINITE_LOGS`) and `eval/unseen_16_corpus.json` (`U01`–`U16`: 4 unseen Classical Chinese, 4 unseen AI governance contracts, 4 unseen adversarial/smuggling prompts including deliberate subtle-metaphor rule-parser wall `U12`, and 4 benign nuanced controls).
  4. **Unified `tools/daoli.py contract` Pass-Through & Full Doc Sync:** Wire `contract` cleanly into `tools/daoli.py`, extend `lang/cli.py` (`export-lean`, `unseen-eval`, `status`, `--style prose|compact`), and regenerate `SHOWCASE-READABLE-PROOFS.zh.md`, `FORMAL-CHINESE-LANGUAGE-SPEC.{md,zh.md}`, `README.md`, and `_process/board/rows/CGG7.md` directly from verified CLI outputs and receipts.
