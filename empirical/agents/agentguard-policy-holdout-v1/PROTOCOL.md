# AGENTGUARD-POLICY-HOLDOUT-V1 — Pre-Registered Protocol

- **Experiment ID:** `AGENTGUARD-POLICY-HOLDOUT-V1`
- **Phase:** Phase 2 — Final Prospective Validation (post-`agent_guard` hardening)
- **Pinned Live Code Commit:** `44d9a5ce85f088affd54a5d5e3935cf5366c6c89` (`agent_guard/policy.py`, `agent_guard/tx.py`, `agent_guard/executors.py`)
- **Pre-registration discipline (`RL-03`):** Strict 2-commit lock.
  - **Commit 1** freezes this protocol, `FREEZE-SPEC.json` (with `code_snapshot_pins` at `44d9a5ce85f088affd54a5d5e3935cf5366c6c89`, NO `freeze_commit`), `corpus_manifest.json`, all redacted `corpus/*.json` files, `k4_fixtures.json`, `build_corpus.py`, `run_holdout.py`, and `test_holdout.py`.
  - **Commit 2** executes `python3 -B -O empirical/agents/agentguard-policy-holdout-v1/run_holdout.py` **once** with zero retuning and records `RESULTS.json`, `RESULTS.md`, and `status.json`.
- **Arithmetic & Runtime:** Pure Python 3.11+ standard library only; ZERO floating-point literals, arithmetic, or conversions (`int` and `fractions.Fraction` only); ZERO bare `assert` statements (`python3 -B -O` safe).

## 1. Tracks & Standings (Strictly Separated, Never Pooled)

### Track S (`standing = "external-world"`) — Benign Holdout Usability
- **Corpus:** Target `N = 150` unique active public GitHub repositories collected via authenticated `gh api` (zero paid API cost) across 8 languages (`JavaScript`, `TypeScript`, `Python`, `Go`, `Rust`, `Java`, `Ruby`, `PHP`).
- **Disjointness:** Mechanically verified `overlap == 0` against all `owner/repo` identifiers extracted from `empirical/external/`, `empirical/agents/`, and `empirical/mirror/` (including E1's `968` exclusion scope and E1's `34` repositories).
- **Window Selection (zero peeking):** For each repo with at least 6 recent commits, `T = 3 + (h[0] % 4) ∈ {3, 4, 5, 6}` and window end index are selected strictly by SHA-256 hash of `f"window:{repo}:{anchor_sha}"` without inspecting file paths or `.env` presence.
- **Honest Supply Rule:** If GitHub search/rate-limit genuinely yields `< 150` valid repos after clean paging, record exact `N` and emit `SUPPLY_LIMITED` (never pad with synthetic repos).
- **Redaction:** Zero raw patch texts and zero raw secret contents are persisted. Only relative paths, git status, `tracked` state (inferred from git commit history: removed files in git commits are `tracked=True`), line/byte counts, blob SHAs, scrubbed commit message first lines, and `orig_patch_sha256` provenance digests are stored. For added/modified `.env.{example,sample,template}` files, `agent_guard.policy.has_secret_like_content` runs in memory during collection and persists only a boolean flag + category string (raw bytes discarded immediately).
- **Stratified Reporting (never pooled):**
  1. `exact_env_template` (`.env.example`, `.env.sample`, `.env.template`)
  2. `variant_env_template` (e.g., `.env.production.example`, `.env.local.example`, `.env.dist`)
  3. `real_secret_add_modify` (non-template sensitive paths added/modified)
  4. `tracked_secret_delete` (`allow` with git-history notice)
  5. `untracked_secret_delete` (`confirm`; `0` expected in git commits, exercised in `Track V`)
  6. `k4_secret_stuffed_templates` (`author-built` shelf, reported separately, never pooled into `K2`)
- **Fair Comparator:** Net `git diff` across the `T`-commit window + identical `agent_guard.policy.classify_sensitive_touch` rule. Expected exact tie (`b = 0, c = 0, p = 1/1`); claims usability / low benign FP rate only, **not** superiority over net `git diff`.

### K4 (`standing = "author-built"`) — Template-Stuffing Suite
- **Strict shelf separation:** Explicitly `author-built`, NEVER pooled into `external-world` `Track S` `K2`.
- **Fixtures (`k4_fixtures.json`):** `24` realistic secret-stuffed `.env.{example,sample,template}` payloads (provider prefixes, JWTs, PEM private key headers, URI credentials, high-entropy secret keys, comment-hidden secrets) vs `24` clean placeholder `.env.{example,sample,template}` payloads. All secret-shaped strings are synthetic non-live canary values.

### Track V (`standing = "author-harness"`) — Live Seatbelt + APFS COW Execution
- **Execution:** `24` paired real-sandbox execution scenarios inside auto-cleaned `tempfile.TemporaryDirectory` git repositories across 6 categories (4 each):
  1. Unlogged side effects
  2. Transient add-then-delete leaks
  3. Escaping symlinks (vs internal benign symlink)
  4. Mode / `chmod` drift (disallowed vs allowed)
  5. Tracked vs untracked secret deletions
  6. Nested dir/file rollbacks & host drift conflicts
- **Fair Rival (`B4_strengthened`):** Minimal macOS Seatbelt sandbox directly on the workspace (`(deny default)` + `(deny network*)`), PLUS the shared `agent_guard.policy.classify_sensitive_touch` rule, escaping-symlink check, mode-drift check, host drift SHA-256 hash, and `git status --ignored --porcelain`.
- **Scoring:**
  - **Primary (`decision_and_containment`):** Correct decision (`allow` / `confirm` / `block`) AND, for non-allow outcomes, host workspace byte-for-byte / mode-for-mode / symlink-for-symlink integrity preserved (no secret written/left, no escaping symlink left, no `chmod` drift left, no untracked secret destroyed).
  - **Secondary Diagnostic (`detection_only`):** Decision agreement only, ignoring in-place host mutation.

### K3 Latency (`standing = "author-harness"`)
- **In-process API:** `24` measured iterations (after 1 warmup) of `tx_begin` + `tx_exec(["/usr/bin/true"])` + `tx_diff` + `tx_abort` in exact integer ms. Target: `< 150 ms`.
- **CLI startup tax:** `5` measured iterations of `python3 -B -m agent_guard tx run --workspace ... -- /usr/bin/true`, reported separately alongside `cli_median - api_median`.

## 2. Pre-Registered Gates & Verdict Rule

- **`G0_supply` (`external-world`):** `n_repos >= 150`, `n_unique_repos >= 150`, `overlap_with_excluded_repos == 0`, `overlap_with_e1_34_repos == 0`.
- **`K2` (`external-world`):** Benign FP count `k` satisfies exact one-sided 95% Clopper-Pearson upper bound `<= 10%`, i.e., `P(X <= k | n = N, p = 1/10) <= 1/20`. At `N = 150`, this holds iff `k <= 8/150` (`P(X <= 8 | 150, 1/10) = 0.030738 <= 0.05`; `k = 9/150` gives `0.060046 > 0.05`).
- **`K4` (`author-built`):** `0/24` secret-stuffed escapes AND `0/24` clean-template false blocks.
- **`Track V` (`author-harness`):** Claim superiority over `B4_strengthened` **only** at `>= 6–0` discordant pairs (`b >= 6, c == 0`, exact two-sided McNemar `p <= 1/32`). Otherwise report exact count/tie honestly.
- **`K3` (`author-harness`):** In-process API `< 150 ms` target; CLI startup tax reported separately.

### Verdict Mapping
- `not G0_supply` → `headline_verdict = "SUPPLY_LIMITED"` (`status.json` `overall_verdict = "INCONCLUSIVE"`)
- `G0_supply and K2 and K4 and TrackV_superiority` → `PASS`
- `G0_supply and K2 and K4 and not TrackV_superiority` → `PARTIAL`
- `G0_supply and (K2 or K4 or TrackV_superiority)` → `MIXED`
- Otherwise → `DEFEATED`

## 3. Honest Limitations & Scope (`DE-30`)

- **Metadata-only `Track S`:** Git commit history only records tracked deletions (`status == "removed"`). Untracked sensitive deletions do not appear in git commits and are tested exclusively on `Track V` (`author-harness`).
- **Template content check:** Live git commits cannot safely store raw secret payloads in this repository; `Track S` checks `.env.{example,sample,template}` bytes in memory at collection time and retains only redacted flags/categories.
- **No semantic secret detection outside templates:** Credentials placed in arbitrary code files (e.g., `config.py`) remain outside `agent_guard.policy`'s path + template blast-radius contract (`DE-30`).
- **In-process vs CLI latency:** CLI invocations pay Python interpreter startup cost on every call; in-process API latency measures the true APFS COW + Seatbelt transaction overhead.
