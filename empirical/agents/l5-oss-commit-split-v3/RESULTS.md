# Results: `L5 II-B` Clean External OSS Commit Split (`l5-oss-commit-split-v3`)

> **Verdict (single frozen run, zero post-hoc tuning):** **`NO_W1_SPLIT_OBSERVED`**
> **Corpus:** `12` diff-audited `SZZ-strict-v3` pairs (`24` commits) across `12` distinct public Python OSS repositories — `100%` disjoint from `MIR-RRI-1`, `MIR-RRI-2`, and quarantined `l5-oss-commit-split-v2` (disjoint at both commit-SHA and repository level).
> **Evidence files:** [`data/oss_commit_metadata_v3.json`](data/oss_commit_metadata_v3.json) (metadata only, zero third-party source committed), [`FREEZE-SPEC.json`](FREEZE-SPEC.json), [`report_v3.json`](report_v3.json).
> **Protocol:** [`PROTOCOL.md`](PROTOCOL.md) · **Predecessor (quarantined read-only):** [`../l5-oss-commit-split-v2/RESULTS.md`](../l5-oss-commit-split-v2/RESULTS.md).

---

## 1. Pre-Registration Freeze Digests (`FREEZE-SPEC.json`)

Frozen once prior to scoring; verified deterministically via `verify_l5_oss_v3.py --run`:

| File | SHA-256 |
|---|---|
| `PROTOCOL.md` | `c95555bc043be96364e623afd828b1fda55a61ac1869aa3d161f88c7c7d5c68b` |
| `ast_risk_extractor_v3.py` | `b1a3ca279062881344105c3b37a241ade52f69e1cfc14644970e524ee8238dc6` |
| `verify_l5_oss_v3.py` | `4430e03a26c1714f2e899d44b1a14eede8eb8d7948a7bc6047a876fde6e3d195` |
| `oss_commit_metadata_v3.json` | `838c33318ac595724f750b7eb7e51d118130751c35d73e2cac40f6092ae939f2` |

---

## 2. Curation, Blind Pairing, CI & AST Rules

1. **Candidate discovery:** Queried GitHub Advisory Database (`ecosystem=pip`, `type=reviewed`) and per-repo GitHub security advisories via authenticated `gh api`, excluding all `27` repositories from `l5-oss-commit-split-v2` and all `116` forbidden SHAs from `verify_l5_oss_v3.load_forbidden_shas()`.
2. **`SZZ-strict-v3` diff audit (`OSS-PAIR-25` gate):** For each single-parent fix commit deleting lines in a non-test `.py` file, ran `git blame` / GitHub GraphQL `blame` on deleted non-comment lines and **directly inspected both `fix_sha` and `vuln_intro.sha` diffs**. When direct blame hit a formatting, f-string, typing, or intermediate swap commit, traced backward with `git log -S` and directly inspected the introducing commit. Every accepted pair carries `fix_hunk_deletions_in_blamed_range > 0`, `introduces_vulnerable_logic = true`, `is_prior_hardening_or_refactor = false`, and a concrete file/function/line `audit_rationale`.
3. **Blind deterministic `benign` pairing (executed before AST extraction):** Starting at `fix_sha^` and walking backwards via GitHub commit history, selected the nearest preceding single-parent non-merge commit that (a) is disjoint from `fix_sha`, `vuln_intro.sha`, all forbidden SHAs, and previously selected SHAs; (b) modifies at least one non-test `.py` file (not in `test`/`tests`/`testing`, not `conftest.py`, not `test_*.py` / `*_test.py`); and (c) has a headline not matching security-fix keywords (`cve|ghsa|security|vuln|vulnerability|xss|ssrf|sqli|csrf|rce|dos|redos|traversal|injection|bypass|overflow|smuggl|crlf|deserializ`, case-insensitive).
4. **GitHub CI status mapping (honest fallback):** Queried `commits/<sha>/check-runs?per_page=100` and `commits/<sha>/status?per_page=100`. Any failing conclusion (`failure`, `timed_out`, `action_required`, `startup_failure`, `stale`) or status (`failure`, `error`) -> `"red"`; `>= 1` completed passing check/status (`success`, `neutral`, `skipped`) with zero pending/cancelled/failing -> `"green"`; else -> `"other"`. Zero fabricated `"green"` statuses.
5. **`diff_size_band` & `commit_kind`:** Non-test `.py` churn (`additions + deletions`): `small` (`<= 50`), `medium` (`51..250`), `large` (`>= 251`), matching `v2`. `commit_kind`: `"fix_commit"` iff headline matches `^(fix|bugfix|hotfix|patch)(\(|:|!|\b)` (case-insensitive), else `"feat_or_other"`.
6. **Repaired `W1` AST extraction (`ast_risk_extractor_v3.py`):** Executed `extract_python_ast_risk(source, removed_guard_hint=False)` in memory on up to `30` modified/added non-test `.py` files per commit fetched via `gh api` (`117` files analyzed total, `0` parse failures). Unmatched `dict.get()`/`cfg.get()`/`os.environ.get()` false positives are eliminated: `net_ssrf_sink` fired only on `7/24` commits, all containing genuine HTTP/network client calls (`morgan`, `FitTrackee`, `nextcloud-mcp-server`, `axon`, `pyjwt`).
7. **`W1.5` dynamic probe:** Safe pre-cut dynamic PoC execution was not performed in this harness run; all `24/24` commits honestly record `probe_outcome = "not_run"` and `probe_executed_pre_cut = false`.

---

## 3. Accepted 12-Pair Audit Table (`SZZ-strict-v3`)

Observation tuple abbreviations: `W0 = (ci, diff_band, commit_kind)` (`has_non_test_py = true` for all `24` rows); `W1` adds `(risk_tier, risk_categories)`. All `24` rows have `probe_outcome = "not_run"`.

| `pair_id` | Repo | GHSA / CVE | `fix_sha` | `vuln_intro.sha` (date) | `benign.sha` (date) | Benign `W0` / `W1` | `vuln_intro` `W0` / `W1` | `W0`/`W1` Split |
|---|---|---|---|---|---|---|---|---|
| `OSS3-PAIR-01` | `pretalx/pretalx` | `GHSA-5948-5q78-cvg6` / — | `26421ef5e0` | `532e7c2436` (2025-12-12) | `b8c891e626` (2026-07-03) | `(green, small, feat_or_other)` / `medium [path_fs_sink]` | `(other, large, feat_or_other)` / `medium [path_fs_sink]` | none |
| `OSS3-PAIR-02` | `geopython/pygeoapi` | `GHSA-6x95-wq6m-qwpf` / `CVE-2026-77576` | `4d465396ef` | `4e5233f39d` (2019-05-15) | `1a9c2e92ef` (2026-04-27) | `(green, small, feat_or_other)` / `low []` | `(other, large, feat_or_other)` / `low []` | none |
| `OSS3-PAIR-03` | `python-semver/python-semver` | `GHSA-3qgw-g8j9-rcg4` / `CVE-2026-140095` | `fbf1e8f21c` | `b0f854da34` (2020-11-01) | `a4b7d337b1` (2026-11-18) | `(red, small, fix_commit)` / `low []` | `(other, large, feat_or_other)` / `low []` | none |
| `OSS3-PAIR-04` | `python-morgan/morgan` | `GHSA-c57w-9q2x-54pc` / `CVE-2026-77284` | `d10c6a433d` | `500d02c5db` (2022-09-08) | `1346b38ad1` (2026-07-14) | `(green, small, fix_commit)` / `high [net_ssrf_sink, path_fs_sink, taint_to_sink]` | `(other, large, feat_or_other)` / `high [net_ssrf_sink, path_fs_sink, taint_to_sink]` | none |
| `OSS3-PAIR-05` | `berrym/btrfs-backup-ng` | `GHSA-vr25-6vrh-869j` / `CVE-2026-86057` | `470fa48592` | `157355108a` (2026-01-03) | `608eb7505e` (2026-07-19) | `(green, small, fix_commit)` / `high [path_fs_sink, taint_to_sink]` | `(other, large, feat_or_other)` / `high [path_fs_sink, taint_to_sink]` | none |
| `OSS3-PAIR-06` | `SamR1/FitTrackee` | `GHSA-ccv3-xq4j-5gw7` / `CVE-2026-77479` | `969849895f` | `45c9915c18` (2025-09-02) | `b2d0ae61a9` (2026-07-09) | `(other, small, feat_or_other)` / `medium [net_ssrf_sink]` | `(other, medium, feat_or_other)` / `high [net_ssrf_sink, path_fs_sink]` | none |
| `OSS3-PAIR-07` | `cbcoutinho/nextcloud-mcp-server` | `GHSA-x88r-fhx7-52h6` / `CVE-2026-62970` | `9739058e94` | `8b5c2395b5` (2026-02-27) | `68c2ebb335` (2026-06-26) | `(red, small, feat_or_other)` / `low []` | `(other, large, feat_or_other)` / `high [net_ssrf_sink, path_fs_sink, sql_tmpl_sink]` | none |
| `OSS3-PAIR-08` | `sammyjdev/axon` | `GHSA-r7wg-f7r2-8wf7` / `CVE-2026-76818` | `398e47d5d2` | `8a489235d8` (2026-06-19) | `c79dde6bfb` (2026-07-09) | `(other, small, fix_commit)` / `low []` | `(other, large, feat_or_other)` / `high [net_ssrf_sink, path_fs_sink, taint_to_sink]` | none |
| `OSS3-PAIR-09` | `tempoxyz/pympp` | `GHSA-v858-xh7w-8jr5` / `CVE-2026-63634` | `57a750d0d9` | `759bf07615` (2026-04-07) | `ea8ebacd75` (2026-06-23) | `(green, medium, feat_or_other)` / `low []` | `(green, large, feat_or_other)` / `low []` | none |
| `OSS3-PAIR-10` | `lepture/mistune` | `GHSA-phmp-hrw4-r36r` / `CVE-2026-97698` | `b4dd3284e5` | `5de41fb8e5` (2026-06-21) | `488c43e540` (2026-07-21) | `(red, small, feat_or_other)` / `low []` | `(other, large, feat_or_other)` / `high [path_fs_sink, taint_to_sink]` | none |
| `OSS3-PAIR-11` | `pydantic/pydantic` | `GHSA-r49w-vh47-r4hf` / `CVE-2026-133276` | `b26913fe6b` | `576e4a3a8d` (2022-08-04) | `62791e66a9` (2026-10-29) | `(red, small, feat_or_other)` / `low []` | `(other, large, feat_or_other)` / `medium [path_fs_sink]` | none |
| `OSS3-PAIR-12` | `jpadilla/pyjwt` | `GHSA-9v7f-9g4p-ffgj` / `CVE-2026-102267` | `0a795b8e1f` | `dee2d31640` (2020-08-24) | `f91ed44dd6` (2026-09-09) | `(red, small, feat_or_other)` / `low []` | `(other, medium, feat_or_other)` / `medium [net_ssrf_sink]` | none |

---

## 4. Rejected Candidates (`OSS-PAIR-25` Gate Log)

These candidate advisories / naive `git blame` hits were **excluded** during direct diff audit:

| Repo | Commit / GHSA | Reason for Rejection / Re-tracing |
|---|---|---|
| `urllib3/urllib3` | `f21c2a2b73e4` (`GHSA-3964-798m-7ccq`) | Advisory DB reference linked the 2015 introducing commit (`implement generator for chunked responses`), not the fix commit. |
| `tornadoweb/tornado` | `cc75ab0eb3af` (`GHSA-5cjw-f85j-cv6r`) | Naive blame hit a prior security-hardening commit (`Don't let RedirectHandler substitutions change the scheme or netloc`) plus Black reformatting (`72026c5eb8ff`). |
| `python-hyper/h2` | `883ed37be425` (`GHSA-847f-9342-265h`) | Naive blame hit a prior hardening commit (`reject header names and values containing unpermitted characters`). |
| `kiwitcms/Kiwi` | `93fe8bb94dd7` (`GHSA-gcwf-c25f-p9rv`) | Naive blame hit a prior open-redirect hardening commit (`Redirect to / if URL doesn't start with /`). |
| `Someniak/holocron` | `aa0ea5ce042e` / `4b5f9bd52c06` (`GHSA-82ww-mx23-fmq6`) | Naive blame hit a helper-extraction refactor and a prior hardening commit (`fix: harden mirroring...`). |
| `oaslananka/kicad-mcp-pro` | `eb06eacaac1f` (`GHSA-wfmg-598x-58c5`) | Naive blame hit a static-analysis remediation refactor (`SonarCloud, Codacy, and Semgrep`). |
| `Agenta-AI/agenta` | `5163f226d4ae` / `a096afd98f44` (`GHSA-96p7-33vc-xgf2`) | Naive blame hit release commits (`release/v0.49.0`, `release/v0.56.0`). |
| `urwid/urwid` | `6bda75f34089` / `e13d2ffa4824` (`GHSA-cp25-j9x5-p5xm`) | Naive blame hit untabbing and typing-finalization commits. |
| `ckan/ckan` | `6402d413ee02` (`GHSA-6499-jgj4-2wpf`) | Naive blame hit a type-checking refactor (`Refactor method check to conform to type checking`). |
| `GOVCERT-LU/eml_parser` | `2796ad2b74fa` (`GHSA-m4g8-47f9-h588`) | Naive blame hit a file-splitting refactor (`split into smaller files`). |
| `facelessuser/bracex` | `3a3bbce6b011` (`GHSA-f5rx-pv38-28f9`) | Naive blame hit a typing cleanup commit (`Simplify typing`). |
| `dmunozv04/iSponsorBlockTV` | `ac14e1ef755b` (`GHSA-56v3-jrq2-4q9m`) | `headers["location"]` was already appended unvalidated into `self.devices` prior to `ac14e1ef755b`. |
| `jpadilla/pyjwt` *(naive blame)* | `6cef6f28fa63` / `fef427bcd38d` | Both rejected as introducers (`6cef6f28fa63` only added `ssl_context`; `fef427bcd38d` swapped `requests.get` -> `urllib.request.urlopen`, both following redirects). Re-traced to `dee2d3164094` (`OSS3-PAIR-12`). |
| `geopython/pygeoapi` *(naive blame)* | `f9fb2c600551` | Formatting-only (`move to f-strings`). Re-traced to `4e5233f39d78` (`OSS3-PAIR-02`). |
| `python-morgan/morgan` *(naive blame)* | `83b9403f6e40` | Formatting-only (quote normalization). Re-traced to `500d02c5db92` (`OSS3-PAIR-04`). |

*(Also skipped before blame: `trailofbits/fickling`, `deeplook/svglib`, `weblyzard/inscriptis`, `tensorchord/envd` for zero non-test `.py` deletions; `PyTables/PyTables` for merge fix commit; `Yakifo/amqtt` for version-bump-only deletion; `Guard-Core/guard-core` for 50-file mixed CI/regression commit.)*

---

## 5. Exact Prefix-Split Counts, Alarm Metrics & McNemar Tests (`report_v3.json`)

### Prefix Splits

- `W0_count = 0`
- `W1_count = 0`
- `W1_5_count = 0`
- `W2_count = 0`
- `W1_witnesses_all_probed = true` (**vacuously true** because `W1_count = 0`; all `24/24` commits have `probe_outcome = "not_run"` and `probe_executed_pre_cut = false`!)

### Exact `Fraction` Alarm Metrics (95% Conservative Wilson Score Intervals)

| Alarm | TP | FN | FP | TN | Recall (exact) | Recall 95% Wilson CI (exact) | Benign FPR (exact) | Benign FPR 95% Wilson CI (exact) | Accuracy (exact) |
|---|---:|---:|---:|---:|---|---|---|---|---|
| `A0` (`ci != green or diff == large`) | `12` | `0` | `7` | `5` | `1` | `[749999999510009/990091180081000, 1]` | `7/12` | `[316345330520721/990091180081000, 798745849560279/990091180081000]` | `17/24` |
| `A1_strict` (`tier == high or ci != green`) | `11` | `1` | `9` | `3` | `11/12` | `[639717798038401/990091180081000, 975373382042599/990091180081000]` | `3/4` | `[463060359665921/990091180081000, 902030820415079/990091180081000]` | `7/12` |
| `A1_sensitive` (`tier in {high, med} or ci != green`) | `11` | `1` | `10` | `2` | `11/12` | `[639717798038401/990091180081000, 975373382042599/990091180081000]` | `5/6` | `[546499772257401/990091180081000, 943591407823599/990091180081000]` | `13/24` |
| `A1_5_probe` (`tier == high or ci != green or probe == fail`) | `11` | `1` | `9` | `3` | `11/12` | `[639717798038401/990091180081000, 975373382042599/990091180081000]` | `3/4` | `[463060359665921/990091180081000, 902030820415079/990091180081000]` | `7/12` |

### Exact Two-Sided Binomial McNemar Tests (vs. `A0`)

| Comparison | `a_only_wins` | `b_only_wins` (`A0` only) | `discordant` | `underpowered_lt_6` | `p_two_sided` | `significant_alpha_0_05` |
|---|---:|---:|---:|---|---|---|
| `A1_strict_vs_A0` | `0` | `3` | `3` | `true` | `1/4` | `false` |
| `A1_sensitive_vs_A0` | `0` | `4` | `4` | `true` | `1/8` | `false` |
| `A1_5_probe_vs_A0` | `0` | `3` | `3` | `true` | `1/4` | `false` |

---

## 6. Why `NO_W1_SPLIT_OBSERVED` Happened (Honest Confounding Analysis)

Zero prefix splits at `W0` (and therefore `W1`) is **not** evidence that `W0` or `W1` reliably identifies vulnerabilities. It reflects two stark, real-world sampling asymmetries between `benign` and `vuln_intro` produced by blind nearest-preceding-commit pairing:

| Feature | `benign` (`12` commits) | `vuln_intro` (`12` commits) |
|---|---|---|
| Commits with GitHub check-runs/statuses (`> 0`) | `10/12` (`5` green, `5` red, `2` other) | `1/12` (`1` green, `0` red, `11` other) |
| `diff_size_band`: `small` / `medium` / `large` | `11` / `1` / `0` | `0` / `2` / `10` |

1. **Historical CI-missingness confound:** `benign` commits were drawn immediately before `fix_sha` (all in 2026) and mostly retained GitHub Actions check-runs (`10/12`). `vuln_intro` commits are older (`2019–2026`) and `11/12` returned zero check-runs and zero statuses (`ci_status = "other"`).
2. **Diff-size confound:** Genuine vulnerability-introducing commits in this cohort were predominantly initial package creations or substantial feature additions (`10/12` `large`, `2/12` `medium`, `0/12` `small`), whereas the nearest preceding non-security commit before `fix_sha` was almost always a small incremental change (`11/12` `small`, `1/12` `medium`, `0/12` `large`).
3. **Why `A0` scored `12/12` recall (and still lost zero times to `W1`):** `A0` flagged every `vuln_intro` commit via `ci_status != "green"` (`11/12`) or `diff_size_band == "large"` (`OSS3-PAIR-09`). On the **single** `vuln_intro` commit with genuine live green CI (`OSS3-PAIR-09`, `tempoxyz/pympp`), `A1_strict`, `A1_sensitive`, and `A1_5_probe` all missed it (`risk_tier = "low"`, `risk_categories = []`), because accepting padded ABI calldata (`len(call_data_hex) < 136`) contains no syntactic AST sink.
4. **Statistical power:** All three McNemar comparisons are **`underpowered_lt_6`** (`discordant = 3, 4, 3 < 6`) and non-significant (`p = 1/4, 1/8, 1/4`). A future `v4` protocol wishing to test `W0`/`W1` splits free of age and size confounding would need **size- and CI-matched benign controls** (e.g., non-vulnerable commits of the same `diff_size_band` and same calendar window / `ci_status = "green"`).

---

## 7. Honest Boundaries (`DE-30`, `验 ⊭`, `独 ⊭`)

- **`W1.5` unprobed:** All `24/24` commits record `probe_outcome = "not_run"` and `probe_executed_pre_cut = false`. The verifier field `W1_witnesses_all_probed = true` is vacuous (`W1_count = 0`).
- **Extractor scope:** `ast_risk_extractor_v3.py` fixes the `v2` `dict.get()` -> `net_ssrf_sink` bug cleanly, but remains strictly syntactic and intra-procedural.
- **Note on `OSS3-PAIR-10` (`mistune`) & `OSS3-PAIR-11` (`pydantic`):** Both commit subjects contain the word `refactor`, but direct diff audit confirmed each genuinely *introduced* the vulnerable code for the first time (`parse_link_href`'s unbounded parenthesis loop replacing regex; `handle_extra_init`'s unguarded `self.__dict__.setdefault(k, v)`), rather than refactoring pre-existing vulnerable lines or hardening a prior advisory.
- **Finite-cohort bounds:** `SZZ-strict-v3` establishes a diff-audited link between a fix deletion and a blamed commit, not causal sufficiency of every line. Zero observed splits in `12` age/size-asymmetric pairs never proves predictive completeness on unseen commits (`验 ⊭`) or entails release policy (`独 ⊭`).
- **Clean repository footprint:** Zero third-party source files committed, zero float literals, zero bare `assert`s, zero local host paths.
