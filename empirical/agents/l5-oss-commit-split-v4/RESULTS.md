# Results: `L5 II-B v4` Gate 0 Supply Audit (`l5-oss-commit-split-v4`)

> **Verdict (Pre-Registered Gate 0 Hard Stop):** **`SUPPLY_LIMITED`** (`5` verified `SZZ-strict-v4` green-CI `W0`-matched pairs `< 16` minimum bar; stopped strictly before AST extraction or scoring).  
> **Substrate Stratum:** `external-world` (read-only GitHub Advisory Database + GitHub REST/GraphQL API audit across `519` unique-repo `2024–2026` reviewed `pip` GHSAs, `100%` disjoint from `v2`, `v3`, `MIR-RRI-1`, and `MIR-RRI-2`).  
> **Artifacts:** [`supply_audit.json`](supply_audit.json) (metadata only, zero third-party source code, zero float literals, zero AST scores), [`gate0_supply_scan.py`](gate0_supply_scan.py).  
> **Predecessor:** [`../l5-oss-commit-split-v3/RESULTS.md`](../l5-oss-commit-split-v3/RESULTS.md) (`NO_W1_SPLIT_OBSERVED`).

---

## 1. Pre-Registered Gate 0 Hard Stop Triggered (`5 < 16`)

Per the pre-registered Gate 0 rule (`< 16` clean `SZZ-strict-v4` diff-audited green-CI pairs → stop immediately as `SUPPLY_LIMITED`, never relax `SZZ-strict` or `ci_status == "green"`), we ran a read-only GitHub Advisory DB supply scan across **four calendar windows covering `2024–2026`** (`519` unique public Python repositories after excluding all `39` repos, `39` GHSAs, and `152` SHAs from `v2`, `v3`, `MIR-RRI-1`, and `MIR-RRI-2`):

| Advisory Window (`published`) | Unique Repos Processed | Fix Merge / Fetch Skip | No Non-Test `.py` Deletions | Blamed `vuln_intro` CI ≠ `green` | Green CI but No `±90d` Matched Benign | Raw Green-CI `W0`-Matched | **`SZZ-strict-v4` Passed** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`2026-H2`** (`2026-07-02..12-03`) | 280 | 18 | 66 | 157 | 8 | 31 | **5** |
| **`2026-H1`** (`2026-01-01..07-01`) | 79 | 8 | 18 | 52 (`48` `other`, `4` `red`) | 0 | 1 | **0** |
| **`2025`** (`2025-01-01..12-31`) | 80 | 7 | 17 | 56 (`56` `other`, `0` `red`) | 0 | 0 | **0** |
| **`2024`** (`2024-01-01..12-31`) | 80 | 14 | 24 | 42 (`42` `other`, `0` `red`) | 0 | 0 | **0** |
| **Total (`2024–2026`)** | **519** | **47** | **125** | **307** | **8** | **32** | **5 (`< 16`)** |

---

## 2. Structural Root Cause: The GitHub CI-Retention × `SZZ-strict` Selection Paradox

Direct diff inspection of all `32` raw green-CI matches exposed a **structural platform wall** explaining both `v3`'s CI-missingness confound and why live green-CI matching cannot yield `≥ 16` strict pairs retroactively:

1. **GitHub expires historical Actions check-runs (`0/98` live CI in `2024–2025`):** Across `160` reviewed `2024–2025` pip GHSAs, **`100%` (`98/98`)** of blamed `vuln_intro` commits returned zero GitHub check-runs/statuses (`ci_status = "other"`). Even in `2026-H1`, `48/53` returned `ci_status = "other"`.
2. **Requiring live `ci_status == "green"` restricts `vuln_intro` to `< 9` months old — where `84.4%` (`27/32`) of naive `git blame` hits fail `SZZ-strict-v4`:** When a vulnerability in an established codebase is patched in `2026`, lines touched within the last 6–9 months are overwhelmingly **prior partial security hardenings** (`13/32`), **refactors/typing/file-splits/formatting** (`5/32`), **unrelated or version-bump hunks** (`5/32`), **pre-existing vulnerabilities touched incidentally** (`3/32`), or **advisory-hunk mismatches** (`1/32`) — NOT the original vulnerability introduction (which typically occurred years earlier, after whose CI records expired).

### Rejection Breakdown (`27 / 32` Rejected at Direct Diff Audit)

| `SZZ-strict-v4` Rejection Category | Count | Example Repositories |
|---|---:|---|
| `prior_hardening` | 13 | `soapbar`, `autobahn-python`, `social-core`, `litellm`, `docling`, `langflow`, `PraisonAI`, `dulwich`, `Decepticon`, `bedrock-agentcore-sdk-python`, `py-libp2p`, `crewAI`, `langroid` |
| `prior_refactor` / `typing_refactor` / `file_split_refactor` / `formatting_refactor` | 5 | `kicad-mcp-pro`, `urwid`, `wlc`, `esphome/device-builder`, `tonapi` |
| `unrelated_hunk` / `version_bump_unrelated_hunk` | 5 | `amqtt`, `fast-agent`, `pyload`, `reachy_mini`, `meta-ads-mcp` |
| `prior_existing_vuln` | 3 | `mercury`, `atomic-agents-stack`, `Q00/ouroboros` |
| `advisory_hunk_mismatch` | 1 | `djust` (`GHSA-r57g-mc79-8hj2` targets `find_handlers_for_template`, blamed `seed_fixtures`) |

---

## 3. Five Surviving `SZZ-strict-v4` Green-CI Pairs (Logged Unscored, Zero AST Executed)

AST extraction (`ast_risk_extractor_v3.py`), `B_diff_regex`, and `W1.5` were **strictly not run** on these `5` pairs to preserve zero peeking and honor the `< 16` hard stop:

| # | Repo | GHSA | `fix_sha` | `vuln_intro` (`date`) | `benign` (`Δdays`) | `W0` Match (`ci, band, kind`) |
|---|---|---|---|---|---|---|
| 1 | `stanfordnlp/stanza` | `GHSA-gh9r-c94j-cmp5` | `b21e1c9b47` | `e01f74dc9b` (`2026-06-26`) | `19d5e0aa35` (`4d`) | `(green, medium, feat_or_other)` |
| 2 | `john-broadway/pacioli` | `GHSA-3hj7-6vmj-h8v4` | `f3c7219f5d` | `7719d06ac6` (`2026-07-26`) | `3a320e0779` (`3d`) | `(green, large, feat_or_other)` |
| 3 | `langchain-ai/langchain-nvidia` | `GHSA-g28h-2cmm-rj9x` | `b483c7cad0` | `e5df5e6551` (`2026-04-22`) | `60466440ac` (`5d`) | `(green, medium, feat_or_other)` |
| 4 | `microsoft/winml-cli` | `GHSA-96p9-rh4f-92cf` | `f4073e0ef4` | `a3348bc6f3` (`2026-04-22`) | `b20e51c7f0` (`36d`) | `(green, large, feat_or_other)` |
| 5 | `huggingface/sentence-transformers` | `GHSA-jhr6-gm9c-rqjv` | `ae1acc3fb2` | `575a5cd783` (`2026-05-04`) | `82ea2dc697` (`29d`) | `(green, medium, feat_or_other)` |

---

## 4. Honest Boundary & Next Options for `L5 II-B`

- **Status of `L5` on `docs/LOOP.md`:** Remains **`partial`** (`TR2` I + `AD1` II-A closed; external OSS II-B open with documented `v3` confound and `v4` `SUPPLY_LIMITED` Gate 0 receipt).
- **What would genuinely unlock `L5 II-B` in a future `v5` (decision for Ren):**
  1. **Non-CI `W0` matched controls (`$0`, immediate):** Drop GitHub's ephemeral `ci_status` field from `W0` and match `vuln_intro` ↔ `benign` strictly on `(diff_size_band, commit_kind, ±90d)` across `2020–2026` (removing the CI-expiration cliff while still eliminating `v3`'s age & diff-size confounds completely!).
  2. **Prospective / archived-CI capture:** Record live CI status as commits land going forward, or use a published CI-archived vulnerability dataset.
