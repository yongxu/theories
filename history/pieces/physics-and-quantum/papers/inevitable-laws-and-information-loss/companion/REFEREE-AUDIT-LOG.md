# Independent Cross-Model Blind Referee Audit Log (`CFP3` · `InevitableLaws` · Reserved Slot: Paper 12)

This log records the verification receipts, independent dual-family blind adversarial reviews, and item-by-item remediations for the `InevitableLaws` Lean 4 formalization (`experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/`) and companion manuscript [`paper-en.md`](../paper-en.md).

## 1. Reviewer Independence & Model Families

- **Reviewer A (Lean 4 Formalization, Verification Harness & Citation Gate):** OpenAI Codex `gpt-6.2-astra` (`cx -m astra -e high --fresh`, read-only, session `01a23d46-be3b-7ee1-ba55-ed237bf4c11d`, 48 read-only commands, 296s).
- **Reviewer B (Western Mathematical-Physics Manuscript, Epistemic Firewalls & Bilingual Overviews):** Google Gemini independent read-only cold-start `research` subagent (`4b7e48e3-b237-46e8-91d7-32dbff133024`, zero parent session history). *(Note: local Anthropic Claude CLI OAuth token on host had expired at review time (`Failed to authenticate: this login reached its time limit`); rather than bypassing authentication, cross-family independence was preserved via OpenAI `gpt-6.2-astra` + Google Gemini independent read-only cold review.)*

---

## 2. Round 1 Blind Review Findings & Exact Remediations

### 2.1. Reviewer A — OpenAI Codex `gpt-6.2-astra/high` (Round 1 Verdict: `MAJOR_REVISE`)

| ID | Severity | Area | Finding Summary | Remediation Applied & Verified |
|---|---|---|---|---|
| **A1** | `MAJOR` | `check_inevitable_laws.py` frozen-path root | `LEAN_ROOT.parents[3]` resolved to `…/experiments` instead of the Git top-level, so `papers/CATALOG.json` and `papers/README.md` queried nonexistent paths; `quantum-operator-layer/QuantumOperatorLayer.lean` was also outside the directory-only frozen entry. | Resolved `REPO_ROOT` via `git rev-parse --show-toplevel`, added `verify_tracked_paths` requiring every frozen path to match tracked files (`git ls-files`), broadened `FROZEN_LEAN` to whole upstream directories (including `quantum-operator-layer`), and added mandatory tamper `frozen_paper_catalog_guard`. Confirmed `papers/CATALOG.json` and `papers/README.md` now appear in `frozen.diff_main_tip` while `diff_merge_base == []` and `status == []`. |
| **A2** | `MAJOR` | `check_inevitable_laws.py` upstream `.olean` freshness & `-R` bug | `has_olean` reused cached `.olean`s without verifying traces against current source; cold-cache fallback passed an absolute upstream path with `-o` without `-R`. | Replaced with `verify_or_rebuild_upstream`: runs `lake +$TOOLCHAIN build --no-build` on all 11 direct upstream workspace targets (recording `traces_verified_by_lake: true`); on cache miss or stale trace, strips workspace `.lake/build/lib/lean` from `LEAN_PATH`, copies upstream `.lean` sources under relative module paths inside `build`, and compiles from `cwd=build`. Added mandatory tamper `upstream_cache_stale_and_cold` testing both cold snapshot build (with poisoned cache stripped) and `--no-build` rejection. |
| **A3** | `MAJOR` | `verify_citations.py` receipt completeness | Paper gate did not compare live digests of `checker_files` (`check_inevitable_laws.py`, `test_inevitable_laws_tampers.py`, `HeadlineContracts.lean`), individual tamper results, or declaration/contract totals. | Upgraded `verify_citations.py` to hash all 3 live `checker_files` against `receipt["checker_files"]`, verify all 23/23 mandatory tamper keys equal `"passed"`, check `frozen` paths/lists, and verify exact declaration and contract counts (`137` theorems, `74` theorem + `4` bundle-projection contracts). |
| **A4** | `MAJOR` | `paper-en.md` §7.2 `L4.5`, `L4.6`, concluding sentence | `L4.6` claimed Bianchi "fixes $G$", whereas Lean takes $f=-R/2+\Lambda$ as a premise and rewrites using the defined `horizonNewtonConstant`; concluding sentence omitted "on symmetric tensors". | Rewrote `L4.5` to *"pointwise null balance iff Ricci–stress balance modulo $\eta$"*, `L4.6` to *"assumed trace relation $f=-R/2+\Lambda$ yields Einstein form with calibrated coupling $G=1/(4\hbar\eta_S)$"*, clarified non-uniqueness when $T=0$ in §5, and restored *"on symmetric tensors"* in §7.2. |
| **A5** | `MINOR` | `HeadlineContracts.lean` bundle weakening & premise check wording | Bundle structures (`SemiclassicalHorizonLaws`, `DimensionlessUncertaintyLaw`, `DimensionlessCoreLaws`, `InevitableLawsDomainLaws`) could lose fields while preserving headline signatures; kernel unused-premise check is syntactic. | Added 4 explicit bundle field-projection contracts to `HeadlineContracts.lean`, enforced them in `verify_contracts`, added mandatory tamper `bundle_field_drop`, and explicitly labeled the premise audit as a syntactic kernel proof-term check in §7.2. |
| **A6** | `MINOR` | `paper-en.md` §§6–7.1 free-label vs. substantive `ParamIndep` | The former free-label fluctuation firewall (retired in the later audit pass) and the dimension arm of `L6.7` are free-label firewalls, whereas `ValidReducedStateLaw` genuinely mentions $\rho$; line 235 inaccurately described a "one-point readout space". | Rewrote §6 and §7.1 to distinguish *substantive invariance under recalibration/admissibility* (`G, c, Λ` in `SemiclassicalHorizonLaws`, `ρ` in `ValidReducedStateLaw`) from *omitted-parameter / free-label firewalls* (`hbar`, `micro`, `rh`, `dim`), and matched line 235 to the universally quantified fiber-factorization biconditional actually formalized in `L6.7`. |
| **A7** | `MINOR` | `paper-en.md` Abstract line 5 | Abstract equated Gibbs variational gap with "information discarded by a thermal description". | Replaced with *"the scaled relative entropy gives the free-energy excess above Gibbs equilibrium"*. |
| **A8** | `MINOR` | `paper-en.md` §2 & §5 formal boundaries | Clarify Helstrom attainment vs. effect upper bound (`detector_guessing_probability_le`) and combinatorial $6L^2$ lattice definition vs. tensor-register entropy (`boundary_bell_register_entropy`). | Added explicit formal-boundary clauses in §2 (with Helstrom [21] citation) and §5 Proposition 5.1. |
| **A9** | `MINOR` | `verify_citations.py` & `citations.json` source headers & claim column | Stored strings are normalized source headers (section binders are in `HeadlineContracts.lean`), and §7.2's final Mathematical claim column was unchecked by the gate. | Renamed JSON field to `source_header`, added `"contracts_file"` linking `HeadlineContracts.lean`, stored `"claim"` per anchor, and updated `verify_citations.py` to enforce exact match on the final claim column of §7.2. |
| **A10** | `MINOR` | `paper-en.md` §1 line 11 decidability phrasing | "Can be decided from the readout" could imply computability/decidability. | Replaced with *"is determined by the readout"*. |

### 2.2. Reviewer B — Independent Read-Only Mathematical-Physics Cold Referee (Round 1 Verdict: `MINOR_REVISE`)

| ID | Severity | Area | Finding Summary | Remediation Applied & Verified |
|---|---|---|---|---|
| **B1** | `MAJOR` | `paper-en.md` §7.1 line 235 (`L6.7`) | Independently flagged the exact same prose-vs-Lean mismatch for `empirical_dimension_and_preparation_firewall` as **A6**. | Resolved jointly with **A6**. |
| **B2** | `MAJOR` | `paper-en.md` §5 Theorem 5.4 & past-horizon orientation ($\lambda < 0$) | Theorem 5.4's bold statement ended at part (i) while `*Derivation.*` and `L4.6` covered Bianchi closure; past-horizon orientation $\lambda < 0$ needed explicit specification for signs of $\chi=-\kappa\lambda k$ and $\theta=-\lambda R_{kk}$. | Split Theorem 5.4's bold statement cleanly into parts (i) and (ii) and explicitly specified the past local Rindler horizon ($\lambda < 0$, future-directed null tangent $k$, positive factor $\kappa(-\lambda)\,d\lambda\,dA$). |
| **B3** | `MINOR` | `INEVITABLE-LAWS-AND-LOSS{.zh}.md` GFM `\|` & Wien tail | `\|` inside GFM table cells gets stripped to `|`; overview cell omitted the asymptotic $\sim\hbar\omega e^{-\beta\hbar\omega}$ alongside the proved envelope $\le(2/\beta)e^{-\beta\hbar\omega/2}$. | Replaced `\|` with `\Vert` and stated both proved envelope and Wien asymptotic in both EN and ZH overview tables. |
| **B4** | `MINOR` | `paper-en.md` `L3.7` & EN/ZH Mermaid `D3` symbol collision | `Λ` used for both UV frequency cutoff and cosmological constant. | Unified UV frequency cutoff notation to $\Omega_{\max}$ (`Ω_max³/(3β)`) across `paper-en.md` §7.2 `L3.7` and both EN/ZH Mermaid diagrams. |
| **B5** | `MINOR` | `INEVITABLE-LAWS-AND-LOSS{.zh}.md` Mermaid clutter & EN/ZH parity | 15 crisscrossing dotted edges, cramped `||`, missing `Mixed-state` in EN `D2` and `de Sitter holography` / `德西特全息` in `Open`. | Grouped `D1`–`D5` inside `subgraph Domains` with 3 clean dotted edges; spaced `|supp f| · |supp f̂|`; aligned EN/ZH wording completely. |
| **B6** | `MINOR` | `paper-en.md` §7.1 line 233 anchor precision | Cited only `L6.6` when claiming individual non-entailment of $\hbar, c, G, \Lambda$. | Cited `L2.8`, `L3.9`, `L4.8`, and `L6.6` with exact distinction between joint-tuple vs. single-coordinate rivals. |
| **B7** | `MINOR` | `paper-en.md` §5 line 155 internal jargon | Undefined *"Stage 2 partial trace"* leaked internal repository terminology. | Replaced with self-contained *"bipartite partial trace (`partialTraceB_density`) over the exterior register"*. |
| **B8** | `MINOR` | `paper-en.md` §6 & EN/ZH overviews (`L5.3`) | Described logical conjunction `prime_catalog_lawvere_incomplete` as a "join". | Replaced with *"companion pairing"* / *"Lawvere pairing"* / *"Lawvere 对角并列"*. |
| **B9** | `NIT` | `paper-en.md` §2 & References | Clarify Greenberger–Yasin (predictability $P$) vs. Jaeger–Shimony–Vaidman / Englert (distinguishability $D$); add references for Helstrom, JSV, Unruh, and Lawvere. | Clarified attribution in §2 and added References [21]–[24]. |
| **B10** | `NIT` | `paper-en.md` §1 & Figure 1 | Rename Figure 1 node `E` to `"Empirical Inputs (Firewall 1)"` and unbold mid-paragraph `P vs NP` deferral. | Applied both edits cleanly. |
| **B11** | `NIT` | `InevitableLaws.lean` & `HorizonThermodynamicsAndGravity.lean` comments | Align root section doc-comments (`L6.1`–`L6.9`) and note $\kappa$-factoring in `deltaQ`/`deltaS`. | Updated doc-comments in both Lean files cleanly before final rebuild. |

---

## 3. Round 2 Re-Verification & Residual Upstream-Cache Remediation

- **Reviewer A Round 2 (`cx -r 01a23d46-be3b-7ee1-ba55-ed237bf4c11d`, read-only, 119s, 16 cmds):** Confirmed **9 of 10** Round 1 findings (`A1`, `A3`–`A10`) **Resolved** with zero mathematical blockers; retained one residual `MAJOR` on **A2**: Lake's default `lake build --no-build` uses non-cryptographic `UInt64` trace hashes and trusts `.hash` sidecars (`trustHash := true`), and the tamper control had not yet tested replacing an existing `.olean` byte on the accepted-cache path.
- **Residual Remediation Applied:**
  1. Upgraded `lake_no_build_check` to pass `--rehash` (disabling `.hash` sidecar trust across all inputs and transitive dependencies).
  2. Added `compute_lake_file_hashes` + `verify_leaf_oleans_against_traces` using `Lake.computeFileHash` directly on disk bytes of every direct upstream `.olean`, rejecting any mismatch against its `.trace` output hash or `.olean.hash` sidecar.
  3. Removed the word "cryptographic" from all Lake trace descriptions (`check_inevitable_laws.py`, `paper-en.md`, `README.md`, `INEVITABLE-LAWS-AND-LOSS{.zh}.md`).
  4. Extended mandatory tamper `upstream_cache_stale_and_cold` with an accepted-cache 1-byte `.olean` mutation control while leaving `.trace` and `.olean.hash` sidecars untouched (verified rejection: `leaf .olean hash mismatch for ProjectionAudit.Core`).
  5. Re-ran `python3 -B -O check_inevitable_laws.py --jobs 1` end-to-end: `--rehash` detected a stale transitive sidecar in the local `.lake` cache and **automatically executed the zero-trust `temp_snapshot_rebuilt` path**, compiling **every workspace upstream dependency from live `.lean` source** inside the temporary snapshot (with `.lake/build/lib/lean/` stripped from `LEAN_PATH`) alongside all 6 `InevitableLaws` modules, all `74 + 4` `HeadlineContracts`, and all `23/23` mandatory tampers.

---

## 4. Post-Remediation Authoritative Verification Receipts

- **Clean-snapshot Lean 4 verification (`python3 -B -O check_inevitable_laws.py --jobs 1`):**
  - `status`: `"passed"`, `python_optimize`: `true`, `toolchain`: `"leanprover/lean4:v4.30.0-rc2"`
  - `upstream_cache`: `mode = "temp_snapshot_rebuilt"`, `rehash_enabled = true` (zero workspace `.olean`s reused from `.lake/build/lib/lean/`; full transitive workspace closure rebuilt from live `.lean` source inside temporary snapshot)
  - `counts`: `137` authored theorems, `62` definitions, `6` types (`0` forbidden tokens, `0` syntactic unused `Prop` premises, `0` `UniversalKernel` imports, axioms `⊆ {Classical.choice, Quot.sound, propext}`)
  - `headline_contracts_verified`: `true` (`74` theorem contracts + `4` bundle field-projection contracts = `78` locked contracts)
  - `tampers_checked`: `true` (**`23/23 passed`**, including accepted-cache 1-byte `.olean` mutation rejection, cold snapshot rebuild with poisoned cache stripped, bundle field drop, and repo-root frozen paper catalog guard)
  - `frozen_paths_checked_untouched`: `true` (`repo_root` = git top-level; `diff_merge_base = []`, `status = []`)
  - Receipt SHA-256: `fe05dfdd8577c7afe8d701e68bedea6555744359c6c555e9a41f49fc77121a86`
- **Citation & Paper Gate (`python3 -B -O verify_citations.py --strict-lines` & `--gate`):**
  - `status`: `"passed"`, `citations_verified`: `51`, `headline_contracts_verified`: `74`, `projection_contracts_verified`: `4`, `checker_files_verified`: `3`, `mandatory_tampers_verified`: `23`, `mathlib_std_anchors`: `51` (`50` `Std 3`, `1` `Std 1` `propext`-only).

---

## 5. Round 3 Final Independent Sign-Off

- **Reviewer A Round 3 (`cx -r 01a23d46-be3b-7ee1-ba55-ed237bf4c11d`, OpenAI `gpt-6.2-astra/high`, read-only, 52s, 8 cmds):** **Verdict: `ACCEPT`.**
  - Independently traced all `11` direct upstream imports through live workspace sources and matched the receipt's full rebuilt closure (**`233` workspace modules rebuilt from source** + `63` external Mathlib/Std imports, with workspace `.lake/build/lib/lean` stripped from `LEAN_PATH`).
  - Verified revised cache-reuse leaf `.olean` disk-byte check (`verify_leaf_oleans_against_traces`) and accepted-cache 1-byte `.olean` mutation rejection control (`test_inevitable_laws_tampers.py:274`).
  - Independently matched receipt SHA-256 `fe05dfdd8577c7afe8d701e68bedea6555744359c6c555e9a41f49fc77121a86`, confirmed clean frozen paths, and ran both `verify_citations.py --strict-lines` and `--gate` under `python3 -B -O` passing all **`51` anchors**, **`74` theorem contracts + `4` bundle field-projection contracts**, **`3/3` live harness hashes**, and **`23/23` mandatory tamper controls**.
- **Reviewer B (Independent Read-Only Mathematical-Physics Cold Referee, `4b7e48e3-b237-46e8-91d7-32dbff133024`):** All `2` `MAJOR`, `6` `MINOR`, and `3` `NIT` findings (`B1`–`B11`) verified resolved in [`paper-en.md`](../paper-en.md), [`INEVITABLE-LAWS-AND-LOSS.md`](../../../theories/becoming/topics/INEVITABLE-LAWS-AND-LOSS.md), [`INEVITABLE-LAWS-AND-LOSS.zh.md`](../../../theories/becoming/topics/INEVITABLE-LAWS-AND-LOSS.zh.md), [`InevitableLaws.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws.lean), and [`HorizonThermodynamicsAndGravity.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean).

## Post-R4 Audit Reconciliation Addendum

During the R4 surgical cleanup of [`paper-en.md`](../paper-en.md) and [`citations.json`](../citations.json), the retired free-label fluctuation placeholder (`L5.6` in the earlier `137`-theorem / `51`-anchor / `74`-theorem + `4`-bundle-contract = `78`-contract audit snapshot above) was removed and the standalone verification receipt was regenerated on the cleaned Lean tree. Current synchronized ledger counts in [`paper-en.md`](../paper-en.md) and [`citations.json`](../citations.json) are `136` authored theorems (`268` environment declarations total), `73` theorem contracts + `4` bundle-projection contracts (`77` locked contracts total), and `50` unique theorem anchors (`L1.1`–`L6.9`). The pre-R4 numbers (`137`, `62`, `51`, `74`, `fe05dfdd...`) in lines 64–79 above are retained verbatim as historical Round 3 audit provenance.
