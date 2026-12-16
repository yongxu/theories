# Cross-Model Peer Review & Audit Log — Paper 6 (Row `PP3`)

This log documents the full adversarial cross-model peer review of Paper 6 (*The Universal Grammar of Multi-Level Codes*), all severity-ranked findings, the failed Claude CLI authentication attempt (logged verbatim without fabrication), and every Lean, Python, and manuscript revision executed in response.

---

## 1. Review Panel Summary & Honest Coverage Note

| Reviewer / Model | Execution Environment | Outcome / Verdict | Scope Audited |
|---|---|---|---|
| **Independent Pro Referee (`pro` subagent)** (`80960064-586a-4c55-ab14-d549d3c50c2b`) | Read-only research subagent | **`REVISE`** | Initial Lean modules (`79` theorems), `verify_paper6_claims.py`, `paper6-universal-grammar-of-multilevel-codes.md`, `paper6-glyph-kernel-companion.zh.md`, `DL2` alignment (`daoli-glyph-dag.json`) |
| **Codex Astra High (`gpt-6-astra/high`) — Round 1** (`cx` session `01a23837-4dcf-7993-bcb0-f549d3c50c2b`, `363s`, `26 cmds`, read-only) | Standalone external OpenAI Codex CLI | **`REVISE`** | Independently replayed all `MC3` simulation grids (`5/9 PASS`, `4/9 FAIL` reproduced verbatim), audited Lean proofs line-by-line, demonstrated Layer A & Layer B mutation bypasses on initial verifier |
| **Codex Astra High (`gpt-6-astra/high`) — Rounds 2–4** (`cx` session `01a23862-96eb-7403-992b-9e2c7e140510`, read-only) | Standalone external OpenAI Codex CLI | **`REVISE` → `REVISE` → `MINOR REVISION`** | Audited `MC4` (`114` theorems, `4/8`), SVG/TeX/PDF, bypasses on `verify_paper6_claims.py`, `probedAbsSenderLoss`, all-cell `CSPartition` IC, and `0.2148` `P-B5` control (`ffa193d54d`, `53a937bf21`, `33a5809808`) |
| **Codex Astra High (`gpt-6-astra/high`) — Final (`Round 5`)** (`cx` session `01a23862-96eb-7403-992b-9e2c7e140510`, audited commit `13327959e1`, `27s`, read-only) | Standalone external OpenAI Codex CLI | **`ACCEPT`** | Verified all 4 Round-4 polish resolutions (`P-C4` `51090–51109` seeds, `README` `pypdf`, `probedAbsSenderLoss s s b pEff ≤ probedAbsSenderLoss s a b pEff`, weak-min `Dynamics.lean` docstrings + refreshed receipt), independently passing `verify_paper6_claims.py --require-paper -O` (`0` errors, `164` decls, `114` theorems) |
| **Claude Code CLI (`claude -p`)** | Local macOS Claude CLI | **Auth Blocked (not run)** | Returned `Failed to authenticate: this login reached its time limit`; zero fabricated review claims recorded per Rule 2 |

---

## 2. Severity-Ranked Findings & Exact Resolutions

### Critical Findings

- **C1 (Both Referees — Compositional "Necessity" vs. Stipulated Dictionary-Upkeep Model & Infinite `CompEncoder` Domain):**
  - *Diagnosis:* `MultiLevelCodes.Core.exactProtocol_alphabet_lower_bound` bounds distinct complete codewords (`(m + 1)^k`), which also applies to lists produced by compositional encoders. Meanwhile, `MultiLevelCodes.Core.compGrammarUpkeep` compared a stipulated quantity `(m + 1) + opUpkeep` directly against complete flat alphabets, and `MultiLevelCodes.Core.CompEncoder` assumed `Nat → Sym₀` (uninhabitable by finite carriers).
  - *Resolution:* Reframed all manuscript and twin claims from global compositional "necessity" to **constructive sufficiency under an explicitly separated dictionary-plus-rule upkeep model** distinguishing atomic vocabulary size, rule upkeep, and codeword length `k` (`MultiLevelCodes.Core.CompEncoder.encode_length`); added finite-carrier `MultiLevelCodes.Core.BoundedCompEncoder`, constructive 2-symbol carrier `MultiLevelCodes.Core.boolBoundedEncoder`, and theorem `MultiLevelCodes.Core.bounded_compositional_dictionary_separation` + `MultiLevelCodes.Core.boolBounded_separation_witness` (`0` axioms).

- **C2 (Both Referees — `IteratedCompTrace` Assumed Transmission & Tautological `understanding_vs_memorizer_witness`):**
  - *Diagnosis:* `MultiLevelCodes.Learning.IteratedCompTrace` supplied an already-injective `CompEncoder` per generation with `atom_transmitted` by hypothesis, and `MultiLevelCodes.Learning.understanding_vs_memorizer_witness` proved `enc.encode w = enc.encode w` by `rfl`.
  - *Resolution:* Fixed `MultiLevelCodes.Learning.understanding_vs_memorizer_witness` to contrast `MultiLevelCodes.Learning.altBinaryEnc` (`altBinaryEnc.atom 2 ≠ 2`) against `id` on all `16` words of `allWords 4 1`; built an explicit sample-driven reconstruction learner (`MultiLevelCodes.Learning.learnAtom`, `MultiLevelCodes.Learning.learnCompEncode`, `MultiLevelCodes.Learning.recIterEncode`); proved inductive survival without assumed transmission under atomic sample coverage (`MultiLevelCodes.Learning.sampled_iterated_learning_survives_forever`, `0` axioms); proved explicit two-atom omission collision (`MultiLevelCodes.Learning.learnCompEncode_collapses_on_two_omitted_atoms`, explaining `MC3` `P-B1`/`P-B2` dropout mechanistically); and reframed `MultiLevelCodes.Learning.compositional_language_survives_bottleneck_forever` transparently as conditional preservation under assumed atomic agreement.

- **C3 (Both Referees — `CSPartition` Equations vs. Complete Crawford–Sobel Equilibrium Bridge):**
  - *Diagnosis:* `MultiLevelCodes.Dynamics.CSPartition` axiomatized interval boundary monotonicity and `4*b` differences without formalizing sender/receiver expected-loss integrals or Bayes–Nash best responses.
  - *Resolution:* Clarified exact scope across manuscript and twin (necessary conditions on `CSPartition` boundary equations + cited Crawford–Sobel 1982 equilibrium equivalence), AND proved the missing game-theoretic bridge directly for the 2-interval construction (`MultiLevelCodes.Dynamics.quadIntervalLoss_eq_midpoint_plus_variance`, `MultiLevelCodes.Dynamics.twoInterval_receiver_best_response`, `MultiLevelCodes.Dynamics.twoInterval_sender_incentive_compatible`), plus exact completing-the-square effective-bias identity `MultiLevelCodes.Dynamics.probed_quadratic_loss_effective_bias` (`b_eff = b - pEff / 2`).

- **C4 (Both Referees — Uncoupled Refinement Conjunction & `living_symbol_system_cannot_seal` Necessity Overclaim):**
  - *Diagnosis:* `MultiLevelCodes.Learning.symbol_refinement_repairs_blind_split` originally conjoined an abstract universe `U` with an unrelated `OpenOntology.OntologyStage`, and prose claimed static vocabularies inevitably turn blind.
  - *Resolution:* Rewrote `MultiLevelCodes.Learning.symbol_refinement_repairs_blind_split` (`0` axioms) directly on a single `OpenOntology.RefiningExtension` (`O₁` to `O₂`), deriving coarse-to-wide monotonicity from `ext.obs_refines`, breaking `OpenOntology.SealingConstraint` from separation on the shared carrier `O₂.State`, and pairing with anchored headroom extension via `MultiLevelCodes.Core.living_symbol_system_cannot_seal`; removed universal inevitability claims in prose.

### Moderate & Minor Findings

- **M1 (Pro — `DL2` Glyph Schema Violations in Chinese Companion Twin):** Replaced OOV `扩` with verified `DL2` glyph `宽` (`Becoming.Kernel.Modal.widening_refines_separates`), eliminated semantic collision on `通` (reserving `通` for bidirectional reachability and writing `传参` / math expressions for channel capacity), tagged every glyph explicitly as `DL2` (`Map / Projection / Construction / Orientation`) vs. `Paper-6 本地记号`, rewrote core formal rules in `[前提] ⊢ 结论` form, and removed prose `生` collisions (`双生`, `发生`, `生物`, `生成`).
- **M2 / Codex #5 & #6 (Universal Factorization Premises & Finite Carrier Witness):** Carried supplied `MinimalCanonicalCode`, representative section, and image restriction explicitly into Abstract, §2.2, and Chinese companion; added truly finite 3-state carrier `MultiLevelCodes.Core.TriState` and theorem `MultiLevelCodes.Core.sweetSpot_finite_carrier_witness` (`2 < 3 < 5`, `0` axioms).
- **Codex #7 (Private-Probe Detection vs. Population Recovery & `2b` Mechanism):** Distinguished existential facade detection (`MultiLevelCodes.Core.private_probe_restores_honest_resolution`), deterministic expected-penalty effective bias (`MultiLevelCodes.Dynamics.probed_quadratic_loss_effective_bias`, `MultiLevelCodes.Dynamics.probed_effective_bias_below_quarter_iff`), and unproved population dynamics from an absorbing 1-message state; added an unproved-hypothesis note calling for an explicit probe-strength sweep above `2b`.
- **Codex #8 (Diagnosis of `P-B1`/`P-B2` Noisy Re-Splitting & Omission Math):** Separated noiseless absorbing collapse (`fallback 0` homonyms) from noisy re-splitting (`seed 20950` in `P-B2` splits `[0, 0, 0]` to `[2, 0, 0]` at generation 9), corrected `2.6%` as single-slot omission probability vs. `≈ 21.59%` (`1 - (1 - (2/3)^9)^9`? more precisely union bound `1 - P(all 9 hit) ≈ 21.59%`) any-slot omission probability, and noted the 9-position atomic map distinction vs. Lean's single shared `atom`.
- **M3 / Codex #9 (Firewall 2 Three-Premise Conditioning):** Restored all three premises (`Becoming.Kernel.Modal.ParamIndep`, satisfiability witness, and same-dynamics countervaluation failing `Worth`) everywhere `MultiLevelCodes.Core.symbol_optimality_never_entails_worth` is stated.
- **Codex #10 (§7 Cross-Domain Candidate Correspondences):** Reframed §7 as explicit Rule-2 candidate correspondences with operational observables, premise requirements, and prospective empirical falsifiers across biology, historical scripts, and AI protocols.
- **Codex #11 (Lock-In Redundancy & Over-Coarse Imposition Vacuum):** Fixed vacuous contradiction in `MultiLevelCodes.Core.overcoarse_imposition_loses_and_needs_outside` (separating pre-imposition state `X` from post-imposition run `SharedCodes.impose c X`), added concrete witness `MultiLevelCodes.Core.overcoarse_imposition_witness`, and renamed consensus persistence accurately around `MultiLevelCodes.Core.RedundantForm` separation (`f2 ≠ f0`, `f2 ≠ f1`).
- **Codex #12 & #13 (Layer A & Layer B Verifier Gaps):** Hardened `companion/verify_paper6_claims.py`: strict bool type checks (`source_unchanged_during_check`, `kernel_checked`), non-empty `source_paths`/`source_sha256` coverage, no missing-key `.get(..., [])` fallback in `axiom_dependencies`, parsed `.lean` declaration reconciliation, registered `21` `external_anchors` (`Becoming.*`, `OpenOntology.*`) checked against `.lean` files on disk, recomputation of all `9` `MC3` verdicts directly from raw `results.json` lookup tables, git blob binding (`mc3_freeze`, `mc3_results`), 4-column Audit Table content + axiom checks, empirical numeric literal checks across both papers, syntactic Firewall-2 lints, and transparent documentation of receipt-checking vs. compiler-build scope.
- **Codex #14 (`25 < 45` Arithmetic Error):** Corrected `25 < 45` to `25 < 55` (`5 + 5 * 10 = 55`) in `MultiLevelCodes.Core.decoupled_multidialect_witness` docstring, English manuscript §4, Chinese companion, and Audit Table.
- **Codex #15 (`FREEZE-SPEC.json` Timezone Erratum):** Preserved `FREEZE-SPEC.json` byte-for-byte without silent edits (keeping SHA-256 `53e20ff63adc08583d678c389a9a521e35bf71fc2f1d19add4c139c3176aeaaf` intact) and documented explicitly in Paper 6 §6 & `README.md` that `created_utc` recorded local UTC+7 timestamp `2026-12-03T02:11:00Z` (`= 2026-12-02T19:11:00Z` UTC), confirmed chronologically prior to run commit `86ea5e164d` (`19:16:56Z`) via freeze commit `ad27bf3517` (`19:15:13Z`).
- **Audit Table Real Content Upgrade:** Replaced module placeholders in Paper 6 §8 with a true 4-column `Substantive Claim | File:Line | Qualified ID | Key Premises, Axioms & Falsifier` table covering all verified theorems (`102` in Round 1 -> `114` in `MC4` Round 2 -> **`140` theorems / `200` declarations** after `MC4 + MC5` local `main` reconciliation).

---

## 3. Round-2 Codex Astra High Findings (`01a23862-96eb-7403-992b-9e2c7e140510`, `REVISE`) & Exact Resolutions

- **R2-Critical-1 (`probedSenderLoss` Sign Mismatch vs. `MC4` `P-C4` Loss):**
  - *Diagnosis:* Signed `MultiLevelCodes.Dynamics.probedSenderLoss` (`+ pEff * (a - s)`) made `(s - 0.10)^2` appear as a downward shift `b - pEff/2 = -0.10` for `b = 0.35, pEff = 0.90`, whereas `mc4_core.py` penalized `pEff * abs(a - s)`.
  - *Resolution:* Added `MultiLevelCodes.Dynamics.probedAbsSenderLoss` (`(a - (s + b))^2 + pEff * |a - s|`) and proved `MultiLevelCodes.Dynamics.probed_abs_truthful_global_min` showing that for `0 ≤ b`, `0 ≤ pEff`, and `2 * b ≤ pEff`, `a = s` weakly minimizes the symmetric absolute probe loss across ALL `a : ℝ` (ruling out any negative bias at `b = 0.35, pEff = 0.90`), attributing `P-C4`'s `0.027511` MSE cleanly to local discrete best-response partition locking across `20` seeds (`51090–51109` at `pEff = 0.90`).
- **R2-Critical-2 (Paper 6 `verify_paper6_claims.py` Layer A & Layer B Bypasses):**
  - *Diagnosis:* `verify_paper6_claims.py` previously accepted duplicate/extra `publication_artifacts`, weak PDF/SVG header checks, identical freeze vs. results SHAs, a single non-empty axiom match in Audit Table Col 4, bare verdict regexes, and omitted contextual `P-B4..P-R4` number checks.
  - *Resolution:* Hardened `verify_paper6_claims.py`: exact `EXPECTED_PUB_ARTIFACTS` set + XML SVG root parse + PDF `%%EOF`/`>= 3000` bytes/`/Type /Page`; strict `mc3_freeze != mc3_results` & `mc4_freeze != mc4_results` + `sim_core.py` / `mc4_core.py` verified absent from freeze trees; Audit Table Col 4 requires ALL non-empty `axiom_dependencies`; enforced contextual number & verdict-row parity across both Paper 6 and its Chinese glyph companion.
- **R2-Moderate-1 (Full `N`-Message All-Cell Sender IC & `Δ^3/12` vs `Δ^2/12`):**
  - *Diagnosis:* `MultiLevelCodes.Dynamics.csPartition_sender_incentive_compatible` covered adjacent boundary transitions, and prose needed explicit separation between integrated cell loss `(Δ)^3 / 12` and conditional cell MSE `Δ^2 / 12`.
  - *Resolution:* Added `MultiLevelCodes.Dynamics.csPartition_mono_le`, `MultiLevelCodes.Dynamics.csPartition_sender_step_right`, `MultiLevelCodes.Dynamics.csPartition_sender_step_left`, and `MultiLevelCodes.Dynamics.csPartition_sender_all_cells_best` proving every `s ∈ [a i, a (i+1)]` weakly prefers `cellMidpoint a i` over EVERY cell `j < N`; updated Paper 6 §5, §8, and the Chinese twin to state integrated loss `Δ^3 / 12` vs. conditional MSE `Δ^2 / 12`.
- **R2-Moderate-2 (`mc.encode` Restriction & Honest `MC4` Scope Notes):**
  - *Resolution:* Fixed Paper 6 §2.2 composition display to `mc.encode = π ∘ q'`, added explicit `P-B5` (`noise = 0.05`) same-seed uncovered comparison (initially misstated as `0.2056` and corrected in Round 3 below to **`0.2148`** [`116/540`] vs. covered **`0.4037`** [`218/540`], accuracy gain `50/540 = +0.0926`), reported exact plus-one Monte Carlo `p = 0.0430` alongside `85/2000 = 0.0425` in `P-R1`, and documented scope qualifiers on `P-R2` (`kSpoofingVariant` / special script codes) and `P-R3` (per-slot credit + factored representation).
- **R2-Minor (`README`, `REFEREE-GUIDE`, Fig 2 Legend, PDF Page Break):**
  - *Resolution:* Synchronized `README.md` & `REFEREE-GUIDE.md` to `114` theorems / `164` decls (with `MC4-FREEZE-SPEC.json` and `build_paper6_figures_and_pdf.py` timestamp note), added `MC4 Control Uncovered` to Fig 2 legend, wrapped the PDF real-world table with `KeepTogether`, and regenerated SVG/TeX/PDF (`fig1..fig3.svg`, `.tex`, `.pdf`).

---

## 4. Round-3 Codex Astra High Verification (`53a937bf21`, `REVISE`) & Exact Resolutions

Codex Astra High (`cx -r 01a23862-96eb-7403-992b-9e2c7e140510`, `164s`, read-only) verified both Lean repairs, both frozen `MC3` (`5/9`) & `MC4` (`4/8`) replays, PDF page layout, `114`-theorem audit coverage, and exposed `4` remaining discrepancies — all fixed:

1. **`MC4` `P-B5` Uncovered Control, Gain Rounding, & `P-C4` Seed Count:** Re-running the frozen `noise = 0.05` seeds (`41050–41069`) via `sim_core.simulate_iterated_learning` gave exact uncovered distinct-output fraction **`116/540 = 0.2148`** vs. covered **`218/540 = 0.4037`**, with `P-B5` accuracy gain `50/540 = +0.0926` (`0.1444` [`78/540`] vs. `0.0519` [`28/540`]). Synchronized `P-B4` (zero noise `1.0000`) vs. `P-B5` (`noise = 0.05`) across Paper 6, Chinese twin, PDF, and audit log (`P-C4` corrected to `20` frozen seeds).
2. **`verify_paper6_claims.py` Layer A & Layer B Bypass Closures:** Added strict `pypdf.PdfReader(..., strict=True)` multi-page & heading extraction checks on `.pdf`, duplicate-`qid` & exact `114`-row count rejection in §8, section-scoped `## Abstract` contextual checks, explicit `## 6` (`MC3` + `MC4` verdicts) and `## 7` (`P-R1..P-R4` verdicts) enforcement, and stale `0.2056` rejection. Confirmed in temporary-copy tamper tests that all 4 Round-3 Codex tampers fail cleanly under `-O`.
3. **Exact Weak-Optimality Scope (`probed_abs_truthful_global_min`, `csPartition_receiver_best_response`):** Removed unproved general-parameter `max(b - p_eff/2, 0)` and uniqueness overstatements from Paper 6 Abstract / §5 / §6.2, Chinese twin §2 / §3.2, §8 Audit Table, and `.tex` / `.pdf` builder; stated strictly that `probed_abs_truthful_global_min` proves weak global optimality (`≤`) at `a = s` over all `a : ℝ` when `0 ≤ b, 0 ≤ pEff, 2 * b ≤ pEff`, and `csPartition_receiver_best_response` proves weak midpoint optimality (`≤`).
4. **Factorization Direction Prose:** Corrected Audit Table row 125 (`MultiLevelCodes.Core.minimalCode_universal_factorization`) and `.tex` §1 item 1 to match `mc.encode = π ∘ q'` (`mc.encode` factors uniquely through every competing exact `q'` with section `rep'`).

---

## 5. Round-4 Codex Astra High Verification (`33a5809808`, `MINOR REVISION`) & Final Polish

Codex Astra High (`cx -r 01a23862-96eb-7403-992b-9e2c7e140510`, `97s`, read-only) verified that all substantive items resolved (`P-B5` `116/540 = 0.2148` uncovered vs. `218/540 = 0.4037` covered and `50/540 = +0.0926` gain reproduced; all 4 tamper mutations rejected under `-O`; `mc.encode = π ∘ q'` factorization direction exact), issuing `MINOR REVISION` solely for 4 polish details — all fixed:

1. **Exact `P-C4` Seed Range (`mc4_core.py:225`):** Updated §3 above to print `51090–51109` (`pEff = 0.90`, `20` seeds) matching `run_exp_c_probe_sweep_and_escape`.
2. **`README.md` Dependency Note:** Updated `verify_paper6_claims.py` description to state `stdlib` + `pypdf` (for strict PDF structural parsing) rather than `stdlib-only`.
3. **Exact Lean Parameter Order (`probedAbsSenderLoss`):** Fixed both `paper6-universal-grammar-of-multilevel-codes.md` §5 item 3 and `paper6-glyph-kernel-companion.zh.md` §2 item 8 to display `probedAbsSenderLoss s s b pEff ≤ probedAbsSenderLoss s a b pEff`.
4. **`Dynamics.lean` Docstrings:** Updated docstrings on `MultiLevelCodes.Dynamics.probed_abs_truthful_global_min` (`weakly minimizes`) and `MultiLevelCodes.Dynamics.csPartition_receiver_best_response` (`weakly minimizes`, preserving exact line numbers), re-ran `lake build MultiLevelCodes` + `check_multi_level_codes.py -O` + `verify_paper6_claims.py --require-paper -O`.

---

## 6. Final Codex Astra High Acceptance (`13327959e1`, `ACCEPT`)

At commit `13327959e1`, Codex Astra High (`cx -r 01a23862-96eb-7403-992b-9e2c7e140510`, `27s`, read-only) issued **`ACCEPT`** across all four Round-4 polish items and independently passed `python3 -B -O papers/multilevel-optimal-codes/companion/verify_paper6_claims.py --require-paper` (`0` Layer A errors, `0` Layer B errors, `164` declarations, `114/114` theorems covered). (Rounds 2–4 prior verdicts before acceptance were `REVISE` on `ffa193d54d`, `REVISE` on `53a937bf21`, and `MINOR REVISION` on `33a5809808`, all in session `01a23862-96eb-7403-992b-9e2c7e140510`.)

---

## 7. `MC4` + `MC5` Reconciliation (`main` @ `0725c25d6f` -> `140` Theorems / `200` Declarations)

Per `HC1` coordinator handoff after `MC-TRAIN` (`MC5` / `MC3-R2`) landed on local `main` (`0725c25d6f`), preserved `MC4` (`2c386e3956`) at salvage ref `refs/salvage/mc4-pre-reconcile-20261203`, merged `main` into `antigravity/mc1-multilevel-codes-20261203` retaining every theorem from both branches (`Core` `61/87` + `Learning` `35/50` + `Dynamics` `44/63` = **`140` theorems / `200` declarations**), retained all three frozen empirical suites (`MC3` `5/9`, `MC3-R2` `7/8`, `MC4` `4/8`), refreshed `multi-level-codes-verification.json`, `CITATION-MANIFEST.json`, SVGs/TeX/PDF, and extended `verify_paper6_claims.py` to check `MC3-R2` alongside `MC3` and `MC4`.
