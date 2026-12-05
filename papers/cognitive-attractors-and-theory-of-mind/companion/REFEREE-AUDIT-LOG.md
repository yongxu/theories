# Cross-Model Peer Review Audit Log — Row `EA2` / Paper 10

Local working draft, 3 December 2026. The pre-review receipts are historical. Round 1 and the subsequent local rechecks appear below. Project credit: [COMMONS.md](../../../COMMONS.md).

## Pre-review scope

This handoff binds Paper 10's 31 audit-table anchors to the existing CognitiveAttractors receipt and live Lean sources, joins three EA1 atlas entries to their landed result record, adds three EA2 dynamics, and refreshes two Chinese edition stamps. The existing EA2 workboard claim covers this work. Branch: `antigravity/ea2-cognitive-attractors-20261203`; baseline HEAD: `9239596491ead9c0c443137f82e6d430e12ea24d`. Changes are local and uncommitted.

The citation checks audit the saved Lean receipt against live source bytes; this self-audit did not recompile Lean or rerun the empirical lab. The lab's held-out findings remain evidence from [its recorded results](../../../experiments/cognitive-attractors-lab/RESULTS.md).

## Pre-review automated receipts

All commands ran from the repository root. Every listed check passed unless explicitly marked skipped.

| Check | Observed result |
|---|---|
| `python3 -B -O papers/cognitive-attractors-and-theory-of-mind/verify_citations.py --strict-lines` | `status: passed`, `python_optimize: true`, `citations_verified: 31`; 21 zero-axiom anchors and 10 Std 3 anchors |
| `python3 -B -O papers/cognitive-attractors-and-theory-of-mind/verify_citations.py --gate` | Same 31/31 anchors and receipt hash; JSON stdout compatible with the collection verifier |
| `python3 -B -O -m unittest papers/cognitive-attractors-and-theory-of-mind/test_verify_citations.py -v` | 5/5 passed, no skips |
| Python AST check of both new Python files | 0 bare assertion statements |
| `python3 -B tools/research/atlas.py` | `errors: []`, 262 dynamics, 1,187 correspondences |
| In-memory `atlas.render(records)` from `registry.load_records()` | Record errors `[]`, render errors `[]`, 54 pages computed in memory |
| `python3 -B tools/research/zh_fronts.py --revised theories/becoming/ONE-PAGE.zh.md theories/becoming/daoli/THE-MAP-OF-WISDOM.zh.md` | Both editions recorded through the authorized tool |
| `zh_fronts.problems()` / `zh_fronts.banner_problems()` | `[]` / `[]` |
| Six research unittest modules below, under `python3 -B -O` | 267 tests: 266 passed, 1 skipped, 0 failures/errors |

The five citation tests cover nested comments and line preservation, nested `let` assignments and full signature extraction, duplicate audit IDs, live strict-line validation with JSON count 31, and a nonexistent file agreed by paper and citations but rejected against the receipt. The loader uses a distinct module name so another paper's verifier cannot be imported accidentally in a combined test run.

```sh
python3 -B -O -m unittest tools/research/tests/test_navigation_pages.py tools/research/tests/test_front_consistency.py tools/research/tests/test_tests_page.py tools/research/tests/test_chinese_fronts.py tools/research/tests/test_atlas.py tools/research/tests/test_uses_pages.py
```

| Research suite | Passed | Skipped |
|---|---:|---:|
| Navigation pages | 54 | 0 |
| Front consistency | 4 | 0 |
| Tests page | 12 | 0 |
| Chinese fronts | 28 | 0 |
| Atlas | 130 | 1 |
| Uses pages | 38 | 0 |

The atlas skip is the historical comparison against code before proof-use rendering: HEAD already contains `PROOF_USES`, so that comparison deliberately skips. No current validation failure was waived.

## Source bindings

Receipt: [cognitive-attractors-verification.json](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/cognitive-attractors-verification.json)

SHA-256: `1236a299ea8b4c1ec91ff1c7f22faa9c1205c249c159cc7969a7c85aa909538e`

The receipt reports `status == passed`, `python_optimize == true`, `frozen_paths_checked_untouched == true`, and `tampers_checked == true`; Core authored union axioms are `[]`, and PhaseTransitions authored union axioms are the standard three. At pre-review time both source hashes matched the receipt:

| Module | SHA-256 |
|---|---|
| `CognitiveAttractorsCore` | `e78e6d8e74269febed2a28ad2ed768b31a99d99c7775d39902e33d6668a9a8dd` |
| `CognitiveAttractorsPhaseTransitions` | `3bf0d70f84f3f639c831783759919cd86d3a1d27f39f8b264163abfd36c8dea3` |

The package contains 38 authored theorems; the paper cites 31 distinct theorems. Every citation records kind `theorem`, exact 1-based line, full normalized header through the outer declaration assignment, receipt-bound file, and axiom list. The verifier checks a one-to-one match with section 8 and the existence and identity of each link target, plus both companion files. Nested `let ... :=` expressions remain inside signatures. Source scans reject `sorry`, `admit`, `axiom`, `unsafe`, and `native_decide` outside comments and strings.

| Review input | SHA-256 at handoff |
|---|---|
| `paper-zh.md` | `6cdbb9392596882e43dec2b5c8125800684d58c0eb4dbc463b610096853942f4` |
| `citations.json` | `2c17868078d5fe371d1907af99dff349f1a405c977610bacdafb63f9a27978bc` |
| `verify_citations.py` | `73d256c5dd8e352e5b58f6c785e439b214e4e44d2262253d7b6c74742c2d75e1` |
| `test_verify_citations.py` | `b00751aa476b5c138ee3f068c406d14b9b9c1fdb5577042df9f79f30b904f1a8` |

## Atlas constraints and scope

The three EA1 entries now bind `affective-attractors-and-moral-alignment`, set the required `standing_without_record` field to `null`, and reference the record's sole hypothesis at 1-based index 1. Their exits and transitions carry that record where a law is named. This record hypothesis states the compilation/axiom envelope; model premises remain explicit in mechanisms and transition conditions.

EA2 adds `joy-sufficiency-vs-craving-ratchet` (B: drains beyond what couples in), `benign-emulation-vs-malicious-envy-red-queen` (H: kept regions, renewal, generation), and `recursive-tom-paranoia-and-machiavellian-firewall` (G: closure and stagnation). All three retain `records: []`, `standing_without_record: argued`, verified map/paper anchors and the lab results with `state: run`.

Atlas declaration resolution consults the core receipt and tracked live Lean sources, not `lean-index.json`; EA2 declarations therefore resolve before merge-train index generation. Comparisons between fixed-policy or fixed-parameter orbits are recorded as transitions, not claimed as proved adaptive exits. C1.5's loss-responsive exit leaves favour under a scheduled read; reserve recovery is not its conclusion. The Machiavellian witness separates accuracy and ego viability from mutual care, preserving Firewall 2.

Only the six assigned files were changed. Generated pages, Lean sources, receipts, experiments, catalog and manifests were left for their owning workflows; no generated page was written by the in-memory render.

## Round 1 — REVISE

On 3 December 2026, OpenAI Codex `gpt-6-astra/high` reviewed `8ec856e681` read-only in session `01a23b9a-2b53-7213-ba38-818d99a3e50b`. The referee compiled all 38 theorem declarations, reported 26 Core theorems with zero axioms and 12 PhaseTransitions theorems with the standard three, and reproduced the frozen outcomes. The requested revisions concern verification, attribution, exposition and integration. Local run log: `/Users/ren/.cache/cx/runs/20261203-181128-32059`.

### Critical findings

1. The verifier rejects all nine declaration-generating tokens listed by the referee. Helper classification requires absence of a direct declaration range and either a constructor/recursor kind or an allowed suffix with a same-module parent of the required kind (stripping `_private.<Mod>.0.` via `Lean.privateToUserName` for same-module `defnInfo` matchers like `sufficiencyReserveOrbit.match_1.eq_{1,2}`). Equation lemmas additionally require theorem kind. The old substring exemption is gone. The previously recorded PhaseTransitions auxiliary `positionalUtility._proof_1` goes through the authored axiom policy and, when its same-module parent definition references the range-free theorem, into its own named receipt entry. Test 11 checks the scanner, classifier, AND compiles & audits a **live Lean 4.30 `run_elab` + `addDecl` programmatic-declaration injection** (`CognitiveAttractors.fake._proof_1` with `propext`, bypassing `scan_source`), verifying `compile_and_audit_module` rejects it (`11/11` live tamper tests passed under `-O`).
2. The external validator pins historical manifest bytes, each source digest, the field schema and types, the four disjoint 80-seed blocks, their separation from seeds 1–5, all ten ordered criterion strings, and the results-to-manifest binding. Six optimized tests exercise the live release and independent semantic, file and byte-level tampering. [Validator](../../../experiments/cognitive-attractors-lab/verify_freeze_manifest.py) · [Tests](../../../experiments/cognitive-attractors-lab/test_verify_freeze_manifest.py)

### Moderate findings

1. Frozen H-C4-1 combines probing, damping and shrinkage. On the same 80 H0 seeds, all open episodes survived with 3,200 probes or with zero probes. All closed episodes failed. With hostility from tick 20 and matched pre-alarm dynamics, informative probes detected 80/80 onsets, uninformative and disabled probes each detected 0/80. Survival after informative detection was 10/80. [Generated comparison](../../../experiments/cognitive-attractors-lab/POSTHOC-DIAGNOSTICS.md)
2. C4b stipulates exact partner belief and branches on ground-truth false belief. The correction to frozen audit lines 602–607 identifies the jointly equal sample observations as accuracy 1 and ego survival. Care/exploitation ego reserves at seed 94101, tick 0, were 10.304523/10.904523. Terminal reserves at diagnostic seed 236 were 24.991062/25.0. The paired empirical equality gives no population TV bound. Paper §6 and both affective maps carry the qualification.
3. C3 measures sensitivity to the assigned exponential cost at fixed positive-depth prediction. Proposed F9 scores one-minute blocks, specifies mutually exclusive errors/timeouts and weights, and pairs social trials with nonsocial rule trees of identical depth and branching. Stage 2 includes equally informative yoked evidence and specifies the extra contrast required for a social-specific interpretation. [Paper §§5–6](../paper-zh.md)
4. The three Lean docstrings now state affordability and the joint decrease, selected core memberships and open/sealed conclusions, and the initial sublevel/box, gain and response hypotheses. A line-by-line comparison with comments stripped preserved all 38 declarations, proofs and source lines. Host `check_cognitive_attractors.py` recompiled both modules, ran all `11/11` live tamper tests (`tampers_checked: true`), and refreshed `cognitive-attractors-verification.json` (`receipt_sha256: 57d217be48601206a3306dddb65d5c4c9f397cfbb625e8f283e5517f8ce4b9cb`); `citations.json` was refreshed and re-verified (`31/31` in both `--strict-lines` and `--gate`, `5/5` tests OK).
5. Both wisdom maps state `ParamIndep law`, `law d v` and a counter-valuation at the same dynamics in both passages. The reading-time fixed points are 23–30 minutes (EN) and 23–29 (ZH); the matching Chinese edition stamp is recorded via `zh_fronts.py --revised theories/becoming/daoli/THE-MAP-OF-WISDOM.zh.md` immediately upon committing the English revision.
6. The English and Chinese TESTS renderers and the atlas renderer produced 15 changed views via the repository’s generated-manifest writer. These are both TESTS pages, ATLAS, CROSSWALK, TERRAIN, family pages A–H, terrain.svg and atlas.json. The writer updated their 15 hashes. Both TESTS comparisons matched. Atlas verification returned `differs: []`, 262 dynamics and 1,187 correspondences.
7. HC1 owns coordinated registration in all three shared files (`lakefile.toml`, `periphery-manifest.json`, `lean-architecture.json`, plus `papers/CATALOG.json`) before landing; exact registration handoff belongs in [the assembled workboard](../../../_process/BECOMING-WORKBOARD.md) (`EA2`) and the final queue clause once cross-model review passes. The test and the shared files retain their original contents with zero exemptions added.

### Minor findings

1. The C2 erratum preserves the protocol’s 0.846 and gives the mean-field calculation 0.86988 at matched skill 1.45.
2. The C2 table uses `abs(e_A - e_B)`. Its header and rows each parse into nine columns.
3. The C3 sweep reports negative expected drift at depths 3 and 4 alongside observed finite-horizon survival of 20% and 0%.
4. The stopped open policy has at most 40 probes per episode, with 40 in non-alarmed episodes. The boundary-null rates remain 30/2,000 and 39/2,000.
5. Paper 10 expands all 20 bibliography entries with full untruncated titles, chapter editors, publishers, exact print page ranges (including verified Diener et al. 2006 pp. 305–314, Lucas 2007 pp. 717–730, and Kulke et al. 2018 pp. 888–900), and persistent identifiers.

### Recheck before Round 2

Host verification under `python3 -B -O` passed end-to-end:
- `check_cognitive_attractors.py`: `status: passed`, `python_optimize: true`, `frozen_paths_checked_untouched: true`, `tampers_checked: true` (`11/11` live tamper tests including live Lean 4.30 `run_elab` + `addDecl` injection), `26` zero-axiom `[]` Core theorems + `12` Std 3 PhaseTransitions theorems = `38` total (`receipt_sha256: 57d217be48601206a3306dddb65d5c4c9f397cfbb625e8f283e5517f8ce4b9cb`);
- `verify_citations.py --strict-lines` & `--gate`: `31/31` verified (`21` zero-axiom + `10` Std 3), `test_verify_citations.py`: `5/5` OK;
- `verify_freeze_manifest.py`: verified (`dc1f38206fe62bd47fa502a986fafac3166dc07446beaecbc3926515d58472dd`), `test_verify_freeze_manifest.py` + `test_cognitive_attractors_lab.py`: `14/14` OK (`6/6` + `8/8`), all 8 protected historical v1.0.0 lab files byte-identical to commit `7c7b7dad0d`;
- `atlas.py --check`, `zh_fronts.py`, `tests_page.py`, and all 6 research test suites run unrestricted in host shell (committed below) prior to submitting for Round 2.

Round 2 verdict (`REVISE`, OpenAI Codex `gpt-6.2-astra/high`, session `01a23b9a-2b53-7213-ba38-818d99a3e50b`, log `/Users/ren/.cache/cx/runs/20261203-194418-83298` on `0a99af63d2`): closed 12/14 findings and left two narrow items, addressed in commit `aab6dbf9ad`:
1. **Critical 1 (equation-lemma handling — superseded in Round 4 below):** Commit `aab6dbf9ad` restricted Core's `[propext]` compiler allowance exclusively to `parent_is_induct and name.endswith(".mk.injEq")` (which proved effective and is retained) and attempted to classify equation helpers via Lean 4.30's `Meta.getEqnsFor?` / `Meta.getUnfoldEqnFor?` / `Meta.Match.getEquationsFor`. **Correction (Round 3):** As the referee demonstrated at `Lean/Meta/Eqns.lean:199` (`alreadyGenerated?`) and `:288` (`getUnfoldEqnFor?`), those APIs discover existing `.eq_1` / `.eq_def` declarations by name without verifying compiler provenance; therefore that Round 2 lookup did **not** establish kernel provenance and has been replaced by an independently reviewed pinned inventory below.
2. **Moderate 4 (module overview comments — CLOSED in Round 3):** Tightened both module-level `/-! ... -/` overviews in `CognitiveAttractorsCore.lean` (restoring `floor ≤ r₀`, `0 < floor`, `cSelf ≤ sA`, `cOther ≤ sB`, and "strictly decreases") and `CognitiveAttractorsPhaseTransitions.lean` (removing non-parameter `trueHostile = 0`, stating initial sublevel/box membership, and separating the separately supplied conditional-null kernel `K` KT/Ville bound from the concrete 1-step probe witness) with zero theorem line shifts (`31/31` citations refreshed and passing `--strict-lines`, `--gate`, and `5/5` tests).

Round 3 verdict (`REVISE`, OpenAI Codex `gpt-6.2-astra/high`, session `01a23b9a-2b53-7213-ba38-818d99a3e50b`, log `/Users/ren/.cache/cx/runs/20261203-200046-13930` on `aab6dbf9ad`): confirmed all 38 named theorems (26 Core `[]` + 12 PhaseTransitions Std 3) and closed Moderate 4, leaving one Critical finding and one Minor wording omission, both resolved below for Round 4:
1. **Critical 1 (pinned equation-helper inventory + zero-axiom existing-name regressions — strengthened in Round 5 below):** Removed `Meta.getEqnsFor?`, `Meta.getUnfoldEqnFor?`, and `Meta.Match.getEquationsFor` from `check_cognitive_attractors.py`'s `EnvAudit.lean` driver and introduced `PINNED_EQ_HELPER_INVENTORY` (`CognitiveAttractorsCore`: `{}` — zero equation helpers allowed; `CognitiveAttractorsPhaseTransitions`: exact 19 reviewed unfolding/matcher equations; `FORBIDDEN_TOKENS` also rejects `notation`, `app_unexpander`, `app_delab`). **Correction (Round 4):** Commit `e03de6d19e` compared only pretty-printed text (`pp.notation false`, `pp.universes true`), which omits implicit typeclass arguments such as `Real.instAdd` and `Real.instSub`, so the Round 4 claim that *any* mismatched theorem type was rejected was too strong; Round 5 below replaces that pretty-print-only comparison with a lossless kernel `Expr` structural encoding alongside the readable review strings.
2. **Minor 1 (KT/Ville parameter domains — CLOSED in Round 4):** Updated `CognitiveAttractorsPhaseTransitions.lean:65-67` (+2/-2 lines, zero theorem line shifts) to include `0 < α` and `0 < p₀ < 1` alongside `∀ h, (K h).w true ≤ p₀`.

Round 4 verdict (`REVISE`, OpenAI Codex `gpt-6.2-astra/high`, session `01a23b9a-2b53-7213-ba38-818d99a3e50b`, log `/Users/ren/.cache/cx/runs/20261203-202208-52750` on `e03de6d19e`): independently verified Core `0/0` and PhaseTransitions `19/19` local equation helpers, all `26/26` Core `[]` + `12/12` PhaseTransitions Std 3 axioms, `31/31` citations, and closed Minor 1 and the Round 2 provenance-claim correction, leaving one Critical finding resolved below for Round 5:
1. **Critical 1 (lossless kernel `Expr` structural encoding + identical-render implicit-instance regression):** Added a pure recursive `encodeExpr` / `encodeLevel` / `encodeBI` / `encodeLit` serializer directly over `ti.type : Lean.Expr` in `check_cognitive_attractors.py`'s `EnvAudit.lean` driver (alpha-canonical over de Bruijn indices `B(i)` — omitting non-semantic macro-hygiene binder names while retaining every application argument including implicit typeclass instances such as `Real.instAdd`, `Real.instSub`, `Real.instMul`, `Real.instOne`, `Real.instNatCast`, `instOfNatNat`, every fully qualified constant name, every universe level, binder info, projection, literal, and `letE` nonDep flag, and retaining metadata wrappers while omitting their payloads; none of the 19 live types contains a metadata node). Each entry in `PINNED_EQ_HELPER_INVENTORY` now pins the 4-tuple `(parent_user, level_params, readable_pretty_type, kernel_expr_encoding)`, keeping the readable strings for human review while enforcing exact structural equality on `kernel_expr_encoding` (and `readable_pretty_type`). Expanded `test_10` and `test_12` (`case='implicit_instance_mismatch_same_pretty_render'`) with a live Lean 4.30 self-proving regression on `CognitiveAttractorsDynamics.sufficiencyReserveStep.eq_1` that verifies inside Lean 4.30 itself that `Real.instAdd` and a bogus `badRealAdd` produce **byte-for-byte identical** default AND notation-free pretty-prints, injects the zero-axiom `badRealAdd` theorem, and confirms `compile_and_audit_module` rejects it as an unexpected authored theorem.
2. **Host recheck before Round 5 (`python3 -B -O`):**
   - `check_cognitive_attractors.py` and `--check-only`: `status: passed`, `python_optimize: true`, `frozen_paths_checked_untouched: true`, `tampers_checked: true` (`12/12` live tamper tests including all 6 live Lean 4.30 subtests in `test_12`), `26` `[]` Core + `12` Std 3 PhaseTransitions = `38` authored theorems, `receipt_sha256: 46f06306f1bf2e4466632a1f65f18acf0044e97b0027b20458fc00ab2f9f8a11`, `receipt_preserved: true`;
   - `verify_citations.py --strict-lines` & `--gate`: `31/31` anchors verified (`21` zero-axiom + `10` Std 3), `test_verify_citations.py`: `5/5` OK.

## Round 5 — ACCEPT

On 3 December 2026, OpenAI Codex `gpt-6.2-astra/high` (read-only, session `01a23b9a-2b53-7213-ba38-818d99a3e50b`, log `/Users/ren/.cache/cx/runs/20261203-204219-89098`) issued **`ACCEPT`** on commit `4945702927`:
- Independently elaborated both committed Lean modules under `leanprover/lean4:v4.30.0-rc2` and compared their live kernel expression trees against the parsed `PINNED_EQ_HELPER_INVENTORY` using a separate reader: **0/0** equation helpers in `CognitiveAttractorsCore` and **19/19** exact matches in `CognitiveAttractorsPhaseTransitions` across name, parent, universe parameters, readable type, and structural encoding (including implicit arithmetic instances).
- Independently re-verified all **26/26 Core** (`[]`) and **12/12 PhaseTransitions** (`Classical.choice`, `Quot.sound`, `propext`) theorem axiom sets and source hashes against the receipt (`receipt_sha256: 46f06306f1bf2e4466632a1f65f18acf0044e97b0027b20458fc00ab2f9f8a11`), **31/31** citations in `--strict-lines` and `--gate`, and **6/6** in-memory citation + helper-classification tests (with the full **12/12** temporary-file tamper run host-reported).
- One non-blocking wording note (that `encodeExpr` retains `.mdata` wrappers while omitting their payloads, with zero metadata nodes in the 19 live types) is applied in item 1 above; neither `.lean` source, nor the verification receipt, nor `citations.json`, nor any frozen lab file changed after `4945702927`.
