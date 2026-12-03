# Cross-Model Peer Review Audit Log — Row `EA2` / Paper 10

Local working draft, 3 December 2026. Prepared by Astra for pre-review self-audit. Independent review is pending coordinator entry. Project credit: [COMMONS.md](../../../COMMONS.md).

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
| `python3 -B tools/research/zh_fronts.py --revised theories/becoming/ONE-PAGE.zh.md theories/becoming/THE-MAP-OF-WISDOM.zh.md` | Both editions recorded through the authorized tool |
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

The receipt reports `status == passed`, `python_optimize == true`, `frozen_paths_checked_untouched == true`, and `tampers_checked == true`; Core authored union axioms are `[]`, and PhaseTransitions authored union axioms are the standard three. Both live source hashes match:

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

## Round 1 — Independent cross-model peer review

Pending coordinator entry:

- Audited commit or file hashes and review date.
- Reviewer identity, model and session/tool provenance.
- Verdict and severity-ranked findings with source anchors.
- Remediation and recheck results where applicable.

The automated results above are pre-review self-audit evidence, not an independent referee verdict.
