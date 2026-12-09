# DW Post-Front Tail Closure Note

> **Scope:** Bounded non-dualist relational wording pass (`audit_final_form.scan_dw_wording`) closing the remaining post-front tail across `theories/becoming/chapters/`, `GLOSSARY.md`, `theories/becoming/topics/*.md` (EN & ZH), and `theories/becoming/results/records/*.json`, following [`NOTE.md`](NOTE.md) and the earlier public-front pass (`d3e28a95a7`). Preserves all exact Lean theorem premises, Rule 2 honesty invariants, Ren's original prose/quotes, immutable record provenance (`history`, `text_versions`, `references`, `sha256`, `id`, `status`, `aliases`), and anchored identifiers.

## Summary Across the Three Slices

| Slice | Target Scope | Before (`scan_dw_wording`) | After (`scan_dw_wording`) | Rewritten | Held / Immutable |
|---|---|---:|---:|---:|---:|
| **Chapters & Glossary** (`chapters-author`) | `01-ROOT.md`, `02-MAP.md`, `03-KNOWING.md`, `05-COLLECTIVES.md`, `07-SIGNIFICANCE.md`, `08-METHOD.md`, `GLOSSARY.md` (+ `GLOSSARY.zh.md` banner sync) | 80 | 46 | 34 primary lines (+ secondary clauses on `02-MAP.md`, `05-COLLECTIVES.md`, `08-METHOD.md`) | 46 (20 test/anchor-locked + 26 named-region prose per `NOTE.md`) |
| **Topics** (`topics-author`) | `theories/becoming/topics/*.md` & `*.zh.md` (13 EN + 7 ZH files flagged initially; 19 files edited) | 68 (52 EN / 16 ZH) | 6 (4 EN / 2 ZH) | 62 | 6 (4 Ren voice in `OPENING{.zh}.md` + 1 generator-locked in `HUMAN-AI-COLEARNING-SA.zh.md` + 1 legacy HTML anchor in `FREE-ENERGY-PRINCIPLE.md`) |
| **Result Records** (`records-author`) | `theories/becoming/results/records/*.json` (825 total files; 87 files flagged initially) | 207 (178 live / 29 immutable-or-anchored) | 29 (0 live / 29 immutable-or-anchored) | 178 live fields across 80 JSON files | 29 (18 `history` + 6 `id`/`related.id`/`dependencies.id` + 3 `aliases` + 2 anchored `title.en`) |
| **Total Post-Front Tail** | Chapters + Glossary + Topics + Records | **355** | **81** | **274** | **81** (0 mutable unguarded live hits) |

## Held / Intentionally Untouched Items

### 1. Result Records (`theories/becoming/results/records/*.json` — 29 held hits, 0 live hits)
- **Immutable `history` (18 hits — 14 EN, 4 ZH):** Historical provenance logs in `closed-capture.json` (2), `conditioning-by-restriction.json` (2), `ending-laws-as-regimes-on-a-lineage.json` (1), `feeding-closure.json` (2), `free-energy-bounds-surprisal.json` (2), `loss-beyond-a-region.json` (1), `losses-of-the-sum-over-histories.json` (2), `one-root-to-its-edge.json` (1), `process-and-frame-as-readings.json` (1), `readings-within-what-they-read.json` (1), `selection-read-off-continuations.json` (1), `universal-practical-warrant.json` (1), `what-the-existence-claim-forbids.json` (1).
- **Record `id` and cross-record `related.id` / `dependencies.id` (6 hits):** `what-the-existence-claim-forbids` as `id` (1), `dependencies.id` in `the-blanket-at-a-steady-state.json` (1), and `related.id` in `a-formations-couplings-as-its-blanket.json`, `conditioning-by-restriction.json`, `free-energy-bounds-surprisal.json`, and `the-markov-blanket-as-a-coupling-structure.json` (4).
- **Historical lookup `aliases` (3 hits):** `"选择看不见动作"` (`the-gap-for-ones-own-act.json`), `"容纳看不见排除"` (`what-taking-all-excludes.json`), `"What the existence claim forbids"` (`what-the-existence-claim-forbids.json`).
- **Anchored `title.en` (2 hits):** `"What the existence claim forbids"` (`what-the-existence-claim-forbids.json`, matching `id` and `#r-what-the-existence-claim-forbids` citations in `03-KNOWING.md` and `08-METHOD.md`) and `"A family of readings within what it reads"` (`readings-within-what-they-read.json`, Lawvere diagonal self-indexed family title referenced in `RESULTS.md` and migration tables).
- **Verbatim quotes inside `correspondence`:** Ren's original English/Chinese quotes (e.g., in `continuing-self-fed-from-beyond.json`, `derived-extent-limits.json`, `learnable-through-a-map.json`, `loss-beyond-a-region.json`, `losses-of-the-sum-over-histories.json`, `raising-what-couples-in-draws-from-beyond.json`, `selection-through-couplings.json`, `the-gap-for-ones-own-act.json`, `what-a-pools-acts-respond-to.json`, `what-pooled-coupling-reaches.json`) were left 100% verbatim; only the surrounding AI-authored readings were re-said relationally.
- **Note on rendered views:** `records/*.md` were left untouched per slice boundaries and await `HC1` merge-time `research.py render`.

### 2. Chapters & Glossary (`chapters-author` — 46 held hits)
- **Locked by navigation/tests/anchors (20 hits):** Exact strings asserted by `OPEN_LEAD`, `LOGIC.md`, `SCIENCES.md`, `ALIGNMENT.md`, `PHILOSOPHY.md`, `spine.json` / `tests_page.thesis_names`, and `#r-what-the-existence-claim-forbids` across `02-MAP.md`, `03-KNOWING.md`, `05-COLLECTIVES.md`, `07-SIGNIFICANCE.md`, and `08-METHOD.md`.
- **Kept per `NOTE.md` ("What already says it well, and stays", 26 hits):** Clauses that explicitly name their region/relation (`"Beyond" where its region is named`) across `01-ROOT.md`, `02-MAP.md`, `03-KNOWING.md`, `05-COLLECTIVES.md`, `07-SIGNIFICANCE.md`, `08-METHOD.md`, and `GLOSSARY.md:24` (the glossary row defining `beyond, outside, within`).

### 3. Topics (`topics-author` — 6 held hits)
- **Ren's first-person original prose (`08-METHOD` `#no-reading-open`, 4 hits):** `OPENING.md:27, 29, 33` (3 EN) and `OPENING.zh.md:37` (1 ZH) preserved 100% verbatim; only AI-authored footnotes in `OPENING{.zh}.md` were rewritten.
- **Generator-locked line (1 hit):** `HUMAN-AI-COLEARNING-SA.zh.md:16` (generated by `tools/daoli.py colearning guide`, byte-locked in `experiments/guarded-alignment-runtime/tests/test_colearning_audit.py`).
- **Backward-compatible anchor (1 hit):** `FREE-ENERGY-PRINCIPLE.md:84` (`<a id="3-what-the-theory-forbids-that-the-literature-claims"></a>` retained above the rewritten heading).
