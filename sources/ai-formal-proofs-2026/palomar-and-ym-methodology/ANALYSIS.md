# Palomar & Yang–Mills Informalization Methodology Analysis

**Epistemic status of external artifacts:** `external_machine_checked_pending_human_peer_review` (all three upstream repositories carry `Apache-2.0` licenses; exact commit SHAs and file SHA-256 digests are recorded in [`PROVENANCE.json`](PROVENANCE.json)).

## 1. Upstream Sources & Provenance

| Upstream Repository | Branch | Exact Commit SHA | License | What Was Harvested |
|---|---|---|---|---|
| `https://github.com/PalomarRegistry/PalomarTemplate` | `main` | `2891de4c48955af824969a263d31b25e7a9a1406` | `Apache-2.0` (`LICENSE-palomar`) | `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `README.md` |
| `https://github.com/anthropics/formal-math` | `main` | `6bb031d7ecd6f25331359cd20e5d4333f389da9b` | `Apache-2.0` (`LICENSE-anthropic`) | `.github/scripts/comparator-check.sh` |
| `https://github.com/scottnarmstrong/yang-mills-informalization` | `main` | `86d5be312abafa24eef6d92c90ed0e7599a17c0c` | `Apache-2.0` (`LICENSE-ym`) | `statement.md`, `summary.md`, `provenance.md`, `method.md`, `manuscript/PROCESS.md` |

Note on `scottnarmstrong/yang-mills-informalization`: the repository analyzes OpenAI's Lean formalization [`OpenAI-YM-20261028`](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464) pinned at `3456e5e75cf8d4cd558955a5c7638fba2d68f464` (Lean 4.32.0, 9,477 files, 74,093 declarations reachable from the 17 headline roots, 100,168 kernel-replayed declarations).

---

## 2. Reusable Lesson I: Palomar's `Challenge` / `Solution` / `comparator` Split

### 2.1 Core Architectural Separation
1. **Small, Human-Auditable Trusted Statement Surface (`Challenge.lean`)**:
   - Declares only the advertised headline theorems (`:= by sorry`), importing only core/Mathlib-level public types and definitions.
   - Enforces strict size caps (`README.md`: **1,000 lines and 100 KiB** for `Challenge.lean`; **10,000 physical lines** per `.lean` file with Lean's module system).
   - Never imports the proof development (`Solution.lean` and internal proof modules), so a mathematical reader only needs to audit `Challenge.lean` and its public definitions to understand what is claimed.
2. **Isolated Proof Development (`Solution.lean`)**:
   - Imports the full proof development and proves every declaration named in `comparator.json` with zero `sorry` and only the permitted axioms.
   - Never imported by `Challenge.lean`, preventing proof internals or sneaky helper axioms from leaking into the statement surface.
3. **Dual-Kernel + Sandbox Verification (`comparator-check.sh` & `comparator.json`)**:
   - `comparator.json` specifies `challenge_module`, `solution_module`, `theorem_names`, `definition_names`, `permitted_axioms`, and `enable_nanoda`.
   - `anthropics/formal-math/.github/scripts/comparator-check.sh` enforces:
     - `permitted_axioms` must be a subset of `["propext", "Quot.sound", "Classical.choice"]` (our `Becoming` core goes strictly stronger: `permitted_axioms: []`, i.e., **zero axioms** and `Init`-only).
     - `enable_nanoda` is forced to `true`.
     - Builds `leanprover/comparator`, `leanprover/lean4export` matched to `lean-toolchain`, `robsimmons/nanoda_lib` (`nanoda_bin`, an independent Rust kernel), and `zouuup/landrun` (Linux Landlock sandbox).
     - Exports proof terms and replays them in **both** Lean's kernel and `nanoda_bin`, verifying exact definitional type equality between each `Challenge` and `Solution` declaration and printing `"Your solution is okay!"`.
4. **Structured Metadata & Epistemic Hygiene (`formalization.yaml` v0.4)**:
   - Separates `sources` origin (`type: original-proof` + `relationship: other` vs. source-based `formalizes` / `adapts` / `independently-proves`).
   - Tracks `status` (`sorry_count` excluding Challenge placeholders, `sorry_in_definitions`, `axioms`), `automation` (models, framework, tool setup, wall time), `fidelity.divergences`, `review.status`, and `alignment.statements` (clause/theorem-level correspondence).
5. **Explicit Verification Boundary (`验 ⊭`)**:
   - `PalomarTemplate/README.md` and `yang-mills-informalization/method.md` both state explicitly: a green `lake build` or `comparator` pass establishes **only** that Lean and NanoDa accept the proof terms and that `Solution` matches `Challenge` under permitted axioms. It does **not** establish mathematical significance, fidelity to an informal mathematical statement, novelty, or peer review.
   - Aligning informal mathematical statements with `Challenge.lean` remains an interpretation problem (`statement.md` + human/multi-model clause audit), never solved by the kernel alone.

### 2.2 Direct Instantiation in Our Repository
- Our `becoming-spec-check/` already used a custom Python `Challenge.lean` / `Solution.lean` signature checker.
- In `experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/`, we now export a standard Apache-2.0 attributed Palomar facade for the `Becoming` core (`leanprover/lean4:v4.30.0-rc2`, `Init`-only, `permitted_axioms: []`), exposing our Four-Pillar (`P1`–`P4`) and Dual Non-Entailment (`验 ⊭`, `独 ⊭`) theorems directly through `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`.

---

## 3. Reusable Lesson II: Armstrong–Hairer's 5-Level Informalization (`yang-mills-informalization`)

### 3.1 The Five Levels of Detail
`scottnarmstrong/yang-mills-informalization` decomposes a 74,000-declaration Lean proof into five synchronized levels:
1. **Level 1 — Exact Theorem (`statement.md`)**: transcribes `YangMills.jointExistence` and `ChallengeSpec.lean` verbatim alongside quantifier-by-quantifier natural mathematics and an explicit **"What is not claimed"** section (e.g., no mass gap, subsequence dependence, fixed order of limits, no generalized free-field exclusion beyond finite Wick profiles).
2. **Level 2 — One-Reading Overview (`summary.md`)**: ~10,000-word synthesis of strategy, parts, normalizations, and explicit incomplete/unexplained steps.
3. **Level 3 — 32 Coherent Units (`outline/units/`)**: structured by mathematical questions rather than Lean directory layout, each tagged with three-round review status (`Draft` by Sonnet → `Checked` against Lean by Opus → `Edited` by GPT). Round 2 caught dropped hypotheses and misattributed assumptions (e.g., proving vs. assuming the one-loop coefficient).
4. **Level 4 — Compiled Dependency Graph & Key Statements (`method.md`)**:
   - **Crucial technical lesson**: source-text import/reference parsing failed badly (~57,000 wrong resolutions and 1.36 million missed implicit/coercion references out of 2.26 million total). Extracting references from **compiled `.olean` elaborated terms** fixed the dependency graph.
   - Coarse-graining via **dominator-tree ownership folding** (folding single-use helpers into their owning theorem) and line-span thresholds (100 to 3,200 lines).
   - Two independent Sonnet readers ranked 2,424 candidate statements in 106 groups (Cohen's $\kappa = 0.72$ on "main or key" vs. technical/bookkeeping) to select 989 key statements.
5. **Level 5 — Human-Readable Manuscript (`manuscript/PROCESS.md`)**:
   - Documents 5 empirical LLM failure modes observed when writing papers directly from Lean:
     1. *Formal packaging leakage*: prose mirrors Lean conjunctions/structures (one rejected draft was 92% definitions, one 776 words long).
     2. *Unbounded bloat*: outlines grew 4.4× across review rounds without length caps.
     3. *Plausible-sounding falsehoods*: fluent explanatory bridges that cite the wrong lemma or invert a bound.
     4. *Silent hypothesis dropping*: shortening a statement silently drops preconditions or variable bindings while still compiling as LaTeX.
     5. *Self-confirmation bias*: a model that wrote a proof or draft is a poor judge of it.
   - **Binding architectural countermeasures in `PROCESS.md`**:
     - **Statements-first frozen spine + clause map**: every clause of the Lean headline theorems must map onto a natural-form statement (target 100 words, hard cap 150 words; definitions target 120, hard cap 200; one idea per statement; zero Lean names/paths/process vocabulary in prose). Changing a frozen statement requires a formal **drift protocol** approved by the project lead.
     - **Strict role separation**: writers propose in isolated directories (never editing the main manuscript); a single editor integrates; fresh-context reviewers (no access to writer reasoning) audit four orthogonal axes: (i) principal-statement owner (3 criteria vs. spine & Lean), (ii) mathematical step-by-step reviewer, (iii) fresh linear reader (no Lean access, must summarize what the section proves), and (iv) sentence-level prose-truth checker.
     - **SHA-256 frozen snapshots + immutable response tables**: verdicts bind to exact SHA-256 manifests; findings are never deleted or rewritten, only resolved with explicit edits or declined with mathematical reasons.

---

## 4. Reusable Lesson III: `provenance.md` Credit-and-Novelty Ledger

`provenance.md` (216 KB, GPT-6 Astra analysis of `OpenAI-YM-20261028` against Bałaban's 1985–89 gauge RG papers, OpenAI's N1–N6 sigma-model preprints, Gawędzki–Kupiainen 1985, and Magnen–Rivasseau–Sénéor 1993) models how to write an honest attribution ledger for large formalizations:
1. **Mechanism-level granularity over vague resemblance**: explicitly distinguishes *"same idea/device"*, *"same general method"*, and *"superficial resemblance"*, pinning exact Lean line ranges (`YM/...lean:L...`) to exact paper equations and page numbers.
2. **Five-way classification vocabulary**:
   - `STANDARD` (textbook mathematics/physics),
   - `ADAPTED-BALABAN` (matched gauge/RG mechanisms),
   - `ADAPTED-NLSM` (matched O(N) sigma-model density/schedule mechanisms),
   - `ADAPTED-OTHER` (other identified older methods, e.g., GK85, MRS93),
   - `candidate-NEW` (explicitly defined as *"a specific combination, estimate or extension for which no matching construction was found; this is a bounded novelty claim, not established priority across the literature"*).
3. **Implementation weight ≠ intellectual ownership**: records declaration-span line counts (410,299 lines across 32 units; 410,820 global union) while warning explicitly that line shares measure code span rather than mathematical originality or idea count.
4. **Endpoint & non-claim separation**: prevents false credit or overclaiming by comparing exact theorem endpoints (e.g., `ChallengeSpec.lean` subsequence limit without mass gap vs. Balaban's small effective coupling vs. N3's canonical massive limit).

---

## 5. Actionable Synthesis for `Becoming` & `AFP1`

1. **Adopt `Challenge`/`Solution`/`comparator` + `PROVENANCE.json` as standard external-ingestion and internal-export hygiene**:
   - External formalizations stay tagged `external_machine_checked_pending_human_peer_review` with exact upstream commit SHAs, `Apache-2.0` licenses, and SHA-256 file manifests.
   - Internal core exports (`becoming-palomar-facade/`) present a ~100-line `Challenge.lean` contract backed by `Solution.lean` at `0` axioms (`permitted_axioms: []`, stricter than Palomar's 3-axiom cap).
2. **Adopt compiled `.olean` inspection + frozen-spine clause maps** when translating `Becoming` Lean theorems into prose (`KERNEL.md`, `EXTERNAL-AI-FORMAL-PROOFS-2026*.md`), preserving exact hypotheses (`验 ⊭`, `独 ⊭`, `OrderedScale` vs. `Nat`, finite vs. infinite) and using independent cross-model verification rather than self-confirmation.
