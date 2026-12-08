# Provenance, Attribution, and Palomar Verification Protocol (`AFP1`)

[Home](../../../README.md) · [External AI Formal Proofs 2026](EXTERNAL-AI-FORMAL-PROOFS-2026.md) · [中文汇编](EXTERNAL-AI-FORMAL-PROOFS-2026.zh.md) · [Formal Kernel](../KERNEL.md) · [Complexity Boundary Charter](COMPLEXITY-BOUNDARY-CHARTER.md) · [Human Audit Guide](HUMAN-AUDIT-GUIDE.md) · [Source Record](../../../sources/15-codex-theory-conversations/2026-12-09-afp1-external-ai-formal-proofs-ingestion.md)

*9 December 2026 (`Row AFP1`). Operational standard for ingesting external machine-checked proofs and exposing internal `Becoming` theorems through a clean `Challenge` / `Solution` / `comparator` interface, grounded in `PalomarRegistry/PalomarTemplate`, `anthropics/formal-math`, `scottnarmstrong/yang-mills-informalization`, and `becoming-palomar-facade/`.*

---

## 1. Purpose & Epistemic Boundaries (`验 ⊭` · `独 ⊭`)

When ingesting external AI-assisted formal proof repositories or publishing challenges/facades for our own kernel, three distinct failure modes must remain separated:

1. **Provenance & License Drift:** Copying snippets without upstream repository URLs, exact commit SHAs, verbatim `LICENSE` files, or cryptographic file digests breaks reproducibility and upstream attribution.
2. **Statement-Alignment Drift (Comparator Gap):** A Lean `Solution` can compile cleanly (`0` `sorry`, permitted axioms satisfied) while subtly weakening or redefining the `Challenge` target, or while the formal `Challenge.lean` diverges from the human mathematical claim.
3. **Epistemic Over-Claiming (`验 ⊭`, `独 ⊭`):** External formalizations carry status **`external_machine_checked_pending_human_peer_review`** until independent human review audits both statement fidelity and proof soundness. As explicitly documented in `PalomarTemplate/README.md` and `yang-mills-informalization/method.md`, a passing Lean/NanoDa build proves kernel acceptance of proof terms under declared axioms only — never mathematical novelty, informal fidelity, real-world applicability (`验 ⊭`), or normative orientation (`独 ⊭`).

---

## 2. External Ingestion & Provenance Standard (`PROVENANCE.json`)

Every harvested external bundle under `sources/ai-formal-proofs-2026/<bundle>/` MUST contain:

- **Verbatim `LICENSE` file(s)** matching upstream licensing (`Apache-2.0` across all `AFP1` upstreams).
- **Compact text-only mirrors** (`docs/*.md`, `ComparatorChallenges/*.{lean,json}`, top-level entry `.lean` files, methodology specs) — **never** multi-MB PDFs or full git clones committed into git.
- **`PROVENANCE.json`** recording:
  - Upstream repository URL(s) and exact `HEAD` commit SHA(s)
  - `license`: `"Apache-2.0"`
  - `epistemic_status`: `"external_machine_checked_pending_human_peer_review"`
  - Per-file manifest with `upstream_path`, `local_path`, `sha256`, and `bytes`
- **`ANALYSIS.md`** dissecting exact Lean theorem names, proof mechanisms, axiom tiers, Lean-vs-preprint scope gaps, `unmapped_yet` hooks, and `P1–P4` / `验 ⊭` / `独 ⊭` boundaries.

### Pinned `AFP1` Upstream Manifest

| Upstream Repository | Pinned Commit SHA | License File(s) | Local Manifest |
|---|---|---|---|
| `https://github.com/openai/math` | `231fff3d84657fd4e36282e32c099d048bbe6b68` (`2026-12-05T01:03:54Z`) | `openai-math-dynamics/LICENSE` (`c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`), `complexity-and-quantum/LICENSE-openai` | `openai-math-dynamics/PROVENANCE.json` (`48` files), `complexity-and-quantum/PROVENANCE.json` (`274`, `272`, `298`) |
| `https://github.com/anthropics/formal-math` | `6bb031d7ecd6f25331359cd20e5d4333f389da9b` | `complexity-and-quantum/LICENSE-anthropic`, `palomar-and-ym-methodology/LICENSE-anthropic` (`c71d239d...`) | `complexity-and-quantum/PROVENANCE.json` (`vp-vnp/`, `eth/`, `isp/`), `palomar-and-ym-methodology/PROVENANCE.json` (`comparator-check.sh`) |
| `https://github.com/PalomarRegistry/PalomarTemplate` | `2891de4c48955af824969a263d31b25e7a9a1406` | `palomar-and-ym-methodology/LICENSE-palomar` (`c71d239d...`) | `palomar-and-ym-methodology/PROVENANCE.json` (`palomar-template/`) |
| `https://github.com/scottnarmstrong/yang-mills-informalization` | `86d5be312abafa24eef6d92c90ed0e7599a17c0c` (analyzing `OpenAI-YM-20261028` @ `3456e5e75cf8d4cd558955a5c7638fba2d68f464`) | `palomar-and-ym-methodology/LICENSE-ym` (`b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1`) | `palomar-and-ym-methodology/PROVENANCE.json` (`yang-mills-informalization/`) |

---

## 3. Palomar `Challenge` / `Solution` / `comparator` & Informalization Protocol

Synthesized from [`palomar-and-ym-methodology/ANALYSIS.md`](../../../sources/ai-formal-proofs-2026/palomar-and-ym-methodology/ANALYSIS.md):

1. **Statement–Proof Isolation (`PalomarTemplate`):**
   - `Challenge.lean` stays small and human-auditable (Palomar caps: **1,000 lines and 100 KiB**; **10,000 physical lines** per `.lean` file), declaring headline targets (`:= by sorry`) and importing public types only — **never** importing `Solution.lean`.
   - `Solution.lean` imports the full proof stack and proves every target in `comparator.json` with `0` `sorry` and only `permitted_axioms`.
2. **Dual-Kernel + Sandbox Verification (`comparator-check.sh` & `comparator.json`):**
   - `anthropics/formal-math/.github/scripts/comparator-check.sh` forces `"enable_nanoda": true`, caps `permitted_axioms` at `["propext", "Quot.sound", "Classical.choice"]` (whereas our `Becoming` core strictly requires `permitted_axioms: []`), exports proof terms via `leanprover/lean4export`, and replays them in both Lean's kernel and the independent Rust kernel `robsimmons/nanoda_lib` (`nanoda_bin`) inside a `zouuup/landrun` Linux Landlock sandbox.
   - Note the audit flag for `openai/math`: all harvested `openai/math` `ComparatorChallenges/*.json` files set `"enable_nanoda": false`, so dual-kernel `nanoda` replay remains unrun there.
3. **Structured Metadata (`formalization.yaml` v0.4) & Spec-Gap Logs (`DEVIATIONS.md`):**
   - `formalization.yaml` tracks `sources` (`original-proof` vs. `formalizes` / `adapts`), `status` (`sorry_count`, `sorry_in_definitions`, `axioms`), `fidelity.divergences`, `review.status`, and clause-level `alignment.statements`.
   - Following `anthropic-isp/DEVIATIONS.md`, any gap between informal paper claims and proved Lean statements is logged explicitly rather than glossed over.
4. **Compiled `.olean` Inspection & Armstrong–Hairer Safeguards (`yang-mills-informalization`):**
   - **Extract dependencies from compiled `.olean` elaborated terms, never source-text regexes:** `method.md` reports that source-text parsing misresolved ~57,000 references and missed 1.36 million implicit/coercion references out of 2.26 million total; `.olean` dominator-tree folding resolved this cleanly.
   - **Prose translation guardrails (`PROCESS.md`):** Against LLM prose failures (formal packaging leakage, unbounded bloat, plausible-sounding falsehoods, silent hypothesis dropping, self-confirmation bias), enforce frozen-spine clause maps (100–150 word statements, zero Lean identifiers in prose unless explicitly cross-referenced), role separation between writers and fresh-context reviewers, and SHA-256-pinned immutable verdict tables.
   - **Mechanism-level credit ledger (`provenance.md`):** Classify attribution explicitly (`STANDARD`, `ADAPTED-BALABAN`, `ADAPTED-NLSM`, `ADAPTED-OTHER`, `candidate-NEW`), separating code line span from mathematical originality.

---

## 4. Local `Becoming` Palomar Facade (`becoming-palomar-facade/`, `理 ⊢`)

Constructed by `@palomar-engineer` at [`experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/README.md) (`Apache-2.0` attributed to `PalomarRegistry/PalomarTemplate` commit `2891de4c48955af824969a263d31b25e7a9a1406`):

- **Toolchain & Hygiene:** Pinned to **`leanprover/lean4:v4.30.0-rc2`** inside the unified `lean/` workspace (zero nested `lakefile.toml`), **`Init`-only** (zero Mathlib), **`permitted_axioms: []`**, **`enable_nanoda: true`**, `Challenge.lean.template` (`121` lines), `BecomingPalomarFacade.lean` (`141` lines), zero duplicate definitions, zero `MARKET_WORDS` (`cost`, `charge`, `credit`, `pay`, `price`).
- **Verified Build & Axiom Output:** Unified `check_becoming_palomar_facade.py --with-tampers` passed (`lean v4.30.0-rc2 -DwarningAsError=true`, `5/5` negative tamper rejections + positive control, receipt `becoming-palomar-facade-verification.json` SHA-256 `f141437b...`), and all 14 theorems returned `does not depend on any axioms` (`#print axioms` = `[]`) with exact `Challenge.lean.template`/`BecomingPalomarFacade.lean` signature equality:

| Pillar / Gate | `BecomingPalomar.*` Facade Theorem (`Challenge.lean.template` / `BecomingPalomarFacade.lean`) | Underlying `Becoming.*` Module |
|---|---|---|
| **`P1` (Observation & Closure)** | `p1_fiberSplit_refutes_closed_cert`, `p1_fiberSplit_map_coarsen`, `p1_exactSummary_iff_fibers` | `Becoming.Kernel.Modal` |
| **`P2` (Persistence & Dissipation)** | `p2_gfp_step_viability`, `p2_cyclic_scale_pair_dissipative_invariant`, `p2_absorbing_radius_transfer` | `Becoming.Kernel.{Modal, DissipativeOpen, Enriched}` |
| **`P3` (Gluing & Anti-Scalarity)** | `p3_total_refutes_crossed_relations`, `p3_monotone_scalar_collapse` | `Becoming.Kernel.Enriched` |
| **`P4` (Diagonal & Unfolding)** | `p4_gap_unsaid`, `p4_unfolds_never_returns` | `Becoming.Kernel.Diagonal` |
| **`验 ⊭` (Model–World Boundary)** | `firewall_verify_sound_prefix_monitor_passes_bad`, `firewall_verify_agree_refutes_exact_classifier` | `Becoming.FinitePrefixFirewall` |
| **`独 ⊭` (Is–Ought Boundary)** | `firewall_param_indep_cannot_entail`, `firewall_param_indep_cannot_entail_dep` | `Becoming.Kernel.Modal` |
