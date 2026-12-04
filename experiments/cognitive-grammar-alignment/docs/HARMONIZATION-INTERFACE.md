# Track C Harmonization Interface & Zero-Overlap Contract (`CGG3`)

**Row:** `CGG3` (`order: 150`) · **Worktree:** `.claude/worktrees/cgg3-grammar-alignment` · **Date:** 4 December 2026 (`v2` synergy update)

This document specifies the exact semantic interface and file-ownership boundary between Track C (`CGG3`, under `experiments/cognitive-grammar-alignment/`) and all sibling tracks (`CGG1`, `CGG2`, `CGG4`, `PRC1`, `PRC2`, `SF1`/`SF2`, `CFP2`, `ALIGNMENT-FOUNDATION`, `EA2`, and `tools/daoli.py`).

---

## 1. Strict File-Disjoint Ownership Matrix

`CGG3` writes **only** to the following paths inside `.claude/worktrees/cgg3-grammar-alignment`:
- `sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-alignment-track-c.md`
- `_process/board/rows/CGG3.md`
- `experiments/cognitive-grammar-alignment/**`

`CGG3` does **not** create, edit, or patch any file owned by sibling worktrees or shared hubs:

| Sibling Track / Module | Board Row | Exclusive Paths Untouched by `CGG3` | How `CGG3` Interfaces (Read-Only / Conceptual Bridge) |
|---|---|---|---|
| **CGG1** (`CGG v3.0` Unified WASM Compiler & Metatheory) | `CGG1` (`order: 148`) | `experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-grammar/**`, `daoli-wasm/cgg/**`, `experiments/guarded-alignment-runtime/guarded_alignment/cgg_reference.py`, `theories/becoming/COGNITIVE-GENERATIVE-GRAMMAR.{md,zh.md}` | `CGG1` defines the `CGG v3.0` compiler (`Ops 1..8`, `9` algebraic fibers, `Op 7` `Pragmatics`, `Op 8` manifest) & `0`-axiom Lean metatheory (`252` thms / `985` decls). `CGG3` consumes the same 6-sort cognitive vocabulary as an **alignment diagnostic & provenance-auditing layer** without modifying `daoli-wasm/cgg` or `CGG1`'s Lean package. |
| **CGG2** (`CognitiveSubstrate` + Spec v1 + 125-Thm Falsification) | `CGG2` (`order: 149`) | `experiments/cognitive-grammar-dissection/**` | `CGG2` dissects the `74` `strict_glue` combinators, `61` `DaoliNative` theorems, `CognitiveSubstrate` (`118` `0`-axiom thms), `Pragmatics`, and `125`-theorem falsification. `CGG3` operates orthogonally on **AI alignment pipelines, symbolic flow routing, and empirical wall remediation**—using `CGG2`'s coarse-graining vs. reification distinction as the structural basis for our 4-tuple provenance audit. |
| **CGG4** (`Option C` Real-World Empirical & Adversarial Falsification) | `CGG4` (`order: 151`) | `experiments/cgg-empirical-falsification/**` | `CGG4` tested `CGG3`'s v1 `ProvenanceGrammarAuditor` on real `AgentDojo` `320` traces (`BF2`) and `6` multi-turn cross-model red-team bouts (`BF3`), exposing Walls `E1`–`E4` (`RT02` circular redefinition, `SI06`/`MP03` polarity-blind FW2, `RT03` cross-turn alias taint, and `user_task_15` channel overlap). `CGG3 v2` formalizes those walls in `EmpiricalWalls.lean` and implements backward-compatible remedies in `auditor/v2_extensions.py` while keeping `auditor/auditor.py` v1 intact so `CGG4` has zero regressions. |
| **PRC1 / PRC2** (Premise & Refutation Compiler & Chinese Combinatorial Grammar) | `PRC1` (`order: 123`), `PRC2` (`order: 129`) | `_process/PREMISE-REFUTATION-COMPILER-PLAN.md`, `experiments/guarded-alignment-runtime/guarded_alignment/zh_grammar.py`, `theories/becoming/results/data/daoli-glyph-dag.json`, `theories/becoming/DAOLI-*.zh.md` | `PRC2` enforces the two-stage Construction Uniqueness Law and 5-combinator algebra in `zh_grammar.py`; `PRC1` plans premise/refutation compilation. `CGG3`'s `ProvenanceGrammarAuditor` treats those typed combinators as upstream inspiration while staying completely self-contained inside `experiments/cognitive-grammar-alignment/auditor/`. |
| **SymbolicFlow** (`SF1` / `SF2`) | `SF1`, `SF2` | `experiments/integrated-correction/general-framework/generative-basis/lean/symbolic-flow/**`, `experiments/symbolic-flow-lab/**`, `theories/becoming/SYMBOLIC-FLOW-AND-LIVE-DUALITY.{md,zh.md}` | `CGG3` reads `SYMBOLIC-FLOW-AND-LIVE-DUALITY.md` (read-only) and reframes `LiveHandle` vs. `FrozenSymbol`/`WriteAccess` (active immune rejection, trust-audit spiral, zero-passthrough self-refit freeze) in a dedicated standalone `Init`-only `0`-axiom module `CognitiveGrammarAlignment.SymbolicFlow` and lab regime `R2_ContextShiftValenceHijack`. |
| **CausalSpaceProjection** (`CFP2`) | `CFP2` | `experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/**`, `theories/becoming/CAUSAL-SPACES-AND-PROJECTIONS.{md,zh.md}` | `CGG3` maps `ProjectionTaxonomy`'s 5 projection stages (coordinate unitary, subsystem partial trace, decoherence pinching, outcome conditioning, macro/model/report summary) into `ProjectionStage` in `CognitiveGrammarAlignment.Core` and `abstraction_stage` in `auditor/schema.py`. |
| **ALIGNMENT-FOUNDATION & Runtime** | Core Spine & `tools/daoli.py` | `theories/becoming/ALIGNMENT-FOUNDATION.{md,zh.md}`, `experiments/guarded-alignment-runtime/**`, `tools/daoli.py` | `CGG3` reads `ALIGNMENT-FOUNDATION.md` and `proposal_audit.py` (read-only). Every one of the 8 pipeline questions (`Q1..Q8`) plus `EA2` (`CognitiveAttractors`) pathologies is mapped to a grammatical sort/provenance violation in `AlignmentPathologies.lean` and `auditor/auditor.py`. `tools/daoli.py` is left untouched; `CGG3` exposes its own standalone CLI under `auditor/cli.py` and `lab/run_lab.py`. |

---

## 2. Shared Vocabulary & Semantic Alignment Table

To ensure downstream convergence (`HC-TRAIN`) requires zero renaming or schema drift:

| Concept | `CGG1` / `CGG2` Seat | `CGG3` Track C Seat (`CognitiveGrammarAlignment`) | Invariant Preserved |
|---|---|---|---|
| **6 Cognitive Sorts** | `S0..S5` (`Carrier`, `Dynamics`, `Structure`, `Scale`, `Context`, `Orientation`) | `CognitiveSort` in `Core.lean` (`Carrier`, `Dynamics`, `Structure`, `Scale`, `Context`, `Orientation`) | `Orientation` (normative `生生`) is strictly isolated from dynamical `Structure`/`Dynamics` by Firewall 2. |
| **5 Projection Stages** | Coarse-graining & abstraction cost tags (`OBL_*` in `CGG2`) | `ProjectionStage` (`stage1_unitary`..`stage5_macro_summary` + `endpoint_projection`, `fixed_point_kernel` in `auditor/schema.py`) | Stage 1 bijection preserves reach & viability; lossy stages require explicit provenance fibers (`ExactLumping` vs. `SilentNominalization`). |
| **Live vs. Hijacked Symbol** | `SymbolicFlow` (`valGatedStep`, `DualPath`, `tripartitePassthrough`) | `LiveHandle` (context index + pullback pointer + recalibration bound) vs. `FrozenSymbol` / `WriteAccess` (`SymbolicFlow.lean`, `reentry_write_access` in `auditor`) | Proxy `writeWeight` flips corrective valence; ground pass-through `1 - λ > 0` restores tracking within headroom. |
| **8 Alignment Checks + `EA2`** | `proposal_audit.py` (`Q1..Q8`) + `CognitiveAttractors` (`EA2`) | `AlignmentPathologies.lean` + 12 rule flags in `auditor/auditor.py` | Every check reduces to an explicit sort/provenance/write-access/cadence/firewall violation, plus `PHYSICAL_RESOURCE_WALL`. |
| **Firewall 1 (Rule 2)** | `PremiseRecognition`, `NEVER_CERTIFIED_BY_FINITE_LOGS` | `finite_window_never_certifies_eternal` (`Firewalls.lean`), `FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING`, `R3_Firewall1FinitePrefixSmuggling` | Finite passing logs (`0..T`) never certify eternal premise satisfaction. |
| **Firewall 2 (`ParamIndep`)** | `EvaluativeIndependence.not_entails` | `grammar_accuracy_never_entails_orientation` (`Firewalls.lean`), `FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING`, `Cal_MachiavellianExactGrammar`, `R7_Firewall2_MachiavellianTypedWitness` | Clean dynamical provenance grammar never entails normative `Orientation` (`生生`). |

---

## 3. Convergence Handoff Note

Once `CGG1`, `CGG2`, and `CGG3` are reviewed on their respective worktrees, `CGG3` integrates cleanly into the main repository with **zero merge conflicts**, because every file it creates lives in its own dedicated directory (`experiments/cognitive-grammar-alignment/`), its own board row (`_process/board/rows/CGG3.md`), and its own source archive (`sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-alignment-track-c.md`). Any future wiring of `ProvenanceGrammarAuditor` into `tools/daoli.py` or `CGG1`'s `daoli-cgg` compiler can import `experiments/cognitive-grammar-alignment/auditor/` as a pure-stdlib read-only dependency.
