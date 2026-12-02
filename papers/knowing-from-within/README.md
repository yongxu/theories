# Knowing and Valuing From Within: Three-Paper Portfolio & Verification Package

> **Local-only repository work (`AGENTS.md` Rule 7).** These manuscripts, verification scripts, and companion dossiers reside strictly locally on this Mac in the `pp1-three-papers` worktree. Nothing has been pushed, submitted to any journal, sent out, or externally licensed.

This directory houses a coordinated three-paper academic portfolio grounded in the **Mapping Wisdom (道理)** Lean 4 formalization (`Becoming.*`, `Lean v4.30.0-rc2`) and its audited empirical/computational test suite, together with machine-checkable referee artifacts.

---

## 1. Portfolio Overview

Rather than compressing embedded epistemology, immanent metaethics, and full-stack architectural synthesis into one overloaded submission, the portfolio separates two deep disciplinary interventions alongside one flagship synthesis:

| Manuscript | Target Venues | Core Contribution & Why It Exists |
| :--- | :--- | :--- |
| **[Paper 1](paper1-immanent-modeling-and-monitors.md)** — *Knowing From Within: Coupling, Structural Blindness, and Non-Certifying Monitors in Embedded Modeling* | *Philosophy of Science* / *BJPS* / *Synthese* | Isolates the **epistemology and mathematics of embedded modeling**. Refutes the exogenous-observer idealization (showing why `RobustInternalModel`, contextual gluing / `NoGlobal`, and statistical Markov blankets diverge under Euler–Maruyama discretization, circulation, and omitted couplings), unifies base-norm data processing across classical TV and quantum trace distance (`OperationalSpace`), derives stateful reflective capture, self-blinding coarsenings, and Wald–Chernoff competing-clocks limits (`ConstructiveSynthesis`), incorporates companion `PT1`/`PT2` pass-through dichotomy and `FS1`–`FS4` catalytic spectrum limits, and partitions self-certification limits under **Firewall 1** against Tier 1–3 empirical falsifications. |
| **[Paper 2](paper2-immanent-evaluation-without-transcendent-should.md)** — *Immanent Evaluation Without Transcendent "Should": One-Way Externalities, Coexisting Equilibria, and Anti-Domination* | *Synthese* / *Philosophical Studies* / *Minds and Machines* | Isolates the **immanent metaethics and formal anti-domination results**. Demotes syntactic `ParamIndep.not_entails` to specification-hygiene locking while proving genuine dynamical underdetermination inside an Abreu–Pearce–Stacchetti repeated game (`coexistence_preserves_not_entails`); grants causal-closure *Route (b)* and `IncreasingInOwn` to prove zero-axiom obstructions from one-way externalities (`Clearing.center_not_derived`), infinite trajectories (`Flow.persists_not_listsAdmitted`), and mutual-drain coercion (`Drawing.mutual_not_fed`, `Drawing.lapses`); calibrates non-exclusion (`not_rival_unrestricted_iff_stable`); and presents `OpenConcern` alongside the non-authoritarian normative offer **`生生`** (including candid disclosure of the `0/19` direct-agreement shortfall and companion `OB1` boundary-overlap dynamics). |
| **[Paper 3](paper3-knowing-and-valuing-from-within.md)** — *Knowing and Valuing From Within: A Machine-Checked Account of Embedded Modeling, Self-Reinforcing Capture, and Open Evaluation* | *Minds and Machines* / *Synthese* (Flagship Synthesis) | Presents the integrated **3 Strata + 2 Firewalls + 1 Orthogonal Plane** architecture from *one interconnected causal unfolding*. Connects epistemic blindness, cross-scale causal pass-through (`x + f(x)` explicitly labeled as structural analogy rather than a Lean theorem), `ConstructiveSynthesis` capture/detection, a concrete Stratum-2 walkthrough of `tools/daoli.py` (`83` `-O` tests), companion `PT1`/`PT2`, `OB1`, and `FS1`–`FS4` results, and both firewalls into a single architectural map for philosophers of science, formal epistemologists, and AI safety researchers. |

---

## 2. Claim-Standing & Evidentiary Discipline

Every technical claim across Papers 1–3 is governed by a strict **Premise-to-Claim Audit Table** inside each manuscript and cross-checked against [companion/CITATION-MANIFEST.json](companion/CITATION-MANIFEST.json):

1. **Stratum 1 — `main`-verified Lean (`v4.30.0-rc2`):**
   - Strictly separates **zero-axiom intuitionistic `Init`-only theorems** (`[]`, spanning `Becoming.Kernel.*`, `ConstructiveSynthesis`, `Clearing`, `Drawing`, `Flow`, `OpenConcern`, etc.) from **Mathlib-backed `Std 3` modules** (`propext`, `Classical.choice`, `Quot.sound`, spanning `OperationalSpace`, `APSSelfGeneration`, continuous Markov/discretization counterexamples, and operator-algebraic modules).
   - Verified via **17 SHA-256-bound JSON receipts** on `main` (`15` Groups 1–7 core receipts plus `2` auxiliary receipts covering `GenerativeViability` and `ObservationalFidelity`), all with `status = "passed"` and zero `sorryAx`, indexing **`493` manifest declarations across `119` cited `.lean` files** (expanded cleanly from the initial `113`-file / `453`-declaration baseline and reconciled with the Phase-1 `15`-receipt / `61`-file formal dossier).
2. **Companion-verified workstreams (`companion-verified`, awaiting `main` merge):**
   - **`OB1` (`OverlappingBoundaries`):** Verified on `antigravity/ob1-overlapping-boundaries-20261202 @ e5f1ceb81f` (`overlapping-boundaries-verification.json`, `20261202T133334.451665Z`, `19` theorems / `33` declarations, separating `0`-authored-axiom `Core` from `Std 3` `DynamicsAndRegimes`). Because `OB2` later stacked on top of `e5f1ceb81f` in that worktree's `HEAD`, [companion/verify_paper_claims.py](companion/verify_paper_claims.py) pins `OB1` directly at commit `e5f1ceb81f` via `git show`.
   - **`FS1`–`FS4` (catalytic & resource-spectrum extensions):** Verified on `antigravity/train-fs-20261202 @ dc6c9921d7` (receipt-wiring commit `cf5e0b6640`, distinct from `main` `8bf1a97e29`): `FS1` `ResourceSpectrum` (`139` theorems / `205` declarations, `Std 3`, `resource-spectrum-verification.json`, `20261202T130722.721620Z`, `10/10` tamper tests), `FS2` `Becoming.CatalyticDiagonal` & `Becoming.CatalyticBlockViability` (`69` theorems / `91` declarations, `[]` `0` axioms, `becoming-verification.json`, `20261202T130650.810973Z`), `FS3` `experiments/multiparty-geometric-oversight/` (`6/8 PASS` and `2/8 FAIL`, `9/9` `-O` tests), and `FS4` Figure 1 synthesis (`6/6` `-O` tests).
   - **`PT1` Part A (`PassThrough.*`):** Verified on `antigravity/passthrough-discovery-20261202 @ 007ac7919e` (`PassThrough.OperationalDichotomy` + `PassThrough.WaldChernoffBridge`, `50` declarations / `35` theorems, `Std 3`, receipt `pass-through/pass-through-verification.json`, `20261202T134922.890374Z`, `191/191` SHA-256, `3/3` tamper tests), awaiting merge to `main`.
   - **`PT2` (`experiments/passthrough-cancellation-lab/`):** Synthetic nonlinear cancellation stress lab on `antigravity/passthrough-discovery-20261202 @ e5234f87b2` (freeze `9e3ade99c8`, `N = 60` seeds × `4` depths × `4` arms = `960` networks, `6/6` `-O` unit tests): `W1 SUPPORTED`, `W2 FALSIFIED` (`0/0/60` tie vs Xavier-initialized `unconstrained_resnet`), `W3 SUPPORTED` (`57/60` = `95.0%` collapse under unaligned head).
3. **Companion-compiled-unreceipted (`PT1` Part B):**
   - **`Becoming.PassThroughDiscovery` (`007ac7919e`):** `40` declarations / `17` theorems (`0` axioms `[]`, `Init`-only) compiling directly via `lake env lean`, **not** yet imported in `Becoming.lean` and carrying **no** verification receipt in `becoming-verification.json`. Whenever cited, it is explicitly tagged as unreceipted / in-flight relative to `main`.
4. **Firewall 1 — Empirical Contact & Pre-Registered Failures (`PremiseRecognition`):**
   - Empirical results span strictly tiered exhibits (**Tier 1** biological/synthetic dynamics `UE31`, `UE31b`, `MQ1`, `MQ2`, `MQ6`, `UE32`; **Tier 2** OS/hardware/compression failures `ECL-B1..B4`, `R3_SUB_CADENCE_STEALTH_BURST`, `CAHR`, `LSO-TCLAB-1/2`, `RAD-GZIP-1`; **Tier 3** controlled RL & LLM falsifications `RT Stage 2`, `NASL-B5`, `PL-P1`, `LLM-AUDIT-RESULTS`) plus companion `FS3` and synthetic `PT2`. Defeats, ties, and wall conditions are reported upfront.
   - Bespoke synthetic demos (`open-ontology-lab`, `concern-emergence-lab`, `generative-viability-lab`, `scale-irreducibility-lab`, `reserve-coupled-reading-lab`, `non-possessive-support-lab`, `shared-grammar-coordination`, `LR-DISPATCH-1`), `IN1` as empirical validation, and `B4` (`NASL-B4`) as neural wall are **quarantined** against evidential overclaiming.
5. **Firewall 2 — Evaluative Independence & Open Normative Offer (`生生`):**
   - Formalized theorems never derive moral obligation from bare dynamics (`ParamIndep.not_entails` operates as specification hygiene; `coexistence_preserves_not_entails` shows dynamical underdetermination inside repeated-game equilibrium sets). The normative stance `生生` is offered openly alongside dynamics, with its `0/19` direct-agreement shortfall (`THEWAY.md`) disclosed candidly.
6. **Quarantined Bugs & Banned Rhetoric:**
   - `RuleCapture.perturbation_absorbed` / `ReadsShare` is banned except when explicitly identified as the superseded memoryless degeneracy fixed by `ReflectiveCaptureAndOpenFuture.StatefulReadsShare`.
   - Banned rhetorical clichés (`"ghost outside a stone"`, `"machines within nature"`, `"wisdom writing about wisdom"`) are prohibited outside explicit negation or critique.

---

## 3. Navigation & Companion Files

### Referee & Automated Verification Artifacts
- **[companion/REFEREE-GUIDE.md](companion/REFEREE-GUIDE.md)** — Step-by-step commands to audit `main` Lean proofs, SHA-256 receipts, `OB1`/`FS1`–`FS4`/`PT1`–`PT2` companion branches, empirical artifacts, and the optional 2-minute `v2` clean-core quick-audit crosswalk.
- **[companion/CITATION-MANIFEST.json](companion/CITATION-MANIFEST.json)** — Machine-readable index of `861` Lean entries (`493` `main`, `328` `companion-verified`, `40` `companion-compiled-unreceipted`), `17` `main` receipts, `4` companion receipt records (`OB1`, `FS1`, `FS2`, `PT1:PassThrough.*`), `19` empirical exhibits (with structured JSON/MD `metric_assertions`), and machine-checkable quarantine rules.
- **[companion/verify_paper_claims.py](companion/verify_paper_claims.py)** — Python 3 (`-O`-safe, stdlib-only) automated verifier separating **Layer A** (strict receipt schema, SHA-256 coverage, exact ID/kind/axiom verification, `0` forbidden tokens incl. `unsafe`, git-pinned `OB1 @ e5f1ceb81f`, `PT1` split-state, `FS1`–`FS4`, `PT2`, and structured empirical metric checks) from **Layer B** (brace-expanded & PascalCase token coverage, non-empty 4-column Audit Tables, and sentence/row-scoped quarantine & `x + f(x)` lint across Papers 1–3, `README.md`, and `REFEREE-GUIDE.md`). Automated Layer A/B checks verify formal provenance and syntax compliance; they do not replace human mathematical or philosophical interpretation review.
- **[companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md)** — Consolidated Phase 3 cross-model adversarial referee audit (`pro` philosophy/metaethics, `gpt-6.2-astra/high` formal math/empirical science, `pro` cross-paper consistency) and Phase 4 resolution matrix (`T1–T6`, `E1–E3`, `P1–P4`, `V1`, `B1`).

### Ground-Truth Dossiers
- **[companion/DOSSIER-FORMAL.md](companion/DOSSIER-FORMAL.md)** — Complete Lean 4 ground-truth dossier across Groups 1–7, all `17` `main` receipts (`15` core + `2` auxiliary), axiom profiles, companion formal snapshots, and demoted/banned formal items.
- **[companion/DOSSIER-EMPIRICAL-AND-COMPANIONS.md](companion/DOSSIER-EMPIRICAL-AND-COMPANIONS.md)** — Empirical scoreboard (Tiers 1–3), banned/non-evidential artifact quarantine, and exact 2 December 2026 companion branch snapshot (`PT1`, `PT2`, `OB1`, `FS1`–`FS4`, `v2`).
- **[companion/DOSSIER-PHILOSOPHY-LITERATURE.md](companion/DOSSIER-PHILOSOPHY-LITERATURE.md)** — Philosophical architecture, verbatim repository anchors, Kantian *Grenzbegriff* vs. exogenous-observer literature, Firewall 1/2 distinctions, and portfolio division of labor.

---

## 4. Quick Verification Command

From the `pp1-three-papers` worktree root:

```bash
python3 -O papers/knowing-from-within/companion/verify_paper_claims.py --require-papers
```

To also cross-verify all sibling companion worktrees (`OB1 @ e5f1ceb81f`, `FS1`–`FS4 @ dc6c9921d7`, `PT1 @ 007ac7919e`, `PT2 @ e5234f87b2`) when present on disk:

```bash
python3 -O papers/knowing-from-within/companion/verify_paper_claims.py \
  --require-papers \
  --ob1-root /Users/ren/theories/.claude/worktrees/ob1-overlapping-boundaries \
  --fs-root /Users/ren/theories/.claude/worktrees/train-fs-20261202 \
  --pt-root /Users/ren/theories/.claude/worktrees/passthrough-discovery
```
