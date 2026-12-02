# Knowing and Valuing From Within: Three-Paper Portfolio & Verification Package

> **Local-only repository work (`AGENTS.md` Rule 7).** These manuscripts, verification scripts, and companion dossiers reside strictly locally on this Mac in the `pp1-three-papers` worktree. Nothing has been pushed, submitted to any journal, sent out, or externally licensed.

This directory houses a coordinated three-paper academic portfolio grounded in the **Mapping Wisdom (道理)** Lean 4 formalization (`Becoming.*`, `Lean v4.30.0-rc2`) and its audited empirical/computational test suite, together with machine-checkable referee artifacts.

---

## 1. Portfolio Overview

Rather than compressing embedded epistemology, immanent metaethics, and full-stack architectural synthesis into one overloaded submission, the portfolio separates two deep disciplinary interventions alongside one flagship synthesis:

| Manuscript | Target Venues | Core Contribution & Why It Exists |
| :--- | :--- | :--- |
| **[Paper 1](paper1-immanent-modeling-and-monitors.md)** — *Knowing From Within: Coupling, Structural Blindness, and Non-Certifying Monitors in Embedded Modeling* | *Philosophy of Science* / *BJPS* / *Synthese* | Isolates the **epistemology and mathematics of embedded modeling**. Refutes the exogenous-observer idealization (showing why `RobustInternalModel`, contextual gluing / `NoGlobal`, and statistical Markov blankets diverge under Euler–Maruyama discretization, circulation, and omitted couplings), unifies base-norm data processing across classical TV and quantum trace distance (`OperationalSpace`), derives stateful reflective capture, self-blinding coarsenings, and Wald–Chernoff competing-clocks limits (`ConstructiveSynthesis`), incorporates `main`-landed `PT1`/`PT2` pass-through dichotomy and `FS1`–`FS4` catalytic spectrum limits, and partitions self-certification limits under **Firewall 1** against Tier 1–3 empirical falsifications. |
| **[Paper 2](paper2-immanent-evaluation-without-transcendent-should.md)** — *Immanent Evaluation Without Transcendent "Should": One-Way Externalities, Coexisting Equilibria, and Anti-Domination* | *Synthese* / *Philosophical Studies* / *Minds and Machines* | Isolates the **immanent metaethics and formal anti-domination results**. Demotes syntactic `ParamIndep.not_entails` to specification-hygiene locking while proving genuine dynamical underdetermination inside an Abreu–Pearce–Stacchetti repeated game (`coexistence_preserves_not_entails`); grants causal-closure *Route (b)* and `IncreasingInOwn` to prove zero-axiom obstructions from one-way externalities (`Clearing.center_not_derived`), infinite trajectories (`Flow.persists_not_listsAdmitted`), and mutual-drain coercion (`Drawing.mutual_not_fed`, `Drawing.lapses`); calibrates non-exclusion (`not_rival_unrestricted_iff_stable`); and presents `OpenConcern` alongside the non-authoritarian normative offer **`生生`** (including candid disclosure of the `0/19` direct-agreement shortfall and `main`-landed `OB1` boundary-overlap dynamics; extended to `OB2` *止戈* in companion Paper 4). |
| **[Paper 3](paper3-knowing-and-valuing-from-within.md)** — *Knowing and Valuing From Within: A Machine-Checked Account of Embedded Modeling, Self-Reinforcing Capture, and Open Evaluation* | *Minds and Machines* / *Synthese* (Flagship Synthesis) | Presents the integrated **3 Strata + 2 Firewalls + 1 Orthogonal Plane** architecture from *one interconnected causal unfolding*. Connects epistemic blindness, cross-scale causal pass-through (`x + f(x)` explicitly labeled as structural analogy rather than a Lean theorem), `ConstructiveSynthesis` capture/detection, a concrete Stratum-2 walkthrough of `tools/daoli.py` (`83` `-O` tests), `main`-landed `PT1`/`PT2`, `OB1`, and `FS1`–`FS4` results, and both firewalls into a single architectural map for philosophers of science, formal epistemologists, and AI safety researchers (with `OB2` *止戈* and unbounded open-catalog / pre-commit oversight follow-ons in companion Papers 4–5). |

**Series Continuation (`PP2` Companion Follow-Ons):** Building directly on `PP1` after `OB-TRAIN` (`6f2db6b244`) and `WS2` (`03adabfe85`), `PP2` extends the formal program in **Paper 4** (*Stopping Conflict From Within*, [../stopping-conflict-zhige/paper4-stopping-conflict-from-within.md](../stopping-conflict-zhige/paper4-stopping-conflict-from-within.md), covering `OB2` *止戈* deterrence and forgiving reopening on `main`) and **Paper 5** (*Beyond Prestated Frames*, [../beyond-prestated-frames/paper5-beyond-prestated-frames.md](../beyond-prestated-frames/paper5-beyond-prestated-frames.md)).

---

## 2. Claim-Standing & Evidentiary Discipline

Every technical claim across Papers 1–3 is governed by a strict **Premise-to-Claim Audit Table** inside each manuscript and cross-checked against [companion/CITATION-MANIFEST.json](companion/CITATION-MANIFEST.json):

1. **Stratum 1 — `main`-verified Lean (`v4.30.0-rc2`, zero unmerged `PP1`-cited companion Lean branches remaining):**
   - Strictly separates **zero-axiom intuitionistic `Init`-only theorems** (`[]`, spanning `Becoming.Kernel.*` incl. `Becoming.PassThroughDiscovery`, `ConstructiveSynthesis`, `Clearing`, `Drawing`, `Flow`, `OpenConcern`, `Becoming.CatalyticDiagonal`, `Becoming.CatalyticBlockViability`, `OverlappingBoundaries.Core`, `OverlappingBoundaries.StoppingConflictCore`, etc.) from **Mathlib-backed `Std 3` modules** (`propext`, `Classical.choice`, `Quot.sound`, spanning `OperationalSpace`, `ResourceSpectrum`, `PassThrough.*`, `OverlappingBoundaries.DynamicsAndRegimes`, `APSSelfGeneration`, continuous Markov/discretization counterexamples, and operator-algebraic modules).
   - Verified via **20 SHA-256-bound JSON receipts** on `main` (`15` Groups 1–7 core receipts, `2` auxiliary receipts covering `GenerativeViability` and `ObservationalFidelity`, `FS1` `ResourceSpectrum`, `OB1+OB2` `OverlappingBoundaries`, and `PT1` `PassThrough.*`, alongside `FS2`/`PT1`-updated `becoming-verification.json` at `20261202T150821.545482Z` across `602` closure modules / `580` core), all with `status = "passed"` and zero `sorryAx`, indexing **`861` manifest declarations across `128` cited `.lean` files**.
2. **Recently Landed `main` Additions (`FS1`–`FS4`, `OB1` + `OB2`, `PT1`, `PT2`, `WS2`):**
   - **`OB1` & `OB2` (`OverlappingBoundaries`, landed via `OB-TRAIN` @ `6f2db6b244`):** Receipt `overlapping-boundaries/overlapping-boundaries-verification.json` (`20261202T150545.319428Z`, `228/228` SHA-256 OK, `36` theorems / `61` declarations / `157` env constants across `5` modules, separating `0`-authored-axiom `Core` + `StoppingConflictCore` `[]` from `Std 3` `DynamicsAndRegimes` + `StoppingConflictDynamics`). `PP1` cites the `19` `OB1` theorems / `33` declarations; `OB2` (*止戈*, `17` theorems / `28` declarations) is developed in companion **Paper 4**.
   - **`PT1` (`PassThrough.*` + `Becoming.PassThroughDiscovery`):** Both parts are now landed and receipt-verified on `main`—`PassThrough.OperationalDichotomy` + `PassThrough.WaldChernoffBridge` (`50` declarations / `35` theorems, `Std 3`, receipt `pass-through/pass-through-verification.json`, `20261202T150911.643086Z`, `191/191` SHA-256) and `Becoming.PassThroughDiscovery` (`40` declarations / `17` theorems, `0` axioms `[]`, wired into `Becoming.lean` and verified in `becoming/becoming-verification.json`, `20261202T150821.545482Z`, `602/602` SHA-256).
   - **`PT2` (`experiments/passthrough-cancellation-lab/`):** Synthetic nonlinear cancellation stress lab landed on `main` (freeze `9e3ade99c8`, execution `e5234f87b2`, `N = 60` seeds × `4` depths × `4` arms = `960` networks, `6/6` `-O` unit tests): `W1 SUPPORTED`, `W2 FALSIFIED` (`0/0/60` tie vs Xavier-initialized `unconstrained_resnet`), `W3 SUPPORTED` (`57/60` = `95.0%` collapse under unaligned head).
   - **`FS1`–`FS4` (`FS-TRAIN @ dc6c9921d7`) & `WS2` (`03adabfe85`):** `FS1` `ResourceSpectrum` (`139` thms / `205` decls), `FS2` `Becoming.Catalytic*` (`69` thms / `91` decls), `FS3` (`6/8` pass, `2/8` fail), `FS4` (`6/6` figure checks), and `WS2` index refresh (`03adabfe85`) are all landed on `main`.
3. **Firewall 1 — Empirical Contact & Pre-Registered Failures (`PremiseRecognition`):**
   - Empirical results span `19` `main` exhibits across strictly tiered evaluations (**Tier 1** biological/synthetic dynamics `UE31`, `UE31b`, `MQ1`, `MQ2`, `MQ6`, `UE32`; **Tier 2** OS/hardware/compression failures `ECL-B1..B4`, `R3_SUB_CADENCE_STEALTH_BURST`, `CAHR`, `LSO-TCLAB-1/2`, `RAD-GZIP-1`; **Tier 3** controlled RL, LLM, and synthetic stress-lab falsifications `RT Stage 2`, `NASL-B5`, `PL-P1`, `LLM-AUDIT-RESULTS`, `FS3`, `PT2`, plus `THEWAY-AUDIT-0-19`). Defeats, ties, and wall conditions are reported upfront.
   - Bespoke synthetic demos (`open-ontology-lab`, `concern-emergence-lab`, `generative-viability-lab`, `scale-irreducibility-lab`, `reserve-coupled-reading-lab`, `non-possessive-support-lab`, `shared-grammar-coordination`, `LR-DISPATCH-1`), `IN1` as empirical validation, and `B4` (`NASL-B4`) as neural wall are **quarantined** against evidential overclaiming.
5. **Firewall 2 — Evaluative Independence & Open Normative Offer (`生生`):**
   - Formalized theorems never derive moral obligation from bare dynamics (`ParamIndep.not_entails` operates as specification hygiene; `coexistence_preserves_not_entails` shows dynamical underdetermination inside repeated-game equilibrium sets). The normative stance `生生` is offered openly alongside dynamics, with its `0/19` direct-agreement shortfall (`THEWAY.md`) disclosed candidly.
6. **Quarantined Bugs & Banned Rhetoric:**
   - `RuleCapture.perturbation_absorbed` / `ReadsShare` is banned except when explicitly identified as the superseded memoryless degeneracy fixed by `ReflectiveCaptureAndOpenFuture.StatefulReadsShare`.
   - Banned rhetorical clichés (`"ghost outside a stone"`, `"machines within nature"`, `"wisdom writing about wisdom"`) are prohibited outside explicit negation or critique.

---

## 3. Navigation & Companion Files

### Referee & Automated Verification Artifacts
- **[companion/REFEREE-GUIDE.md](companion/REFEREE-GUIDE.md)** — Step-by-step commands to audit `main` Lean proofs (`861` decls across `128` `.lean` files, `20` `main` receipts covering `OB1`/`OB2`, `PT1`, `FS1`–`FS2`), empirical artifacts (`19` `main` exhibits including `FS3` and `PT2`), and the optional 2-minute `v2` clean-core quick-audit crosswalk.
- **[companion/CITATION-MANIFEST.json](companion/CITATION-MANIFEST.json)** — Machine-readable index of `861` `main` Lean entries (`0` companion-only entries remaining), `20` `main` receipts (`0` companion receipts), `19` `main` empirical exhibits (with structured JSON/MD `metric_assertions`), and machine-checkable quarantine rules.
- **[companion/verify_paper_claims.py](companion/verify_paper_claims.py)** — Python 3 (`-O`-safe, stdlib-only) automated verifier separating **Layer A** (strict receipt schema, SHA-256 coverage, exact ID/kind/axiom verification across all `861/861` `main` decls and `20/20` `main` receipts, `0` forbidden tokens incl. `unsafe`, `FS1`–`FS4`, `OB1`, `PT1`, `PT2` freeze + metrics, and `19` structured empirical exhibit checks) from **Layer B** (brace-expanded & PascalCase token coverage, non-empty 4-column Audit Tables, and sentence/row-scoped quarantine & `x + f(x)` lint across Papers 1–3, `README.md`, and `REFEREE-GUIDE.md`). Automated Layer A/B checks verify formal provenance and syntax compliance; they do not replace human mathematical or philosophical interpretation review.
- **[companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md)** — Consolidated Phase 3 cross-model adversarial referee audit (`pro` philosophy/metaethics, `gpt-6.2-astra/high` formal math/empirical science, `pro` cross-paper consistency) and Phase 4 resolution matrix (`T1–T6`, `E1–E3`, `P1–P4`, `V1`, `B1`).

### Ground-Truth Dossiers
- **[companion/DOSSIER-FORMAL.md](companion/DOSSIER-FORMAL.md)** — Complete Lean 4 ground-truth dossier across Groups 1–7, all `20` `main` receipts (`16` core incl. `FS1`/`FS2`/`PT1`, `2` auxiliary, plus `OverlappingBoundaries` and `PassThrough`), axiom profiles, and demoted/banned formal items.
- **[companion/DOSSIER-EMPIRICAL-AND-COMPANIONS.md](companion/DOSSIER-EMPIRICAL-AND-COMPANIONS.md)** — Empirical scoreboard (Tiers 1–3, `19` `main` exhibits), banned/non-evidential artifact quarantine, and exact 2 December 2026 landing records (`PT1`, `PT2`, `OB1`/`OB2`, `FS1`–`FS4`, `WS2`, `v2`).
- **[companion/DOSSIER-PHILOSOPHY-LITERATURE.md](companion/DOSSIER-PHILOSOPHY-LITERATURE.md)** — Philosophical architecture, verbatim repository anchors, Kantian *Grenzbegriff* vs. exogenous-observer literature, Firewall 1/2 distinctions, and portfolio division of labor.

---

## 4. Quick Verification Command

From the repository root (`/Users/ren/theories` or worktree root):

```bash
python3 -B -O papers/knowing-from-within/companion/verify_paper_claims.py --require-papers
```

*(Note: `--ob1-root`, `--pt-root`, and `--fs-root` remain accepted as deprecated no-op flags for backwards compatibility; all `OB1`, `PT1`, `PT2`, and `FS1`–`FS4` citations now verify directly on `main` via `--root`.)*
