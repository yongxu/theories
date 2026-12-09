# Lean Kernel Interface & Repo Health Contract (formerly Foundation v1 Freeze Charter)

*AI-written specification charter (`25 November 2026`, reframed `27 November 2026` atop unified `leanprover/lean4:v4.30.0-rc2` Lake workspace receipt `becoming-checks/20261127T204313.731940Z`). Machine-checkable companion: [`FOUNDATION-FREEZE-v1.json`](FOUNDATION-FREEZE-v1.json) + [`lean-architecture.json`](../experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json). Verified by [`check_foundation_freeze.py`](../tools/research/check_foundation_freeze.py) and [`test_foundation_freeze.py`](../tools/research/tests/test_foundation_freeze.py). Read [`AGENTS.md`](../AGENTS.md) Rules 1–7, [`DIRECTION.md`](DIRECTION.md), and [`BECOMING-WORKBOARD.md`](BECOMING-WORKBOARD.md) for governing repository rules.*

## Purpose

This contract enforces **Lean Kernel Interface & Repo Health**: the exact, machine-checkable boundary separating axiomatic purity (`0`-axiom `Init`-only kernel and spine), Lake packaging, and downward Board Rule 9 architecture hygiene without blocking legitimate core compression or cross-substrate unification.

Passing this repo health contract does not claim that every open question is solved or that the formal model fits any actual unfolding ([`AGENTS.md`](../AGENTS.md) Rule 2; [`08-METHOD.md`](../theories/becoming/chapters/08-METHOD.md#the-work-by-its-own-laws)). It establishes three things:

1. Every base formal invariant currently claimed in [`ALIGNMENT-FOUNDATION.md`](../theories/becoming/ALIGNMENT-FOUNDATION.md) and [`CANONICAL-MAP.md`](../theories/becoming/topics/CANONICAL-MAP.md) is checked programmatically with zero `assert`-stripping loopholes (`-O`-safe).
2. Post-surgery invariants (zero `fun _ : Unit => True` firewalls after `T2` surgery on `fd2868daf`, `EndogenousDetectionRace` `section PartC` promotion after `T4` landing on `fd2868daf`, `0` unpinned `market_names`, and `08-METHOD.md:674` synced from `Eight` to `Five`) are separated into `--strict-post-surgery` so both default mode and `--strict-post-surgery` pass with exit `0` (`post_surgery_ready: true`) at landing.
3. Every remaining open frontier item is classified into one of three non-overlapping governance buckets while allowing review-gated downward compression (`Board Rule 9`) and `L0` cleanup rather than freezing accidental coupling.

---

## The Five-Point Lean Foundation v1 Freeze Bar

### 1. Six-Seam Alignment Loop Closed

The core alignment loop must be closed and unified in Tier A (`0`-axiom core):

- **Terminal seam bus:** [`SeamLoop.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean) linking the five cross-seam bridges alongside `seamLoop_metaethical_firewall`.
- **Five promoted `L2` core modules:** [`PremiseRecognition.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseRecognition.lean), [`PerformativeRecognition.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean), [`CausalConeDownstream.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CausalConeDownstream.lean), [`HandoffOptionEntry.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/HandoffOptionEntry.lean), and [`SeamLoop.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean).
- **Open-ended composition & whole-theory unification:** [`OpenEndedComposition.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenEndedComposition.lean) (retiring the duplicate `lean-pillar-a` copy) and [`MasterSpine.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MasterSpine.lean).
- **Part C promotion target:** [`EndogenousDetectionRace.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean) `section PartC` (endogenous discovery beyond fixed external recalibration triggers: `51` theorems / `83` decls landed via `fd2868daf` Track 4, compiled into `Becoming.EndogenousDetectionRace`'s audited receipt and gated by `--strict-post-surgery`; semantic adequacy rests on Bar 5 cross-model review and semantic tamper tests).

### 2. Subtraction & Honesty Surgery

Before tagging the post-surgery freeze:

- **Zero hollow firewalls:** No `fun _ : Unit => True` metaethical firewall instantiations remain in flagship or tracked core modules (resolved across [`MasterSpine.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MasterSpine.lean) and [`EndogenousEmergence.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousEmergence.lean) via `T2` on `fd2868daf`).
- **Zero stubbed witnesses:** Zero code-level occurrences of `sorry`, `admit`, or `native_decide` across flagship Lean modules (checked after comment stripping so doc-comment statements such as `` `0` `sorry` `` do not false-positive).
- **Zero duplicate laws:** Board Rule 9 (*generalize below, not beside*) enforced across core compressions (e.g., `HandoffOptionEntry.SafeHandoff` derived as the `σ = 0` specialization of `PremiseRecognition.SlackSafeHandoff`; `WayUnderARule` positioned below `LineOnAStock`; Wave 2 duplicate compressions).
- **Market-word hygiene:** Unpinned `market_names` debt (`Becoming.MergeClass.spent_consumed` -> `second_condition_consumed`, `Becoming.Weighting.Restraint.pays` -> `ownScore`, `Becoming.Coverage.charge` -> `colorSign`) is eliminated (`8 -> 5` pinned only; `remaining_unpinned_market_names: []`, and [`08-METHOD.md`](../theories/becoming/chapters/08-METHOD.md#names) synced to `Five`) and enforced as a `--strict-post-surgery` invariant.
- **Audited prior art (`B1`–`B6`):** Literature positioning and failure-first boundaries kept intact across `B1`–`B5` stress-lab & alignment benchmarks ([`ALIGNMENT-FOUNDATION.md`](../theories/becoming/ALIGNMENT-FOUNDATION.md), [`neural-alignment-stress-lab/RESULTS.md`](../experiments/neural-alignment-stress-lab/RESULTS.md)) and `B6` known-results third-part debt auditing ([`08-METHOD.md §8`](../theories/becoming/chapters/08-METHOD.md#known-results)).

### 3. Clean Tier A / Tier B / Tier C Contracts

| Tier | Scope | Authoritative Receipt / Manifest | Machine-Checked Contract |
|---|---|---|---|
| **Tier A (Core: L0 Kernel + L1 Discrete)** | `0`-axiom relational spine (`Init`-only; 16-module closed `L0-kernel` `BecomingKernel` + `L1-discrete` `Becoming`) | [`becoming-verification.json`](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json) | `status == "passed"`, `core_compiles_from_prelude: true`, `0` nonempty authored axioms (`leanprover/lean4:v4.30.0-rc2`), closed 16-module `L0-kernel`, all 8 flagship modules present |
| **Tier B (Layered Extensions & Bridges)** | Unified `v4.30.0-rc2` Lake packages: `18` `L0-universal` (`BecomingUniversal` / `UniversalKernel` & `OperationalSpace`), `5` `L1-L3-constructive` (`GenerativeViability`, `ScaleIrreducibility`, `OpenOntology`, `ConstructiveSynthesis`, & `ConcernEmergence`), `13` `L2-continuous` (`BecomingMath`), `1` `L3-operator` (`BecomingQuantum` / `QuantumOperatorLayer`), `20` `bridges-domain` (`BecomingBridges`), `2` `bridges-legacy` (`BecomingLegacyBridges`) | [`periphery-manifest.json`](../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json) | `59/59` entries (`57` Mathlib + `2` non-Mathlib, unified `leanprover/lean4:v4.30.0-rc2`), exact `18 / 5 / 13 / 1 / 20 / 2` layer split, `0` stale receipts (verified via SHA-256 against [`check_periphery.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py), [`module_checker.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/module_checker.py), [`check_operational_space.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/check_operational_space.py), [`check_universal_kernel.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/universal-kernel/check_universal_kernel.py), [`check_generative_viability.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/check_generative_viability.py), [`check_scale_irreducibility.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/check_scale_irreducibility.py), [`check_open_ontology.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/check_open_ontology.py), [`check_constructive_synthesis.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/check_constructive_synthesis.py), [`check_concern_emergence.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/check_concern_emergence.py), and [`check_quantum_operator_layer.py`](../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/check_quantum_operator_layer.py)) |
| **Tier C (Runtime & Tamper)** | Exact-rational diagnostic runtime, anytime-valid trajectory auditor, replay, lab/pipeline audits & tamper suites | [`guarded-alignment-runtime/README.md`](../experiments/guarded-alignment-runtime/README.md), [`premise_auditor.py`](../experiments/hard-unknowns/recognition-auditor/premise_auditor.py), [`evidence-replay/README.md`](../experiments/evidence-replay/README.md), [`generative-viability-lab/RESULTS.md`](../experiments/generative-viability-lab/RESULTS.md), [`open-ontology-lab/RESULTS.md`](../experiments/open-ontology-lab/RESULTS.md), [`concern-emergence-lab/RESULTS.md`](../experiments/concern-emergence-lab/RESULTS.md), [`real-pipeline-audit/RESULTS.md`](../experiments/real-pipeline-audit/RESULTS.md) | `8` structural checks + `trajectory_audit.py` enforcing `NEVER_CERTIFIED_BY_FINITE_LOGS` (`83` `-O` tests incl. unified `tools/daoli.py`, `18` of them for the adapter of the pre-registered retrospective `audit-llm`: [results](../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)), `14` recognition-auditor tests, `16` evidence-replay tests, `16` generative-viability-lab `-O` tests, `15` open-ontology-lab `-O` tests, `19` concern-emergence-lab `-O` tests, `13` real-pipeline-audit `-O` tests, and `14` promoted semantic tamper suites (`test_pillar_a_tampers.py`, `test_cone_handoff_tampers.py`, `test_rule2_recognition_tampers.py`, `test_seam_loop_tampers.py`, `test_endogenous_discovery_tampers.py`, `test_universal_kernel_tampers.py`, `test_evaluative_independence_tampers.py`, `test_generative_viability_tampers.py`, `test_scale_irreducibility_tampers.py`, `test_open_ontology_tampers.py`, `test_core_kernel_i_rule9.py`, `test_operational_space_tampers.py`, `test_constructive_synthesis_tampers.py`, `test_concern_emergence_tampers.py`) |

### 4. Complete 3-Bucket Open-Frontier Classification

All remaining open items from [`08-METHOD.md#open-items-ranked`](../theories/becoming/chapters/08-METHOD.md#open-items-ranked) (items 1–12), [`DIRECTION.md`](DIRECTION.md) §"What we do not know", and [`BECOMING-WORKBOARD.md`](BECOMING-WORKBOARD.md) legacy scratch disposition are exhaustively partitioned into three governance buckets:

#### Bucket A — `outside_lean_by_theorem`

Items proven non-derivable from finite logs or represented dynamics alone, or requiring an independent human standpoint outside formal checking:

- **A1. Rule 2 empirical correspondence:** On the constructed `ConePlant` witness, for any finite horizon `T`, `drainMax`, and `upStream`, paired traces `(trGood, trBad)` agree on `0..T` so every sound monitor on `conePlantUpObs` or `conePlantPortObs` passes both on `0..T` while `trBad` violates `conePlantPremise drainMax` at every `T + 1 + k` (`Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`); whether an actual physical, biological, or neural system meets a theorem's premises remains an empirical recognition and falsification obligation ([`AGENTS.md`](../AGENTS.md) Rule 2; `08 §12` item 4 empirical correspondence).
- **A2. Normativity, `Unrestricted`, and one-way downstream ethics:** Represented dynamics leave significance free and never entail `Unrestricted` or concern for one-way downstream dependents (`Becoming.ReadsOnlyDynamics.not_entails`, `Becoming.SeamLoop.seamLoop_metaethical_firewall`, `Becoming.Clearing.center_not_derived`; `08 §12` item 4 philosophical & item 12 normative scope; `DIRECTION.md` §"What we do not know" bullet 6).
- **A3. Independent human cold read:** Under its hypotheses (`WithheldLevels`, `BalancesOn`, and `beyond` lying outside `f`'s coupling closure), selections through couplings within the closure agree with and without the withheld part (`Becoming.Flow.unselected_beyond_coupling`); in repository governance ([`08-METHOD.md#review-status`](../theories/becoming/chapters/08-METHOD.md#review-status)), Ren's cold read of [`CANONICAL-MAP.md`](../theories/becoming/topics/CANONICAL-MAP.md) and independent human/external scholarly review remain external obligations whenever human readers lie outside automated review loops.

#### Bucket B — `deferred_post_v1`

Genuine formal or organizational work explicitly postponed beyond Lean Foundation v1 freeze:

- **B1. Unbounded-domain endogenous scope and order formation** (`08 §12` item 12 dynamical part beyond finite `EndogenousEmergence`; `DIRECTION.md` bullet 6 dynamical part: Tier B `#26 ConcernEmergence` formalizes open-ontology concern-order emergence, harm-aware scale condensation, continuous replicator/bistable/discount phase transitions, native `L3` operator concern, and coupled 3-layer firewalls, while general unbounded-domain non-convex/physical order and scope genesis remain deferred post-v1).
- **B2. Novel `Site`/`cap` ontology discovery beyond explicit epochs** (`DIRECTION.md` bullets 2 and 4: Tier B `#23 OpenOntology` formalizes the `L1`–`L3` open-morphism, diagonal-escape, and endogenous scale-condensation skeleton, while continuous non-convex neural feature emergence and physical ontology genesis remain deferred post-v1).
- **B3. Dense and continuous lifts of the natural-number laws.** The measured reserve recurrence has a sharp product bound, and storage along a solution interval has a Grönwall bound. General dense and stochastic lifts remain open under item 6 of [Method §12](../theories/becoming/chapters/08-METHOD.md#open-items-ranked).
- **B4. Lifting all `World` and process theorems onto bare grammar** (`08 §12` item 1: beyond `MasterSpine`'s 5 `shared_laws` lifts and K3's 33 exchange-read central laws).
- **B5. Infinite-state weak higher categories** (beyond Wave U6's finite `RelSpan`/`OplaxHistory` and strict 2D/3D `DoubleKernel` certificates).
- **B6. Remaining ranked proofs.** Items 2, 3, 5, 7, 8, 9, 10 and 11 of [Method §12](../theories/becoming/chapters/08-METHOD.md#open-items-ranked) record the W3 return and successor-block results, fixed-parameter replicator ODEs, and the separation of two mixed-outcome orders beside the broader open questions. General endogenous drift in [DIRECTION](DIRECTION.md#what-we-do-not-know) remains open beyond Part C.
- **B7. Legacy scratch and inactive workboard disposition.** DJ’s atlas entry closed, `ScratchPositionTerms` was absorbed and `ScratchBelowEndsUptake` remains an optional join. Four scratch countermodels are archived. The ONE-PAGE lock parenthesis was superseded on 26 November. The board keeps the parked branches and the inactive DW wording pass. [Dispositions](BECOMING-WORKBOARD.md#open-claims)

#### Bucket C — `empirical_crack_maintenance_channel`

Bucket C covers targeted Lean repairs under Board Rule 9 when a real or closed-loop system falsifies a prediction or exposes a gap in the model's representation. The `L0` and `L1` layers are also open to reviewed mathematical revisions, including Rule 9 compression that derives existing laws from a more general one. [27 November governance reset](../sources/15-codex-theory-conversations/2026-11-27-governance-reset-and-universal-kernel-goals.md)

- **C1. Closed-loop SQLite WAL actuation latency:** Defines the maintenance trigger for landed track `empirical-closed-loop-2026-11-25` (`main` Rounds 1–2 through `dbed85180`, [`CRACK-REPORT.md`](../experiments/empirical-closed-loop/CRACK-REPORT.md) and [`RESULTS.md`](../experiments/empirical-closed-loop/RESULTS.md)): permits a surgical patch only if actuation-delay or stale-snapshot serialization cracks falsify current cadence/serialization hypotheses.
- **C2. AgentDojo `G2` fiber split:** Concrete tool-use / observation-fiber viability splits exposing unmodeled observational or anti-gaming cracks against `ObservationalFidelity` and `PerformativeRecognition`.
- **C3. `LA2` stepwise persistence:** Stepwise vs. whole-run persistence cracks in trained learners (`BECOMING-WORKBOARD.md` `AJ`/`LA2`).
- **C4. `LA4` multi-step `L1` compounding & common-mode drift:** Multi-step drain compounding and correlated common-mode judge/policy drift ([`experiments/drain-beyond-the-reward/DESIGN.md`](../experiments/drain-beyond-the-reward/DESIGN.md)).

#### Ranked Open-Item Mapping (`08-METHOD.md#open-items-ranked` Items 1–12)

| # | `08 §12` Open Item | Class in `08 §12` | Primary Freeze Bucket | Bucket Entry IDs |
|---:|---|---|---|---|
| 1 | One base, and the theorems over every law of exchange | further proof | `deferred_post_v1` | `B4`, `B5` |
| 2 | One evaluative chain | further proof | `deferred_post_v1` | `B6` |
| 3 | How evaluation forms within the unfolding | further proof | `deferred_post_v1` | `B6` |
| 4 | The alignment direction on the spine | philosophical | `outside_lean_by_theorem` | `A1`, `A2` |
| 5 | What widening compares | further proof | `deferred_post_v1` | `B6` |
| 6 | Amounts that may be dense | further proof | `deferred_post_v1` | `B3` |
| 7 | Which law holds, and how a member's law comes about | further proof | `deferred_post_v1` | `B6` |
| 8 | Identity from continuity, not naming | further proof | `deferred_post_v1` | `B6` |
| 9 | Evolution's selection term | further proof | `deferred_post_v1` | `B6` |
| 10 | What a rise draws from beyond | further proof | `deferred_post_v1` | `B6` |
| 11 | The practical premises under the condition | further proof | `deferred_post_v1` | `B6` |
| 12 | How scope and order form | philosophical | `deferred_post_v1` (dynamical) / `outside_lean_by_theorem` (normative) | `B1`, `A2` |

### 5. Full Gate & Cross-Model Verification

Before the final freeze tag is cut:

- [`COVERAGE.json`](../theories/becoming/results/completion/COVERAGE.json) and [`COMPLETION.md`](../theories/becoming/results/completion/COMPLETION.md) report `0` findings across all seven criteria `K1`–`K7`.
- `python3 -B tools/research/check_foundation_freeze.py --strict-post-surgery` exits `0` with `base_invariants_ok: true` and `post_surgery_ready: true`.
- `python3 -B -O -m unittest tools/research/tests/test_foundation_freeze.py -v` passes with zero errors (written pre/post-surgery invariant so live-repo checks agree with `post_surgery_ready` rather than contradicting `--strict-post-surgery`).
- Full repository gate (`FULL=1 make gate`, run once at freeze completion rather than after each landing), link checks, strict record freshness, and independent cross-model read-only verification pass with zero credential findings (`gate.py secrets`), zero local-path leaks in authored or rendered public front docs, specs, source, and tests as `gate.py` checks them (independent `/Users/` scan excludes auto-generated `lean_steps.cache` / `lean_steps.reused` runner metadata inside live `*-verification.json` and retained `verification.json` receipts; historical session logs under `_process/research/` are preserved under Rule 5 and are not part of this bar), and full Rule 7 local-only compliance.

---

## Running the Machine Verifier

```bash
# Default mode: validates all base invariants and reports live post-surgery readiness accurately
python3 -B tools/research/check_foundation_freeze.py

# Strict post-surgery mode: exits 1 if any hollow firewall, unpromoted Part C gap, or surgery debt remains
python3 -B tools/research/check_foundation_freeze.py --strict-post-surgery

# Unit tests under Python -O (verifying zero assert-stripping dependence)
python3 -B -O -m unittest tools/research/tests/test_foundation_freeze.py -v
```

---

## Formal v1.0 Freeze Certification Snapshot (2026-12-09)

Certified atop converged `main @ 7795f5572a5c` (prior to `FRZ1`, `HC-TRAIN-233`, `leanprover/lean4:v4.30.0-rc2`) with zero deferred formalization or subtraction debt:

- **Tier A (0-Axiom Core Spine):** `becoming-verification.json` (`utc: 20261209T080937.195194Z`, `status: passed`, `core_compiles_from_prelude: true`) — **`625` closure modules / `602` core modules, `28,638` theorems, `40,793` declarations, `0` authored axioms, `0` sorry** (following `Joint Step C` `LegacyPrelude` retirement + `SUB3` Wave 2 `Becoming/Optimum.lean` 6-submodule split).
- **Tier B (Layered Periphery):** `periphery-manifest.json` reports **`139/139` active entries (`94` Mathlib + `45` non-Mathlib; `89` `L1-L3-constructive`, `33` `bridges-domain`, `12` `L2-continuous`, `4` `L3-operator`, `1` `L0-universal`), `0` stale receipts, `0` tampers owed, `0` SCC package cycles**, duplicate-theorem ratchets clean (`158/178` & `14/16`, `0` violations across `138` checked / `44` `Init`-only packages), plus standalone `formal/Dao/{Core,Analysis,Learning,Alignment}` (`DAO1`–`DAO3`, `check_architecture.py` exit `0`, `verify_sitop_wire_parity.py` `26/26`).
- **Tier C (Runtime, Audit & Corpus Gates):** `audit_final_form.py --strict-fronts` & `check_foundation_freeze.py --strict-post-surgery` both `ok: true` — **`700` runtime tests (`512` unit + `188` e2e), `37/37` papers PASS, `825` registered records, `223` active experiment directories (`176` registered trials in `TESTS.md`), `0` broken links, `0` front discrepancies, `0` DW hits**, and completion criteria `K1`–`K7` all met (`0` findings).
- **Explicit Scope & Boundary (`验 ⊭`, `独 ⊭`, Rule 2):** Post-formal empirical labs and live evaluations (`EMP1`) remain outside Formal v1.0 scope. Every formal result remains bounded by **`验 ⊭`** (finite observation never certifies future horizons), **`独 ⊭`** (`ParamIndep` dynamical non-entailment of normative choice or the step of invariance; explicit stance held in [`THEWAY.md`](../THEWAY.md)), and **`AGENTS.md` Rule 2** (`unmapped_yet` empirical falsifiability).
