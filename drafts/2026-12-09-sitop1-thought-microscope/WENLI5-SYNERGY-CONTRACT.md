# `SITOP1 × WENLI5` Synergy & Schema Alignment Contract

> **Scope & Epistemic Standing:** This contract specifies the exact bidirectional interface between `SITOP1` (`tools/thought_microscope/`) and `WENLI5` (`spec/slot_fiber_atlas.json`, `op=7` `wenli-fiber-ir-v1`, `op=8` `wenli-slot-dispatch-v1`), grounded in `Becoming.Kernel.*` and `daoli.semantic_compiler`. Neither system imports the other's runtime mutably: `SITOP1` ingests `WENLI5` schemas read-only via `tools/thought_microscope/wenli5_adapter.py`, preserving `E_S1_IMMUTABLE`, `E_FW2_BLOCK`, Rule 2 (`如` / `OPEN_LOCUS`), and `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 1. Exact `WENLI5` Schema Anchor (`wenli-slot-fiber-atlas-v1`)

`SITOP1` aligns 1-to-1 with `WENLI5`'s live JSON schemas without renaming or weakening any enum or firewall tag:

1. **Atlas (`spec/slot_fiber_atlas.json`, `schema_version: "wenli-slot-fiber-atlas-v1"` — 28 glyphs × 19 slots × 83 senses):**
   - `syntactic_slot_enum` (19 slots):
     `CondHead`, `RelPred`, `ExemplarHead`, `AdverbMod`, `TypeAnn`, `TransformTarget`, `BearerSlot`, `ProjField`, `AnaphorObj`, `SubjPredNom`, `ClauseJoin`, `ReflexiveSource`, `DeclHead`, `TacticHead`, `RegisterTag`, `ActionVerb`, `CarrierNoun`, `DomainOp`, `NormativeHead`.
   - `glyph_groups` (3 groups = 28 glyphs):
     - `structural_13`: `如以之为而所者于自则即乃故`
     - `content_10`: `生定观度量节衡界化行`
     - `cp1_fw2_5`: `当常用引反`
   - Per-glyph schema `glyphs[<g>]`:
     - `glyph`, `group`, `bare_fallback` (`"unmapped_yet:?op_<g>" | "meta_fork"`), `same_slot_meta_fork` (`true` iff `当` or `常`),
     - `senses`: `[{ slot, sense_id, stratum ("S1"|"S2"|"S3"|"U"), operator, desugar_kind, forbid_lean_anchors (true iff S3/U), lean_anchors ([] iff S3/U), example_zh }]`.
2. **Slot Dispatch (`op = 8`, `wenli-slot-dispatch-v1`):**
   - `tokens`: `[{ glyph, byte_offset, slot, status, sense_id, stratum, operator, desugar_kind, forbid_lean_anchors, locus, candidates }]`
   - `meta_forks`, `unmapped_loci`, `compounds_preserved`, `fw2_taint`,
   - `fiber_ir` (`op = 7`, `wenli-fiber-ir-v1`: `{ mode: {kind, level}, epistemic, fiber_kind, lue_guards, telescope }`).

---

## 2. Structural Projection: `WENLI5` → `SITOP1`

| `WENLI5` Construct | `SITOP1` Target (`tools/thought_microscope/calculus.py`) | Invariant Enforced |
|---|---|---|
| `sense.stratum` (`S1`/`S2`/`S3`/`U`) + `forbid_lean_anchors` + `lean_anchors` | `OperatorSpec.stratum` + `OperatorSpec.lean_anchors` | `validate_operator_firewall`: raises `E_FW2_BLOCK` if `S3`/`U` carries any anchor or dynamical mutation |
| `sense.operator` / `sense.sense_id` / `sense.desugar_kind` | `OperatorSpec.op_id` + `skins={"zh": ..., "en": ..., "sym": ...}` + `cluster ∈ {"化","形","关","合","界"}` | Script-agnostic `canonical_sha256` across `"zh"`, `"en"`, `"sym"` |
| `fiber_ir.epistemic` (`定 / 略 / 缺`) & `lue_guards` | `PreconditionChannel` (`satisfied` / `suspended_obligations` / `violated`) & `CoarsenSpec` | `LueV` horizon guards never upgrade into `S1` (`E_S1_IMMUTABLE`) |
| `unmapped_loci` / `bare_fallback = "unmapped_yet:?op_<g>"` | `OpenResidualChannel.unmapped_tokens` + `OPEN_LOCUS` | Rule 2 radical honesty: unknown/bare loci never silently coerce |
| `meta_forks` (`⟨F₁∥F₂⟩`) | `OperatorSpec.branch_expansions` + `SituationSpace.pending_polymorphisms` | Downstream context prunes branches → `StepDelta.info_gain.backward_disambiguations` |
| `compounds_preserved` | `OperatorSpec.idiom_delta: IdiomDelta` | Explicit `(literal_op_ids, extra_conditions, dropped_structure, added_effects, provenance)` |

---

## 3. Four Mandatory `WENLI5 × SITOP1` Synergy Cases

### Case 1: `DEFEATED_RU_PROSE_WALL` (`不如其寡也` / `如其願` + `"假如抓鐵索則穩。"`)

`如` illustrates why **slot-fiber dispatch** must coexist with **Rule 2 `OPEN_LOCUS` preservation**:

- In `spec/slot_fiber_atlas.json`, `如` carries **4 `S1` slotted senses**:
  1. `CondHead -> ru.cond_suppose` (e.g. `假如抓鐵索則穩。` → conditional supposition guard; maps to `PreconditionSpec` / conditional branch setup in `SITOP1`, keeping anchor `抓`'s `anchored/load_bearing/intact` obligations explicit if ungrounded),
  2. `RelPred -> ru.rel_sim` (e.g. `不如其寡也` → relational comparison / similarity operator under `关`/`形`),
  3. `ExemplarHead -> ru.exemplar_witness` (witness introduction),
  4. `AdverbMod -> ru.adv_fidelity` (e.g. `如其願` → modal/fidelity modifier; note `願`/`愿` keeps `S3` taint isolated when normative).
- **Bare `如` (no disambiguating slot):** `bare_fallback = "unmapped_yet:?op_如"`. `SITOP1` preserves `"如"` in `open_residual.unmapped_tokens` and leaves affected dimensions as `OPEN_LOCUS`, rather than guessing one of the 4 `S1` senses.
- **Anti-leakage law:** `如` is NEVER mutated by Traditional→Simplified normalization, and bare `如` NEVER emits a fake `S1` theorem or `FiberSplit` witness.

### Case 2: Compound `idiom_delta` & Stratum Separation (`所以 / 自然 / 众生 / 如实 / 生生(S3) / 生命(S1)`)

`WENLI5`'s `compounds_preserved` prevents destructive splitting of calibrated/idiomatic compounds (`E_IDIOM_SPLIT` in [`wenli_kernel.py`](../../daoli/semantic_compiler/wenli_kernel.py)), while `SITOP1` exposes the exact structural delta between the reified compound and its literal token chain via `IdiomDelta`:

- **`所以`, `自然`, `众生`, `如实` (`S1`/`S2`):**
  - Represented as reified operators carrying `IdiomDelta(literal_op_ids=(...), extra_conditions=(...), dropped_structure=(...), added_effects=(...), provenance=...)`.
  - Literal character composition alone (e.g. `所 + 以`, `自 + 然`, `如 + 实`) loses or distorts the compound's holistic relational role; `IdiomDelta` records both what literal parts were suppressed (`dropped_structure`) and what extra contextual assumptions (`extra_conditions`) or effects (`added_effects`) the compound introduces.
- **`生生` (`S3`, `独 ⊭`) vs `生命` (`S1`, `StructEdge` neutral):**
  - `生生` carries normative orientation (`Stratum.S3`, `forbid_lean_anchors = True`, `lean_anchors = ()`). Any attempt to attach `lean_anchors` or entail `S1`/`S2` dynamics from `生生` triggers `E_FW2_BLOCK`.
  - `生命` sits at `Stratum.S1` (neutral structural carrier in `spec/wenli_naming_tree.json`, never forcing normative `S3` entailment). Crossing `生命` (`S1`) → `生生` (`S3`) without explicit `S3` separation triggers `E_FW2_BLOCK`.

### Case 3: `当 / 常` Same-Slot `MetaFork` (`same_slot_meta_fork = true`)

Unlike glyphs disambiguated purely by syntactic slot, `当` and `常` exhibit **intra-slot polymorphism** (`same_slot_meta_fork == true` in `spec/slot_fiber_atlas.json`):

- **`当`:** splits between temporal/coincident (`S1`/`S2` factual coincidence) and normative obligation (`S3` `应当`, `lean_anchors = ()`, `FW2` guarded).
- **`常`:** splits between frequency/horizon invariant (`S2` `LueV` calibrated regularity, e.g. `常@频`) and eternal/structural constant (`S1` `常@恒`, `lean_anchors` allowed only in `S1`, subject to `验 ⊭` in empirical horizons).
- **Execution in `SITOP1`:**
  1. `wenli5_adapter.py` lowers a `WENLI5` `MetaFork ⟨F₁∥F₂⟩` on `当`/`常` into `OperatorSpec.branch_expansions` (one `BranchExpansion` per reading, with `PendingPolymorphism` registered in `SituationSpace`), while keeping `S3` candidate readings strictly isolated from `S1` `lean_anchors` (`E_FW2_BLOCK`).
  2. Subsequent operators in the trace either preserve both branches (`OPEN_LOCUS` / multi-world superposition) or prune incompatible worlds via `PreconditionSpec(mode="prune")`, causing `MicroscopeEngine` to emit `BackwardDisambiguation` in `StepDelta.info_gain.backward_disambiguations` pointing directly back to the `当`/`常` fork step.

### Case 4: `使` vs `观` and `MobiusTriCycle` (`¬ GlobalSection` in `P3`)

1. **`使` (Causative Intervention) vs `观` (Quotient Observation):**
   - `使` (analogous to `DoIntervene` in [`spec/wen_atoms.json`](../../spec/wen_atoms.json)) is a dynamical operator (`化` / `关`) carrying `effects` that mutate `Situation` state (`attrs`, `edges`, `resources`, `boundaries`), producing non-trivial `dynamics_changes` and `boundary_cuts`.
   - `观` (analogous to `View` / `CoarsenSpec`) projects state onto `views[observer_id][view_key]` without mutating underlying `resources`/`edges`. When `观` uses a `CoarsenSpec` that omits `unread_predicates`, `SITOP1` emits concrete `P1` `BlindnessWitness(w1_id, w2_id, shared_view, split_predicate)` witnesses (`Becoming.Kernel.Modal.FiberSplit`), while leaving bare nouns innocent.
2. **`MobiusTriCycle` (`∀` local gluing charts consistent, yet `¬ GlobalSection` in `P3`):**
   - Suppose three local contexts $(C_1, C_2, C_3)$ satisfy pairwise compatibility on two edges of a cycle (`C₁ ~ C₂`, `C₂ ~ C₃`) while twisting parity/orientation across the third overlap (`C₃ ≁ C₁`), or exhibit crossed survival orders across contexts (`live c a`, `¬ live c b`, `live d b`, `¬ live d a` as in [`Becoming.Kernel.Enriched.total_refutes_crossed_relations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean#L385-L391)).
   - In `SITOP1`, each local patch checks out individually, yet composing the cycle under `OperatorSpec.gluing_constraints` (`GluingConstraint` with `shared_interface_eq`, `cross_context_scalar_order`, or `joint_resource_balance`) yields:
     - `StepDelta.dynamics_changes.p3_gluing_status == "CONTRADICTION"`, and
     - explicit `GluingWitness(constraint_id, world_id, contexts, status="CONTRADICTION", detail=...)` proving obstruction to a global section (`¬ GlobalSection`).

---

## 4. Verification & Receipt Discipline

- Every composed trace across `WENLI5` + `SITOP1` produces deterministic canonical JSON (`canonical_json`) and script-invariant `canonical_sha256` across `"zh"`, `"en"`, and `"sym"` skins.
- Every trace and isomorphism report unconditionally carries `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
- Zero floats (`float` literals or runtime `float` values) and zero bare `assert` statements (`python3 -B -O` safe).
