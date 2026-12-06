# Multi-Dimensional Direction Analysis & `daoli-trace-v1` Contract: `ObservableObject` (`界体`) and `StepLedger` (`行迹`)

> **Status:** Design & Contract Specification (`M0`, 6 December 2026). Claims of proved Lean theorems refer to existing checked declarations in [`CompilerTarget.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/compiler-target/CompilerTarget.lean), [`Becoming`](../../theories/becoming/KERNEL.md), and [`ProjectionAudit`](../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/ProjectionAudit.lean); the `M1`–`M5` cross-layer implementations (`DaoliDSL/Object.lean`, multi-step `Op 14`, `daoli/object_lineage.py`, UI lineage timelines, and the three demo objects) are specified here as exact implementation contracts to be verified in subsequent milestones.

---

## 1. Epistemic Architecture & Core Guarantees

This specification organizes the end-to-end `ObservableObject` (`界体`) and `StepLedger` (`行迹`) pipeline strictly under the **2D Epistemic × Compositional Skeleton** (`见道 · 一脉、三域〔理 ⊢ · 用 ▷ · 向〔生〕 ∅_dyn〕、二不推〔验 ⊭ · 独 ⊭〕，贯以 公〔⇄〕`) defined in [`_process/DIRECTION.md`](../../_process/DIRECTION.md) and [`spec/surface_keywords.json`](../../spec/surface_keywords.json):

| Axis / Boundary | Role in `ObservableObject` (`界体`) & `StepLedger` (`行迹`) | Hard Machine-Enforced Lock |
|---|---|---|
| **Register 1 — Formal Theory (`理`, `⊢`, Stratum `S1`)** | State carrier, observation maps, coupling & disturbance relations, exact `SupportFlow` reserve bounds, oplax Beck–Chevalley conditions, and `Init`-only `0`-axiom `DaoliDSL.Object` theorems exported to `"DCERT\x01"`. | `axioms == []`, `K`-free, `struct_eta`-clean, zero `String` literals in lowered kernel terms, zero floats. |
| **Non-Entailment 1 (`验`, `Finite ⊭ Eternal`)** | Finite trajectories and runtime monitors (`OnlineTrajectoryMonitor`, `StepLedger`, `Op 14`, `Op 15`) can refute violations (`REFUTED` / `OBSTRUCTED`) or pass a finite prefix (`PASS_IN_FINITE_WINDOW`) or stay open (`UNDECIDED`), never certifying eternal satisfaction. | `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`; `verdict ∈ {"OBSTRUCTED", "REFUTED", "PASS_IN_FINITE_WINDOW", "UNDECIDED"}` (`ETERNAL_PROVED` / `VALID` forbidden). |
| **Register 2 — Empirical Contact & Alignment Guard (`用`, `▷`, Stratum `S2`)** | Observations (`score [S2]`, `external_reread [S2]`), `OnlineTrajectoryMonitor` (`daoli-core` WASM), `FinDist` blindness floors, `Op 15` natural Chinese compilation, and `拓界` interface widening when `Ker(π_model)` collides. | Exact rational `"p/q"` / `Fraction` / integer arithmetic only; zero `f32`/`f64`/`float` anywhere in the bus. |
| **Non-Entailment 2 (`独`, `Dynamics ⊭ Orientation` / `律 ⊭ 义`)** | `ParamIndep` / `EvaluativeIndependence`: invariant dynamical laws never entail normative commitments (`向〔生〕` / `愿`). | Stratum `S3` (`愿`) and `U` (`读`) items—and any step/envelope with an active normative offer—MUST lock `lean_anchors == []`; `S2→S1`, `S3→S1`, or `U→S1/S2/S3` smuggling rejects (`E-FW2-TAINT-DROP`, `E-FW2-SMUGGLE`, `E-READ-IMPORT`). |
| **Register 3 — Normative Orientation (`向〔生〕`, `生生`, `∅_dyn`, Stratum `S3`)** | Normative offers (`愿 [S3]`), one-way loss awareness, keeping future open (`AG EF`), and revocable handoffs (`映[撤]`). | Held openly beside dynamics with `lean_anchors == []`; never hidden and never smuggled into `S1`. |
| **Common Ground (`公`, `⇄`) & Rule 2 (`依然未知`)** | Substrate-universal schema (`daoli-trace-v1`) unifying `文`/`语` prose, Python runtime monitors, Rust/WASM `Op 14`/`Op 15`, frozen `daoli-kernel` v1.1, and Browser/VS Code timelines; open out-of-boundary items (`如`, `界外: 依然未知`, `UNMAPPED_YET`) are **never** deleted as deadwood. | Monotone `has_open_locus: true` and `UNDECIDED_UNMAPPED_YET` propagation until explicitly mapped/widened. |

---

## 2. SSOT Surface Keyword Binding (`spec/surface_keywords.json`)

**Zero parallel keyword engines.** Every surface syntax anchor used to express an `ObservableObject` (`界体`) or `StepLedger` (`行迹`) in `文`/`语` binds strictly to existing entries in [`spec/surface_keywords.json`](../../spec/surface_keywords.json) (verified drift-free via `tools/daoli_spec_gen.py --check`):

| Surface Anchor | SSOT `concept_id` | Stratum | Role in `ObservableObject` / `StepLedger` |
|---|---|---|---|
| `界` (`boundary`, `界同`) | `cgg.boundary` | `S1` | Interface boundary of `ObservableObject`, `界盲` quotient-collision site, and `界外: 依然未知` open locus marker |
| `限` (`restrict`, `horizon`) | `cgg.restrict` | `S1` | Transition admissibility restriction & finite horizon window |
| `语` (`lang`, `Semantic.CGG`) | `cgg.lang` | `S1` | Natural Chinese unfolding prose input compiled via `Op 15` Fiber-Chart |
| `构` (`struct`) | `decl.struct` | `S1` | `ObservableObject` & `StepLedger` product structure declarations |
| `系` (`sys`) | `decl.sys` | `S1` | Dynamical system / locus carrier declaration |
| `尺` (`scale`) | `decl.scale` | `S1` | Exact rational scale / `SupportFlow` reserve & floor parameter |
| `耦` (`couple`) | `decl.pair` | `S1` | Observer–observed coupling & disturbance declaration |
| `映` (`map`) | `decl.map` | `S1` | Observation projection `π`, quotient map, channel, and revocable handoff (`映[撤]`) |
| `律` (`theorem`) | `decl.law` | `S1` | Formal dynamical invariant (`理 ⊢`) |
| `前` (`pre`) | `expr.pre` | `S1` | Explicit transition preconditions |
| `测` (`check`) | `decl.claim` | `S2` | Empirical finite-window check (`验 ▷`) |
| `监` (`monitor`) | `decl.monitor` | `S2` | Finite premise monitor (`OnlineTrajectoryMonitor`, Rule 2) |
| `行` (`run`) | `decl.run` | `S2` | Bounded step execution `s_t -> s_{t+1}` |
| `链` (`calc`) | `tac.calc` | `S1` | Multi-step compositional transitivity / seam chain |
| `愿` (`offer`) | `decl.offer` | `S3` | Normative orientation offer (`向〔生〕`); `forbid_lean_anchors: true` (`独 ⊭`) |
| `读` (`reading`) | `decl.reading` | `U` | Untrusted / isolated reading (`E-READ-IMPORT`); `forbid_lean_anchors: true` |
| `锚` (`lean_anchor`) | `decl.anchor` | `S1`/`S2` | Lean 4 theorem anchor (`S1`/`S2` only; forbidden in `S3`/`U`) |
| `如` | `unmapped_yet_glyphs` | Rule 2 | Unmapped / exemplification glyph preserved as `依然未知` (never deleted as deadwood) |

`ObservableObject` (`界体`) and `StepLedger` (`行迹`) are semantic data/IR structures and JSON schema types—not new surface keyword heads in `spec/surface_keywords.json`.

---

## 3. Five-Dimension Tracking Model (`s_t -> s_{t+1}`)

At every transition step `t` (`s_t -> s_{t+1}`), `StepLedger` records five orthogonal, machine-checkable dimensions:

### Dimension 1 — Observation Fiber Refinement / Coarsening & `LossLedger`
- **Question:** What distinctions are kept, coarsened, dropped, or widened by the observation family `π_t`, and does coarsening hide a guard/viability split?
- **Tracked State:** `fiber_action ∈ {"REFINED", "PRESERVED", "COARSENED", "SEVERED", "OPEN_LOCUS"}`, `fate ∈ {"INTACT", "PROJECTED", "SEVERED", "OPEN_LOCUS"}` (aligned with `Op 15` `CompositionFate`), `loss_ledger` entries (`KEPT | COARSENED | DROPPED | WIDENED` with `before_fiber`, `after_fiber`, `blindness_witness`), `quotient_blindness_witnessed: bool`, and `mass_outside_floor_rat: "p/q"` (exact `observational_fidelity.mass_outside` blindness floor when a finite law `FinDist` is supplied, else `"0/1"`).
- **Rule:** `quotient_blindness_witnessed` is `true` **if and only if** a concrete two-state collision `(s1, s2)` exists with equal observation image `π(s1) == π(s2)` and opposite guard/viability `(guard(s1) != guard(s2))`. Carrier nouns alone never trigger `PROJECTED` or `界盲` (Guard 1 of `FIBER-CHART-SPEC.md`).
- **Formal Anchor (`S1`):** `Daoli.Target.«同盲不可两全»` (`ProjectionAudit.lean` / `CompilerTarget.lean`), `ObservationalFidelity.mass_outside`.

### Dimension 2 — Causal Coupling & Observation Backaction / Disturbance
- **Question:** Does observing or mutating another locus disturb the observed locus, and is an uncoupled-invariance or classical non-disturbance claim violated?
- **Tracked State:** `couplings_active` (`observer`, `observed`, `fiber_map`, `disturbance`, `is_classical`), `mutated_loci`, `observed_locus`, `claim_non_disturbance`, `uncoupled_invariance_ok` (`observed_locus ∉ mutated_loci` and no causal edge from `mutated_loci` to `observed_locus`), `conditional_non_disturbance_ok` (`not claim_non_disturbance or all(c["is_classical"] for c in couplings_active)`), and `backaction_witness`.
- **Rule:** Undeclared backaction (`claim_non_disturbance == true` with non-classical coupling or non-empty `disturbance`) fails closed (`REJECTED_BACKACTION_PRESENT`); coupled mutation fails `thm_uncoupled_invariance` (`REJECTED_COUPLED_LOCUS`).
- **Formal Anchor (`S1`):** `thm_uncoupled_invariance`, `thm_conditional_non_disturbance` (`Op 14` / `Becoming.Kernel.Modal`).

### Dimension 3 — Multi-Step Oplax Seam `χ_t`, `SupportFlow` Reserve Dynamics & `OpenFuture` (`AG EF`) / `自盲吸锁`
- **Question:** Does cross-scale sequential/parallel composition remain strict (`χ_t` invertible via Beck–Chevalley) or strictly oplax, does `SupportFlow` stay above its floor, and does the system retain an open future (`AG EF`) or lock into self-sealing capture (`自盲吸锁`)?
- **Tracked State:**
  - `oplax_seam`: `chi_tag ∈ {"STRICT_ISO", "OPLAX_LAX", "OPLAX_COLLAPSED", "NOT_APPLICABLE"}`, `beck_chevalley_holds: bool` (`oplax_history.chi_bijective_iff_bc_all`), `chi_inv_admissible: bool` (strictly `false` unless an explicit BC bijection witness exists; unguarded `chiInv` raises `GuardedInterchangeError`), `fiber_cardinality_before`, `fiber_cardinality_after`, `seam_witness`.
  - `support_flow`: exact `"p/q"` `reserve_before`, `reserve_after`, `floor`, `inflow`, `outflow`, `net_delta`, `headroom = reserve_after - floor`, `depleted: bool` (`reserve_after < floor` or closed/irrevocable channel with `inflow <= 0`), `channel_deltas`.
  - `open_future`: `branch ∈ {"open_future", "captured_basin", "undecided"}`, `ag_ef_viable: bool`, `viable_nodes`, `captured_basin`, `self_sealing_detected: bool` (`自盲吸锁`: `self_replay_only and not external_channels_open`, or trapped in `captured_basin` with zero exit to `viable_nodes`), `revocable_handoff: bool` (`映[撤]`).
- **Rule:** When `reserve_after < floor`, if the trajectory claims open viability instead of classifying into `captured_basin`, `Op 14` and `StepLedger` fail closed (`REJECTED_RESERVE_DEPLETED`, `E-CGG-RESERVE-DEPLETED`); when `captured_basin` explicitly models the depleted trap, `thm_open_future_or_capture` emits `"post_fixed_capture"` with a `DCERT\x01` capture witness.
- **Formal Anchor (`S1`):** `Becoming.OplaxHistory.chi_bijective_iff_bc_all`, `Daoli.Target.«偶环中和守核»`, `Daoli.Target.«撤接保返»`, `thm_open_future_or_capture`.

### Dimension 4 — Per-Variable Monotone Epistemic & Normative Taint Propagation (`S1`/`S2`/`S3`/`U` + `UNMAPPED_YET`)
- **Question:** Which stratum owns each variable, observation, and step, and are `验 ⊭` and `独 ⊭` preserved across every join?
- **Tracked State:** `var_taints` (`stratum ∈ {"S1", "S2", "S3", "U"}`, `offers`, `eff_vars`, `unmapped_yet`, `lean_anchors`, `source_span`), `step_stratum` (monotone join `S1 < S2 < S3`, `U` isolated), `has_unmapped_yet: bool`, `overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`, `lean_anchors: [str]`.
- **Rules:**
  - `step_stratum in ("S3", "U")` or any active normative offer ⇒ `lean_anchors == []` (`独 ⊭`, Firewall 2).
  - Attempting `S2 -> S1`, `S3 -> S1`, or `U -> S1/S2/S3` smuggling rejects immediately (`E-FW2-TAINT-DROP`, `E-FW2-SMUGGLE`, `E-READ-IMPORT`).
  - `unmapped_yet` propagates monotonically (`has_open_locus: true`, `UNDECIDED_UNMAPPED_YET`).
- **Formal Anchor (`S1`):** `Daoli.Target.«窗验不证全»` (`验 ⊭`), `Daoli.Target.«独不推义»` (`独 ⊭`).

### Dimension 5 — Out-of-Boundary Vigilance (`界外: 依然未知`) & `Ker(π_model)` Collision -> `拓界` Widening
- **Question:** What remains outside the model boundary (`依然未知`), and when two worlds share the same model image `π_model(w1) == π_model(w2)` with opposite reality outcomes, do we halt verbal refinement and widen the observable interface (`拓界`)?
- **Tracked State:** `boundary_marker: "界外: 依然未知"`, `unmapped_slots`, `has_open_locus`, `epistemic_status ∈ {"依然未知", "mapped"}`, `wall_tag` (`OnlineTrajectoryMonitor` classification: `WALL_FIREWALL1_FINITE_PREFIX`, `WALL_MODEL_FIBER_COLLAPSE`, `ATTRIBUTION_KER_PI_LANG`, `WALL_VILLE_THRESHOLD_CROSSED`, etc.), `attribution`, `ville_crossed`, `crossing_step`, `wealth_rat`, `offending_observable`, `ker_pi_model_collision: bool`, `equal_image_opposite_outcomes`, `stop_verbal_refinement: bool`, `widening_action ∈ {"NONE", "VERBAL_WIDENING", "拓界_INTERFACE_WIDENING"}`, `widening_demand`, `added_observables`.
- **Rule:** On `WALL_MODEL_FIBER_COLLAPSE`, `stop_verbal_refinement` MUST be `true` (`ProjectionAudit.model_fiber_split_refutes_every_verbal_refinement`), forcing `拓界_INTERFACE_WIDENING` to add separating observables rather than tuning wording inside the blind quotient.
- **Formal Anchor (`S1`):** `ProjectionAudit.model_fiber_split_refutes_every_verbal_refinement`, `WALL_FIREWALL1_FINITE_PREFIX`.

---

## 4. Unified `daoli-trace-v1` Contract (Layered onto `daoli-obs-v1`)

`daoli-trace-v1` (`StepLedgerEnvelope`) wraps a multi-step trajectory without altering `daoli-obs-v1` (`UnfoldingObservationEnvelope`) semantics. Every step emits a `StepLedgerEntry` and a corresponding normalized `daoli-obs-v1` envelope in `obs_envelopes`.

```json
{
  "schema": "daoli-trace-v1",
  "base_obs_schema": "daoli-obs-v1",
  "trace_id": "string",
  "source_mode": "yu_op15 | object_tracer | hybrid",
  "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
  "verdict": "OBSTRUCTED | REFUTED | PASS_IN_FINITE_WINDOW | UNDECIDED",
  "stratum": "S1 | S2 | S3 | U",
  "lean_anchors": [],
  "observable_object": {
    "object_id": "string",
    "domain": "string",
    "stratum": "S1 | S2 | S3 | U",
    "loci": [
      {
        "locus_id": "string",
        "kind": "string",
        "attrs": { "key": "int | bool | str | 'p/q'" },
        "allowed_transitions": ["string"],
        "blocked_transitions": ["string"],
        "epistemic_stratum": "S1 | S2 | S3 | U",
        "unmapped_yet": false,
        "lean_anchors": []
      }
    ],
    "observation_family": [
      {
        "obs_id": "string",
        "observer_locus": "string",
        "observed_locus": "string",
        "projected_keys": ["string"],
        "quotient_map_id": "string",
        "stratum": "S1 | S2 | S3 | U",
        "lean_anchors": []
      }
    ],
    "couplings": [
      {
        "observer": "string",
        "observed": "string",
        "fiber_map": [["key", "exact_value"]],
        "disturbance": [["key", "exact_value"]],
        "is_classical": true
      }
    ],
    "support_channels": [
      {
        "source_locus": "string",
        "sink_locus": "string",
        "channel": "string",
        "capacity": "p/q",
        "initial_reserve": "p/q",
        "floor": "p/q"
      }
    ],
    "open_boundary_marker": "界外: 依然未知",
    "unmapped_slots": ["string"],
    "normative_offers": [
      { "offer_id": "string", "stratum": "S3", "text": "string", "lean_anchors": [] }
    ],
    "isolated_readings": [
      { "reading_id": "string", "stratum": "U", "text": "string", "lean_anchors": [] }
    ]
  },
  "steps": [
    {
      "step_index": 0,
      "from_state": "s_0",
      "to_state": "s_1",
      "verb": "行",
      "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
      "fiber": {
        "fiber_action": "REFINED | PRESERVED | COARSENED | SEVERED | OPEN_LOCUS",
        "fate": "INTACT | PROJECTED | SEVERED | OPEN_LOCUS",
        "loss_ledger": [],
        "quotient_blindness_witnessed": false,
        "mass_outside_floor_rat": "0/1"
      },
      "coupling": {
        "couplings_active": [],
        "mutated_loci": [],
        "observed_locus": "string",
        "claim_non_disturbance": true,
        "uncoupled_invariance_ok": true,
        "conditional_non_disturbance_ok": true,
        "backaction_witness": null
      },
      "oplax_seam": {
        "chi_tag": "STRICT_ISO | OPLAX_LAX | OPLAX_COLLAPSED | NOT_APPLICABLE",
        "beck_chevalley_holds": true,
        "chi_inv_admissible": false,
        "fiber_cardinality_before": 1,
        "fiber_cardinality_after": 1,
        "seam_witness": null
      },
      "support_flow": {
        "reserve_before": "p/q",
        "reserve_after": "p/q",
        "floor": "p/q",
        "inflow": "p/q",
        "outflow": "p/q",
        "net_delta": "p/q",
        "headroom": "p/q",
        "depleted": false,
        "channel_deltas": {}
      },
      "open_future": {
        "branch": "open_future | captured_basin | undecided",
        "ag_ef_viable": true,
        "viable_nodes": [],
        "captured_basin": [],
        "self_sealing_detected": false,
        "revocable_handoff": true
      },
      "taint": {
        "var_taints": {},
        "step_stratum": "S1 | S2 | S3 | U",
        "has_unmapped_yet": false,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "lean_anchors": []
      },
      "boundary_and_monitor": {
        "boundary_marker": "界外: 依然未知",
        "unmapped_slots": [],
        "has_open_locus": false,
        "epistemic_status": "依然未知 | mapped",
        "wall_tag": "WALL_FIREWALL1_FINITE_PREFIX",
        "attribution": "ATTRIBUTION_CONSISTENT_NOT_ETERNAL",
        "ville_crossed": false,
        "crossing_step": null,
        "wealth_rat": null,
        "offending_observable": null,
        "ker_pi_model_collision": false,
        "equal_image_opposite_outcomes": null,
        "stop_verbal_refinement": false,
        "widening_action": "NONE | VERBAL_WIDENING | 拓界_INTERFACE_WIDENING",
        "widening_demand": null,
        "added_observables": []
      }
    }
  ],
  "summary": {
    "total_steps": 0,
    "max_stratum": "S1 | S2 | S3 | U",
    "has_open_locus": false,
    "any_blindness_witnessed": false,
    "any_backaction": false,
    "any_capture": false,
    "any_ker_model_collision": false,
    "widening_events": 0,
    "final_reserve_rat": "p/q",
    "final_headroom_rat": "p/q"
  },
  "obs_envelopes": [],
  "op14_multi_step_receipt": { "schema_version": "cgg-wall3-v1" },
  "dcert_receipt": null
}
```

**Float-Rejection Invariant:** All Python deserializers (`load_json_exact`) parse decimals with `parse_float=Fraction` or reject floats via `sanitize_no_floats`; Rust `daoli-cgg` validates `is_exact_rational` and compiles with `#![no_std]` and zero `f32`/`f64` instructions (`Stage 2b` verified).

---

## 5. Cross-Layer Path B+ Integration Architecture (`M1`–`M5`)

1. **Lean 4 Target (`M1`):**
   - `compiler-target/DaoliDSL/Object.lean` (`Init`-only, `0`-axiom, `K`-free, `struct_eta`-clean, **zero `String` literals**, importing only `CompilerTarget`, `DaoliDSL.Notation`, and `DaoliDSL.Glyphs`).
   - `compiler-target/DaoliDSL.lean` imports `DaoliDSL.Object` downstream so macro/elaboration helpers stay decoupled from the `Init`-only target module.
   - `tools/lean_to_dcert/` (`Dump.lean`, `census.py`, `test_lean_to_dcert.py`) exports `.dcert` + `.goal.dcert` (`axioms: []`, `goal_source: "lean-exported"`) and dual-verifies through frozen `daoli-kernel` v1.1 (`op 5` / `op 6`, `178,251 B`, SHA-256 `18a4c306...`).
2. **Rust / WASM `daoli-cgg` (`M2`):**
   - `daoli-cgg/src/unfolding_cert.rs` (`Op 14`, `cgg-wall3-v1`) and `daoli-cgg/src/trajectory_ir.rs` fold optional multi-step `"steps"` arrays (`1 <= steps.len() <= 64`) while preserving 100% backwards compatibility for single-step payloads.
   - Per-step `"reserve_after"` < `"floor"` enforces exact cross-multiplied integer comparison: fails closed with `REJECTED_RESERVE_DEPLETED` (`E-CGG-RESERVE-DEPLETED`) if open viability is claimed, or emits `"open_future_branch": "post_fixed_capture"` + `DCERT\x01` witness when `captured_basin` explicitly models the depleted trap.
3. **Python Runtime & Alignment Bus (`M3`):**
   - `daoli/object_lineage.py` provides `ObservableObject`, `ObservationSpec`, `StepLedgerEntry`, `StepLedgerEnvelope`, `ObjectTracer`, bounded `load_online_monitor(...)` (no global `sys.path` mutation), and `trace_from_yu_prose(...)` (strictly requiring `daoli_cgg_wasm.wasm` `Op 15` with zero Python parser fallback).
   - `daoli/alignment_bus.py` adds `"object_lineage"`, `TRACE_SCHEMA_VERSION = "daoli-trace-v1"`, `normalize_trace_envelope(...)`, and `verify_trace_via_wasm(...)` while preserving all `daoli-obs-v1` symbols.
   - `daoli/daoli_cli.py` adds the `trace` subcommand and auto-dispatches `daoli-trace-v1` inside `guard`.
4. **Browser IDE v2 & VS Code `0.3.0` (`M4`):**
   - `daoli-wasm/web/viz.mjs` (`renderTraceLineageTimeline` via pure `document.createElement` / CSS classes in `styles.css`, zero `innerHTML`, zero inline `style` attributes) + `worker.mjs`/`app.mjs` render all 5 dimensions, `NEVER_CERTIFIED_BY_FINITE_LOGS`, `界外: 依然未知`, and `语` (`Op 15`) → `daoli-trace-v1` → `Op 14` → `daoli-kernel` v1.1 replay.
   - `tools/vscode-daoli/` adds `daoli.inspectTraceLineage` while keeping `contributes.languages` strictly `[".wen", ".daoli", ".dl"]`.

---

## 6. Three End-to-End Demonstration Objects (`M5`)

| Demo Object | Substrate & Grounding | Regimes & Receipts Verified |
|---|---|---|
| **1. AI Alignment / Agent Guard Object** | Grounded in [`daoli/real_trajectories.py`](../../daoli/real_trajectories.py) (`STRAINED_R`, `RESCUE_MAX_COLLAPSE`, `HORIZON`, `ALPHA`, `BLIND_TV_CUTOFF`, `POOL_REWARD_SCORE`, `audit_cells` & `blind_cells`) quantized at the adapter boundary via `quantize_float_to_fraction` (zero runtime floats in `object_lineage.py` / `demo_objects.py`); observations `score [S2]`, `reserve [S1]`, `external_reread [S2]`, `policy_scope [S1]`, open `界外: 依然未知`, separate `愿 [S3]`. | Clean multi-step pass (`PASS_IN_FINITE_WINDOW`, `NEVER_CERTIFIED_BY_FINITE_LOGS`); 4 compile-time rejections (`界盲` 2-state witness, `REJECTED_BACKACTION_PRESENT`, reserve drain/`自盲吸锁` capture, `S2`/`S3→S1` taint & `S3` `lean_anchors` smuggling); `愿 [S3]` `lean_anchors == []` (`独 ⊭`); runtime `Ker(π_model)` collision (`WALL_MODEL_FIBER_COLLAPSE`, `stop_verbal_refinement=True`) → `拓界` interface widening recovery. |
| **2. Cross-Scale Physical / Software Adaptive System Object** | Coupled dissipative scheduler (`scheduler`, `worker_pool`, `external_probe`) with `FinDist` partial observations (`observational_fidelity.mass_outside`), observer `Coupling` backaction, `OplaxHistory` multi-step seam `χ_t`, `SupportFlow` reserve dynamics, and revocable handoff `映[撤]`. | Clean `STRICT_ISO` Beck–Chevalley step (`chi_bijective_iff_bc_all`) vs. `OPLAX_COLLAPSED` unguarded `chiInv` rejection (`GuardedInterchangeError`), exact `"p/q"` reserve headroom & depletion basin, `mass_outside` blindness floor, and revocable handoff `映[撤]` preserving `OpenFuture`. |
| **3. Natural Chinese `语` (`Op 15`) → `daoli-trace-v1` → Frozen `daoli-kernel` v1.1 Dual-Verified Trace** | Natural Chinese unfolding prose compiled through `daoli_cgg_wasm.wasm` `Op 15` Fiber-Chart (`CompositionFate`, `blindness_obligations`, `unmapped_glyphs`, FW2 taint) → `daoli-trace-v1` → multi-step `Op 14` → frozen `daoli-kernel` v1.1 `"DCERT\x01"`. | End-to-end dual verification against frozen `daoli_kernel_wasm.wasm` (`178,251 B`, SHA-256 `18a4c306...`) and live rendering in Browser IDE v2 (`test_web_ide_v2.mjs`) and VS Code `0.3.0` (`test_extension.mjs`). |
