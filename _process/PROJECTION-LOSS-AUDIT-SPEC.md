# Projection-Loss, Discourse Turn-Seam & Situationality Audit Specification (`PRC3` · v1.1 Audit-Closed)

> **历史阶段计划/快照（非现行指令，2026-12-06 标注）：** 本文件保留作过程溯源与历史链接锚点，不代表当前方向或活跃约束。现行原则、方向与实时任务请看 [`AGENTS.md`](../AGENTS.md)、[`DIRECTION.md`](DIRECTION.md) 与 [协同看板](BECOMING-WORKBOARD.md)。

*3 December 2026 — Authorized by Ren ([verbatim source](../sources/15-codex-theory-conversations/2026-12-03-projection-loss-turn-seam-and-situationality.md)), Row `PRC3` (`_process/board/rows/PRC3.md`, strictly local per `AGENTS.md` Rule 7; hardened against all 13 `gpt-6.2-astra/high` adversarial audit findings).*

---

## 1. Core Architectural Principle

Whenever a dynamic structure is compressed into words or concise `文` ("讲道理"), a language projection $\pi_{\text{lang}} : X_{\text{full}} \to X_{\text{verbal}}$ abbreviates, coarsens, or drops premises, coupled variables, quantifier orders, thresholds, observation interfaces, and evaluative parameter slots into the fiber $\ker(\pi_{\text{lang}})$.

Instead of treating $X_{\text{verbal}}$ as informal prose detached from $X_{\text{full}}$, `PRC3` elevates the **paired triple** into a first-class formal and compiler object:

$$(X_{\text{full}},\; X_{\text{verbal}} = \pi_{\text{lang}}(X_{\text{full}}),\; \mathrm{Loss}(\pi_{\text{lang}}))$$

This applies `K1` (`Becoming.Kernel.Modal.agree_refutes_closed_cert`, `exactSummary_iff_fibers`, `widening_refines_separates`) reflectively to the act of verbalizing `道理` itself:

1. **Single Resolved Projection (`ResolvedProjection`):** Rendering, verbal fiber keys, premise ablation, turn auditing, and real-situation confrontation all derive from ONE resolved projection per `(X_full, profile)` (under `l2_lossless`, every declared variable enters the resolved verbal key and every premise resolves to `KEPT`; compact/prose profiles partition variables/premises deterministically via `KEPT | COARSENED | DROPPED | DEFAULT_FIXED | STRATUM_CROSSED`).
2. **Discourse & Turn (`转折`) Seam Audit:** Every multi-step chain requires unique step/turn IDs and exactly one directed turn per adjacent step pair `(steps[i] → steps[i+1])`. Every `转折` is bound to actual endpoint step claims, cleanly separating:
   - `SOUND_SEAM` (`SeamAligned` holds across the bounded carrier);
   - `SEAM_LEAK` (non-null end-to-end witness `pre₁ ∧ post₁ ∧ ¬ pre₂ ∧ ¬ post₂`, refuting both `SeamAligned` and `pre₁ → post₂`);
   - `SEAM_DEFICIT_ONLY` (non-null witness `post₁ ∧ ¬ pre₂` refuting `SeamAligned`, with no end-to-end `pre₁ ∧ ¬ post₂` witness on the bounded carrier);
   - `GENUINE_REGIME_TURN` (`StructuralTurn` / `OrderedThresholdTurn`, bound to opposite endpoint step claims across a formal gate/threshold flip on a shared verbal fiber);
   - `UNSCOPED_CONTRADICTION` (witnessed contradictory endpoint assertions on an inhabited fiber without a separating gate) vs. `TURN_EVIDENCE_UNDECIDED`;
   - `FIREWALL2_SMUGGLING_TURN` (`ParamIndep` dynamic-to-normative jump).
3. **Computable Situationality & Two-Projection Attribution:**
   - **Type I (Premise / Threshold Situational):** True individual-necessity premise ablation (`SEPARATING_ESSENTIAL` iff a same-resolved-verbal-fiber pair `(s₁, s₂)` satisfies ALL OTHER premises on both states while flipping the candidate premise and conclusion, matching `PRC1`'s `target_b.py`; duplicated premises are not falsely marked individually essential while the joint fiber split is still caught; benign drops yield `REDUNDANT_WITHIN_BOUND`, never eternal `VALID`).
   - **Type II (Crossed-Context Situational):** `Becoming.Kernel.Enriched.total_refutes_crossed_relations` — flattening crossed contexts into a context-free scalar ranking forces situational failure.
   - **Type III (Evaluative / Orientation Situational — Firewall 2):** AST-inferred stratum taint (`infer_expr_stratum`) forbids `S1` expressions from referencing higher-stratum variables without caller bypass flags, checks functional target well-definedness on `(d, v)`, preserves sparse unobserved cells without fabrication, and detects non-entailment whenever `law(d, v)` holds while `¬ target(d, v₀)` holds on the same dynamics `d` (even if `target` is false at every orientation).
   - **Two-Projection Attribution ($\pi_{\text{model}} : \text{World} \to X_{\text{full}}$ vs. $\pi_{\text{lang}} : X_{\text{full}} \to X_{\text{verbal}}$):**
     - `ATTRIBUTION_VISIBLE_PREMISE_MISMATCH`: a visible/kept premise fails on $\Sigma$;
     - `ATTRIBUTION_KER_PI_LANG`: all kept premises hold, while ≥ 1 hidden/dropped/coarsened premise in $\mathrm{Loss}(\pi_{\text{lang}})$ fails on $\Sigma$;
     - `ATTRIBUTION_MODEL_PREDICTED_FAILURE`: all formal premises hold and `model_holds == False` matching `real_holds == False` (model was not defeated);
     - `ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT`: all formal premises hold and `model_holds == True` yet `real_holds == False` (Firewall 1 defeat); the stronger impossibility claim (`model_fiber_split_refutes_every_verbal_refinement`) is asserted strictly when a 2-world model-fiber split (`model_fiber_split_witnessed: true`, equal model images with opposite `real_holds`) is supplied;
     - `ATTRIBUTION_CONSISTENT_NOT_ETERNAL`: consistent with $\Sigma$ (`⌈验⌉ ⊬ 永立`, never `VALID`).

---

## 2. Lean 4 `0`-Axiom Formal Core (`ProjectionAudit`)

Located under `experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/` (`5` modules, `Init`-only, strictly `0` axioms `[]` — zero `propext`, zero `Quot.sound`, zero `Classical.choice`, `set_option genInjectivity false` on all Prop-carrying structures):

| Module | Role & Flagship Theorems | Core Kernel Anchors (Board Rule 9) |
|---|---|---|
| `ProjectionAudit.Core` | `VerbalProjection`, `Situational`, `VerbalInvariant`, `verbalInvariant_iff_closed`, `situational_refutes_verbal_cert`, `situational_witnesses_dropped_diff`, constructive `exists_diff_fin_coord` / `situational_localizes_dropped_coord`, `paired_projection_verbalInvariant` (standalone reusable widening theorem), `widening_by_dropped_restores_exactness` (exporting `VerbalInvariant` directly), `benign_drop_preserves_verbalInvariant`, `ablation_split_certifies_situational` & `ablation_individual_necessity` (`OtherPrems`) | `Becoming.Kernel.Modal` (`Closed`, `factorizing_cert_iff_closed`, `agree_refutes_closed_cert`, `reads_off_iff_fibers`, `widening_refines_separates`) |
| `ProjectionAudit.SeamAndTurn` | `ReasoningStep`, `SeamAligned`, `composeStep`, `ChainAligned`, `chain_sound`, `SeamDeficit`, `SeamLeak`, `seamLeak_refutes_composition`, `seamLeak_compatible_with_verbal_match`, `StructuralTurn`, `structuralTurn_implies_situational`, `unscoped_contradictory_turn_refuted`, `orderedThresholdTurn` | `Becoming.Kernel.DissipativeOpen` (`OrderedScale`) |
| `ProjectionAudit.TwoProjections` | `two_projection_attribution_dichotomy`, `model_fiber_split_refutes_every_verbal_refinement`, `finite_audit_never_certifies_global_invariance`, `verbal_catalog_diagonal_unsaid`, `crossed_contexts_force_scalar_verbal_situational`, `evaluative_turn_smuggling_refuted` | `Becoming.FinitePrefixFirewall`, `Becoming.Kernel.Diagonal`, `Becoming.Kernel.Enriched`, `Becoming.Kernel.Modal` (`ParamIndep`) |
| `ProjectionAudit.Instances` | Concrete `0`-axiom witnesses: `k1_verbal_blindness_and_widening` (`K1`), `k7_competing_clocks_structural_turn` (`K7`), `k2_concurrent_seam_leak` (`K2`), `f2_value_smuggling_turn_witness` (Firewall 2) | `ConstructiveSynthesis.ReflectiveCapture.reflective_competing_clocks_iff` |
| `ProjectionAudit` | Umbrella export + `projection_audit_master_witnesses` | Re-exports all 4 submodules |

Verification: `check_projection_audit.py` (leaving shared `module_checker.py` untouched) runs strict import allowlist, `module_checker.py` declaration & axiom audit, AND per-module kernel environment enumeration across **all 5 modules** (`per_module_environment_audit`, every constant `axioms == []`), writing the 5-field standard receipt `projection-audit-verification.json`, guarded by `test_projection_audit_tampers.py` (`-B -O`). Registered across `lakefile.toml`, `lean-architecture.json`, and `periphery-manifest.json` passing `SH1`'s `test_lean_manifest_sync.py`.

---

## 3. Pure-ADT Runtime Engine & Stage -1 Differential Oracle (`wasm_pure: true`)

| Artifact | Purpose |
|---|---|
| `experiments/guarded-alignment-runtime/guarded_alignment/projection_audit.py` | Pure stdlib, frozen-ADT (`@dataclass(frozen=True, slots=True)`), zero-`assert` (`-O`-safe), zero-`float` (exact `Rat`/`Fraction`), zero-`eval`, zero-syscall engine with type-tagged canonical wire keys (`bool`/`rat`/`str` never collide), pre-evaluation AST validation, AST-inferred Firewall-2 taint, single `ResolvedProjection`, and injection-safe `0`-axiom `Fin N` Lean witness emitters. |
| `experiments/guarded-alignment-runtime/guarded_alignment/prc3_projection_audit_schema.json` | JSON Schema `urn:prc:projection-audit:v1` (`schema_id: "prc3-projection-audit-v1"`, `version: 1`, operator-specific `ExprNode` constraints, reconciled `RoleSlot` enum aligned with `PRC2` `RoleKind`/`RoleSlot`, XOR `wasm_pure`/`host_lean_only`). |
| `experiments/guarded-alignment-runtime/guarded_alignment/projection_audit_golden_v1.json` | `15` deterministic `wasm_pure: true` differential oracle cases (`PA01–PA10` including two-world `PA09` model-fiber split, plus `PA_T1–PA_T5` negative tamper guards). |
| `experiments/guarded-alignment-runtime/tests/test_projection_audit.py` | `-B -O` unit, schema-conformance, adversarial regression, and live Lean `v4.30.0-rc2` `0`-axiom witness compilation test suite. |

---

## 4. Harmonious Cross-Session Integration Contracts

`PRC3` maintains strict file-disjointness from `PRC1`, `PRC2`, `PRC4`, `FB1–FB4`, and `EA2` (`Board Rule 10`):

1. **With `PRC1` (`bac62706`):** Exact stratum tags (`S1/0ax`, `S1/Std3`, `S2`, `S2@V`, `S3`, `U`), 3-valued/strict verdicts (`REFUTED` exit `3`, `WITNESS_FOUND`/`UNDECIDED_BOUNDED`/`UNBOUNDED_DELEGATE_TO_LEAN` exit `0`, `COMPILE_ERROR:*`/`REJECTED_TAMPER:*` exit `4`, never `VALID`), and individual-necessity ablation labels (`SEPARATING_ESSENTIAL`, `REDUNDANT_WITHIN_BOUND`, `ABLATION_UNDECIDED`). Post-`PRC1` freeze, `tools/daoli.py audit-projection` wires cleanly as an additive ~15-line subcommand.
2. **With `PRC2` (`fd47cb26`, frozen `df08df5285`):** Aligned `RoleSlot` vocabulary (covering PRC2's directional slots plus `state`/`action`/`guard`/`reserve`/`threshold` projection roles), canonical `{"tag": "Rat", "num": "<str>", "den": "<str>"}` zero-float rationals, and uniform `schema_id` + `version` + XOR `wasm_pure`/`host_lean_only` wire envelope.
3. **With `PRC4` (`c330f9e0`, `daoli-wasm/`):** Stage -1 differential oracle `projection_audit_golden_v1.json` is directly ingestible by Node 23 / `daoli-core`; all `ProjectionAudit` theorems and auto-emitted `Fin N` witnesses replay in Lean `v4.30.0-rc2` with strictly `[]` axioms (`genInjectivity false`).
4. **With `HC1` (`7e9debfc`) & `SH1` (`b5b76f9172`):** Synced atop `HC-TRAIN-6A` (`b5b76f9172`) with 3-way `lakefile.toml` / `lean-architecture.json` / `periphery-manifest.json` registration passing `test_lean_manifest_sync.py` under `BECOMING_JOBS=1` / `GATE_JOBS=1`.
