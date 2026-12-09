# Compositional Situation-Refinement & Tri-Partition Lab (`WFB1` Phase 0)

- **Overall Certification (`验 ⊭` / `AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Track:** `WFB1` Phase 0 — Zero-external-dependency Python 3 prototype & pre-registered falsification suite
- **Static Hygiene:** Pure Python 3 stdlib only; `0` `ast.Assert` statements (`-B -O` safe); `0` `float` literals (exact discrete/integer/set lattice)
- **Frozen Manifest:** [`FROZEN_MANIFEST.json`](FROZEN_MANIFEST.json)

---

## 1. Implemented Architecture

1. **[`refinement_engine.py`](refinement_engine.py)** (Phase 1A zero-duplication facade re-exporting [`daoli/semantic_compiler/refinement.py`](../../daoli/semantic_compiler/refinement.py)):
   - `SituationCondition` refinement lattice: exact meet (`⊓` via `meet` / `&`), monotone narrowing (`⊑` via `refines` / `<=`), algebraic & semantic bottom-conflict detection (`⊥`), and exact integer/set pruning.
   - `SituationModel.check_fiber`: checks `ContextEq` vs `FiberSplit` vs `BottomConflict` across candidate worlds `Ω_σ`, returning fiberwise `CONTEXT_EQ` whenever cue-key groups do not split (`P1`), and emitting concrete witness pairs and splitting dimensions otherwise.
   - `ScopeGuard`: tracks `SafelyOmitted` background/frame slots under `σ`, invalidates and elevates them to `NeedsGuidance` (`SITUATION_SHIFT_INVALIDATION`) on any `σ -> σ'` shift that introduces a `FiberSplit` or lacks an invariance witness, and never silently demotes `NeedsGuidance -> SafelyOmitted` on a shift (`M5` / Lean `revalidateOnShift`, `探`-only resolution).
   - `analyze_tri_partition` & `inspect_sem_expr_underspecification`: first-class `(preserved, safely_omitted, needs_guidance)` analyzer explicitly enforcing:
     - per-slot structural underspecification checks even when `roles`/`args` are non-empty (`P4`, e.g. `抓` with only `agent` still flags `grasped_object` / `motion_freedom`), so `抓则稳` → `NEEDS_GUIDANCE`, NEVER `INTACT` (even in a degenerate 1-world situation);
     - emergent compositional split (two individually `ContextEq` clauses with caller-supplied `local_frame_condition` frames whose composition splits a fiber in `σ`; under shared scope `local_frame_condition=None`, `no_emergent_split_under_shared_scope` holds) → `NEEDS_GUIDANCE`;
     - false specificity / over-constraining conflict (`⊥`, algebraic or semantic, including `[3,3] \ {3} == ⊥` and tightened `refines`) → `CONFLICT_BOTTOM`;
     - atomic routing of `unmapped_yet` (`如`) and non-compositional `idiom_drift` (`东西`, `马上`, `左右`, `所以`, `自然`, `众生`, `燃可燃`, `五阴`, etc.) to `NeedsGuidance` / `OPEN_LOCUS` without character splitting or "dead character" labeling;
     - `FW2` (`独 ⊭`) isolation catching normative/evaluative smuggling (`当`/`应`/`宜`/`勿` etc.);
     - `analyze_sem_expr_tri_partition` preservation of `needs_guidance:`-prefixed premises and explicit `invariance_witnesses` requirement before routing `redundant_premises` to `SafelyOmitted`.
   - `resolve_guidance`: monotonically supplies live guidance (`C_new = C_old ⊓ C_guid ⊑ C_old`), verifying both condition narrowing and bucket monotonicity (`monotone_narrowing_verified=False` on any silent `略 -> 缺` or `-> ⊥` regression, `P3`), and requiring explicit `verified_replacements` with provenance to move `unmapped_yet` entries into `Preserved` (`P2`, ignoring deprecated `mark_resolved_unmapped`).
   - `validate_and_load_basis_table`: loads `@basis-architect`'s `basis_table.json` (`schema_version = "wen-finite-basis-v1"`, `34` `B_0` primitives across `C1_he`, `C2_dong`, `C3_mingque`, `C4_shoujie`, `12` macro expansions, `431` legacy contractions), rejecting missing `如`, dead-character labels, or `S3`/`U` `lean_anchors` smuggling.

---

## 2. Pre-Registered Scenarios (`12 / 12 PASS`)

| ID | Category | Scenario | Outcome | Observed Verdict |
|---|---|---|---|---|
| `S01` | `(a)` Underspecification | `抓则稳` known-glyph structural underspecification | `PASS` | `NEEDS_GUIDANCE` (`FiberSplit`, `grasped_object`, `motion_freedom`; NEVER `INTACT`) |
| `S02` | `(a)` Framed control | `急抓固定栏杆，则稳` (`handrail ⊓ blocked`) | `PASS` | `INTACT` (`ContextEq`, `NEVER_CERTIFIED_BY_FINITE_LOGS`) |
| `S03` | `(b)` Situation shift | Two-Lakes / fishery (`σ_1` isolated → `σ_2` coupled 70t mussel floor) | `PASS` | `σ_1` `INTACT` (`SafelyOmitted`) → `σ_2` `NEEDS_GUIDANCE` (`downstream_mussel_bed` elevated) |
| `S04` | `(b)` Situation shift | Rail-only `σ_1` → rail-vs-chick `σ_2` | `PASS` | `σ_1` `INTACT` → `σ_2` `NEEDS_GUIDANCE` (`grasped_object` elevated) |
| `S05` | `(c)` Emergent split | Two individually `ContextEq` boat clauses composed (`合`) | `PASS` | `emergent_compositional_split=True`, `NEEDS_GUIDANCE` on `lake_renewal_regime` |
| `S06` | `(d)` Conflict `⊥` | Algebraic (`blocked ⊓ free`) & semantic (`chick ⊓ structural_anchor`) | `PASS` | `CONFLICT_BOTTOM` (`is_bottom=True` / `Ext_σ=∅`) |
| `S07` | `(e)` Monotone guidance | Live guidance on `抓则稳` (`handrail`, `blocked`) with `ambient_wind` | `PASS` | `grasped_object`, `motion_freedom -> Preserved`; `ambient_wind -> SafelyOmitted`; `monotone=True` |
| `S08` | `(f)` Rule 2 `unmapped_yet` | `如是观之` (`如` atomic protection) | `PASS` | `OPEN_LOCUS` (`unmapped_yet:如` preserved, never dead) |
| `S09` | `(f)` Atomic `idiom_drift` | `东西所以然` protected atomically, then atomically calibrated | `PASS` | `OPEN_LOCUS` (no `东+西` split); atomic calibration clears `idiom_drift:东西`, `idiom_drift:所以` |
| `S10` | `(g)` Blind-trial wall | Read-only `ZL-10-001` (`blind_trial_receipt.json`) | `PASS` | `OPEN_LOCUS` (`如` + `燃可燃`/`五阴` + FW2 `应`; `14` loci standalone, `8` with `basis_table.json`) |
| `S11` | `(g)` Blind-trial wall | Read-only `WZ5-0459` & `ZL-10-008` (`blind_trial_receipt.json`) | `PASS` | `OPEN_LOCUS` (`东西` atomic without `东` split; `如` + `兔/角/龟/毛` OOV) |
| `S12` | `(g)` Blind-trial wall | Read-only `ZL-10-012` & `ZL-10-032` (`blind_trial_receipt.json`) | `PASS` | `OPEN_LOCUS` (FW2 `当`/`应` smuggling + `可燃` + OOV) |

---

## 3. Honest Failure Boundaries (`验 ⊭`, `独 ⊭`, Rule 2)

1. **`验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`):** Even `S02` and `S07` (`fate = INTACT` under `σ`) remain strictly bounded to the tested finite worlds `Ω_σ`. As `S03` and `S04` demonstrate, an unmodeled coupling or new referent (`σ_1 -> σ_2`) immediately invalidates previously `SafelyOmitted` assumptions.
2. **`独 ⊭` (`FW2` Boundary):** Normative/evaluative modals (`应`, `当`, `宜`, `勿`) appearing in classical analytical passages (`ZL-10-001`, `ZL-10-012`, `ZL-10-032`) cannot be promoted into `S1` dynamical entailments; the engine routes them to `NeedsGuidance` / `OPEN_LOCUS` (`FW2_NORMATIVE_SMUGGLING`).
3. **Finite Static Cue Walls (from `experiments/strong-character-blind-trial/`):**
   - `如` (`129 / 129` occurrences in the blind trial) and doctrinal OOV vocabulary (`兔/角/龟/毛`, `纬/经/伸/展`) remain `unmapped_yet` (`OPEN_LOCUS`) rather than fabricated guesses.
   - Multi-character compounds (`东西`, `所以`, `燃可燃`, `可燃`, `五阴`) cannot be decoded by character-level composition and stay atomic `OPEN_LOCUS` until calibrated in live situation guidance.
   - Even loading the full `34`-primitive / `455`-contracted `basis_table.json` vocabulary reduces `ZL-10-001` open loci from `14` to `8`, yet faithfully preserves `OPEN_LOCUS` rather than forcing a brittle parse.

---

## 4. Verification & Frozen Manifest Digests

- `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/wen-finite-basis-lab -v` → **`Ran 17 tests` (`OK`, `0` skipped, `0` warnings)**
- `PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wen-finite-basis-lab/freeze_and_verify.py verify` → **`VERIFY_OK: 4 frozen SHA-256 files verified, 12/12 pre-registered scenarios PASS, certification=NEVER_CERTIFIED_BY_FINITE_LOGS`**
- Frozen SHA-256 digests (`FROZEN_MANIFEST.json`):
  - `refinement_engine.py`: `f7dbd1ed6e95beadc0b294e050f21cfb567c1f5e0421f9cefff12020f6661961`
  - `scenarios.py`: `864406d7495b51070c39d75671980bd25a1d140db78fd340be5b7f60649e8839`
  - `test_wen_finite_basis_lab.py`: `3b57a80ce49f3d10b1e90bf41066ac8ba5603b61f208d4ec6746310ca416801c`
  - `freeze_and_verify.py`: `b7d23ea4b00739247af2e00639c06bf25c40c4d18d8e17d0b69b828c7d26835f`
  - Read-only upstream `experiments/strong-character-blind-trial/results/blind_trial_receipt.json`: `f7f7272a0eb54b6cf07215bca6da9ba5906f43ddbb1f4542a44a00a45810456c`
