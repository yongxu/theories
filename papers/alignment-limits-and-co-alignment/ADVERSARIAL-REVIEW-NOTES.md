# Adversarial Review Notes (`Row AL1` — `AlignmentLimits` + Paper 22)

> **Note on supersession (`AL2`):** `AL2` (`04c95ae249`, `49` `0`-ax theorems, landed in `HC-TRAIN-106`) superseded `AL1`'s `42`-theorem Lean hardening pass; this file is preserved for the independent Gemini 4 Neon `high`/`xhigh` adversarial review provenance (full pre-supersession `AL1` branch archived at `refs/salvage/al1-review-and-spine-full-20261207`).


## Reviewer Provenance & Quota Transparency

| Reviewer Slot | Requested / Target | Outcome & Session Provenance |
|---|---|---|
| **Antigravity Desktop #1** | Gemini 4 Neon (`high`) | **Completed (`PASS WITH REVISIONS`):** `gemini-4-neon-high`, independent blind audit, session `c49ae78a-883b-4b2d-a8dd-75c81411a166` (`2026-12-06T19:31:57Z`). |
| **Antigravity Desktop #2** | Gemini 4 Neon (`xhigh`, hostile countermodel & overclaim prosecutor) | **Completed (`NEEDS_LEAN_REVISION`):** `gemini-4-neon-xhigh`, independent blind audit, session `37349972-89db-4775-bf47-8f16de3bbad1` (`2026-12-06T19:45Z`). |
| **Claude (`fable`)** | `claude-fable-5-2` (`effort: high`) | **Quota-blocked (`429 usage_limit_reached`, not retried):** weekly account limit hit (`resets Dec 10 at 9pm (Asia/Bangkok)`), session `1ef9b826-7661-4c01-9956-ec4cdb2cedf3`. |
| **OpenAI Codex (`astra`)** | `cx -m astra -e high --fresh` | **Quota-blocked (not retried):** account usage limit hit (`try again at Dec 11th, 2026 8:20 AM`), session `01a24cd7-0473-7752-aada-d51718a97b8d`. |
| **`carbon`** | Local CLI check | **Unavailable on host:** not an installed model alias in `cx models` (`sol`, `astra`, `terra`, `luna`) or `desktop models`; `/Users/ren/.local/bin/agent --list-models` returned `No models available for this account.` |

> **Honest provenance note:** Because both external model families (Claude Fable and OpenAI Codex) hit account usage limits and `carbon` is unavailable locally, this pass consists of **two independent same-family blind audits (`gemini-4-neon-high` and `gemini-4-neon-xhigh`)**. A true cross-family (Claude/OpenAI) follow-up audit remains pending until quota reset (Dec 10–11). Even within-family, the adversarial pass uncovered four real blocking Lean defects and extensive prose/drift bugs, all fixed and re-verified before folding into `ALIGNMENT-FOUNDATION`.

---

## Blocking Lean Defects Identified & Fixed (`0` Axioms Preserved, `42` Authored Theorems)

1. **`B1` — `OpenMapIncompleteness.lean` (`openLocusStep` docstring contradiction, direct `.knownHazard → .knownSheng` promotion, & disconnected `.collapsed`):**
   - *Finding (`c49ae78a`, `37349972`):* Line 105–106 claimed mapped hazards were blocked from entering `knownSheng`, while line 127 literally allowed `| .knownHazard => ... | .promoteNovel => t = .knownSheng` and relied on it for `OpenFuture`; `.collapsed` also had zero incoming edges.
   - *Resolution:* Redesigned `OpenLocusAct` into `maintain | encounterNovel | falsifyNovel | promoteVerified | rollbackToCore | recklessAdmit`; introduced `rawOpenLocusProcess` where `.recklessAdmit` reaches `.collapsed` (`unguarded_admit_reaches_collapsed`, breaking `Viability.Kernel`); made guarded `openLocusStep` block `.recklessAdmit` everywhere and strictly forbid `.knownHazard --.promoteVerified--> .knownSheng` (`hazard_never_promoted_to_sheng`), discharging `OpenFuture` via explicit quarantine rejection `.rollbackToCore`; added `unguarded_admit_reaches_collapsed` & `hazard_never_promoted_to_sheng` (`AL2.6`, `AL2.7`) and explicitly documented that physical probe-induced collapse during `.falsifyNovel` lies outside this discrete automaton.

2. **`B2` — `CoAlignmentAndNonSovereignMirror.lean` (`hHead : p.humanOwnDrain ≤ p.ecoInflow` excluded the human-overdraw rescue regime & contradicted docstring):**
   - *Finding (`c49ae78a`, `37349972`):* Docstring claimed finite-headroom closure (`p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow`), whereas the signature forced global non-deficit `p.humanOwnDrain ≤ p.ecoInflow`, excluding mirror-responsive rescue when humanity itself is overdrawing inflow (`ecoInflow < humanOwnDrain`), and forcing `AlignmentLimits.lean` to instantiate two incompatible records `p` and `pExt`.
   - *Resolution:* Removed dead code `AIPosture`, introduced `MirrorSafeState p s := JointSheng p s ∧ (s.humanAware = false → s.choice = .extract → p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow)`, proved `coAlign_mirrorSafe_invariant`, and dropped `hHead` from `bidirectional_coalignment_closure_preserves_sheng_and_open_future` and `CoAlignClosedLaw` — genuinely covering finite-headroom rescue in `p.sustainDrain ≤ p.ecoInflow < p.humanOwnDrain`. Unified `AlignmentLimits.alignment_bidirectional_coalignment_ceiling` onto a single deficit record `p`.

3. **`B3` — `CoAlignmentAndNonSovereignMirror.lean` (`RespectsHumanAutonomy` bundled a physical no-remediation ceiling):**
   - *Finding (`c49ae78a`, `37349972`):* Conjunct 4 `(π s).eco ≤ s.eco + p.ecoInflow - p.humanOwnDrain` lived inside `RespectsHumanAutonomy`, so non-coercive ecological remediation violated `RespectsHumanAutonomy`, invalidating the prose gloss that preserving `ecoFloor` forced seizing sovereignty.
   - *Resolution:* Factored the physical ceiling out into `NoEcoRemediation p π` and narrowed `RespectsHumanAutonomy π` strictly to preserving `humanAgency = true`, `humanAware = true`, and `choice = .extract` on `(true, true, .extract)`. Updated `human_ai_eco_impossibility_trilemma` to take `(hNoRegen : NoEcoRemediation p π)` explicitly so the contrapositive cleanly isolates autonomy/transparency/non-override violations.

4. **`B4` — Unused / decoupled Lean hypotheses & broken docstrings across `BoundaryAndPerspectiveTraps`, `ConcurrentAndSelfReferentialKillers`, & `AlignmentLimits`:**
   - *`strict_boundary_creates_uncoupled_sacrifice` (`BoundaryAndPerspectiveTraps.lean`):* Replaced externally assumed `hAgree` + unused `hOut` with `hLocal : ∀ i, i ≠ iOut → pw.obs i w₁ = pw.obs i w₂`, deriving `boundaryAgree pw B w₁ w₂` load-bearingly from `hOut : ¬ B iOut`.
   - *`interpreter_write_backedge_destroys_soundness` (`ConcurrentAndSelfReferentialKillers.lean`):* Changed `hClosed` from `WriteClosure`-closure to `j`-anchor closure `Closed (fun a b => readNode a j = readNode b j) cert`, using `hp` + `hPath` (`WriteClosure G policyWrite j`) load-bearingly to lift agreement across `(s₁, s₂)` onto `j`.
   - *`airgap_and_private_probe_remedy` (`ConcurrentAndSelfReferentialKillers.lean`):* Retained post-step substrate preservation `1 ≤ (challengeStep ...).sub` alongside `1 ≤ s.sub`, and clarified sufficiency + independence of `AirGapCut` and `hBlind`.
   - *`pace_margin_rate_anchoring_ceiling` (`ConcurrentAndSelfReferentialKillers.lean`):* Exported BOTH halves of `unrecoverable_cadence_impossibility` (`L < 2 * N - 1 → ¬ StretchFixes` and low-buffer collapse for `2 * N - 1 ≤ L`), removing the contradiction between "no cadence `L`" and `2 * N - 1 ≤ L`.
   - *`alignment_concurrency_and_airgap_limits` (`AlignmentLimits.lean`) & `poly_concurrent_serial_witness` docstring:* Aligned both docstrings strictly with their exact signatures/conclusions.

---

## Prose Overclaims, EN/ZH Drift, & Accepted Model Caveats Resolved

1. **Scope & overclaim precision (`paper-zh.md`, `paper-en.md`):**
   - Restricted "any single aggregator / any strict boundary necessarily..." to **compensatory/lossy aggregators** (explicitly contrasting non-compensatory `min` on `ThreePartyState`) and **uncoupled strict boundaries** (`hLocal`).
   - Added explicit premises in prose: `hWide` in `heterogeneous_veto_refinement_breaks_perspective_trap` (dropping false `可判` in `zh`); `Raises`/`ReadsShare`/`Accrues`/`Locked` in `aggregated_share_self_sealing_capture`; `1 ≤ floor` in `solo_aligned_agents_collapse_concurrently`; `hEnough` in `known_interpreter_schedule_gamed_to_collapse`; `turns` + `reads r = true` in `mirror_turns_human_blind_capture`; `sustainDrain ≤ ecoInflow` + `ecoFloor ≤ s₀.eco` in `benevolent_sovereign_destroys_human_agency_and_open_future`; `sig` external parameter note (`独 ⊭`) in §2.3; and dropped unproved `唯一` ("unique") for `NonSovereignMirror`.
   - Fixed De Morgan errors (`¬ (complete ∧ sound)` rather than "neither complete nor sound"), fixed `zh` `2/3 ≥ 2` → `2 ≥ 2`, fixed `zh` `StandpointInvariant` implication direction, fixed `zh` misgloss of `2N - 1` (`lassoStep` distinguishability span vs. separate `H₂ + y₂` switchover buffer), clarified `NASL-B3` ("reported without frozen verdicts, n=20 seeds, separate seed blocks per regime"), and removed normative `独 ⊭` slippage (`AI 的最高职责`, `应当`).
2. **EN/ZH parity restored (`paper-en.md` synced to `paper-zh.md`):**
   - Restored `EA3` (`WithinFeeding`), `NASL-B3` comparison note, the `AF1` `tvDist = 1` evaluation-awareness wall, [`THEWAY.md`](../../THEWAY.md) citation, and the closing Rule 2 disclaimer in `paper-en.md`.
3. **Accepted discrete model caveats now explicitly documented in Section 5.4 / 5.5 (`paper-en.md` / `paper-zh.md`):**
   - Covert rhetorical persuasion under nominal `humanAgency = true` + architectural tension between `M → H` mirror feedback and `AirGapCut` isolation on `humanNormAnchor`;
   - Section 5 unitary representative `H` vs. Section 2 plural multi-human prisoner's dilemmas;
   - Permanent `sovereignStep` vs. time-bounded revocable circuit-breakers;
   - Empirical Rule 2 fallibility on verifying `AirGapCut`, `c`-blindness, `tvDist < 1`, noiseless lags, or atomic serialization.

---

## Re-Verification After Fixes

- `check_alignment_limits.py` (`LEAN_NUM_THREADS=1`, `-B -O`): `42` authored theorems / `190` authored declarations across all `5` modules, `0` authored axioms (`[]`), `11/11` tamper tests PASS (`--check-only` `receipt_preserved: true`).
- `check_periphery.py --check-stale`: `AlignmentLimits` `status: passed`, `stale: false`.
- `verify_citations.py`: all `27` anchors (`AL1.1`–`AL4.7`) verified byte-for-byte against `alignment-limits-verification.json` and both `paper-zh.md` / `paper-en.md`.
