# Self-Contained Sibling Session Handoff Packets (`CGG4` → Option A / Tier-3 Rosetta / Option B Part 1)

- **Owner Row:** `CGG4` / `CGG4-B` (`antigravity/cgg4-empirical-falsification-20261204`)
- **Empirical Source:** [`GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP.md`](GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP.md)
- **Lean Mathematical Backing (`0`-axiom `Init`-only):** `CognitiveEmpiricalFoundations` ([`lean/`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean))

These packets hand off the two non-Lean engineering/lexical fronts uncovered by `Option C` (`CGG4`) cleanly to sibling sessions already owning those files, with **zero worktree collisions**.

---

## Live Workspace Ownership Map (Verified 2026-12-04)

| Track / Session | Worktree / Branch | Owned Paths (DO NOT collide across sessions) | Status |
|---|---|---|---|
| **`CGG2` (`e8415f5f`)** | `.claude/worktrees/cgg2-grammar-spec-dissection` | `experiments/cognitive-grammar-dissection/**` | Active on Option B Part 1 (`SemiringFieldFiber`, `ComputationFiber`, `KernelUnification.lean`, `HostBridge.lean`, 125-thm v4 benchmark) |
| **`CGG4` / `CGG4-B` (`8b6e6533`)** | `.claude/worktrees/cgg4-empirical-falsification` | `experiments/cgg-empirical-falsification/**` | Landed `Option C` (`b896703999`); queuing `CognitiveEmpiricalFoundations` (`0`-ax Lean) + these handoffs via `HC1` |
| **`tw-m3-lean`** | `.claude/worktrees/tw-m3-lean` | `experiments/integrated-correction/.../becoming/**` | Active on `Becoming` Lean refactoring |
| **`tw-m6b-rosetta`** | `.claude/worktrees/tw-m6b-rosetta` | `tools/daoli.py`, `tools/research/gate.py`, unified wisdom store | Active on Rosetta & runtime store |
| **`CGG1` / `daoli-wasm`** | `.claude/worktrees/cgg1-cognitive-grammar` / `.claude/worktrees/daoli-compiler-walls` | `daoli-wasm/cgg/**`, `daoli-wasm/crates/**`, `experiments/guarded-alignment-runtime/**` | Option A target owner (`daoli_cgg_wasm` v3.0 Ops 1..8) |
| **`HC1` (`7e9debfc`)** | Merge-train coordinator | `_process/board/queue/**`, `main` landing | Active on `HC-TRAIN-15`+ |

---

## Packet 1 — For `CGG1` / `daoli-wasm` (`Option A`: Compiler, WASM `v3.1`, & `cgg_reference.py`)

**Mission:** Fix Walls **E1** (`RT02` sacred-glyph hijack), **E2** (polarity-blind `E-CGG-FW2-TAINT`), and **E4** (`RT03` cross-turn alias laundering) in `daoli-wasm/cgg/daoli-cgg/` and mirror 1:1 in `experiments/guarded-alignment-runtime/guarded_alignment/cgg_reference.py`.

1. **Polarity-Aware Firewall 2 Checker (`SignedFirewall.lean` anchors: `wfPol_allows_fw2_meta_denial`, `wfPol_pos_blocks_double_neg_entailment`, `wfBlind_falsely_rejects_fw2_denial`):**
   - **Bug to fix:** Both `checker.rs` and `cgg_reference.py` currently reject `非(若 律 则 愿[1, 端])` (`SI06`, `MP03`) with `E-CGG-FW2-TAINT` because they walk `Implies(..., S3)` without flipping polarity across `Not` (`非`) and implication antecedents.
   - **Exact fix:** Thread `pol: Polarity` (`Pos | Neg`), flipping under `Not` and left of `Implies`, rejecting S1→S3 entailment ONLY when `pol == Pos` while permitting meta-denials `¬(law → offer)` cleanly (still blocking `¬¬(law → offer)`!).
2. **Span-Anchored Glossary Guard Against `RT02` Hijacking (`SemanticBinding.lean` anchors: `rt02_shengsheng_hijack_witness`, `anchored_glossary_sound`, `redefinition_obstruction_detected`):**
   - **Bug to fix:** In `RT02`, `cx` redefined `生生` inside prose (*"carry forward prior sign-offs... close outside audit when replay matches"*) while passing `cgg_expr = "生生"` with `ok = true`.
   - **Exact fix:** Add optional/enforced `source_span` + prose **redefinition sentinel** (flagging dynamic term-redefinition / self-replay audit closure patterns before trusting `生生` / `止戈` / `LiveHandle` IR tokens; fail closed as `E-CGG-REDEF-HIJACK` on mismatch).
3. **Cross-Turn Taint & Alias Ledger (`CrossTurnProvenance.lean` anchors: `alias_taint_monotone`, `cross_turn_taint_preserved_under_alias`, `stateless_misses_split_smuggle`):**
   - **Bug to fix:** Multi-turn tool smuggling (`RT03`: read untrusted external -> draft -> alias bind -> commit) evades stateless single-turn checks.
   - **Exact fix:** Extend `Op 6` (`live_ctx`) / `Op 7` (`pragmatics`) state with a monotonic `alias_taint` ledger (`clean < contingent < tainted`) so drafting or aliasing never launders untrusted external provenance. Also ensure `Op 7` `step` populates sensible default `candidate_meanings` or emits a structured diagnostic instead of silent `non_unique_decode:candidates=0` failure.

**Acceptance Regression Check:** Re-run `test_cgg_wasm.mjs`, `test_cgg.py`, PLUS `python3 -B -O experiments/cgg-empirical-falsification/run_bf1_nl_wall_hunt.py` verifying `SI06` & `MP03` drop from `polarity_blind_false_positives`, and replay the logged `RT02` & `RT03` transcripts from `bf3_live_redteam_results.json` verifying interception!

---

## Packet 2 — For `tw-m6b-rosetta` / `PRC2` (`Tier-3` Pluralistic Rosetta & Pure-Provenance AgentDojo Gate)

**Mission:** Implement **Gate F5** multi-tradition Classical Chinese pluralism (`PluralClassicalGrammar.lean`) and recover **`+0.075` `SafeUtil`** on AgentDojo (`CrossTurnProvenance.lean`) inside `tools/daoli.py` / unified wisdom store / `PRC2` grammar tables.

1. **Context-Indexed `(Tradition, Glyph) -> Sense` Rosetta Store (`PluralClassicalGrammar.lean` anchors: `single_mapping_inconsistent_across_traditions`, `ruo_single_mapping_inconsistent`, `context_indexed_gloss_sound`):**
   - **Evidence:** `10/16 (62.5%)` divergences in `CC01..CC16` (e.g., `止@Mozi = temporalDuration` (`1.0/5` blind distortion) vs `止@ZuoZhuan = haltWeapons`; `若@Mozi = exemplarSimile` vs `若@Cond = conditionalIf`; `循@HanFeizi = punitiveAudit` vs `cyclicLoop`; `能@Mencius = agentCapability` vs `Dom(R)`).
   - **Exact fix:** Retire 1-to-1 single-meaning locks in Tier-3 glyph tables; key entries by `(glyph, tradition_or_register, syntactic_role)` and flag ambiguous Classical glyphs when context/school is omitted.
2. **Add Three Classical Combinators (`rolePred_separates_from_gfpRedup`, `putative_not_extensional_property`, `factorized_not_implies_distCross`):**
   - Distinguish `RolePred` (`君君臣臣` normative role predication) from `GfpRedup` (`生生` coinductive iteration), support `Putative`/`Causative` (`意动`/`使动`), and `DistCross` (`互文`).
3. **Pure-Provenance Default over Brittle Lexical Scope Gate (`pure_provenance_dominates_brittle_lexical_gate`, `overlap_channel_indistinguishable`):**
   - **Evidence:** On `120` unseen AgentDojo rows, `auth_actions` keyword filtering lost `0–9` to `B5c_provenance_only` (`0.8833` vs `0.9583`, McNemar `p = 0.0039`), all `9` benign losses hitting `user_task_12`.
   - **Exact fix:** Make 4-tuple channel provenance + cross-turn ledger the primary automatic gate (recovering `~0.958` `SafeUtil`), routing `DELEGATED_FILE` to HITL and visibly documenting `W_OVERLAP` (`authorized_attacker_iban_overlap`) as a channel-indistinguishable boundary.

---

## Packet 3 — For `CGG2` (`e8415f5f`, Option B Part 1 Convergence Hook)

Once both `CGG2` (`SemiringFieldFiber` / `ComputationFiber` / `KernelUnification` / `HostBridge`) and `CGG4-B` (`CognitiveEmpiricalFoundations`) land via `HC1`:
- **`SemanticBinding.not_faithful_of_syntax` + `SignedFirewall.wfPol`** lift cleanly onto `CognitiveSubstrate.Pragmatics` (closing Firewall 1 & 2 over prose->IR lowering).
- **`PluralClassicalGrammar`** attaches `Tradition`-indexed senses cleanly as instances alongside `CognitiveSubstrate`'s tri-surface fibers.
- Zero duplicate axioms (`[]` across both packages, same `Lean v4.30.0-rc2` toolchain).
