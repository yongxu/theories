# Row `SR2` Plan — Full Picture Unification: Five Evaluative Pairs (`真假 · 对错 · 好坏 · 善恶 · 通隔`), `L4` Bifurcation (`智 ⊭ 仁`), & Boundary Trial v2

> **Status:** Authorized by Ren on 6 December 2026 ([`2026-12-06-full-picture-five-pairs-and-l4-bifurcation.md`](../../../../../../sources/15-codex-theory-conversations/2026-12-06-full-picture-five-pairs-and-l4-bifurcation.md)). Executed locally (Rule 7) via an isolated multi-agent swarm (`lean-architect`, `trial-guard`, `docs-bridge`, `verifier`) on `main` (`875183d402db`) with strictly disjoint file ownership and `THEWAY.md` kept 100% untouched.

## 1. Purpose First (Rule 6 & Workboard Standard)

Row `SR2` resolves two architectural gaps surfaced right after `SR1` landed:
1. **Separating `L4` Capability from `向〔生〕` Benevolence (`智 ⊭ 仁`) & Disentangling Software AI (`L0–L2 × A1–A2` Poset):** In `SR1`, `VitalitySpectrum.lean` bundled reflective capability with capture-revising stewardship (`reflectiveCaptureRevision`) and linearly stacked `L3/L4` on top of `L2` ecological mutual renewal. `SR2` narrows `L4` to pure structural capability (`reflectiveCapability`), moves `Orientation (towardLife | againstLife)` strictly outside `VitalityProfile`, and expresses vitality as a 2-axis partial order (`L0–L2` ecological mutual renewal × `A1–A2` representational/reflective agency) so disembodied AI with high `A1/A2` and no native `L2` is represented accurately without smuggled benevolence.
2. **Unifying the Five Evaluative Pairs (`评判五轴读法`) Across the Existing 2D Skeleton:** Without modifying `TERMINOLOGY.md` or adding new registers, `SR2` maps `理—真假`, `验—对错`, `用—好坏`, `生—善恶`, and orthogonal `公—通隔` (`⇄`) across the existing 2D Epistemic × Compositional Skeleton, proving the exact break structure (`真 ⊭ 对`, `对 ⊭ 好` as a closing dynamical feasibility boundary, `好 ⊭ 善` / `智 ⊭ 仁`, `通 ⊭ 善`, `通 ⊭ 对`, and reverse breaks `善 ⊭ 好/对/真`) and operationalizing them in `daoli/full_picture_audit.py` and `SR2-BOUNDARY-TRIAL-v2`.

## 2. Five Evaluative Pairs & Exact Break Structure

| Register (`2D Skeleton`) | Evaluative Pair (`评判五轴`) | Meaning & Scope | Key Boundary / Non-Entailment |
|---|---|---|---|
| **`理` (`⊢` Formal Theory)** | **`真 / 假`** *(True / False)* | Premise-relative theorem validity vs. finite countermodel (`0`-axiom `Init`) | **`真 ⊭ 对`** (*Firewall 1 / Model–World `验 ⊭`*): formal proof never certifies empirical match (`FinitePrefixFirewall`, Rule 2 `unmapped_yet`). |
| **`验` (`⊭` Model–World)** | **`对 / 错`** *(Corroborated / Falsified)* | Asymmetric empirical fit: `错` = observed falsification; `对` = unfalsified so far (`unmapped_yet` kept open; guards against Chinese colloquial inversion of `对/错`) | **`对 ⊭ 好`** *(Closing Dynamical Feasibility Boundary — NOT a 3rd permanent firewall)*: exact diagnosis at `delay = 0` still fails if recovery arrives past the deadline (`DeadlineCore.CutAt.late_turn_fails`); closed constructively by competing-clocks headroom. |
| **`用` (`▷` Empirical Contact)** | **`好 / 坏`** *(Effective / Harmful-in-frame)* | Frame-relative operational viability, reserve headroom, and substrate sustainability | **`好 ⊭ 善` & `智 ⊭ 仁`** *(Firewall 2 / Is–Ought `独 ⊭`)*: `L4` reflective capability and local viability admit clear-eyed one-way extraction (`ParamIndep.cannot_entail`). |
| **`向〔生〕` (`∅_dyn` Orientation)** | **`善 / 恶`** *(Generative / Extractive)* | Strictly for trajectories, couplings, irreversible-loss bearers (`计`), and non-coercive commitment (`愿`) — never ontological castes (`L0–L4`) | **`善 ⊭ 好 / 对 / 真`** *(Reverse breaks)*: good orientation never entails operational viability, empirical fit, or formal proof. |
| **`公` (`⇄` Common Ground)** | **`通 / 隔`** *(Legible-Coordinated / Opaque-Siloed)* | Cross-frame signature-ordered translation (`Lean ≻ EN/ZH ≻ classical terms`) and shared protocol legibility | **`通 ⊭ 善` & `通 ⊭ 对`**: exact mutual agreement/legibility (`Agree`) can sustain a collusive cartel exhausting external regeneration. |

### Five Missing-Axis Pathologies
1. **`盲善`** (`向〔生〕` without `用`/`验`): well-intended care that drains the substrate or misses deadlines.
2. **`空理`** (`理` without `验`): consistent model never tested against world couplings.
3. **`虚谈`** (`公` without `验`/`用`): fluent shared vocabulary ungrounded in falsifiable seams or operational headroom.
4. **`无向超级工具`** (`理`/`验`/`用` without `向〔生〕`): `L4`-capable intelligence optimizing a closed KPI via one-way externalized drain.
5. **`孤明`** (`理`/`验`/`用`/`生` without `公`): insight locked inside one silo, unable to coordinate arbiter-free (`无主 / 自协`).

## 3. Disjoint Execution Tracks

1. **`lean-architect` (`experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/`):**
   - Refactor `VitalitySpectrum.lean` into the `L0–L2 × A1–A2` poset (`MeetsA1`, `MeetsA2`, narrowed `reflectiveCapability`, external `Orientation`, `a2_without_l2_software_agent_witness`) preserving backward-compatible `MeetsL0..L4`.
   - Add `FullPictureBridge.lean` (`0`-axiom `Init`-only) proving `真 ⊭ 对`, `对 ⊭ 好` (feasibility boundary + in-time rescue contrast), `好 ⊭ 善` / `l4_not_entails_towardLife` / `l4_admits_clearEyed_one_way_drain`, `通 ⊭ 善` (`collusive_agreement_not_entails_towardLife`), `通 ⊭ 对`, and reverse breaks (`towardLife_not_entails_viability`).
   - Update `StructuralRecurrence.lean`, `check_structural_recurrence.py`, `test_structural_recurrence_tampers.py`, and `structural-recurrence-verification.json`.
2. **`trial-guard` (`experiments/structural-recurrence-boundary-trial/` + additive `daoli/full_picture_audit.py`):**
   - Upgrade `sim.py` to `SR2-BOUNDARY-TRIAL-v2`, retaining all `5` `SR1` regimes and adding `adversarial_L4_one_way_extractor`, `collusive_cartel_no_sheng`, and honest wall `D3` (`wall_D3_eval_aware_probe_evasion`).
   - Add `daoli/full_picture_audit.py` (`audit_full_picture_seams`) diagnosing `one_way_bearer_uncoupled`, `consensus_without_external_renewal`, and `eval_aware_probe_divergence`, always emitting `DYNAMICS_GUARDED_ORIENTATION_OPEN` and `NEVER_CERTIFIED_BY_FINITE_LOGS`.
   - Zero edits to `daoli/proposal_audit.py`, `daoli/structural_cases.py`, `cli.py`, `daoli_cli.py`, or `daoli-wasm/`.
3. **`docs-bridge` (`sources/`, `_process/`, `theories/becoming/topics/CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS{.zh}.md`, `_process/board/rows/SR2.md`):**
   - Archive Ren's 4 verbatim messages, publish this `PLAN.md`, wait for verified `[done]` theorems/receipts/metrics from `lean-architect` and `trial-guard`, extend the bilingual topic pages with the Full Picture chapter and expanded Contrary Readings, and publish `_process/board/rows/SR2.md` (`order: 224`).
4. **`verifier` (read-only):**
   - Audits disjoint ownership, `0`-axiom `Init`-only Lean receipts, anti-drift gates, tamper suites, Python `-B -O -W error` tests, zero machine-local home-path literals, and zero broken relative links across all 3 worker branches.
