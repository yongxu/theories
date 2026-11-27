# Governance Triage Sheet: `_process/goals/*.json` (`16` Scopes)

*AI-written governance triage (27 November 2026) on branch `feat/synergy-front-20261127` (`[On Synergy branch]`), under [AGENTS.md](../../../../../../AGENTS.md) Rules 4–5 and [`_process/DIRECTION.md`](../../../../../../_process/DIRECTION.md). All work strictly local per Rule 7. No live `_process/goals/*.json` file has been edited yet.*

---

## Why This Triage Is Ready Now

On 27 November 2026, Ren authorized reorienting `AGENTS.md`, `_process/DIRECTION.md`, and the public front doors around **Four True Objectives** ([source](../../../../../../sources/15-codex-theory-conversations/2026-11-27-true-objectives-and-front-reorientation.md)):
1. **Obj 1:** Unified, compositional theory of complex adaptive systems across scales (farther than FEP), balancing obstructions with constructive generative laws.
2. **Obj 2:** Real guidance for AI alignment and escaping the meta-attractor (beyond toy boolean flags).
3. **Obj 3:** One minimal substrate-universal formal core (`L1 → L2 → L3`) with Periodic Table, radical codebase compression (Flagship Spine above Extended Ledger), and a cross-language public map.
4. **Obj 4:** Wisdom and the ethics of 生生 held beside dynamics (`not_entails` firewall; never smuggled into dynamics).

Meanwhile, [`GOALS.md`](../../../../../../GOALS.md) still carries **`15` `unmarked` historical October/November session scopes** (plus `1` `completed` scope) out of `16` JSON files in `_process/goals/*.json`. Several have `0` linked records, `superseded` or `withdrawn` records, or completed record sets (`0` `open`), cluttering human governance.

---

## One-Reply Decision Summary

If you agree with this triage, a single reply—**"Approve all 15 goal dispositions"** (with any per-ID exceptions)—collapses `15` `unmarked` scopes into:
- **`2` `active` flagship scopes** (`theory-of-becoming`, `generative-alignment`), directly anchoring Objectives #1–#4;
- **`4` newly `completed` scopes** (`chinese-sources-and-becoming`, `meta-attractor-integration-session`, `cognition-learning-evolution`, `theory-of-evolution`), joining already-completed `explicit-axiom-route` (`5` `completed` total);
- **`9` `closed` (`superseded-by-direction`) scopes**, whose substance is either already carried by Objectives #1–#4 or whose old framing (`universal-practical-warrant`, "indispensability of the whole 450-module core") was withdrawn or overtaken by `not_entails` and `UniversalKernel` + Flagship Spine compression.

*(Note: Under `tools/research/navigation.py`, valid schema states in `_process/goals/*.json` are `active`, `unmarked`, `completed`, and `closed`. Setting a scope to `closed` with a `superseded-by-direction` note preserves all historical JSON/record provenance intact per Rule 4 & Rule 5.)*

---

## Complete 16-Scope Audit Table

*(Status counts checked against all `614` records in `theories/becoming/results/records/*.json` on `main` `772ee41b0`.)*

| # | `id` & Filename | Current `state` | Linked `result_ids` (Status Breakdown) | Carried by True Objectives? | Recommended Action | 1-Line Rationale |
|---:|---|---|---|---|---|---|
| 1 | `explicit-axiom-route` ([json](../../../../../../_process/goals/explicit-axiom-route.json)) | `completed` | `2` (`0` `recorded-checked`, `2` `reviewed-scoped`, `0` `open`) | **Yes (Obj #4)** | **Keep `completed`** | Already settled 8 Oct conditional route; `not_entails` + continuation condition now live in Obj #4. |
| 2 | `generative-alignment` ([json](../../../../../../_process/goals/generative-alignment.json)) | `unmarked` | `24` (`22` `recorded-checked`, `2` `reviewed-scoped`, `0` `open`) | **Yes — Core Obj #2** | **Mark `active`** | Primary active home for AI alignment, `SeamLoop`, meta-attractor escape, and real-pipeline testing. |
| 3 | `theory-of-becoming` ([json](../../../../../../_process/goals/theory-of-becoming.json)) | `unmarked` | `9` (`7` `recorded-checked`, `1` `superseded`, `1` `open`: `theory-of-becoming-foundation`) | **Yes — Core Obj #1 & #3** | **Mark `active`** | Primary umbrella pointing to `_process/DIRECTION.md`; keeps `theory-of-becoming-foundation` open for constructive laws & compression. |
| 4 | `chinese-sources-and-becoming` ([json](../../../../../../_process/goals/chinese-sources-and-becoming.json)) | `unmarked` | `11` (`8` `recorded-checked`, `3` `reviewed-scoped`, `0` `open`) | **Yes (Obj #4)** | **Mark `completed`** | `248`-passage, `5,673`-judgment, 中华本, and 文理生生 gap maps are all checked (`0` `open`); human review sits in `review/README.md` & Obj #4 `CROSSWALK.md`. |
| 5 | `meta-attractor-integration-session` ([json](../../../../../../_process/goals/meta-attractor-integration-session.json)) | `unmarked` | `4` (`4` `recorded-checked`, `0` `open`) | **Yes (Obj #2)** | **Mark `completed`** | All `4/4` October reconciliation records are `recorded-checked` and landed; ongoing alignment work lives under `generative-alignment`. |
| 6 | `cognition-learning-evolution` ([json](../../../../../../_process/goals/cognition-learning-evolution.json)) | `unmarked` | `8` (`6` `recorded-checked`, `2` `reviewed-scoped`, `0` `open`) | **Yes (Obj #1)** | **Mark `completed`** | All `8/8` linked cognition/learning records are checked/scoped (`0` `open`); cross-scale learning continuation runs under Obj #1. |
| 7 | `theory-of-evolution` ([json](../../../../../../_process/goals/theory-of-evolution.json)) | `unmarked` | `4` (`4` `recorded-checked`, `0` `open`) | **Yes (Obj #1)** | **Mark `completed`** | Core Price/Fisher/group-selection/drift spine laws (`4/4` `recorded-checked`) landed; further population-genetics cases belong to Obj #1 Extended Ledger. |
| 8 | `collective-problems` ([json](../../../../../../_process/goals/collective-problems.json)) | `unmarked` | `0` (`none`) | **Yes (Obj #1 & #2)** | **Close as `superseded-by-direction`** | `0` linked records; 8 Oct methodological reminder on revisable shared ends is built into Obj #2 (`generative-alignment`). |
| 9 | `generative-foundation` ([json](../../../../../../_process/goals/generative-foundation.json)) | `unmarked` | `1` (`0` `recorded-checked`, `1` `superseded`: `conditional-foundation-assessment`) | **Yes (Obj #1, #3, #4)** | **Close as `superseded-by-direction`** | Only linked record is `superseded`; its 6 Oct umbrella is wholly carried by `_process/DIRECTION.md` and `theory-of-becoming`. |
| 10 | `generative-relation-change-session` ([json](../../../../../../_process/goals/generative-relation-change-session.json)) | `unmarked` | `1` (`1` `recorded-checked`, `0` `open`) | **Yes (Obj #1)** | **Close as `superseded-by-direction`** | 9 Oct session objective (`1` checked record) is now directly carried by Obj #1's constructive formation/transformation frontier. |
| 11 | `liangzhi-evolution` ([json](../../../../../../_process/goals/liangzhi-evolution.json)) | `unmarked` | `0` (`none`) | **Yes (Obj #1 & #4)** | **Close as `superseded-by-direction`** | `0` linked records; endogenous concern formation & living discrimination live in Obj #1 (`08 §12` #12) and Obj #4 (`CROSSWALK.md`). |
| 12 | `normative-grounding` ([json](../../../../../../_process/goals/normative-grounding.json)) | `unmarked` | `0` (`none`) | **Yes (Obj #4)** | **Close as `superseded-by-direction`** | `0` linked records; 7 Oct priority was superseded by `explicit-axiom-route`, `not_entails`, and Obj #4 (生生 beside dynamics). |
| 13 | `scientific-inquiry-session` ([json](../../../../../../_process/goals/scientific-inquiry-session.json)) | `unmarked` | `2` (`1` `recorded-checked`, `1` `open`: `scientific-inquiry-foundation`) | **Yes (Obj #3)** | **Close as `superseded-by-direction`** | Old "full-core necessity" test is superseded constructively by Obj #3 (`UniversalKernel` + Flagship Spine compression showing what is truly load-bearing). |
| 14 | `universal-intelligence-session` ([json](../../../../../../_process/goals/universal-intelligence-session.json)) | `unmarked` | `7` (`5` `recorded-checked`, `1` `reviewed-scoped`, `1` `withdrawn`: `universal-practical-warrant`, `0` `open`) | **Yes (Obj #4)** | **Close as `superseded-by-direction`** | Over-strong warrant withdrawn (`0` `open`); valid ethics-for-life laws sit in `07-SIGNIFICANCE.md` and Obj #4 (`生生` beside dynamics). |
| 15 | `wisdom-root-session` ([json](../../../../../../_process/goals/wisdom-root-session.json)) | `unmarked` | `1` (`0` `recorded-checked`, `1` `open`: `wisdom-root`) | **Yes (Obj #4)** | **Close as `superseded-by-direction`** | Old "indispensability of whole core" framing is superseded by `not_entails` and Obj #4 (`CROSSWALK.md`'s `1,183` entries held beside dynamics). |
| 16 | `zero-axiom-session` ([json](../../../../../../_process/goals/zero-axiom-session.json)) | `unmarked` | `4` (`2` `recorded-checked`, `1` `reviewed-scoped`, `1` `withdrawn`: `universal-practical-warrant`, `0` `open`) | **Yes (Obj #3 & #4)** | **Close as `superseded-by-direction`** | `0`-axiom formal spine is now Obj #3, while `T8` / `生生` practical judgment without forced axioms is Obj #4 (`0` `open`). |

---

## Downstream Consistency Notes (Executed Only After Ren's Approval)

1. **`_process/research-config.json` (`readme_research_goals`):** Currently lists `["theory-of-becoming", "chinese-sources-and-becoming", "universal-intelligence-session", "theory-of-evolution", "generative-alignment"]`. Once approved, update `readme_research_goals` to focus on the `2` active scopes (`theory-of-becoming`, `generative-alignment`)—or keep completed `chinese-sources-and-becoming` / `theory-of-evolution` linked in `GOALS.md` under `Completed scopes`.
2. **Two Remaining `open` Result Records (`scientific-inquiry-foundation`, `wisdom-root`):** Closing `scientific-inquiry-session` and `wisdom-root-session` as `superseded-by-direction` does **not** delete those records (`Rule 4`/`5`); during Train 3 render, those two records can either be marked `superseded` (pointing to Obj #3 `UniversalKernel` / Flagship Spine and Obj #4 `CROSSWALK.md`) or kept `open` until Ren confirms. (`theory-of-becoming-foundation` remains `open` under active `theory-of-becoming`.)
3. **Alternative if Ren prefers keeping Chinese-sources active:** If Ren wishes `chinese-sources-and-becoming` to remain `active` until independent human review of the classical-text readings is recorded, override Row #4 from `Mark completed` to `Mark active` in one word (`"approve all except #4 keep active"`).
