# Drafts Lifecycle Index (`drafts/`)

As of 8 December 2026, `drafts/` contains **51 directories** (plus this index). By `AGENTS.md` Rule 5, drafts are preserved for provenance rather than silently deleted, but they are **not** canonical theorem receipts or peer-reviewed papers. Every directory is classified into one of three lifecycle states below:

- **`active` (`14` dirs):** Live cross-frontier syntheses, external-review / cold-read packets, convergence dashboards, and empirical contact backlogs still referenced directly during current work.
- **`landed-in-experiments` (`22` dirs):** Design notes, adversarial audit logs, and GPU archival summaries whose code, Lean modules, or canonical results have landed in [`experiments/`](../experiments/README.md) (and/or [`papers/`](../papers/README.md)). Canonical GPU results for `EX1-LLM`–`EX9-GPU` now live in `experiments/real-llm-*/`, with concise redirect stubs kept here so existing links do not break.
- **`historical-archive` (`15` dirs):** Pre-`Becoming` September–October 2026 essays, talk scripts, translations, and early mission drafts. Retained read-only for provenance and historical continuity.

## Retention & Hygiene Rules

1. **No canonical claims from `drafts/` alone:** Formal theorems live in [`theories/becoming/KERNEL.md`](../theories/becoming/KERNEL.md) and [`papers/`](../papers/README.md); empirical verdicts and failures live in [`experiments/`](../experiments/README.md) and [`TESTS.md`](../TESTS.md).
2. **Consolidate landed results into `experiments/` or `papers/`:** Once a working draft lands its implementation and results, leave at most a redirect stub (when cited by `TESTS.md` or records) or mark it `landed-in-experiments` here; never maintain two diverging copies of the same results table.
3. **Never delete `historical-archive` without salvage:** Preserve September–October drafts read-only; if retired from `drafts/`, archive under `_process/history/` rather than removing history (`AGENTS.md` Rule 5).

---

## 1. `active` (`14` directories)

| Directory | Entry / Key Files | Role |
|---|---|---|
| [2026-12-05-dl-neuroscience-roadmap](2026-12-05-dl-neuroscience-roadmap/EMPIRICAL-CONTACT-BACKLOG.md) | `EMPIRICAL-CONTACT-BACKLOG.md`, `crosswalk-dl-mechanisms.md`, `crosswalk-neuroscience.md` | Held empirical & real-training contact backlog (`E1–E5`) and DL/neuroscience crosswalk |
| [2026-12-06-bgk3-3d-rhg-fault-tolerance](2026-12-06-bgk3-3d-rhg-fault-tolerance/README.md) | `README.md` | Synthesis note on full 3D RHG circuit-level fault-tolerant shallow quantum advantage (`BGK3`) |
| [2026-12-06-civilizational-confrontation](2026-12-06-civilizational-confrontation/MOZI-AND-MADHYAMAKA-STRESS-READS.md) | `MOZI-AND-MADHYAMAKA-STRESS-READS.md`, `.zh.md` | Cross-tradition confrontation stress reads (Mozi & Madhyamaka) |
| [2026-12-06-continuous-emergence-bridge](2026-12-06-continuous-emergence-bridge/CCE1-BRIDGE-NOTES.md) | `CCE1-BRIDGE-NOTES.md` | Wave B1 (`CCE1`) continuous concept emergence formal bridge notes |
| [2026-12-06-external-review-packets](2026-12-06-external-review-packets/README.md) | `README.md`, `PACKET-I`–`PACKET-IV` | External peer-review & human cold-read entry packets (`EX1-PUB`) |
| [2026-12-06-fm1-fullmap-closure](2026-12-06-fm1-fullmap-closure/FULLMAP-REMAINING-WORK-AND-FRONTIER-SYNTHESIS.md) | `FULLMAP-REMAINING-WORK-AND-FRONTIER-SYNTHESIS.md` | Full-map closure audit & remaining work synthesis (`FM1`) |
| [2026-12-06-fm2-swarm-closure](2026-12-06-fm2-swarm-closure/RECORDS-PARITY-SUMMARY.md) | `RECORDS-PARITY-SUMMARY.md`, `TESTS-PARITY-AUDIT.md` | Periphery records & `TESTS.md` parity audit (`FM2`) |
| [2026-12-06-frontier-convergence](2026-12-06-frontier-convergence/FRONTIER-COORDINATION-DASHBOARD.md) | `FRONTIER-COORDINATION-DASHBOARD.md`, `RULE4-RULE9-SUBTRACTION-ROADMAP.md` | Frontier coordination dashboard & Rule 4/9 subtraction roadmap |
| [2026-12-06-grand-unification](2026-12-06-grand-unification/GRAND-UNIFICATION-ARCHITECTURE.md) | `GRAND-UNIFICATION-ARCHITECTURE.md`, `krw2-*`, `wkst-ac0-blueprint.md` | Grand unification architecture (one window order, two duals) |
| [2026-12-06-ha4-human-readaloud](2026-12-06-ha4-human-readaloud/SEEING-THE-WAY-READ-ALOUD.md) | `SEEING-THE-WAY-READ-ALOUD.md`, `.zh.md`, `AI-COLD-READ-AUDIT.md` | `HA4` plain-language read-aloud synthesis & cold-read audit log |
| [2026-12-06-krw-cuts](2026-12-06-krw-cuts/MASTER-BOUNDARY-REPORT.md) | `MASTER-BOUNDARY-REPORT.md`, `cut1`–`cut3`, `six-wall-charter-and-calibration.md` | Master boundary report across three frontier cuts & six-wall charter |
| [2026-12-06-observable-object-step-ledger](2026-12-06-observable-object-step-ledger/DIRECTION-ANALYSIS.md) | `DIRECTION-ANALYSIS.md` | Multi-dimensional direction analysis & `daoli-trace-v1` contract |
| [2026-12-06-tier1-unified-architecture](2026-12-06-tier1-unified-architecture/TIER1-UNIFIED-MASTER-MAP.md) | `TIER1-UNIFIED-MASTER-MAP.md`, `.zh.md` | Tier-1 unified master architecture blueprint (`UNIFY1`) |
| [2026-12-06-ufold1-mother-law-folding](2026-12-06-ufold1-mother-law-folding/UFOLD1-FOLD-REPORT.md) | `UFOLD1-FOLD-REPORT.md`, `ufold1_subtraction_audit.json`, `verify_ufold1_phase1.py` | Rule-9 Tier-1 7-caller rewire & Rank-4/Rank-6 mother-law folding report (`UFOLD1`) |

---

## 2. `landed-in-experiments` (`22` directories)

| Directory | Entry / Draft Artifact | Canonical Landed Target |
|---|---|---|
| [2026-12-05-krw-frontier](2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md) | `UNIFIED-KRW-FRONTIER-SYNTHESIS.md`, `dv-decoupling-attack.md`, `strong-comp-beyond-cubic.md` | [`experiments/krw-frontier-lab/`](../experiments/krw-frontier-lab/cut1_conditional_d_walk.py), [`krw2-o1st-lab/`](../experiments/krw2-o1st-lab/ad_refutation.py) |
| [2026-12-05-non-domain-structural-basis](2026-12-05-non-domain-structural-basis/NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md) | `NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md` | [`experiments/structural-basis-falsification/`](../experiments/structural-basis-falsification/RESULTS.zh.md) |
| [2026-12-06-cfp7-deep-quantum-foundations](2026-12-06-cfp7-deep-quantum-foundations/POST-COPENHAGEN-UNIFIED-SYNTHESIS.md) | `POST-COPENHAGEN-UNIFIED-SYNTHESIS.md`, `.zh.md` | [`experiments/deep-quantum-foundations-lab/`](../experiments/deep-quantum-foundations-lab/RESULTS.md) |
| [2026-12-06-cfp8-quantum-frontier-foundations](2026-12-06-cfp8-quantum-frontier-foundations/QUANTUM-FRONTIER-FOUNDATIONS-SYNTHESIS.md) | `QUANTUM-FRONTIER-FOUNDATIONS-SYNTHESIS.md`, `.zh.md` | [`experiments/quantum-frontier-foundations-lab/`](../experiments/quantum-frontier-foundations-lab/aqft_modular_gravity_lab.py) |
| [2026-12-06-ha2-fleet](2026-12-06-ha2-fleet/t1-negative-aesthetics.md) | `t1`–`t5` working notes | [`experiments/aesthetic-cognition-mirror-lab/`](../experiments/aesthetic-cognition-mirror-lab/t1_negative_aesthetics/RESULTS.md) & [`papers/aesthetic-mirror-frustration-and-cognitive-learning/`](../papers/aesthetic-mirror-frustration-and-cognitive-learning/paper-zh.md) |
| [2026-12-06-ha3-routes-ab](2026-12-06-ha3-routes-ab/CROSS-FRONTIER-FOLDING.md) | `CROSS-FRONTIER-FOLDING.md`, `ADVERSARIAL-REVIEW-NOTES.md` | [`experiments/aesthetic-mirror-deepening-lab/`](../experiments/aesthetic-mirror-deepening-lab/RESULTS.md) |
| [2026-12-06-krw3-beyond-cubic](2026-12-06-krw3-beyond-cubic/wall-5b-universal-2body-obstruction.md) | `wall-5b-universal-2body-obstruction.md`, `ADVERSARIAL-REVIEW-NOTES.md` | [`experiments/krw3-beyond-cubic-lab/`](../experiments/krw3-beyond-cubic-lab/krw3_wall5b_lab.py) |
| [2026-12-06-krw4-arity3](2026-12-06-krw4-arity3/wall-5c-arity3-hypergraph-and-nuclear-barriers.md) | `wall-5c-arity3-hypergraph-and-nuclear-barriers.md` | [`experiments/krw4-arity3-hypergraph-lab/`](../experiments/krw4-arity3-hypergraph-lab/krw4_arity3_lab.py) |
| [2026-12-06-krw5-dynamic-holonomy](2026-12-06-krw5-dynamic-holonomy/wall-5d-dynamic-holonomy-nonpsd-and-rank-barriers.md) | `wall-5d-dynamic-holonomy-nonpsd-and-rank-barriers.md` | [`experiments/krw5-dynamic-holonomy-lab/`](../experiments/krw5-dynamic-holonomy-lab/krw5_dynamic_holonomy_lab.py) |
| [2026-12-06-m5-shell-retirement](2026-12-06-m5-shell-retirement/M5-ATOMIC-RETIREMENT-RUNBOOK.md) | `M5-ATOMIC-RETIREMENT-RUNBOOK.md` | [`experiments/m5-shell-retirement-kit/`](../experiments/m5-shell-retirement-kit/m5_retirement_plan.py) |
| [2026-12-06-narrow-gates](2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md) | `NG1-MASTER-SYNTHESIS.md`, `gate-a`–`gate-c` | [`experiments/narrow-gates-lab/`](../experiments/narrow-gates-lab/gate_a_recursive_lambda_spec_lab.py) |
| [2026-12-06-pnp-frontier](2026-12-06-pnp-frontier/PHASE2-SYNTHESIS.md) | `PHASE2-SYNTHESIS.md`, `PNP-MULTISTAGE-ROADMAP.md`, `track1`–`track3` | [`experiments/pnp-frontier-lab/`](../experiments/pnp-frontier-lab/krw_adaptive_resampling_and_ckm_switch.py) |
| [2026-12-06-pnp-probes](2026-12-06-pnp-probes/PROBES-AB-UNIFIED-SYNTHESIS.md) | `PROBES-AB-UNIFIED-SYNTHESIS.md`, `probe-a`, `probe-b` | [`experiments/tc0-whitebox-capp-lab/`](../experiments/tc0-whitebox-capp-lab/anti_choprs_parity_barrier_lab.py) & [`williams-tc0-capp-lab/`](../experiments/williams-tc0-capp-lab/gap2_nqp_and_fixed_poly_lab.py) |
| [2026-12-06-real-llm-boundary-trials](2026-12-06-real-llm-boundary-trials/REAL-GPU-RESULTS.md) | `REAL-GPU-RESULTS.md` (redirect stub), `DESIGN-AND-PREREGISTRATION.md`, `ADVERSARIAL-AUDIT-LOG.md` | [`experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md`](../experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md) |
| [2026-12-06-real-llm-gpu-battery](2026-12-06-real-llm-gpu-battery/ARCHIVE-SUMMARY.md) | `ARCHIVE-SUMMARY.md` (redirect stub) | [`experiments/real-llm-gpu-battery/ARCHIVE-SUMMARY.md`](../experiments/real-llm-gpu-battery/ARCHIVE-SUMMARY.md) |
| [2026-12-06-real-llm-gpu-followup](2026-12-06-real-llm-gpu-followup/ARCHIVE-SUMMARY.md) | `ARCHIVE-SUMMARY.md` (redirect stub) | [`experiments/real-llm-gpu-followup/ARCHIVE-SUMMARY.md`](../experiments/real-llm-gpu-followup/ARCHIVE-SUMMARY.md) |
| [2026-12-06-tc0-2-linear-width-capp](2026-12-06-tc0-2-linear-width-capp/TC0-2-LINEAR-WIDTH-AND-SUPERLINEAR-WIRE-FASTCAPP.md) | `TC0-2-LINEAR-WIDTH-AND-SUPERLINEAR-WIRE-FASTCAPP.md`, `ADVERSARIAL-REVIEW-NOTES.md` | [`experiments/tc0-2-linear-width-capp-lab/`](../experiments/tc0-2-linear-width-capp-lab/tc0_2_linear_width_capp_lab.py) |
| [2026-12-06-tc0-whitebox-capp](2026-12-06-tc0-whitebox-capp/TC0-1-WHITEBOX-FASTCAPP-AND-THEOREM-A4.md) | `TC0-1-WHITEBOX-FASTCAPP-AND-THEOREM-A4.md`, `ADVERSARIAL-REVIEW-NOTES.md` | [`experiments/tc0-whitebox-capp-lab/`](../experiments/tc0-whitebox-capp-lab/anti_choprs_parity_barrier_lab.py) |
| [2026-12-06-track-c-emergence](2026-12-06-track-c-emergence/STAGE0-MATHEMATICAL-MODEL.md) | `STAGE0-MATHEMATICAL-MODEL.md` | [`experiments/nonlinear-concept-emergence-lab/`](../experiments/nonlinear-concept-emergence-lab/README.md) |
| [2026-12-06-vp-vnp-study](2026-12-06-vp-vnp-study/VNP1-MASTER-SYNTHESIS.md) | `VNP1-MASTER-SYNTHESIS.md`, `read1`–`read3` | [`experiments/vp-vnp-weapon-lab/`](../experiments/vp-vnp-weapon-lab/tensor_price_boolean_transfer_lab.py) |
| [2026-12-06-williams-tc0-gap12](2026-12-06-williams-tc0-gap12/WILLIAMS-TC0-GAP12-REPORT.md) | `WILLIAMS-TC0-GAP12-REPORT.md`, `LEAN-READY-BLUEPRINT.md` | [`experiments/williams-tc0-capp-lab/`](../experiments/williams-tc0-capp-lab/gap2_nqp_and_fixed_poly_lab.py) |
| [2026-12-07-cfp9-quantum-frontiers](2026-12-07-cfp9-quantum-frontiers/CFP9-UNIFIED-FRONTIERS-SYNTHESIS.md) | `CFP9-UNIFIED-FRONTIERS-SYNTHESIS.md`, `.zh.md` | [`experiments/cfp9-frontier-labs/`](../experiments/cfp9-frontier-labs/README.md) |

---

## 3. `historical-archive` (`15` directories, Sep–Oct 2026)

| Directory | Entry | Historical Context |
|---|---|---|
| [2026-09-04-one-work](2026-09-04-one-work/ESSAY.md) | `ESSAY.md`, `STRUCTURE.md` | Early Sep 2026 essay (*Opening a Road, or Holding a Gate*) |
| [2026-09-05-generative-foundations](2026-09-05-generative-foundations/README.md) | `README.md`, `WHITEPAPER-v1.1.md`, `Meta-Attractor-诊断工作表.md` | Pre-Becoming generative foundations whitepaper & meta-attractor worksheet |
| [2026-09-05-zhishan-foundation](2026-09-05-zhishan-foundation/宣言工作稿.md) | `宣言工作稿.md`, `理论主线与组织立场.md` | Early Sep 2026 organizational & manifesto drafts |
| [2026-09-26-ai-safety-community](2026-09-26-ai-safety-community/README.md) | `README.md`, `使命与共识-v0.3`–`v0.6.md` | Late Sep 2026 Chinese AI safety community mission drafts |
| [2026-09-26-community-mission](2026-09-26-community-mission/NOTES.md) | `NOTES.md`, `立场与使命-v0.1`–`v0.3.md` | Community mission & *From Xiaokang to Datong* draft |
| [2026-09-28-capability-outruns-correction](2026-09-28-capability-outruns-correction/NOTES.md) | `NOTES.md`, `When_Capability_Outruns_Correction_v2.tex/.pdf` | Late Sep 2026 pre-Lean manuscript draft |
| [2026-10-02-iaseai-selecting-the-selectors](2026-10-02-iaseai-selecting-the-selectors/README.md) | `README.md`, `NOTES.md`, `Selecting_the_Selectors_IASEAI27_draft.pdf` | Oct 2026 IASEAI'27 draft & talk proposal |
| [2026-10-02-shengsheng-en](2026-10-02-shengsheng-en/NOTES.md) | `NOTES.md`, `Shengsheng-Buxi-EN.md` | Oct 2026 English translation draft of 生生不息论 |
| [2026-10-03-ocasc-ai2040-review](2026-10-03-ocasc-ai2040-review/REVIEW.md) | `REVIEW.md`, `FEEDBACK.md` | Oct 2026 review notes on external US–China AI cooperation draft |
| [2026-10-03-the-game-of-winning](2026-10-03-the-game-of-winning/PLAN-v2.md) | `PLAN-v2.md`, `PLAN-v3.md`, `SCRIPT.md`, `film.html` | Oct 2026 interactive/film script prototype |
| [2026-10-04-guardian-anarchy](2026-10-04-guardian-anarchy/README.md) | `README.md`, `FOUNDATION.zh.md`, `EXPERIENCE.zh.md`, `IMAGINATION.zh.md` | Oct 2026 creative/philosophical world draft |
| [2026-10-04-no-safe-way-to-win](2026-10-04-no-safe-way-to-win/TALK.md) | `TALK.md`, `TALK.zh.md`, `SCRIPT.md`, `frontier.py` | Oct 2026 talk script (*No Safe Way to Win*) |
| [2026-10-04-soi-si-lom-5-2](2026-10-04-soi-si-lom-5-2/README.md) | `README.md`, `translation-zh.md`, `verification.json` | Oct 2026 audio recording translation archive |
| [2026-10-10-opening](2026-10-10-opening/README.md) | `README.md`, `history/` | Early Becoming opening drafts (10 Oct 2026) |
| [2026-10-22-the-core](2026-10-22-the-core/THE-CORE.md) | `THE-CORE.md` | 22 Oct 2026 short core essay (*More future, not less*) |
