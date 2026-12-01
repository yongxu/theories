# Unified `v2` Clean-Core Spike Specification (14-Day Executable Plan)

- **Date:** 2026-12-01
- **Status:** Grounded directly on live [`/Users/ren/theories-spike/`](file:///Users/ren/theories-spike) (HEAD `99f14ed` + Day-2 hardenings) and read-only quarry [`/Users/ren/theories/tmp/v1-archive-2026-12-01.sqlite`](file:///Users/ren/theories/tmp/v1-archive-2026-12-01.sqlite) (`main` frozen at `v1-pause-2026-12-01`), aligning [`tmp/HARMONY-2026-12-01.md`](../HARMONY-2026-12-01.md) and [`SYNTHESIS2.md`](SYNTHESIS2.md).
- **Primary Question (Hypothesis H5):** Can a minimal clean core (`Core` 0-axiom `Init`-only + thin Mathlib `Models`, ≤ 12 Situation Maps, premise-joined SQLite/IR views, simple baselines upfront, and plain Lean without CJK identifiers or custom DSLs) carry the irreducible mathematics and empirical/wisdom contact of `v1` without reproducing `v1`'s ~27,700-declaration / ~600-module sprawl?

---

## 1. Anchor State Already Verified on Disk (Days 1–2 Complete Baseline)

Rather than speccing a `v2` repo from zero, this specification builds directly from what is **already running and passing** in `/Users/ren/theories-spike/` (verified read-only via `python3 -B /Users/ren/theories-spike/tools/check.py --check`):

| Component in `/Users/ren/theories-spike/` | Live State (Day 2 Verified) | Role in 4-Organ Harmony (`547bb47d` + `64ccbee5`) |
|---|---|---|
| **0-Axiom Core (`lean/Core/`)** | `Core.lean` + 3 files (`FiberBlindness.lean` `145` LOC, `Irreducibility.lean` `146` LOC, `Persistence.lean` `185` LOC): `62` declarations, strictly `0` axioms (`Init`-only) | **Core Laws (`常理`):** unifies Firewalls 1–2 (`fiber_blindness` → `finite_prefix_cannot_certify_tail`, `finite_prefix_witness_failure`, `dynamics_only_not_entails_value`), `Gfp` + 1D reversal vs. monotone lock, and `OrderedScale` irreducibility (`Bool × Nat`). |
| **Mathlib Models (`lean/Models/`)** | `Models.lean` + `ConeDiversity.lean` (`250` LOC): `10` declarations, standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`) | **Models & Carriers:** `同则不继` (`homogeneous_pool_collapses`), `d ≤ k * r` (`minimum_diversity_lower_bound`), tight covering (`heterogeneous_viability_tight`), weak duality (`dual_certificate_sound`), posited linear cost (`coordination_overhead_wall`), linked upward to `FrontierCliffs/ConeDiversity.lean` (`k ≤ d` Farkas converse). |
| **IR & Verifier (`lean/Export.lean` + `tools/check.py`)** | `Export.lean` (`55` LOC) + `check.py` (`155` LOC) = `210/300` tooling LOC (`manifest.jsonl`: `72` lines); injects `LEAN_SIG`, blocks `sorryAx`/Core axioms/`THEWAY.md` `lean_*` keys, blocks orphan public theorems, regenerates `INDEX.md`. | **Single Source of Truth:** Lean types ARE the schema; zero hand-typed counts; `INDEX.md` is generated. |
| **Situation Cards (`laws/*.md`)** | `4/12` cards (`fiber-blindness-and-firewalls.md`, `reversal-vs-collapse.md`, `cone-diversity.md`, `scale-irreducibility.md`) | **Situation Maps (`境与界`):** Premise-Breakdown Tables (`schema` vs. `result` vs. `wall`), genuine 2D boundaries, `INTERPRETED` wisdom links, `tests:` bindings. |
| **Empirical & Cold-Read Contact** | `tests.yaml` (`10` tests: `8` historical failures/ties/corroborations from `TESTS.md`, `RT-STAGE-2`, `TEST-A-BLIND-AUDIT`), `experiments/test-a-blind-audit-protocol.md` (Arm A vs. external 1-page Arm B), `COLD-READ-TEST.md` | **Field Guide (`行`):** Mandatory `simple_baseline` and `outcome_if_false` per test; blinded external audit; human cold read. |
| **Open Normative Offer** | `THEWAY.md` (`check.py` enforces zero `lean_*` frontmatter keys) | **The Way (`道`):** Firewall 2 enforced structurally by tooling. |
| **Governance Drafts (`proposals/`)** | `AGENTS.md.proposed`, `DIRECTION.md.proposed`, `NOW.md.proposed`, `WORKFLOW.md.proposed`, `DIFF-SUMMARY.md` | Held strictly as proposals for Ren's sign-off; `v1` `AGENTS.md` / `_process/DIRECTION.md` untouched. |

**`v1` Quarry Verified (`tmp/v1-archive-2026-12-01.sqlite`):**
`745` records (`491` `F01`, `73` `F07`, `66` `F04`, `37` `F11`, `15` `F22`, `14` `F09`, `12` `F02`, `10` `F10`, `8` `F05`, `7` `F06`, `5` `F08`, `4` `F03`, `2` `F29`, `1` `F13`), `599` `core_modules`, `59` `periphery_modules`, `105` `tests`.

---

## 2. Folding Legacy Inputs as Generated SQLite/IR Views (Zero Hand-Edited `v1` Files)

To absorb `FD`, `Handoff 09`, `WS v9`, `CF`, and human cold reads without reviving `v1`'s manual front-page rewrites or JSON record bloat, extend `tools/check.py` (within the existing `90` LOC remaining under its `300`-LOC cap, or a clean `<= 300` LOC read-only view compiler) to build a derived **`spike.sqlite`** alongside `INDEX.md` directly from:
1. `/Users/ren/theories-spike/manifest.jsonl` (compiled Lean declarations + `uses` edges + axiom lists)
2. `/Users/ren/theories-spike/laws/*.md` (`lean_law`, `lean_cases`, `lean_walls`, `tests`)
3. `/Users/ren/theories-spike/tests.yaml` (`simple_baseline`, `outcome_if_false`, `verdict`)
4. Authored append-only `disposition.tsv` / `wisdom_links.jsonl` / `cold_reads.jsonl` + read-only quarry `/Users/ren/theories/tmp/v1-archive-2026-12-01.sqlite`

### 2.1 Five Generated SQLite/IR Views (Replacing Five Manual `v1` Processes)

| Incoming Input Absorbed | Why Manual `v1` Failed (Observed Evidence) | Generated SQLite View in `spike.sqlite` | Exact Binding Rule & What Stops Forever |
|---|---|---|---|
| **1. `FD` (`fd-20261201/tmp/fd/INVENTORY.md`: `63` closed rows) + Codex `aa82f8bad0`** | `INVENTORY.md:628-653` proved hand-maintained fronts drifted across 5 files (`DIRECTION.md:26` printed retired `13` modules/`PeriodicTable`, `KERNEL.md:79` listed `Löb`/`Gluing` as off-branch, `DIRECTION:29` denied coupled stride-2 examples after `CL`–`CL6` built floor `191` at radius `7`, `CANONICAL-MAP:62` still printed lifted `1,200`-token cap). `aa82f8bad0` patched only `6+6` lines on `README-FIRST-SCREEN` / `README-ZH`. | **`v_front_ledger`** (`manifest` + `laws` + `tests` + `v1_quarry.records` left-joined on `v1_disposition`) | **No counts or module names ever hand-typed on `README.md` / `INDEX.md`.** `aa82f8bad0`'s insight ("explain Core + Models through shared composition invariants") sits cleanly in the authored 5-sentence `README.md` frame while `v_front_ledger` tracks disposition of all `745` `v1` records (`instantiated` / `subsumed` / `kept_as_refutation` / `retired` / `pending`) and surfaces every `v1` `FD` gap (`MP4`–`MP12`, `CL`–`CL6`, `EV20`–`EV29`, `NP`/`NPF`, `GT`) automatically until disposed. |
| **2. `Handoff 09` (`09-L123-wisdom-map-census.md`: 12 basic laws × 5 cells)** | Handoff 09 noted `~4,700` laws reduce to `~12` base notions (`KERNEL §1.2`), missing a per-law map showing empty cells across the 5 elements: (1) statement & premises, (2) wall per premise, (3) situation map, (4) real cases, (5) sayings. | **`v_law_census`** (`laws/*.md` frontmatter/sections × `manifest` × `tests` × `v_wisdom_map`) | Directly evaluates completeness of each card `1..12` on the 5 Handoff-09 columns (`has_law`, `walls_count_vs_premises`, `has_situation_map`, `tests_count`, `sayings_count`). **Rule:** zero new Lean lands except to fill an empty cell on a card with `≤ 12` total cards. |
| **3. `WS v9` (`06-row-WS-second-wave.md`, `registry.json` v7 → v8/v9)** | `v1` wisdom store (`13` passes, `971` sayings, `1,011` links, `271` terms in `34` languages on `main`; `registry.json` at v7 with `v8` open cases on partial/vacuous boundaries) previously linked sayings to prose records/themes rather than structured premise coordinates. | **`v_wisdom_map`** & **`v_blind_check_queue`** (joining `sayings` + `wisdom_links(saying_id, law_card, reading, premises_met, premises_violated, partial_word_gap, relation, blind_checked)` to `laws/*.md` + `lean_walls`) | **Store semantics preserved cleanly:** 1 reader per pass file + independent blind check; sayings attach to **(Law Card, Reading, Premise Coordinates)** so `lean_walls` mechanically generate the "where it breaks" column. Resolves `WS v9` open boundary: holds side still requires full claim proved over `every` course of a situation (no empty/partial holds side), adding optional `partial_word_gap` metadata when one unproved lexical remainder leaves the dynamics claim intact. Any `blind_checked = 0` row (e.g., Row DT's Zhu Xi Link 9 prior to verdict landing) appears in `v_blind_check_queue`. |
| **4. `CF` (`13-row-CF-carrier-fit.md`, `CarrierFitCoupling.lean`, `LevelsRelated.lean`)** | `handoffs/13` showed forcing `process <-> web` bridges added bloat on 3/4 checks (`17 vs 1`, `28 vs 16`, `22 vs 12` lines; `45 vs 51` on `alike_within_closed_via_runs`), while `Becoming/LevelsRelated.lean` (`115` LOC on `main`) ALREADY factored 4 finite-horizon siblings into `related_until` + `Flow.levels_related_until`. | **`v_carrier_bloat`** (querying `uses` fan-in + module LOC in `manifest.jsonl` + bridge-vs-direct LOC ledger) | **Anti-bloat CF rule encoded in SQLite/CI:** if instantiating a shared law for carrier `C` via a cross-carrier adapter costs *more* LOC (adapter + proof) than proving `C`'s theorem directly, **forbid the adapter** and keep clean sister theorems (`SYNTHESIS2.md` fallback). Only horizon-indexed equivalence (`related_until` / `runs_related` `16`-LOC candidate) enters `Core` if `≥ 2` actual `Models` carriers delete net lines through it. |
| **5. Human Cold-Read Kit (`tmp/human-cold-read-kit-2026-12-01/` + `COLD-READ-TEST.md`)** | `SIX-DECISIONS.md` flagged `0` attributable unfamiliar human responses (`gpt-6.2-sol` scored `5/5` on both `case_only` and `map_then_case`, failing to discriminate reading effect). | **`v_cold_read_friction`** (`cold_reads` table ingested into `tests.yaml` & SQLite) | Stores participant ID, arm (`case_only` vs. `map_then_case`), `EN`/`ZH`, 5-item scores, Q6 citation check, `Where I got stuck` quotes, and `COLD-READ-TEST.md` Q1–Q4 comprehension checks under the same Firewall-1 visibility (`outcome_if_false` if `map_then_case` humans stall or score below `case_only`). |

---

## 3. Executable 14-Day Schedule (Days 3–14 Building on Live `/Users/ren/theories-spike/`)

> Days 1–2 (`99f14ed` + `ScaleIrreducibility`) already established `Core` (`3` modules, `62` decls, `0` axioms), `Models.ConeDiversity` (`10` decls), `Export.lean` + `check.py` (`210/300` LOC), `4/12` law cards, `10` tests, and `Test A` protocol. Days 3–14 execute the exact Week-1 scientific stress tests before committing `v2` as primary.

### Week 1 (Days 3–7): Two Joins, Three Mathlib Carrier Benchmarks & 20-Record Compression Trial

- **Days 3–4 — Week-1 Join Test 1: Law 4 (*Bounded Monotone Quantity Stops*)**
  - **What we test:** Attempt one shared `Core` abstraction uniting `KERNEL §1.2` Law 4's two unjoined halves:
    1. *Additive Descent* (`Amounts.rests` / `DiscreteDissipative.nat_stretch_balance` — never rises, every active step draws `≥ ε`, `k·ε` exceeds initial budget `b` → finite steps).
    2. *Bounded-Rank Stabilization* (`Becoming/Kernel/Enriched.lean:424-455`: `witnessed_rank_stabilizes`, `monotone_chain_stabilizes_within` — step either satisfies `Steady` or raises `Nat` rank `≤ N` → stabilizes within `N - f j`).
  - **Method:** Parameterize over `Core.Irreducibility.OrderedScale V` (already in `Core/Irreducibility.lean`!) without adding Mathlib or algebraic typeclasses (`Nat` additive vs `Nat` reversed/capped slack `rank + slack = N`).
  - **Pass / Fallback:** Pass if unified proof + both instantiations (`nat_descent_stops` + `bounded_rank_stabilizes`) compile in `≤ 80` LOC, `0` axioms, zero dummy casts. **Fallback (strict CF rule):** if forcing descent + rank into one structure requires ugly subtraction shims or case splits, keep two clean sister lemmas (`Core/Persistence.lean` or `Core/ScaleStop.lean`) rather than bloated unity.

- **Days 3–4 — Week-1 Join Test 2: Law 6 (*Summary Blindness + Enriched `V`-DPI + Both Firewalls + Exact Decoder*)**
  - **What we test:** Extend `Core/FiberBlindness.lean` (`145` LOC, already unifying Firewalls 1–2!) in two directions recommended by `SYNTHESIS2.md` + `KERNEL.md:54`:
    1. *Preorder-valued distinguishability (`V`-DPI):* generalize equivalence `FactorsThrough eq J` to monotone preservation `DistPreserving (d : X → X → V) (f : X → Y) (d' : Y → Y → V)` over a bare `PreorderRel V` (no Mathlib typeclasses!), recovering `fiber_blindness` at `V = Prop` (`eq` vs `¬`) AND providing the monotone composition skeleton for `[0, ∞]` DPI in `Models`.
    2. *Exact decoder converse:* port `Kernel.Modal.exactSummary_iff_fibers` (`KERNEL.md:54`) beside `fiber_blindness` and test whether judging necessity + refutation share a crisp structural lemma or stay clean dual sister theorems (note `KERNEL.md:54` flagged both halves as unjoined!).
  - **Pass / Fallback:** Pass if `FiberBlindness.lean` stays `≤ 220` LOC, `0` axioms, zero typeclass diamond with `Models`, and downstream `Models` base-norm DPI imports cleanly.

- **Days 5–6 — Three Mathlib Carrier Benchmarks (Strict Case-vs-Standalone LOC Gate)**
  Benchmark each of the three priority `v1` Mathlib carriers directly inside `lean/Models/` against verified `v1` standalone baselines, measuring **adapter + bridge + case theorem LOC** vs. `v1`:

  | Benchmark | `v1` Standalone Baseline (Exact Verified LOC) | `v2` Target Construction (`lean/Models/`) | Pass Criterion (Case Size & Clarity) |
  |---|---|---|---|
  | **1. Quantum DPI** | `OperationalSpace/Base.lean` (`657` LOC) + `OperationalSpace/Models/QuantumL3.lean` (`1,079` LOC; `l3_kraus_traceDist_dpi_via_baseNorm` at `:193`) = **`1,736` LOC** (or `Base.lean` + Kraus slice `~200` LOC) | `Models/BaseNormDPI.lean` + minimal finite-dim Kraus CPTP trace-dist instance instantiating `Core`'s `IsScaleDPI` / monotonicity skeleton (no `QuantumOperatorLayer` `520`-decl stack) | Adapter + Kraus DPI proof takes **strictly fewer lines** (`≤ 350` LOC total) than `v1`'s standalone path and matches `l3_kraus_traceDist_dpi_via_baseNorm` exact statement. |
  | **2. Anytime Ville Supermartingale** | `ConstructiveSynthesis/VilleSupermartingale.lean` = **`720` LOC** (`anytime_ville_inequality` at `:493`, `anytime_ville_inequality_sharp` at `:552`) | `Models/VilleMartingale.lean` using `Core.Persistence` (`Reach` / prefix closure / stopped-process invariant) for first-crossing freezing + `treeProb K (crossed M (1/α)) [] T ≤ α` | Core persistence bridge saves repeated finite-tree induction boilerplate; total file **strictly `< 500` LOC** (net saving vs. `720` LOC) with explicit sharpness witness preserved. |
  | **3. Wald–Chernoff Detection Lower Bound** | `ConstructiveSynthesis/WaldChernoffDetection.lean` = **`1,394` LOC** (`wald_chernoff_lower_bound` at `:1022`, `stochastic_competing_clocks_impossibility`) | `Models/WaldChernoff.lean` reusing `Core.FiberBlindness` (zero-KL blindness as `fiber_blindness` corollary!) + discrete KL chain rule + binary KL DPI | Binary-KL DPI + competing-clocks impossibility compile cleanly in **strictly `< 900` LOC**; passive blindness `α_T + β_T = 1` reduces cleanly to `Core` / zero-KL without bespoke tree wrapper bloat. |

- **Day 7 — 20-Record Compression Trial (Quarried from `v1` `F01`)**
  - Select a connected cluster of **20 `F01` records** from `/Users/ren/theories/tmp/v1-archive-2026-12-01.sqlite` (`SELECT id, title, modules_json FROM records WHERE family='F01'` — specifically the `Flow` / `LevelsRelated` / `Continuation` / `WhatLasts` finite-horizon exhaustion & coupled-blindness cluster, e.g., `own-count-misses-joint-excess`, `what-lasts-is-fed-from-within-through-a-loop`, `copied-witnesses-change-nothing`, and `LevelsRelated`'s 4 unified siblings).
  - Compress all 20 record claims into `Core` theorems + Premise-Breakdown parameters + `disposition.tsv` entries.
  - **Hard Metric:** Count net new Lean declarations required in `v2`: target **`3–6` declarations**; **`≥ 15` declarations triggers Kill Criterion #3** (meaning we are transcribing `v1`, not compressing!).

### Week 2 (Days 8–14): Generated Views, Remaining Law Cards, Test A, Cold Read & Day-14 Gate

- **Days 8–9 — Generated SQLite (`spike.sqlite`) & Views Compiler**
  - Add SQLite view generation (`v_front_ledger`, `v_law_census`, `v_wisdom_map`, `v_carrier_bloat`, `v_cold_read_friction`) inside `tools/check.py` (keeping `tools/ <= 2` files; verify `Export.lean + check.py` against `300` LOC cap — if SQLite view generation pushes past `300` LOC, decide cleanly whether views live in SQL `.sql` view definitions checked by `check.py` or raise cap once to `500` LOC per `proposals/AGENTS.md.proposed`!).
  - Populate initial `disposition.tsv` covering `FD`'s `63` closed rows + the `20`-record compressed `F01` trial, and migrate Row DT's blind-checked Link 9 + `r-way-theway` (`0/19` direct agreements) into `wisdom_links.jsonl` under `v_wisdom_map`.

- **Days 10–11 — Expand Situation Cards (`4/12 → 8–10/12`) Guided by `v_law_census`**
  - Close the highest-value `Handoff 09` gaps (`v_law_census` empty cells), prioritized strictly by shared cross-domain usefulness:
    - `#5 Joint Excess & Feeding Loops` (`own-count-misses-joint-excess` + `what-lasts-is-fed-from-within-through-a-loop` + Law 4)
    - `#6 Bounded-Window & Pigeonhole Recurrence` (`FiniteCounting` / `ReturnsInTime` / `ListedReadings`)
    - `#7 Closed Self-Refit Lock vs. External Turn` (`ClosedCapture.lock_outlives_loss` + `ShareMixing.forgets_iff` / Zhu Xi & Law 0/9 boundary)
    - `#8 Competing Clocks & Switch Headroom` (`PacedStock` / `SeamLoop` + `WaldChernoff` + `RAD-GZIP-1` / `LSO-TCLAB` refutations upfront)
    - `#9 Statistical Verification & Anytime Refutation` (`Ville` + `AgentDojo-Audit` + `RT-STAGE-2`)
    - `#10 Compositional Multi-Scale Viability` (`CL`–`CL6` coupled stride-2 floor `191` / `SealTree` scope notes + `WS`/`OpenComposition`)

- **Days 11–13 — Empirical Test A + Unfamiliar Human Cold Reads**
  - **Run `TEST-A-BLIND-AUDIT`** per frozen protocol ([`/Users/ren/theories-spike/experiments/test-a-blind-audit-protocol.md`](file:///Users/ren/theories-spike/experiments/test-a-blind-audit-protocol.md)): lock `3–5` external public AI/agent pipeline post-mortem commits, run blinded Arm A (4-law Premise-Breakdown + `TV=0` + receipt audit, 2h cap) vs. Arm B (independent published 1-page SRE/ML-eval checklist, 2h cap), score blinded precision & recall on executed reproducers/ground truth, and log into `tests.yaml` + `v_cold_read_friction`.
  - **Run Unfamiliar Human Cold Reads** with Ren using [`/Users/ren/theories/tmp/human-cold-read-kit-2026-12-01/`](../human-cold-read-kit-2026-12-01/README-FOR-REN.md) (`2–5` humans on `ONE-PAGE` + `REPAIR-COOP-TRANSFER`) plus `theories-spike/COLD-READ-TEST.md` (`1–2` humans on `spike/README.md` + 1 law card), logging exact verbatim scores and `Where I got stuck` into `v_cold_read_friction`.

- **Day 14 — Comprehensive Gate & Go/No-Go Decision (`v2` Promotion vs. Kill)**
  - Run full verification (`lake +leanprover/lean4:v4.30.0-rc2 build Core Models`, `Export.lean`, `check.py --check`, SQLite view integrity checks).
  - Present Ren: `v_law_census` snapshot, 3 carrier benchmark LOC report, 20-record `F01` compression ratio, `Test A` blinded results, and human cold-read transcript logs.

---

## 4. Explicit Kill Criteria (When to Abort, Split, or Narrow)

Combine `SYNTHESIS2.md` Week-1 kills, `theories-spike/proposals/DIRECTION.md.proposed` Day-14 kills, `CF` bloat guards, and empirical honesty rules into **seven objective tripwires**:

1. **Join Contortion Kill (Week 1, Days 3–4):** If unifying Law 4 (descent + rank) or Law 6 (blindness + DPI + decoder) requires case splits, dummy algebraic structures, Mathlib typeclass leakage into `Core`, or **more lines than separate proofs**, **drop the forced join** and keep clean sister theorems (`SYNTHESIS2.md` fallback).
2. **Carrier Overhead Kill (Week 1, Days 5–6):** If *any* of the 3 Mathlib benchmarks (**Quantum DPI** vs `1,736`/`657` LOC, **Ville** vs `720` LOC, **Wald–Chernoff** vs `1,394` LOC) takes **more lines** as a `Core`-instantiated case than a direct standalone proof (`v_carrier_bloat` flags ratio > `1.0`), **abort cross-carrier wrapping** on that domain (Row CF lesson).
3. **Transcription-Not-Compression Kill (Day 7):** If folding the `20` overlapping `F01` `v1` records yields **`≥ 15` new Lean declarations** instead of the `3–6` target, the `Core` premise parameterization is failing to factor the theory — stop migration and redesign premise signatures before migrating another record.
4. **Tooling & DSL Bloat Kill (Ongoing):** If non-Lean verification/SQLite/generator tooling exceeds **`300` LOC** (`check.py` hard cap — or **`500` LOC** only if explicitly approved via `AGENTS.md.proposed`), or reintroduces custom macros, CJK Lean identifiers (`«...»`), or hand-edited counts, freeze and strip immediately.
5. **Empirical Diagnostic Parity / Defeat (`outcome_if_false`, Days 11–13):** If Arm B (the published external 1-page SRE/ML-eval checklist) ties or outperforms Arm A on precision and recall across the `n = 3–5` `Test A` post-mortem codebases — **and** `RT-STAGE-2` equal-budget `0.680` control ties adaptive Ville — **demote all applied engineering superiority claims to `INTERPRETED`** (`tests.yaml` rule).
6. **Human Cold-Read Comprehension Kill (Days 11–14):** If unfamiliar human readers on `theories-spike/COLD-READ-TEST.md` cannot restate a law card's reversal vs. collapse condition or separate `PROVED` / `TESTED` / `OFFERED` cleanly within 15 minutes (or score worse / report severe confusion on `map_then_case` vs `case_only` in `human-cold-read-kit-2026-12-01`), **halt structural expansion** until Situation Cards and `README.md` pass human comprehension.
7. **Dual-Head Sprawl Kill (Governance):** If substantive new theorems resume landing on `v1` `main` while `v2` is running (two active growing trees at once), halt one immediately per `SYNTHESIS2.md`.
