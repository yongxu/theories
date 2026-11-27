# Hypothesis & Premise Clustering Report

> **AI-written analysis (27 November 2026, Synergy Front, branch `feat/synergy-front-20261127`).** No human has reviewed this document. Every count and wording below is deterministically computed by [`analyze_spine_and_hypotheses.py`](analyze_spine_and_hypotheses.py) into [`hypothesis_clusters.json`](hypothesis_clusters.json), cross-verified against [`theories/becoming/results/atlas/JOINS.md`](../../../../../../theories/becoming/results/atlas/JOINS.md), [`theories/becoming/results/atlas/entries/premises.json`](../../../../../../theories/becoming/results/atlas/entries/premises.json), and all `614` files in `theories/becoming/results/records/*.json`.

---

## 1. Exact Corpus Parity Check (`JOINS.md` & `premises.json`)

| Store | Measured Metric | Exact Value | Parity Reference |
|---|---|---:|---|
| **Result Records (`records/*.json`)** | Total record files | **614** | `606` live (`583` `recorded-checked` + `20` `reviewed-scoped` + `3` `open`), `8` non-live (`7` `superseded` + `1` `withdrawn`) |
| **Live Record Hypotheses** | Total live hypothesis entries | **1,433** | Exact match to `JOINS.md` (`1,433, 1,353`) |
| **Live Hypothesis Wordings** | Distinct English wordings | **1,353** | Exact match to `JOINS.md` (`1,433, 1,353`) |
| **Normalized Syntactic Skeletons** | Full-entry variable/symbol-stripped skeletons | **1,351** | `94.28%` of hypotheses are compound multi-clause paragraphs |
| **Atomic Clauses (split at `;` / `. `)** | Total atomic clauses / distinct normalized clauses | **3,607 / 3,091** | Top clause `"no axiom"` appears `214×` |
| **Extracted Lean Premises (`premises.json`)** | Total premise entries | **1,782** | `1,745` `hypothesis of a law`, `11` `commitment of the representation`, `9` `World premise`, `7` `local hypothesis`, `6` `dynamics and correspondence`, `4` `ethics or practice` |
| **Top-25 Canonical Template Coverage** | Live hypotheses matching ≥ 1 template | **1,332 / 1,433** (`92.95%`) | `101 / 1,433` (`7.05%`) domain-specific residuals |

### Why Raw Wording Deduplication Only Saves `80` Entries (`1,433 → 1,353`)
Raw record `hypotheses` are authored as compound multi-sentence paragraphs bundling three distinct kinds of commitments into one block:
1. **Axiom / Toolchain policy** (`"No axiom."`, `"Zero-axiom Lean Init core..."`, `"Periphery: Mathlib reals."`)
2. **Modelling / Representation choices** (`"Discrete steps, counted from step 0; natural-number levels, needs and amounts."`, `"Decidable equality..."`)
3. **Theorem-specific Lean binders** (`Balance`, `Dependent`, `Acting`, `ReadsShare`, `Unread`, `OpenComponent`, `Unrestricted sig`)

When normalized only as full paragraphs, `1,433` entries collapse to `1,351` skeletons; when split into atomic clauses and matched against canonical Lean-backed premise templates, **`1,332 / 1,433` (`92.95%`)** resolve cleanly onto **`25` canonical standardization templates** across **`18` structural families**.

---

## 2. Structural Families & `premises.json` Lean Heads

### 2.1 Live Hypotheses by Structural Family (`hypothesis_clusters.json`)
*(Multi-label: one compound hypothesis paragraph can instantiate multiple structural families.)*

| Structural Family | Live Hypotheses Matching | Structural Family | Live Hypotheses Matching |
|---|---:|---|---:|
| Process & Run Structure | 675 | Witnesses & Countermodels | 118 |
| Decidability & Finiteness | 327 | Learning, Inquiry & Codes | 110 |
| Foundations & Axiom Policy | 286 | Observation, Quotient & Lumping | 104 |
| Dependence, Support & Agency | 235 | Composition, Interfaces & Handoffs | 96 |
| Exchange & Balance Dynamics | 202 | Closure & Invariance | 90 |
| Order & Quantitative Bounds | 192 | Evolution, Lineage & Descent | 88 |
| Time & Carrier Commitments | 171 | Metaethics & Scope Boundary | 88 |
| Selection, Capture & Rule-Shaping | 168 | Periphery (`L2` Reals & `L3` Operator) | 66 |
| Regime Margins & Stock Drawdown | 145 | Pace, Cadence & Deadlines | 46 |

### 2.2 Top Lean Namespace Heads in `premises.json` (`1,782` entries)
The `1,782` extracted premise entries cluster overwhelmingly around a small spine of Lean namespaces:
- `Becoming.Web` (`641` refs), `Becoming.Optimum` (`562`), `Becoming.Flow` (`488`), `Becoming.RegimeMargin` (`111`), `Becoming.World` (`74`), `Becoming.RuleRebuilding` (`56`), `Becoming.ClosedCapture` (`54`), `Becoming.ReadInTime` (`53`), `Becoming.Amounts` (`40`), `Becoming.TurningInTime` (`40`), `Becoming.CountedCodes` (`39`), `Becoming.RuleShaping` (`36`), `Becoming.ReadingLoop` (`35`), `Becoming.GroupEnding` (`35`), `Becoming.Tolerance` (`35`).

### 2.3 Most Repeated Exact Wordings & Normalized Clauses
- **Top exact wordings:** `"Discrete steps, counted from step 0; natural-number levels, needs and amounts."` (`20×`), `"Discrete steps."` (`14×`), `"Discrete steps, natural-number amounts."` (`10×`), `"Periphery: Mathlib reals."` (`9×`), `"A part is a decided family (part : F → Bool)."` (`6×`), `"Balance (Flow.Balances)."` (`5×`), `"Whole-number amounts."` (`4×`), `"Discrete steps, whole-number amounts."` (`4×`).
- **Top normalized atomic clauses (`3,607` total):** `no axiom` (`214×`), `discrete steps` (`30×`), `discrete steps counted from step <VAR>` (`25×`), `natural number levels needs and amounts` (`21×`), `balance` (`13×`), `discrete steps natural number amounts` (`10×`), `periphery mathlib reals` (`9×`), `part is decided family` (`8×`).

---

## 3. Top-25 Highest-Yield Standardization Templates (Rule-1 Semantics Preserved)

Each template below pairs a standardized canonical wording with its **exact Lean binder pattern** and **Rule 1 semantics guard** so compressing prose never weakens or alters formal hypotheses.

| Rank | Template ID | Live Hits | Primary | `premises.json` Hits | Canonical Standardized Wording | Exact Lean Binder / Check | Rule 1 Semantics Guard |
|---:|---|---:|---:|---:|---|---|---|
| 1 | `T24_supplied_parameters_and_carriers` | 502 | 82 | 277 | Generic polymorphic carriers and supplied parameters (`Type u`, `Rel`, `Family`, `Situation`) with no unstated structural axioms. | `{S A F C : Type*} (R : Rel ...)` | No hidden finiteness, decidability, or symmetry is assumed unless explicitly listed. |
| 2 | `T01_zero_axiom_init_core` | 286 | 286 | 2 | Zero-axiom Lean Init-only core (no `propext`, `Classical.choice`, `Quot.sound`, or `funext` unless explicitly noted). | empty axiom report (`#print axioms = []`) | Never claim axiom-freedom when Mathlib `ℝ` or `Classical` is imported. |
| 3 | `T23_determined_process_and_runs` | 268 | 47 | 291 | Process transition structure (`Process S A`, `Run P`, `Trace P`, or deterministic `next` step map). | `(P : Process S A) (r : Run P)` / `(next : S → A → S)` | Distinguish nondeterministic relational `Process` from deterministic `next`. |
| 4 | `T05_finite_listed_distinct` | 200 | 84 | 87 | Finite carrier or active subset given as an explicit duplicate-free list (`Distinct` / `List` / `Fintype`). | `(cs : List F) (hDistinct : Distinct cs)` / `[Fintype α]` | Preserves list-vs-`Prop` distinction (`Distinct` list vs abstract `Fintype`). |
| 5 | `T25_monotone_numeric_inequalities` | 192 | 12 | 814 | Order & quantitative threshold premises (positivity, monotonicity, `a ≤ b` / `a < b` slack conditions). | `(hPos : 0 < x) (hLe : a ≤ b) (hMono : Monotone f)` | Strict (`<`) vs weak (`≤`) inequalities are load-bearing for termination/separation. |
| 6 | `T04_decidable_equality_predicates` | 189 | 117 | 12 | Constructive decidability (`Decidable` / `DecidableEq` / `Bool` indicator) for the specified carrier or predicate. | `[DecidableEq α] [DecidablePred P]` / `(part : α → Bool)` | Retains constructive `Decidable` binders without smuggling `Classical.propDecidable`. |
| 7 | `T07_activity_needs_support` | 171 | 93 | 119 | Activity needs support: a relatum/formation is active only where levels meet its required threshold (`Dependent`). | `(hDep : World.Dependent w)` / `(hSup : Web.Supported ...)` | Keeps exact direction (`active → supported`) vs `Embodied` (`↔`). |
| 8 | `T13_selection_blind_beyond_coupling` | 156 | 53 | 336 | Selection / optimization reads only what couples into the objective or share weighting over a specified horizon. | `(hCoupled : ...) (order : ...) (w : Weighting ...)` | Keeps explicit whether coupling is static, step-local, or pooled across agents. |
| 9 | `T06_world_balance_accounting` | 145 | 71 | 90 | Balance: every level change across a step equals total given minus total taken (`Flow.Balances` / `World.Balanced`). | `(hBal : Flow.Balances ...)` / `(hBal : World.Balanced w)` | Distinguish global `Balances` from local `BalancesOn` (singleton/coupled only). |
| 10 | `T16_regime_margin_headroom_drawdown` | 145 | 50 | 179 | Regime margin & stock constraints (`FromNothing`, `Keeps`, `Short`, `Meets`, reserve headroom ≥ floor). | `(hFrom0 : FromNothing ...)` `(hKeeps : Keeps ...)` | Distinguish bounded-cap (`hi`) laws from uncapped (`taken_below`) laws. |
| 11 | `T02_discrete_steps_from_zero` | 140 | 103 | 7 | Discrete steps indexed by `Nat` from `0`. | `(t : Nat)` / `(step : Nat → S → ...)` | Distinct from continuous-time (`ℝ`); preserves `Nat` induction and finite prefixes. |
| 12 | `T21_concrete_witness_countermodel` | 118 | 34 | 12 | Concrete finite witness / countermodel construction exhibiting separation on a named finite plant. | concrete `def` on `Bool` / `Fin k` / finite inductive carrier | Rule 2: a finite witness proves existential possibility/refutation, not universal necessity. |
| 13 | `T20_learning_inquiry_refutation` | 110 | 38 | 57 | Learning & inquiry: finite-prefix testing, probe admission, refutation-based elimination, or code adoption from hearings. | `(probe : ...) (hist : List ...) (hSound : ...)` | Preserves exact epistemic access (probe/history visibility vs hidden state). |
| 14 | `T12_quotient_observation_agreement` | 104 | 37 | 112 | Observation / quotient readout: monitor or lumped part depends only on agreement classes (`Respects Agree`, `GoAlikeUnder`). | `(Agree : U → U → Prop) (hResp : Respects Agree cert)` | Preserves equivalence-free `Respects` vs full equivalence relation requirements. |
| 15 | `T08_only_active_give_take` | 98 | 17 | 45 | Only active relata/formations give (`Acting`) and take (`Taking`) across a step. | `(hAct : Flow.Acting ...) (hTake : Flow.Taking ...)` | Do not merge `Acting` and `Taking` unless the theorem uses both. |
| 16 | `T17_open_composition_interface_handoff` | 96 | 22 | 56 | Compositional contract / epoch handoff (`OpenComponent`, `composeContract`, revocable post-proposal gate, shared pool). | `(C₁ C₂ : OpenComponent ...) (hGate : ...)` | Aggregate composition requires explicit interface/compatibility hypotheses, not component viability alone. |
| 17 | `T09_supplied_exchange_law` | 94 | 30 | 42 | Exchange relation / `ReadOffExchange` (with optional `withRest` closing the environment as one relatum). | `(E : ExchangeLaw ...)` / `(hROE : World.ReadOffExchange ...)` | Preserves heterogeneous vs homogeneous `Flow` scope (critical for the 3 open K3 findings). |
| 18 | `T03_nat_amounts_levels` | 89 | 21 | 1 | Natural-number (`Nat`) levels, needs, and exchange amounts (least positive unit `1`, saturating subtraction). | `(level need take give : ... → Nat)` | Saturating `Nat` subtraction (`a - b = 0` for `a ≤ b`) is load-bearing; not interchangeable with `ℤ`/`ℝ`. |
| 19 | `T18_evolution_lineage_offspring` | 88 | 14 | 97 | Lineage & descent: parent-to-offspring lists (`kids`), generation indexing, or group-structured reproduction. | `(kids : ...) (hDesc : Flow.Descent ...)` | Preserves closed-lineage vs open-recruitment assumptions. |
| 20 | `T19_metaethics_continuation_firewall` | 88 | 33 | 17 | Metaethical firewall & widening: `Significance`, `Unrestricted sig` (continuation condition), and `ReadsOnlyDynamics.not_entails`. | `(sig : Pos → Nat → F → Prop) (hDyn : ReadsOnlyDynamics law)` | **Critical:** `not_entails` requires an inhabited witness + dynamics-only predicate; never treat `Unrestricted` as entailed. |
| 21 | `T22_mathlib_real_prob_operator` | 66 | 26 | 10 | Mathlib `ℝ`/`ℂ` periphery: `FinDist`, `FinKernel`, Gaussian bounds, or Type I CPTP channels (`DensityState`, `KrausChannel`). | `[Fintype n] (ρ : DensityState n) (K : FinKernel U V)` | Explicitly leaves the 0-axiom Init-only core and uses Mathlib axioms (`Classical.choice`, `propext`, `Quot.sound`). |
| 22 | `T10_closure_reachability_invariant` | 61 | 22 | 51 | Closure / invariance: region closed under admissible steps or coupling relation (`ClosedUnder`, `WithinClosure`, `Invariant`). | `(hClosed : ClosedUnder rel R)` / `(hInv : Invariant P I)` | Distinguishes finite-step `Reach` from eternal `Viability.Kernel`. |
| 23 | `T15_cadence_pace_latency_window` | 46 | 21 | 71 | Cadence / deadline constraint: rule refresh period, observation delay, or bounded response window (`h`, `K`, `N`). | `(period delay horizon : Nat) (hWindow : ...)` | Exact inequality sharpness (`K + 1 ≤ 2*h`, off-by-one step indices) must not be coarsened. |
| 24 | `T11_viability_kernel_certificate` | 30 | 14 | 42 | Viability kernel / certificate: invariant safe set closed under controlled steps above a viability floor (`Viability.Kernel`). | `(cert : Viability.Certificate P V)` / `(hK : Viability.Kernel P V s)` | Universal `Kernel` (all runs stay safe) is strictly stronger than existential `Keepable`. |
| 25 | `T14_rule_capture_unread_lock` | 27 | 5 | 50 | Capture & unread lock: rule read monotonically from share (`ReadsShare`), favouring kept upward, external loss unread (`Unread`). | `(hReads : ReadsShare ...)` `(hUnread : ClosedCapture.Unread ...)` | Preserves `ReadsShare` sense (on rule vs on reading/mind). |

---

## 4. Recommended Standardization Protocol (for Atlas / Record Generation)

1. **Factor Boilerplate into Structured Record Tags:** Replace the ~`500` repeated free-prose openings (`"No axiom."`, `"Discrete steps, counted from step 0; natural-number levels, needs and amounts."`, `"Decidable equality..."`, `"Periphery: Mathlib reals."`) with structured schema tags (`T01`–`T05`, `T22`) rendered deterministically, reserving free prose strictly for theorem-specific structural bindings.
2. **Pin Every Hypothesis Clause to Its Lean Predicate Head:** Where `premises.json` already maps `1,745` `hypothesis of a law` entries onto `Becoming.Web`, `Becoming.Optimum`, `Becoming.Flow`, etc., emit the normalized Lean binder signature (`T06`–`T21`) alongside the English wording so `atlas_index.py` joins by Lean symbol rather than brittle regexes on prose.
3. **Keep the `101` Domain-Specific Residuals Explicit:** The `101` unmatched hypotheses (e.g., tie-breaking rules in `HeldForReading.byReading`, reading convention notes in `GenerativeComparison`, and specific finite-world designs) carry genuine semantic differences and should remain explicit rather than forced into coarse buckets.
