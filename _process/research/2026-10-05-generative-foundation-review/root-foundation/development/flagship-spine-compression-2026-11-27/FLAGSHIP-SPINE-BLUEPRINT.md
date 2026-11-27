# Flagship Spine Blueprint — Radical Codebase Compression & Three-Layer Spine

> **AI-written blueprint (27 November 2026, Synergy Front, branch `feat/synergy-front-20261127`).** No human has reviewed this document. All numbers below are deterministically computed by [`analyze_spine_and_hypotheses.py`](analyze_spine_and_hypotheses.py) into [`FLAGSHIP-SPINE-SPEC.json`](FLAGSHIP-SPINE-SPEC.json) from the live worktree baseline (`becoming-verification.json` receipt `20261127T021500.926859Z`, Lean `v4.30.0-rc2`) and read-only snapshots of peer branches `feat/universal-kernel-unification-20261127` (`[Pending UK]`) and `feat/generative-viability-core-20261127` (`[Pending GV]`). Epistemic honesty (`Rule 2`, `ReadsOnlyDynamics.not_entails`) is our baseline floor; nothing here retires or deletes any file in the Extended Ledger.

---

## 1. The Architectural Problem & Discovery

Across the `L0`–`L1` core (`experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/*.lean`), the live repository has grown to **`447` `.lean` files (`373,140` lines, `22,543` theorems across `450` closure modules)** plus **`19` periphery modules** (`periphery-manifest.json`). Of those `447` files:
- **`115 / 447` (`25.73%`)** are leaf modules with `0` incoming `Becoming.*` imports (`103` core, `6` instance, `5` application, `1` legacy periphery `Becoming.FallibleInquiry`).
- **`199 / 447` (`44.52%`)** lie outside the transitive import closure of `Becoming.MasterSpine ∪ Becoming.AlignmentSpine ∪ Becoming.SeamLoop` (`248` modules: `234` in `MasterSpine`, `204` in `AlignmentSpine`, `248` in `SeamLoop`).

A newcomer or independent reviewer cannot audit `373,140` lines of Lean before verifying the central claims of the Theory of Becoming. Operationalizing Priority #3 of [`_process/DIRECTION.md`](../../../../../../_process/DIRECTION.md), this blueprint separates a slim, human-auditable **Flagship Spine** (**`26` landed modules** = `22` `L0`/`L1` core + `4` `L2`/`L3` periphery, plus **`2` pending peer-session umbrellas**: `#20 UniversalKernel` `[Pending UK]` and `#21 GenerativeViability` `[Pending GV]`) cleanly above the **Extended Ledger** (`425` remaining `Becoming.*` modules + `15` remaining periphery modules).

### Compression Ratio at a Glance

| Slice | Module Count | Direct Lines | Direct Theorems | Transitive `Becoming.*` Closure | Status |
|---|---:|---:|---:|---:|---|
| **Flagship Core (`L0` + `L1`)** | **22** | **36,804** (`9.86%`) | **1,395** | **248 / 447** (`55.48%`) | `[Landed on main]` (`Frame` upgraded `[Pending UK]`) |
| **Flagship Periphery (`L2` + `L3`)** | **4** (`10` files w/ `QOL` submodules) | **13,548** | **540** | imports `OpenComposition`, `OplaxHistory`, `PacedStock`, `RelSpan`... | `[Landed on main]` |
| **Pending Peer Umbrella `#20`** | `UniversalKernel` (`5` files) | — | **34** (`69` decls) | unifies `L0` (`Frame` Tier 0a) → `L1`/`L2`/`L3` | `[Pending UK]` (`20261127T023541.915974Z`) |
| **Pending Peer Umbrella `#21`** | `GenerativeViability` (`4` files) | — | **124** (`244` decls) | constructive `R`, `O*`, `⊗` over `EndogenousHeadroomDP` + `L2`/`L3` | `[Pending GV]` (`20261127T084405.661671Z`) |
| **Extended Ledger (`Becoming.*`)** | **425** | **336,336** (`90.14%`) | **21,148** | Preserved intact; Wave 2/3 Rule 9 subtraction targets `G1` | `[Landed on main]` |
| **Extended Periphery (`L2`/Domain/Legacy)** | **15** | **11,317** | **593** | Domain bridges (`FreeEnergyReals`, `EntropyProduction`, etc.) | `[Landed on main]` |

> **Key Structural Receipt:** The `22` Flagship Core modules contain under **`10%` (`9.86%`)** of `Becoming/*.lean` source lines, yet their transitive import closure (`248` modules) matches the **exact** union `MasterSpine ∪ AlignmentSpine ∪ SeamLoop` (`248/447`) and pulls in every foundational hub (`Witnesses` in-degree `44`, `Frame` `23`, `CoreHelpers` `21`, `Prelude` `20`, `Recurrence` `18`, `Decidedness` `15`, `Grammar` `14`, `GrammarLaws` `13`, `OpenComposition` `13`).

---

## 2. The Flagship Spine (`26` Landed Modules + `#20 UniversalKernel` + `#21 GenerativeViability`)

### 2.1 `L0` Kernel & Universal Core (`6` Landed + `#20 UniversalKernel` `[Pending UK]`)

| # | Module | Status | Lines | Theorems | Closure | Role in the Spine |
|---:|---|---|---:|---:|---:|---|
| 1 | `Becoming.Frame` | `[Landed on main]` / `[Upgraded Pending UK Tier 0a]` | 304 | 33 | 5 | `Frame`, `Run`, `ClosedUnder`/`WithinClosure`, `Invariant`; `[Pending UK]` adds Init-only Tier 0a `Respects`, `singleProcess`, `agree_refutes_factorizing_cert`, `widening_heals_iff`, detaching `World`/`Witnesses` (`L0-kernel` `13→11`) |
| 2 | `Becoming.Grammar` | `[Landed on main]` | 931 | 75 | 1 | `0`-import root of relational grammar primitives (`«际»`, `«及»`, `«类»`, `«生»`, `«亡»`, `«住»`, `«生生»`) |
| 3 | `Becoming.GrammarLaws` | `[Landed on main]` | 2,887 | 224 | 4 | Universal closure, persistence, and regularity laws on the grammar |
| 4 | `Becoming.Viability` | `[Landed on main]` (`[Detached Witnesses on UK]`) | 347 | 27 | 10 | `Viability.Kernel`, `Viability.Certificate`, eternal step-safety invariance |
| 5 | `Becoming.World` | `[Landed on main]` (`[Moved L0→L1 on UK]`) | 137 | 2 | 6 | Exchange world structure, `Balanced`/`Dependent`/`Acting`/`Taking`, `ReadOffExchange` |
| 6 | `Becoming.RelSpan` | `[Landed on main]` | 1,051 | 38 | 2 | Relational spans (`RelSpan`), `mapTrace`, cross-scale correspondence substrate |
| **#20** | **`UniversalKernel`** (`5` submodules) | **`[Pending UK]`** | — | **34** | cross-layer | `L0-universal` (Mathlib): `AdmissibleMap`, `Distinguishability`, `dpi_comp`, `ContractiveTube.certifies_kernel`, Tier 0a `L3` commutant-drain split, standalone `MetaethicalFirewallWitness`, and **4 separated Tier +1 predicates** (`JointPOVMCompatiblePair`, `ProjectiveNonDisturbing`, `UniversalBellLocality`, `UniversalBroadcastable`) |

### 2.2 `L1` Core Pillars (`16` Landed Modules, Zero-Axiom Init-Only)

#### Pillar A — Blindness & Drain (`3` modules)
| # | Module | Status | Lines | Theorems | Closure | Role in the Spine |
|---:|---|---|---:|---:|---:|---|
| 7 | `Becoming.Selection` | `[Landed on main]` | 989 | 70 | 33 | Selection blind beyond coupling closure and pooled selection laws |
| 8 | `Becoming.ClosedCapture` | `[Landed on main]` | 995 | 62 | 91 | Meta-attractor capture lock (`Locked`, `Unread`, `Accrues`, `ReadsShare`) |
| 9 | `Becoming.UnifiedDrawdown` | `[Landed on main]` | 3,368 | 105 | 186 | Unified overdraw, temporal aliasing, open fleet restraint (carries `1` honest open `K3` scope) |

#### Pillar B — Turning & Recognition (`5` modules)
| # | Module | Status | Lines | Theorems | Closure | Role in the Spine |
|---:|---|---|---:|---:|---:|---|
| 10 | `Becoming.PacedStock` | `[Landed on main]` | 2,377 | 49 | 160 | Fine-step stock under coarse rule cadences (`pace_margin_feasibility_window_exact`) |
| 11 | `Becoming.AdaptiveLoops` | `[Landed on main]` | 1,317 | 60 | 145 | Assume-guarantee joint viability kernel (`assume_guarantee_joint_kernel`) & unread collapse |
| 12 | `Becoming.PremiseRecognition` | `[Landed on main]` | 1,598 | 74 | 132 | Finite-prefix monitor bounds and 3-class premise-recognition refutability envelope |
| 13 | `Becoming.PerformativeRecognition` | `[Landed on main]` | 1,023 | 33 | 241 | Performative facade compliance, probe-schedule gaming, and private challenges |
| 14 | `Becoming.EndogenousDetectionRace` | `[Landed on main]` | 4,573 | 154 | 239 | Pre-capture endogenous detection race in time and lock-out thresholds |

#### Pillar C — Composition, Scale & Terminal Spine (`7` modules)
| # | Module | Status | Lines | Theorems | Closure | Role in the Spine |
|---:|---|---|---:|---:|---:|---|
| 15 | `Becoming.OpenComposition` | `[Landed on main]` | 2,336 | 39 | 74 | `OpenComponent` contracts, `close_contract_kernel`, `compose_close_interchange` |
| 16 | `Becoming.OpenEndedComposition` | `[Landed on main]` | 2,688 | 123 | 158 | Open-ended epoch handoffs and anchored vs. unanchored self-revision |
| 17 | `Becoming.HandoffOptionEntry` | `[Landed on main]` | 1,915 | 49 | 244 | Option-value coarsening loss, XOR entry screening, revocable headroom gates |
| 18 | `Becoming.OplaxHistory` | `[Landed on main]` | 785 | 22 | 124 | Oplax `Span(F)` history comparison, `FiberViabilitySplit`, Causal Goodhart |
| 19 | `Becoming.DoubleKernel` | `[Landed on main]` | 1,829 | 36 | 125 | Guarded double-category certificate kernel (`guarded_oplax_sound`) |
| 20 | `Becoming.SeamLoop` | `[Landed on main]` | 864 | 24 | 248 | Terminal six-seam alignment loop integrating indistinguishability, detection, handoffs, and firewall |
| 21 | `Becoming.MasterSpine` | `[Landed on main]` | 3,955 | 63 | 234 | Terminal `L1` synthesis (`WholeArchitecture`, grammar lifts, K6 firewall; already `-1,141` lines vs. Nov 25 audit) |

#### Pillar D — Ethics & Epistemic Firewall (`1` module)
| # | Module | Status | Lines | Theorems | Closure | Role in the Spine |
|---:|---|---|---:|---:|---:|---|
| 22 | `Becoming.Significance` | `[Landed on main]` | 535 | 33 | 29 | Defines `ReadsOnlyDynamics`, `admits_rival`, and `ReadsOnlyDynamics.not_entails` (`L4` ethics boundary) |

### 2.3 `L2` Continuous/FEP/Transfer, `L3` Operator & Constructive Frontier (`4` Landed + `#21 GenerativeViability` `[Pending GV]`)

| Slot | Module | Layer | Status | Lines | Theorems | `Becoming.*` Seeds | Role in the Spine |
|---:|---|---|---|---:|---:|---:|---|
| 23 | `ObservationalFidelity` | `L2-continuous` | `[Landed on main]` | 1,513 | 70 | `Becoming.OplaxHistory` (+ `FiniteProbKrylov`, `AlignmentReals`, `BecomingReals`) | TV-DPI, Dobrushin contraction, `MetricLaxSim` tube transfer |
| 24 | `SurvivalDistinguishability` | `L2-continuous` | `[Landed on main]` | 304 | 16 | `Becoming.OplaxHistory` (+ `FiniteProbKrylov`) | `n - 1` Krylov horizon distinguishability over finite-mode survival |
| 25 | `QuantitativeTransfer` | `L2-continuous` | `[Landed on main]` | 2,191 | 83 | via `ObservationalFidelity` | Youden `J ≤ TV`, sequential Gaussian sample-vs-lag wall, panel variance floor |
| 26 (`#19`) | `QuantumOperatorLayer` (`7` files) | `L3-operator` | `[Landed on main]` | 9,540 | 371 | `Becoming.OpenComposition`, `Becoming.OplaxHistory`, `Becoming.PacedStock` | Type I operator algebra, CPTP DPI, `pauli_xz_no_joint_povm`, `luders_nondisturb_iff_commute`, commutant drain, Petz recovery |
| **#21** | **`GenerativeViability`** (`4` files) | `L1/L2/L3-constructive` | **`[Pending GV]`** | — | **124** (`244` decls) | `EndogenousHeadroomDP`, `OpenComposition`, `HandoffOptionEntry`, `Significance`, `ObservationalFidelity`, `FreeEnergyReals`, `ExpectedFreeEnergyReals`, `QuantumOperatorLayer` | **Constructive Pillar:** `Core` (`75` thms: receipt-driven refinement `R`, boundary sandwich, pooling `⊗` + shared-reserve gates), `ContinuousFEPBridge` (`20` thms: `J(O,a,q;τ)` unifying minimax `V_O` at `τ=0` and `FreeEnergy` at `τ=1`), `DynamicSubalgebraBoundary` (`29` thms: Type I subalgebra widening + Lüders disturbance) |

---

## 3. Architecture Diagram (`L0 → L3` + Pending Peer Convergence)

```mermaid
flowchart TB
  subgraph L0["L0 Kernel & Universal Core"]
    G["Becoming.Grammar & GrammarLaws"] --> F["Becoming.Frame (Tier 0a on UK)"]
    F --> V["Becoming.Viability"]
    G --> RS["Becoming.RelSpan"]
    V --> W["Becoming.World (L1 on UK)"]
    UK["#20 UniversalKernel [Pending UK] (L0-universal)"]
  end

  subgraph L1["L1 Core Pillars (0-Axiom Init-Only)"]
    direction LR
    B["Blindness & Drain: Selection, ClosedCapture, UnifiedDrawdown"]
    T["Turning & Recognition: PacedStock, AdaptiveLoops, PremiseRecognition, PerformativeRecognition, EndogenousDetectionRace"]
    C["Composition & Scale: OpenComposition, OpenEndedComposition, HandoffOptionEntry, OplaxHistory, DoubleKernel"]
    E["Ethics Firewall: Becoming.Significance (ReadsOnlyDynamics.not_entails)"]
  end

  subgraph TERM["L1 Terminal & Constructive Convergence"]
    SL["Becoming.SeamLoop"]
    MS["Becoming.MasterSpine"]
    GV["#21 GenerativeViability [Pending GV] (Core + FEP + L3)"]
  end

  subgraph L2L3["L2 Continuous & L3 Operator Periphery"]
    OF["ObservationalFidelity & SurvivalDistinguishability & QuantitativeTransfer"]
    QOL["#19 QuantumOperatorLayer (L3-operator)"]
  end

  L0 --> L1
  B --> MS
  T --> SL
  C --> SL
  C --> MS
  E --> SL
  E --> MS
  L1 --> OF
  OF --> QOL
  F --> UK
  OF --> UK
  QOL --> UK
  T --> GV
  C --> GV
  E --> GV
  OF --> GV
  QOL --> GV
```

---

## 4. How the Extended Ledger (`425` Core + `15` Periphery Modules) Sits Below/Beside the Spine

No file is deleted by separating the Flagship Spine. Instead, all **`425`** remaining `Becoming/*.lean` files (`336,336` lines, `21,148` theorems) and **`15`** remaining `periphery-manifest.json` modules (`11,317` lines, `593` theorems) are partitioned cleanly into six Extended Ledger drawers:

| Extended Ledger Group | Modules | Lines | Role & Retention Policy |
|---|---:|---:|---|
| **`L0_L1_supporting_core_in_spine_closure`** | 226 | 211,921 | Intermediate lemmas, domains, and building blocks transitively imported by the `22` Flagship Core modules (plus `EndogenousAlignment`, `AlignmentSpine`, `EndogenousOrder`, `ScopeDynamics`, etc.). Retained as the verified proof foundation beneath `MasterSpine` and `SeamLoop`. |
| **`G2_standalone_or_domain_core_outside_spine_closure`** | 160 | 92,245 | Legitimately standalone general-becoming, physics, causal-order, population-biology, calibration, and `FP` constructive frontier leaves (`EndogenousEmergence`, `EndogenousHeadroomDP`, `PulseSiteCapDiscovery`, `AffectedPartyVerification`, `DynamicSiteCapDiscovery`, `DownstreamConcernAndMediatedReturn`, `SeamLoopSwitchoverBridge`). |
| **`G1_downward_compression_candidates`** | 20 | 18,453 | Ranked Board Rule 9 downward-merge targets (`4` already landed/partial in Wave 1; `16` scheduled for post-`UK` Wave 2/3 — see [`LEAF-AND-K3-COMPRESSION-QUEUE.md`](LEAF-AND-K3-COMPRESSION-QUEUE.md)). |
| **`instance_modules`** | 11 | 10,502 | Concrete system/tradition instantiations (`Hexagrams`, `HexagramLaws`, `HexagramSequences`, `HexagramSites`, `PlaceTransitionNets`, `RuleRebuilding`, etc.). |
| **`application_modules`** | 7 | 2,699 | Scoped application examples (`Coverage`, `Dispatch`, `OpenedCorrection`, `ResponseLearning`, `ScopedReach`, etc.). |
| **`legacy_periphery_in_Becoming_dir`** | 1 | 516 | `Becoming.FallibleInquiry` (tracked in `periphery-manifest.json` as `bridges-legacy`). |
| **Extended Periphery (`periphery-manifest.json` minus 4 Flagship)** | 15 | 11,317 | `AlignmentReals` (`1,967` L, `60` thms), `FreeEnergyReals` (`1,340` L, `70` thms), `ExpectedFreeEnergyReals` (`996` L, `49` thms), `CellsUnderNoise` (`791` L, `57` thms), `LinearBlankets` (`881` L, `62` thms), `EntropyProduction` (`882` L, `44` thms), `RegimeReals` (`260` L, `14` thms), `Representation` (`736` L, `47` thms), `SlowingDown` (`346` L, `24` thms), `Becoming.FallibleInquiry` (`516` L, `31` thms), `BecomingReals` (`900` L, `31` thms), `RenewalBridge` (`130` L, `12` thms), `FiniteProbKrylov` (`645` L, `21` thms), `InterfaceBits` (`459` L, `55` thms), `MovingFeatureCone` (`468` L, `16` thms). *(Note: `Becoming.FallibleInquiry` is counted once in `Becoming/*.lean` and once in `periphery-manifest.json`.)* |

---

## 5. Convergence Roadmap (`main` → `UK` → `GV` → Wave 2/3 Compression)

1. **Merge `#20` (`feat/universal-kernel-unification-20261127`, `[Pending UK]`):** Lands Tier 0a (`Becoming.Frame` quotient kernel + `L0-kernel` `13→11` contraction) and Tier 0b (`UniversalKernel` + 4-predicate Periodic Table + 5-domain Rule 2 map).
2. **Merge `#21` (`feat/generative-viability-core-20261127`, `[Pending GV]`):** Lands the constructive generative core (`GenerativeViability.{Core, ContinuousFEPBridge, DynamicSubalgebraBoundary}`) unifying receipt-driven refinement `R`, boundary sweet-spot `O*`, witness pooling `⊗`, and `L2`/`L3` bridges.
3. **Execute Wave 2/3 Board Rule 9 Compression (Post-`UK`):** Collapse the remaining `G1` duplicates and standardize the `1,433` live record hypotheses using [`HYPOTHESIS-CLUSTERING-REPORT.md`](HYPOTHESIS-CLUSTERING-REPORT.md) and [`LEAF-AND-K3-COMPRESSION-QUEUE.md`](LEAF-AND-K3-COMPRESSION-QUEUE.md), without ever dropping Rule 1 binder precision or Rule 2 empirical humility.
