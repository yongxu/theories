# Terminology Standard & 2D Architecture Reference (`TERMINOLOGY.md`)

[Home](README.md) · [中文总表](GLOSSARY.zh.md#二维骨架与-18-项标准术语表) · [Glossary](GLOSSARY.md) · [Where everything is](MAP.md) · [Direction](_process/DIRECTION.md)

*Authorized 4 December 2026 ([`2026-12-04-seeing-the-way-2d-skeleton-and-naming.md`](sources/15-codex-theory-conversations/2026-12-04-seeing-the-way-2d-skeleton-and-naming.md), row `SK1`). This root reference governs repository prose, fronts, and tooling diagnostics (`theories/becoming/results/wisdom/`). Existing sealed `results/records/*.json` hashes and Lean theorem identifiers remain unchanged (see the historical alias rows below).*

---

## 1. Canonical 2D Epistemic × Compositional Skeleton

- **Canonical EN:** **Seeing the Way (`见道`) — Three Registers (`Formal Theory ⊢ · Empirical Contact ▷ · Normative Orientation ∅_dyn`), Two Proved Non-Entailments (`⊭`), One Common Ground (`⇄`)**
- **Canonical ZH:** **见道 · 一脉、三域（`理 ⊢` · `用 ▷` · `向〔生〕 ∅_dyn`）、二不推（`验 ⊭` · `独 ⊭`），贯以 `公`（`⇄`）**
- **Operational Situational-Awareness Loop (non-architectural):** `见理 → 验实 → 立向 ↔ 构用 → 通公`
- **10-Second Verbal Summary (never merge `理` and `用` formally):** `图（理·用） · 向〔生〕 · 公`
- **Decoupled Dependency Tiers (retiring `Periphery`):** **`Zero-Axiom Core`** (`Init 0-ax` / `零公理核`) vs. **`Extended Domains`** (`Mathlib` / `算析拓域`), orthogonal to compositional role.

| Epistemic Register \ Compositional Role | **`Invariant` (`本`)** | **`Projection` (`影`)** | **`Construction` (`构`)** |
|---|---|---|---|
| **`Formal Theory` (`理`, `⊢`)** | Relational Core (`素核 ⊢₀`, `Becoming.Kernel.*`, `Init 0-ax`); Operational Core (`算核 ⊢_op`, `OperationalSpace`, `Mathlib`) | Domain & scale models (`L2`, `L3`, `OpenOntology`, `OpenConcern`, `SymbolicFlow`, `OB1`, `EA1–4`, `CFP1–6`, `CB1–4`) | Constructive Methods (`ConstructiveSynthesis` 7 pillars, `GenerativeViability`, `OB2`) |
| **Non-Entailment 1 — `Model–World Boundary` (`验`, `Finite ⊭ Eternal`)** | *Model ≠ World (`Rule 2`, `PremiseRecognition`)*: sound finite monitors refute or stay undecided (`⊭` eternal satisfaction) | | |
| **`Empirical Contact` (`用`, `▷`)** | Failure-first ledger (`TESTS.md`) & universal breakage patterns (`tools/daoli.py diagnose`) | Pre-registered **Boundary Trials** (`试界场`, neural & domain labs) + 6D situational awareness (`DAOLI-SA-CONTEXT`) | **Alignment Guard** (`护轨`, `tools/daoli.py`, `guarded-alignment-runtime/`, `daoli-wasm/`) |
| **Non-Entailment 2 — `Is–Ought Boundary` (`独`, `Dynamics ⊭ Orientation` / `律 ⊭ 义`)** | *Evaluative Independence (`ParamIndep.cannot_entail`)*: dynamics-only laws carry `∅_dyn` arrow into orientation (`normative` entries locked to `lean_anchors == []`) | | |
| **`Normative Orientation` (`向〔生〕`, `∅_dyn`)** | [`THEWAY.md`](THEWAY.md) (Ren's unedited open ethical essay held beside dynamics across `ParamIndep.not_entails`, zero `lean_anchors` — an open ethical offer, not a theorem or speculative metaphysics) | `生` (keep diverse futures open for life, AI within it) | `计` (count irreversible losses & bearers) · `愿` (non-coercive commitment) |
| **`Common Ground` (`公`, `⇄`)** | `DaoliNativeKernel` (`L1`, `0-ax`) & `WisdomFirewallBifurcation` | `DAOLI-ROSETTA` & `CROSSWALK` (`1,187` entries) | Strict authority order: **`Lean signatures ≻ controlled EN/ZH ≻ minimal glyphs & classical wisdom`** |

---

## 2. Standard 18-Term Vocabulary

| # | Legacy Term | Glyph × Symbol | Canonical ZH | Canonical EN |
|:-:|:--|:--:|:--|:--|
| 1 | `3 Strata` | `理 · 用 · 向〔生〕` | 三域（加 `公` 合称四面） | Three Registers (`Formal · Empirical · Normative`) |
| 2 | `2 Firewalls` | `二不推（⊭）` | 二不推 | Two Non-Entailments (`⊭`) |
| 3 | `Firewall 1` | `验（⊭）` | 验不推常 / 有限前验边界 | Model–World Boundary (`Finite-Prefix Non-Certification`) |
| 4 | `Firewall 2` | `独（律 ⊭ 义）` | 律义独立 / 律不推义 | Is–Ought Boundary (`Evaluative Independence`) |
| 5 | `Orthogonal Plane` | `公（⇄）` | 公共桥面 / 公地 | Common Ground (`Translation & Index Layer`) |
| 6 | `Core Kernel I / II` | `素核（⊢₀）· 算核（⊢_op）` | 关系素核 / 操作算核 | Relational Core (`Init`) / Operational Core |
| 7 | `Periphery` | `拓` (`零公理` vs `算析`) | 算析拓域 / 域支 | Extended Domains (`Mathlib-Backed Modules`) |
| 8 | `ConstructiveSynthesis` | `构（∃）` | 构造法 / 构策篇 | Constructive Methods |
| 9 | `Map / Projection / Construction / Orientation` | `本 · 影 · 构 · 向` | 本律 · 影切 · 构策 · 立向 | Invariant · Projection · Construction · Orientation |
| 10 | `Receipt` | `凭` (`印#`) | 验凭 / 核验记录 | Verification Record (`Attestation`) |
| 11 | `Tamper Suite` | `讹` (`试讹 ¬✓`) | 试讹检 / 负例校验 | Verifier Negative Tests (`Falsification Suite`) |
| 12 | `Stress Lab` | `试` (`试 ⚔`) | 试界场 / 失效边界实验 | Boundary Trials (`Failure-Boundary Lab`) |
| 13 | `Meta-attractor` | `锁` / `晦锁` (`⟲`) | 自盲吸锁 / 自反闭锁 | Self-Sealing Capture / Reflective Capture |
| 14 | `Pass-through` | `贯` (`x + f(x)`) | 因果贯通 | Causal Pass-Through |
| 15 | `Canonical Map` | `总图` (`图`) | 道理总图 / 理论总图 | Master Map / Theory Overview |
| 16 | `Cold Read` | `初读` (`初`) | 初读审阅 / 陌生人初读 | Fresh Read (`Unaided First Read`) |
| 17 | `Guardian-free` | `无主` / `自协` | 无执宰 / 无需仲裁者 | Arbiter-Free (`Self-Enforcing`) |
| 18 | `Guarded Alignment Runtime` & `XX Firewall` | `护轨` · `阻` · `智 ⊭ 仁` | 对齐护轨器 · 证明阻障 · 察不推仁 | Alignment Guard (`daoli`) · Proof Barriers · Insight–Care Non-Entailment |

---

## 3. Historical Aliases & Unchanged Identifiers (1-Line Map)

- **`3 Strata` (`第 1–3 层`):** Historical alias for **Three Registers** (`Formal · Empirical · Normative`, `三域`).
- **`Firewall 1` / `Rule 2`:** Historical alias for **Model–World Boundary** (`验 ⊭`); Lean identifier **`FinitePrefixFirewall`** remains unchanged.
- **`Firewall 2`:** Historical alias for **Is–Ought Boundary** (`独 律 ⊭ 义`); Lean identifiers **`ParamIndep.cannot_entail`** and **`metaethical_firewall_universal`** remain unchanged.
- **`Orthogonal Plane`:** Historical alias for **Common Ground** (`公 ⇄`).
- **`Periphery`:** Historical alias for **Extended Domains** (`Mathlib-Backed Modules`, `算析拓域 / 域支`), retired so core vs. extended mathematical status is no longer conflated with `Init` vs. `Mathlib` dependency.
- **`meta-attractor` (`元吸引子`):** Preserved historical alias for **Self-Sealing Capture / Reflective Capture** (`自盲吸锁 / 自反闭锁`); folder [`theories/meta-attractor/`](theories/meta-attractor/README.md) keeps its path.
- **`Map` (compositional role):** Historical alias for **Invariant** (`本`), distinguishing structural laws from **the Map** (`总图`).
- **`Receipt`:** Historical alias for **Verification Record** (`验凭`); sealed [`theories/becoming/results/records/*.json`](theories/becoming/results/records/) paths and SHA-256 hashes remain unchanged.
- **`Tamper Suite`:** Historical alias for **Verifier Negative Tests** (`试讹检`).
- **`Stress Lab`:** Historical alias for **Boundary Trials** (`试界场`).
- **`Cold Read`:** Historical alias for **Fresh Read** (`初读`).
- **`Guardian-free` (`无守卫`):** Historical alias for **Arbiter-Free / Self-Enforcing** (`无主 / 自协`), reserving `守` for the grammar operator.
- **`Guarded Alignment Runtime` / `XX Firewall`:** Historical aliases for **Alignment Guard (`daoli`)** (`对齐护轨器`), **Proof Barriers** (`证明阻障`), and **Insight–Care Non-Entailment** (`察不推仁`); existing Lean identifier **`WisdomFirewallBifurcation`** remains unchanged, while compiler error code `COMPILE_ERROR:独不推义` standardizes to `COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN`.
