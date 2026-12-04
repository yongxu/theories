# Lean 4 & Cross-Plane Terminology Authority (`TERMINOLOGY.md`)

Single source of truth for canonical identifiers, 3-tier translation authority, CJK collision resolutions, and legacy synonym retirements across `experiments/integrated-correction/general-framework/generative-basis/lean/` (`Becoming.*`, `OperationalSpace.*`, kept periphery packages, `SeeingTheWay`, and `DaoliL2`).

---

## 1. 3-Tier Authority Order

Per `AGENTS.md` (Orthogonal Plane) and `theories/becoming/DAOLI-ROSETTA.md`, authority flows strictly downward:

| Tier | Authority | Canonical Locus | Role |
|---|---|---|---|
| **Tier 1** | Verified Lean 4 English identifiers | `Becoming.Kernel.{Modal,DissipativeOpen,Enriched,Diagonal,FiniteCounting}`, `OperationalSpace.*` | Canonical formal ground. Modal & relational core: `Gfp`, `Closed`, `Box`, `ContextEq`, `ParamIndep`, `ExactSummary`. Dissipative & operational core: `DiscreteDissipative.{inRate,outRate}`, `ContractiveSublevel`, `Span`, `BaseNormSpace.{cone,trace,baseSeminorm}`, `PositiveUnitMap`, `Broadcasts`, `BinaryEffectCompatible`. |
| **Tier 2** | Controlled EN / ZH prose & metadata | `COMMONS.md`, `theories/becoming/THE-MAP-OF-WISDOM.md`, `theories/becoming/KERNEL.md`, `tools/research/wisdom_ir.py` | Controlled English & Chinese explanatory prose mapped 1-to-1 to Tier 1 Lean signatures without smuggling Stratum-3 commitments (`ParamIndep` / Firewall 2). |
| **Tier 3** | Single conflict-free CJK / Classical Chinese crest | `theories/becoming/results/data/daoli-glyph-dag.json` (`PRC2`), `becoming/Becoming/Grammar*.lean` (`文言简铭`), `daoli-l2/DaoliNative*.lean` (`PRC1`) | Display & standalone Classical Chinese relational calculus (`Grammar*.lean`) / dual-surface target (`DaoliNative*`). Must never collide with or shadow Tier-1 English names in active packages. |

---

## 2. 5 CJK Collision Resolution Register

The following five cross-module CJK symbol/notation collisions are **banned outside their single canonical owner**:

| Symbol / Notation | Canonical Owner & Exact Meaning | Forbidden Collision (Banned) |
|---|---|---|
| `«核»` | `Becoming.Grammar.*` bisimulation / relational kernel only | **Never** use `«核»` or `核[F]` as an alias for `Becoming.Kernel.Modal.Gfp` (use `Gfp` in Tier-1 English; reserve `«核»` exclusively for Grammar bisimulation kernel). |
| `承` (`承[...]`) | `Becoming.GrammarLaws.«承»` = precursor box `Box («逆» R) P` | **Never** reuse `承[R]` for forward successor `Box R P` (`SeeingTheWay.Glyphs` / retired wrappers). |
| `同` (`同[...]`) | Qualified forms only: `«原际»` or `«界同[L]»` | **Never** use bare `同[L]` (ambiguous between `ContextEq L` and relation `R`). |
| `通` / `拟确` | `«确约[L, q]»` with fixed `(L, q)` argument order (`ExactSummary L q`) | **Banned** cross-module notations `通[q, L]` and swapped-arg `拟确[L, q]`; standard Tier-1 name is `Becoming.Kernel.Modal.ExactSummary`. |
| `生` / `生生` | Separate seats: `Becoming.Grammar.lean` L1 structural generation vs. Stratum-3 ethical direction `生生` (`THEWAY.md`) | **Never** conflate Stratum-3 normative `生生` with L1 structural persistence inside Tier-1 Lean theorems (enforced by Firewall 2 `ParamIndep` & `wisdom-ir.json`). |

*Note:* 1-line CJK wrapper shells in Tier-1 Lean core are prohibited; `SeeingTheWay` and periphery packages must import/reference `Becoming.Kernel.Modal.{Closed,Box,Gfp,ContextEq,ParamIndep,ExactSummary}` directly.

---

## 3. Canonical Synonym Collapse Table

Replace duplicated or domain-misnamed aliases with their canonical Tier-1 identifiers:

| Canonical Tier-1 Term | Retired / Forbidden Alias | Notes |
|---|---|---|
| `Reserve` / `Stock` | Ad-hoc domain counters | Substrate-universal viability stock across L1/L2 (`Becoming.Viability`, `PacedStock`). |
| `Margin` / `Headroom` | `Slack`, `Buffer` (when referring to viability cone headroom) | Standardized across `GenerativeViability`, `OpenOntology`, `OpenConcern`. |
| `inRate` / `outRate` | Inverted `draw` / `supply` | Canonical sign convention on `DiscreteDissipative` (`outRate - inRate`). |
| `Reading` / `Summary` / `ExactSummary` / `Quotient` | `View`, `Code` (outside `MultiLevelCodes`) | Quotient & observability hierarchy under `Becoming.Kernel.Modal`. |
| `ContractiveSublevel` | `BoundaryCone` | Sublevel viability/contraction certificate in `OperationalSpace`. |
| `DemandStream` | `ThoughtStream` | Substrate-neutral demand-stream name in `ReserveCoupledReading` / cognitive modules. |
| `OverloadTransferState` | `MartyrdomState` | Neutral structural state name in `NonPossessiveSupport`. |
| Pure Tier-1 English names | `lf_*`, `Hexagram.*`, `ChanceFloors.*`, CJK-only `«际»`/`«类»` refs | Removed from Tier-1 core packages; replaced by `Rel`, `EquivClass`, and canonical Tier-1 modules. |

---

## 4. Region & Manifest Taxonomy Conventions

- Active `region` enum values in `periphery-manifest.json` and `theories/becoming/results/data/regions.json` use singular **`"collective"`** (never plural `"collectives"`), alongside `"map"`, `"knowing"`, `"way"`, etc.
- Active package directory names must match their Lake library root (`open-concern/` for `OpenConcern`, matching `lakefile.toml`).
