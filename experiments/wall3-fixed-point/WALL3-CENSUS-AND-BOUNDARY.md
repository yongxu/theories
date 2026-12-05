# Wall 3 Formal Structure Census & 4-Wall Boundary Ledger (`W3F1` · M1)

> **Milestone:** M1 — Wall 3 Formal Structure Census & Boundary  
> **Machine-Readable Artifact:** [`wall3_census.json`](wall3_census.json)  
> **Verifier:** `python3 -B -O experiments/wall3-fixed-point/verify_wall3_fixed_point.py --census-only`  
> **Ground Truth:** Live `.lean` sources + kernel verification receipts (`*-verification.json`) under `experiments/integrated-correction/general-framework/generative-basis/lean/` (`leanprover/lean4:v4.30.0-rc2`, single root `lakefile.toml`), `daoli-wasm/Cargo.toml` + `crates/` + `cgg/` + `STEP6B.md`, and `daoli/zh_grammar.py`.

---

## 1. Executive Summary & Global Counts

| Metric | Live Verified Count |
|---|---|
| Active `lakefile.toml` files repo-wide | **1** (`experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml`) |
| Total `.lean` files in `becoming/` | **610** (`becoming/Becoming/*.lean` strictly read-only) |
| Censused Lean modules across Wall 3 + External Bridges | **97** |
| — Wall 3 Internal (`0`-ax `Init`-only decidable core) | **83** |
| — Wall 3 External (`host_lean_only` / `Mathlib` / `Std 3` / `Lean` meta / model metatheory) | **12** |
| — Wall 4 Boundary Spec (`Diagonal` self-reference boundary) | **2** (`Becoming.Kernel.Diagonal`, `Becoming.Diagonal`) |
| Exported `structure`/`inductive`/`class` type constructors | **325** |
| Exported `def`/`abbrev` relation & transformation operators | **2,495** |
| Proved `theorem`/`lemma` declarations | **4,372** (`0` `sorry`, `0` authored axioms) |
| Module import dependency edges | **962** |
| Verified Task B duplicate / overlap clusters | **5** |
| `daoli-wasm` workspace crates | **12** (`daoli-kernel` + `daoli-kernel-wasm` frozen TCB + 10 consumer/compiler crates) |

---

## 2. Package-by-Package Lean 4 Census

| Package | `srcDir` | Layer | Read-Only | Modules Censused | Wall 3 Internal (`0`-ax) | Wall 3 External | Wall 4 Spec | Type Ctors | Rel/Op Defs | Theorems |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| **`BecomingKernel`** | `becoming` | `L0-kernel` | Yes | 8 | 7 | 0 | 1 | 13 | 81 | 435 |
| **`BecomingSpine`** *(15 Lake roots + 9 grammar/law/frame roots)* | `becoming` | `L1-discrete` | Yes | 24 | 23 | 0 | 1 | 73 | 866 | 1,989 |
| **`Becoming`** *(Lake root umbrella)* | `becoming` | `L1-discrete` | Yes | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| **`DaoliGrammar`** | `daoli-grammar` | `L1-L3-constructive` | No (M3) | 28 | 28 | 0 | 0 | 100 | 427 | 418 |
| **`StructuralBasis`** | `structural-basis` | `L1-L3-constructive` | No (M3) | 5 | 5 | 0 | 0 | 20 | 75 | 56 |
| **`BoundaryCalculus`** | `boundary-calculus` | `L1-L3-constructive` | No (M3) | 1 | 1 | 0 | 0 | 16 | 31 | 42 |
| **`CompilerTarget`** | `compiler-target` | `L1-L3-constructive` | No (M3) | 4 | 2 | 2 | 0 | 7 | 63 | 17 |
| **`DaoliUCIC`** | `daoli-ucic-metatheory` | `L1-L3-constructive` | No (M3) | 15 | 12 | 3 | 0 | 85 | 718 | 1,225 |
| **`DaoliL2`** | `daoli-l2` | `L1-L3-constructive` | No (M3) | 7 | 3 | 4 | 0 | 1 | 182 | 128 |
| **`CharacterPolymorphism`** | `character-polymorphism` | `L1-L3-constructive` | No (M3) | 3 | 1 | 2 | 0 | 10 | 48 | 52 |
| **`DaoliGrammarHostBridge`** | `daoli-grammar-host-bridge` | `bridges-domain` | No (M3) | 1 | 0 | 1 | 0 | 0 | 4 | 10 |
| **Total** | — | — | — | **97** | **83** | **12** | **2** | **325** | **2,495** | **4,372** |

> **Notes on `BecomingSpine` & `periphery-manifest.json`:**  
> `BecomingSpine` exposes 15 Lake root targets (`Becoming.World` through `Becoming.EvaluativeIndependence`), plus 9 foundational grammar/law/frame/diagonal modules (`Becoming.Grammar`, `Becoming.GrammarLaws`, `Becoming.GrammarMap`, `Becoming.GrammarReadings`, `Becoming.Frame`, `Becoming.Laws`, `Becoming.Recurrence`, `Becoming.Diagonal`, `Becoming.Context`) inside the 610-file `becoming/` tree. `periphery-manifest.json` indexes `106` downstream periphery targets across the workspace (`L0-universal`, `L2-continuous`, `L3-operator`, `L1-L3-constructive`, `bridges-domain`, `bridges-legacy`).

---

## 3. `daoli-wasm` Workspace Crate Census

| Crate | Workspace Path | Dependencies | `.rs` Files | Rust Source Bytes | Status |
|---|---|---|---:|---:|---|
| **`daoli-kernel`** | `crates/daoli-kernel` | `[]` (`#![no_std]`, `#![forbid(unsafe_code)]`) | 12 | 200,430 | **FROZEN TCB** |
| **`daoli-kernel-wasm`** | `crates/daoli-kernel-wasm` | `["daoli-kernel"]` | 1 | 11,790 | **FROZEN TCB** |
| `daoli-core` | `crates/daoli-core` | `["daoli-kernel"]` | 15 | 236,062 | Wall 3 Alignable (M4) |
| `daoli-core-wasm` | `crates/daoli-core-wasm` | `["daoli-core"]` | 1 | 9,433 | Wall 3 Alignable (M4) |
| `daoli-stage0` | `crates/daoli-stage0` | `["daoli-core", "daoli-kernel"]` | 10 | 155,525 | Wall 3 Alignable (M4) |
| `daoli-stage0-wasm` | `crates/daoli-stage0-wasm` | `["daoli-core", "daoli-stage0"]` | 1 | 5,549 | Wall 3 Alignable (M4) |
| `daoli-smt` | `crates/daoli-smt` | `["daoli-core", "daoli-kernel"]` | 8 | 267,879 | Wall 3 Solver (`QF_LRA+EUF`) |
| `daoli-smt-wasm` | `crates/daoli-smt-wasm` | `["daoli-core", "daoli-kernel", "daoli-smt"]` | 1 | 6,808 | Wall 3 Solver WASM |
| `daoli-elab` | `crates/daoli-elab` | `["daoli-kernel"]` | 10 | 284,267 | Wall 3 Alignable (M4) |
| `daoli-elab-wasm` | `crates/daoli-elab-wasm` | `["daoli-core", "daoli-elab", "daoli-kernel"]` | 1 | 23,372 | Wall 3 Alignable (M4) |
| `daoli-cgg` | `cgg/daoli-cgg` | `["daoli-core", "daoli-kernel", "daoli-smt"]` | 10 | 336,911 | Wall 3 Alignable (M4) |
| `daoli-cgg-wasm` | `cgg/daoli-cgg-wasm` | `["daoli-cgg"]` | 1 | 4,567 | Wall 3 Alignable (M4) |

**Frozen `daoli-kernel` WASM Seal (`STEP6B.md`):**
- Binary size: **`155,753` bytes**, `0` WASM imports, `0` floating-point instructions
- SHA-256: `ed668410e1ad01cec9e37883c45215913d46d58f8e87087c58f1d6e3435745aa`
- Wire format: `DCERT\x01`
- `Term` (7 constructors): `Sort`, `Var`, `Const`, `Pi`, `Lam`, `App`, `Let`
- `RoleSlot` (8 variants): `Any`, `Premise`, `Witness`, `Domain`, `Value`, `Proof`, `Motive`, `Elim`
- `Stratum` (4 variants): `S1`, `S2`, `S3`, `U`

---

## 4. Verified Duplicate & Overlap Clusters (Task B Handover for M3)

| Cluster | Live Modules & Duplicate Symbols | Canonical Convergence Target |
|---|---|---|
| **1 · Relational / Modal / Dissipative** | `DaoliGrammar.Semantics` (`Rel`, `ClassRel`, `seqRel`, `meetRel`, `converseRel`, `mutualRel`, `domProjSem`, `codProjSem`, `contRel`, `boxOp`, `diaOp`, `closedPred`, `Reach`, `MonotoneOp`, `PostFixed`, `Gfp`, `guardBoxOp`, `ParamIndep`, `WindowEq`, `WindowClosed`), `DaoliGrammar.UniversalCombinators` (`VClosed`, `VReach`, `VStorage`), `BoundaryCalculusCore` (`detStepProc`, `detOrbit`) | Collapse via `abbrev` (`rfl`) onto `Becoming.Kernel.{Modal,DissipativeOpen,Enriched,FiniteCounting}` and `Becoming.Recurrence.Law.orbit` (read-only). |
| **2 · Live Cognition & Sweet-Spot** | `DaoliGrammar.LiveCognition` (`LiveCtx`, `SurpriseWitness`, `refineSummary`, `rollbackSummary`) vs. `DaoliGrammar.SubstrateLiveCognition` (`CogCtx`, `RevExp`, `PartitionBurden`) | Unify onto one canonical `0`-ax live-refinement / burden-sandwich combinator layer rooted in `Becoming.Kernel.Modal.widening_refines_separates` + `GenerativeViability.boundary_sweet_spot_sandwich`. |
| **3 · Divergent AST / `RoleSlot` / `Stratum` / `Taint`** | 7 divergent schemas across Wall 3:<br>1. `DaoliGrammar.Syntax`: `CGGExpr` (**29** ctors), `RoleSlot` (**11**), `Stratum` (`s1,s2,s3,u`), `Taint`<br>2. `DaoliGrammar.FormalChinese.Syntax`: `FormalTerm` (**30** ctors)<br>3. `DaoliGrammar.UCICLowering`: `UCICTerm` (**7** ctors) lowering via magic `.const 1..25`<br>4. `DaoliUCIC.{Syntax,TaintLattice}`: `Term` (**7**), `RoleSlot` (**8**), `Stratum` (`S1,S2,S3,U`), `TaintEffect`<br>5. `daoli-kernel` (**FROZEN**): `Term` (**7**), `RoleSlot` (**8**), `Stratum` (`S1,S2,S3,U`), `TaintEffect`<br>6. `daoli-cgg/src/ir.rs`: `CGGExpr` (**50** ctors), `RoleSlot` (**11**), `Stratum` (`S1,S2,S3,U`), `Taint`<br>7. `daoli/zh_grammar.py`: `ConstructionKind` (**5**), `ParticleKind` (**34**), `RoleSlot` (**23**) | Unify `DaoliGrammar` internal ASTs (eliminating magic `.const 1..25` onto canonical `K_1..K_5 + K_6a/b/c` table) and bridge `DaoliGrammar ↔ DaoliUCIC/daoli-kernel` via explicit `embedRoleSlot`/`projectRoleSlot`/`embedStratum`/`embedTaint` without reverse layer imports. |
| **4 · Pragmatics & Provenance** | `DaoliGrammar.Pragmatics` (`Posture`, `SpeechAct`, `UnderspecProtocol`, `zhigeStep`, `grimStep`) vs. `DaoliGrammar.Empirical.CrossTurnProvenance` (`Channel`, `TaintLevel`, `TurnStep`) vs. `DaoliGrammar.Empirical.SignedFirewall` (`Pol`, `SignedFormula`, `wfBlind`, `wfPol`) | Factor shared pragmatics/repair/provenance lemmas into one canonical `0`-ax module in `DaoliGrammar` and derive empirical instances from it. |
| **5 · `Nat`/`Bool`/`List` Helpers** | `BoundaryCalculusCore` (`natLeBool`, `natLtBool`, `le_sub_of_add_le`, `sub_eq_zero_of_le`), `StructuralBasis.ThreeTierBoundary` (`natLtBool`), `DaoliGrammar.Syntax` (`natEq`, `natLe`, `natMin`, `memNat`, `subsetNat`), `DaoliGrammar.Substrate` (`nmax`), `DaoliGrammar.FormalChinese.Syntax` (`encodeBool`, `decodeBool`, `nthElem`), `DaoliGrammar.SemiringFieldFiber` (`nat_zero_add`, `nat_add_comm`, `nat_mul_comm`, `nat_trichotomy`), `DaoliGrammar.Empirical.CrossTurnProvenance` (`natEq`), `DaoliUCIC.TaintLattice` (`subsetList`, `unionList`) | Collapse `BoundaryCalculusCore` & `StructuralBasis` helpers onto `Becoming.Prelude` / `Becoming.CoreHelpers`; consolidate `DaoliGrammar` helpers into one low module inside `DaoliGrammar` (no cycles). |

---

## 5. Explicit 4-Wall Boundary Ledger

| Wall | Formal Anchors | Inside Wall 3 (`W3F1` Target) | Outside Wall 3 (Excluded / Stratified) |
|---|---|---|---|
| **Wall 1 · Empirical (`验 ⊭`)** | `Becoming.PremiseRecognition` (`agree_refutes_closed_cert`), `StructuralBasis.ThreeTierBoundary` §4, `DaoliGrammar.Syntax.LossTag.finiteWindow` | Sound finite monitors (`refuted` / `undecided`), explicit `finiteWindow` tags, `unmapped_yet` preservation (Rule 2). | Infinite-horizon eternal certification from finite logs (`Finite ⊭ Eternal`). |
| **Wall 2 · Normative (`独 ⊭`)** | `Becoming.Kernel.Modal.ParamIndep`, `Becoming.EvaluativeIndependence`, `StructuralBasis.ThreeTierBoundary` §5, `DaoliL2.WisdomFirewallBifurcation`, `DaoliUCIC.TaintLattice`, `daoli-kernel::taint` | Monotonic taint lattice (`S1 ≤ S2 ≤ S3` plus strictly isolated `U` via `forbidReadingU` / `join(U, non-U) = none`), `[S3]` offers (`lean_anchors == []`), `[U]` read isolation, 16+1 dual-guard slots. | Deriving normative `Target(d, v)` from `v`-invariant dynamics (`Dynamics ⊭ Orientation`). |
| **Wall 3 · Decidability (`可判定墙`)** | `83` `0`-ax `Init`-only core modules across `BecomingKernel` (7), `BecomingSpine` (23), `Becoming` (1), `DaoliGrammar` (28), `StructuralBasis` (5), `BoundaryCalculus` (1), `CompilerTarget` (2), `DaoliUCIC` (12), `DaoliL2` (3), `CharacterPolymorphism.Core` (1) + `daoli-wasm` crates | `K3`/Bochvar 3-valued logic, Presburger / `QF_LRA + EUF`, bisimulation-invariant modal μ-calculus (`Gfp`/`Box`/`Closed`/`Reach`), Miller pattern unification, finite bounded witnesses (`Fin n`, `List`, `Bool`, `Nat`), explicit 7-ctor μCIC `DCERT\x01` proofs. | **12 Wall 3 External (`host_lean_only` / `Mathlib` / `Std 3` / `Lean` meta) modules:** `DaoliGrammarHostBridge`, `CharacterPolymorphism.InformationBounds`, `CharacterPolymorphism`, `CompilerTarget.Periphery`, `DaoliDSL`, `DaoliNativePeriphery`, `DaoliNativeSynthesis`, `DaoliL2`, `DaoliL2Periphery`, `DaoliUCIC.ClassicalConsistency`, `DaoliUCIC.CarneiroSoundness`, `DaoliUCIC` — plus `OperationalSpace` (`L0-universal`), `L2-continuous`, `L3-operator`, `bridges-domain` (Gödel multiplication, Goldfarb HOU, Church FOL, continuous/measure/quantum analysis). |
| **Wall 4 · Self-Reference (`自指墙`)** | `Becoming.Kernel.Diagonal` (`Says`, `gap`, `Moves`, `gap_unsaid`, `claims_incomplete`, `Unfolds`, `unfolding`), `Becoming.Diagonal`, `StructuralBasis.MinimalGenerators.stratified_meta_diagonal_wall` (`OpenSlot.cheng`), `DaoliUCIC.LevelAlgebra` / `daoli-kernel::level` (`K-ATK-1`) | Stratified meta-reference (`L_{n+1}` `称/曰` quoting `< n`), acyclic universe level constraints, explicit `OpenSlot` witness separating decidable core from reflection. | Single-layer self-certification of consistency `Con(T)` or unstratified global truth (`不 + 自 + 者`). **Never** pull the `Diagonal` tower into Wall 3 core. |
