# Wall 3 Forward Purification (`Lean → 文字系统`) — Compositional Algebra & Primitive Glyph Basis (`W3F1` · M2)

> **Milestone:** M2 — Forward Purification (`Lean → 文字系统`)  
> **Machine-Readable Artifact:** [`wall3_glyph_algebra.json`](wall3_glyph_algebra.json)  
> **Ground-Truth Census:** [`wall3_census.json`](wall3_census.json) · [`WALL3-CENSUS-AND-BOUNDARY.md`](WALL3-CENSUS-AND-BOUNDARY.md)  
> **Scope:** Strictly inside Wall 3 (`83` `0`-axiom `Init`-only decidable modules + `daoli-wasm`, keeping `becoming/Becoming/*.lean` read-only and `daoli-kernel` frozen at `155,753` B).

---

## 1. Minimal Orthogonal Wall 3 Compositional Algebra (Replacing Ad-Hoc `C1–C8`)

Rather than maintaining an ad-hoc 8-rule surface list (`C1–C8`) over `PHASE5-WEN2-ARCHITECTURE.md` §2.0.2, Wall 3 compositional morphology compiles exceptionlessly onto **`5` core orthogonal constructive generators (`K_1`–`K_5`) + `3` separately Padoa-tested boundary gates (`K_6a`, `K_6b`, `K_6c`) = `8` irreducible algebraic generators**.

### 1.1 The 8 Orthogonal Generators (`K_1`–`K_5` + `K_6a` / `K_6b` / `K_6c`)

| ID | Formal Algebra Constructor | μCIC / `CGGExpr` Grounding | Canonical Lean Anchors | Subsumed `C1–C8` Rules | Proved `0`-Axiom Separation (`DaoliGrammar.Metatheory`) |
|---|---|---|---|---|---|
| **`K_1`** | Predicative Role-Typed Abstraction & Application (`Π / λ / App`; `Let` derived) | `DaoliUCIC.Term.{pi, lam, app}`, `CGGExpr.roleApp` | `StructuralBasis.MinimalGenerators.{genForall, genZhe}` | `C5` (lambda/role binder), `C8` (positional `.patient` application `生之`) | `CognitiveGrammar.wall3_k1_app_pi_independent` |
| **`K_2`** | Single-Carrier Subtype & Asymmetric Fiber Refinement (`Subtype / ▷ / Restrict`) | `CGGExpr.{guard, restrict, bearer, domProj, codProj}` | `Becoming.Kernel.Modal.guardBoxOp`, `DaoliGrammar.ParametricFiber` | `C1` (`A ▷ B ≠ B ▷ A`), `C2` (`Rel ▷ Carrier`), `C5` (`DynObj`/subtype) | `CognitiveGrammar.wall3_k2_sigma_refine_independent` |
| **`K_3`** | Cartesian Product & Conjunction (`× / ∧ / ⊗`; `Swap` derived) | `CGGExpr.{prod, meet, converse, mutual}` | `Becoming.Grammar.«合»`, `Becoming.Commuting.Symmetric`, `MinimalGenerators.genAnd` | `C6` (symmetric `相_sym`/`互`), `zh_grammar.COORDINATE` | `CognitiveGrammar.wall3_k3_prod_sym_independent` |
| **`K_4`** | Quotient, Contextual Summary & Fiber-Pin (`ContextEq / ExactSummary / (字, 位)`) | `CGGExpr.{quotPack, classPack, contPack, atCtx, seq}` | `Becoming.Kernel.Modal.{ContextEq, ExactSummary}`, `CharacterPolymorphism.Core.FiberContextDisjoint`, `StructuralBasis.FiberPolysemy.SlotDisjoint` | `C3` (quotient blindness & polarity typing), `C8` (`字@境`) | `CognitiveGrammar.wall3_k4_quotient_fiber_independent` |
| **`K_5`** | Inductive / Coinductive Fixed Point (`Lfp / Gfp`; `Reach` derived, `Box` FO-derived) | `CGGExpr.{lfp, gfp, redup}` | `Becoming.Kernel.Modal.Gfp`, `Becoming.Grammar.«及»` | `C7` (reduplicative iteration `AA`: `步步`, `代代`, etc.) | `CognitiveGrammar.wall3_k5_fixpoint_independent` |
| **`K_6a`** | **Firewall 1 Empirical Gate** (`WindowClosed` / `.u` / `finiteWindow`) | `CGGExpr.monitor`, `LossTag.finiteWindow` | `Becoming.PremiseRecognition`, `Becoming.Kernel.Modal.agree_refutes_closed_cert`, `StructuralBasis.ThreeTierBoundary.firewall1_never_certified_by_finite_logs` | Wall 1 finite-prefix monitor isolation (`Finite ⊭ Eternal`) | `CognitiveGrammar.wall3_k6a_fw1_gate_independent` |
| **`K_6b`** | **Firewall 2 Normative Gate** (`ParamIndep` / `TaintEffect` / `∅_dyn`) | `CGGExpr.offerNode`, `TaintEffect` (`S1 ≤ S2 ≤ S3` + isolated `U`) | `Becoming.Kernel.Modal.ParamIndep`, `Becoming.EvaluativeIndependence`, `DaoliUCIC.TaintLattice` | Wall 2 taint isolation (`生生[S3]`, `爱情[S3]`, `计失[S3]`) | `CognitiveGrammar.wall3_k6b_fw2_gate_independent` |
| **`K_6c`** | **Wall 4 Stratification Gate** (`Quote_n` / `L_{n+1}` `称·曰` / `Level`) | `Sort(Level)`, `CGGExpr.metaLift` | `Becoming.Kernel.Diagonal.{Says, Unfolds}`, `StructuralBasis.MinimalGenerators.stratified_meta_diagonal_wall` | Stratified meta-reference (`L_{n+1}` quotes `< n`; blocks `Con(T)`) | `CognitiveGrammar.wall3_k6c_wall4_gate_independent` |

### 1.2 Algebraic AST Signature & Padoa Independence (`PROVED_ALL_8_ALGEBRA_GENERATORS_AND_MINGEN11_ZERO_AXIOM`)

Under the **first-order Wall 3 AST signature** (`DaoliGrammar.Metatheory.Wall3AST` with no `Prop` Church-encoding axioms inside the Wall 3 combinator basis—distinct from `daoli-kernel` itself, which implements Lean 4's **impredicative `Prop`** via `IMax(u, 0) = 0` in [`level.rs`](../../daoli-wasm/crates/daoli-kernel/src/level.rs)/[`check.rs`](../../daoli-wasm/crates/daoli-kernel/src/check.rs) and is relied upon by `Becoming.Kernel.Modal.Gfp`), `K_1` (`Π/λ/App`) cannot Church-encode `K_2` (single-carrier `Subtype`), `K_3` (two-carrier `Prod/And`), `K_4` (`ContextEq`), or `K_5` (`Lfp/Gfp`). Both `MinGen11` (`11` first-order atoms + `StructuralBasis.MinimalGenerators.fouze_iff_not_then`) and all **`8` higher compositional constructors (`K_1..K_5 + K_6a/b/c`, keeping `K_6a/b/c` strictly separate)** are now proved **`0`-axiom Padoa-independent** in `DaoliGrammar.Metatheory` (`CognitiveGrammar.wall3_k1_app_pi_independent` .. `CognitiveGrammar.wall3_k6c_wall4_gate_independent`), via two-model separations:
- **`K_1` vs rest:** `Bool -> Bool` application `(fun f x => f x)` vs collapsed constant evaluation `(fun _ _ => true)` separates `K_1` (`ParamIndep` over `App`).
- **`K_2` vs rest:** Refined single-carrier subtype `{b : Bool // Restrict(true, b)}` (`Restrict(true, false) = false`) vs unrefined full carrier `{b : Bool // True}` (`Restrict(true, false) = true`) separates `K_2` while `K_1`, `K_3..K_6c` stay invariant.
- **`K_3` vs rest:** Two-carrier Cartesian product & boolean meet (`&&` vs `||` / mutual `R x y ∧ R y x` vs unilateral `R x y`) separates `K_3` from single-carrier `K_2` (`core_and_independent`).
- **`K_4` vs rest:** Fine `S1` quotient `Prod.fst : Bool × Bool → Bool` vs trivial quotient `fun _ => true` separates `K_4` (`g3_strictly_above_g2` & `core_factor_independent`).
- **`K_5` vs rest:** Unbounded fixed point `Lfp`/`Gfp` (`«及» chainStep2` vs single-step `chainStep2` at `(0, 2)`) separates `K_5` (`core_reach_independent`).
- **`K_6a` vs rest (excl. `K_6b`, `K_6c`):** Finite prefix agreement `PrefixAgree T trGood trBad` forces `.u` undecided on `S2` sound monitors while differing on eternal truth at `T + 1`.
- **`K_6b` vs rest (excl. `K_6a`, `K_6c`):** `ParamIndep` over evaluative parameter `v : Bool` (`v = true` vs `v = false`) with fixed dynamics, finite monitors, and universe levels.
- **`K_6c` vs rest (excl. `K_6a`, `K_6b`):** Two distinct meta-quotation models `M1` (`quoteValid 1 0 = true`, stratified `tgt < src`) vs `M2` (`quoteValid 1 0 = false`, flat collapse) agreeing identically on every `K_1..K_6b` operator (`Unfolds.never_returns`, `stratified_meta_diagonal_wall`).

**Derived Operators (`:=`):**
- `Let(x : A := v, b) := K_1.App(K_1.Lam(.any, A, b), v)` (derived from `K_1`).
- `Swap(p) := K_3.Pair(K_3.Snd(p), K_3.Fst(p))` (derived from `K_3`).
- `Box(R, P, x) := K_1.Pi(y, R x y → P y)` (FO-derived from `K_1.Pi + 际`).
- `及(R) := K_5.Lfp(λ X x z, x = z ∨ ∃ y, K_3.Meet(R x y, X y z))` (independent in FO `MinGen11` without `K_5`; derived from `K_5`).
- `C1` (`A ▷ B`) `:= K_2.Subtype(head=B, pred=K_2.Restrict(A))`.
- `C5` role nominalizers: `所(V) := K_2.Subtype(Patient(V), K_1.Lam(.patient, V))`, `能(V) := K_2.Subtype(Agent(V), K_1.Lam(.agent, V))`, `者(P) := K_2.Subtype(Subject(P), K_1.Lam(.subject, P))`.
- `C6` mutual coupling: `相_sym(V) := K_1.Lam(x, K_1.Lam(y, K_3.Meet(K_1.App(V, x, y), K_1.App(Swap(V), x, y))))`.

### 1.3 Exceptionless `C1–C8` Compilation & `PRC7` (`P1-4`, `P1-5`, `P1-6`, `P1-11`, `P1-12`) Resolution

| Legacy | Pattern | Wall 3 Algebraic Compilation | Stratum & Taint | `PRC7` Resolution |
|---|---|---|---|---|
| **C1** | `蜂蜜` ≠ `蜜蜂` | `蜂蜜 := K_2.Sigma(蜜, Restrict(蜂))` ≠ `蜜蜂 := K_2.Sigma(蜂, Restrict(蜜))` | `S1 / cleanS1` | Resolves `P0-2`: `蜂/蜜` live in scoped domain lexicon (`zh_grammar_golden_v1`), compiled via `K_2` without ad-hoc tables |
| **C2** | `爱情` / `友情` | `爱情[S1] := K_2.Fiber(IsNonPossessiveLove, 情)`; `爱情[S3] := K_6b.Offer(爱_norm, 情)[∅_dyn]`; `友情[S1] := K_2.Fiber(CoRegulation, 情)` | `S1` (mech) \| `S3` (offer) | **Resolves `P1-4`:** `爱情[S1]` anchors on `BoundaryCalculusCore.IsNonPossessiveLove`; `爱情[S3]` carries `S3` taint & `anchors == []` |
| **C3** | `有情` / `无情` / `非闭` / `界盲` | `有情 := K_1.App(有, K_4.FiberPin(情))`; `无情 := K_1.App(无, K_4.FiberPin(情))`; `非闭 := K_1.App(非, K_5.Closed)`; `界盲 := K_4.QuotBlind(Agree s t ∧ P s ∧ ¬ P t)` | `S1 / cleanS1` | **Resolves `P1-6`:** intra-fiber polarity disambiguation + `▷` (`K_2`) vs `∘` (`K_1/K_4`) vs `⊗` (`K_3`) + quotient blindness `界盲` |
| **C4** | `假如` / `如果` / `如何` | `unmapped_yet_frame(假, 如)`, `unmapped_yet_frame(如, 果)`, `unmapped_yet_frame(如, 何)` | `S1 / cleanS1` | Preserves `如` explicitly in `unmapped_yet` (Rule 2) without claiming a closed `K_4` law for bare `如` |
| **C5** | `所生` / `能生` / `观者` | `所生 := K_2.Sigma(Patient, K_1.Lam(.patient, 生_mech))`; `能生 := K_2.Sigma(Agent, K_1.Lam(.agent, 生_mech))`; `观者 := K_2.Sigma(Subject, K_1.Lam(.subject, 观))` | `S1 / cleanS1` | Typed `RoleSlot` binder projection; `K_6b` blocks stripping `S3` if `生` is `向〔生〕` |
| **C6** | `相生` / `相助` / `互补` / `储耗` | `相生 := K_3.Meet(生_mech, Swap(生_mech))`; `相助 := K_1.App(助, partner)` (when directed) \| `K_3.Mutual(助)` (when symmetric); `互补 := K_3.Meet(补, Swap(补))`; `储耗 := K_3.Prod(储[D](x') + 补 ≤ 储[D](x) + 耗)` | `S1 / cleanS1` | **Resolves `P1-5`:** `相_sym` (`K_3`) vs `相_dir` (`K_1`) disambiguated cleanly by fiber tag + `DissipativeOpen` `储耗` |
| **C7** | `步步` / `生生` | `步步 := K_5.Lfp_Iter(步)`; `生生 := K_6b.Offer(S3, K_5.Gfp_Open(生[∅_dyn]))` | `S1` (`步步`) \| `S3` (`生生`) | **Resolves `P1-4`:** `Taint.join` preserves `S3` across `K_5` iteration on `生生` |
| **C8** | `生之` / `当@今` vs `当@应` | `生之 := K_1.roleApp(.patient, 生_mech, 之[.patient])`; `当@今 := K_4.FiberPin(当→今, S1)`; `当@应 := K_6b.Offer(当→应, S3)` | `S1` \| `S3` (`应`) | `StructuralBasis.FiberPolysemy.dang_split_restores_lossless_and_fw2` |
| **P1-12** | `否则` | `否则 := 不 + 然 + 则` (closed-vocab expansion) | `S1 / cleanS1` | **Resolves `P1-12`:** eliminates out-of-vocab `否` |

**Intra-Fiber Polarity Typing (`PRC7` `P1-6`):**
- `不` : `Prop → Prop` (`¬ P`) — predicate/clausal negation (`不闭`);
- `非` : `∀ {α}, α → α → Prop` / `(α → Prop) → α → Prop` (`x ≠ y`, `¬ C x`) — copular/categorical exclusion (`非对易`, `非闭`);
- `无` : `∀ {α}, (α → Prop) → Prop` (`¬ ∃ x, P x`) — existential/channel absence (`无情`);
- `有` : `∀ {α}, (α → Prop) → Prop` (`∃ x, P x`) — existential/channel presence (`有情`).

**`idiom_drift` Policy (`PRC7` `P1-11`, `AGENTS.md` Rule 2):**
Opaque diachronically frozen idioms satisfying `T1` (non-compositionality: `meaning(AB) ≠ eval(K_k(A, B))`), `T2` (historical irreversibility), `T3` (atomic `Term.Const` binding), and `T4` (explicit `idiom_drift` tag, never faked as `C1–C8` and never deleting `unmapped_yet`) — e.g. `东西` (generic entity/object), `马上` (immediately / `顿·即刻`), and `左右` (when meaning "approximately" rather than chiral pair `左 ⊗ 右`).

---

## 2. Minimal Orthogonal Primitive Glyph Basis & Lattice Unification

This section unifies four repository layers into a single acyclic hierarchy:
1. **`StructuralBasis.MinimalGenerators` (`MinGen11` + `2` `OpenSlot`s):** `11` first-order primitive lexical atoms (`不 且 凡 同 · 者 · 际 及 分 量 · 此 · 宜`, where `不` = G0 negation, `同` = G0 identity, `此` = G4 de se indexical anchor) + `2` open slots (`称` for Wall 4 stratified reflection `K_6c`, `乘` for Wall 3-external Peano multiplication). All `11` have `0`-axiom Lean Padoa theorems (`core_not_independent` .. `core_ought_independent`). These `11` FO lexical atoms are kept distinct from the `8` higher compositional constructors (`K_1..K_5 + K_6a/b/c`), under which `及 := K_5.Lfp(际)` is derived.
2. **`BoundaryCalculusCore` (`6` Layers × `12` Ops):** All `6` layers (`reserve, observation, concern, autonomy, overlap, metaHorizon`) and `12` operations (`widenNonPossessive` .. `acknowledgeInflow`) compile as **derived `Tier C` domain macros** over `K_1..K_5 + K_6a/b/c` with **zero new primitive glyphs**.
3. **`DaoliGrammar` (`CGGExpr` / `FormalTerm`):** Lowered via canonical named combinator table (`ConstId 1..23`, eliminating magic `.const 1..25`).
4. **`daoli-glyph-dag` Three-Tier Lattice:**
   - **Tier A (`域无关结构算子`):** Zero-dynamics pure-logic operators (`∀ {α : Type u}`, 0 time steps, 0 measures, 0 value axioms; `G0–G4` + isolated `G5` FW2 slot).
   - **Tier B0 (`不可约动基`, 7 glyphs):** `化 反 成 坏 体 用 立` (`StructuralBasis.ThreeTierBoundary.TierB`).
   - **Tier B1 (`通用过程`, 41 unique glyphs):** `动静存亡变定往来进退升降聚散离隔越跨起止续断顺逆返环流显隐虚实行作取舍观遇承通闭开` (`动` deduplicated).
   - **Tier C (`分域公理根`, 20 roots):** `C1` (`量 限 储 耗 补 失`, 6) + `C2` (`率 距 熵 正`, 4) + `C3` (`读 选 内 指 言 代 害`, 7) + `C4` (`验 义 生`, 3).
   - **`unmapped_yet` (Rule 2):** `如` explicitly preserved in `lexical_substrate.unmapped_yet` (0 corpus hits = *still unknown* `依然未知`, never deadwood).

---

## 3. Complete Resolution of All 10 Task A Defects (`daoli-glyph-dag.json` + `unified_wen.py`)

Full machine-readable resolution tables live in `wall3_glyph_algebra.json#task_a_10_defects_resolution`:

1. **Live unsplit `当`:** Remove `当` from `lexical_substrate.structural_relators`; split `benchmark_50` (`B-03`: `解若无遗，即界同而必同`; `B-15`, `B-45`: `当且仅当 → 即`; `B-29`: `当为 → 应为`); lock `当 → 即(↔) / 今(now) / 应(FW2 O)` via `FiberPolysemy.dang_split_restores_lossless_and_fw2`.
2. **Tier B0/B1 ghost roster + `动` dedup:** Deduplicate `动` in `b1_process_duals` (`42 → 41` unique); promote all **`24`** glyphs missing from `v2.6.0` `408` closed vocab (`4` Tier B0 `化, 成, 坏, 立` + `17` Tier B1 `作, 动, 取, 变, 存, 定, 往, 散, 断, 来, 舍, 虚, 观, 起, 越, 进, 降` + `3` `non_cwm \ (B0∪B1)` `利, 寡, 损`) into `derived` with strictly acyclic `0`-OOV `def_expr`s (zero upward tier leaks).
3. **9 hijacked glyphs freed + 2/3-char aliases:** Liberate `退, 聚, 破, 显, 隐, 实, 源, 开, 易` to universal `0`-OOV, cycle-free Tier B senses and bind narrow domain theorems to `退相, 鞅聚, 扰破, 共显, 界隐, 有限实, 外源, 补开, 对易`; migrate `native_kernel_bindings[]` `易` (`码易律不异 → Daoli.Native.«码换律不异»`, `非易实证 → Daoli.NativePeriphery.«非对易实证»`, using `Daoli.NativePeriphery.«对易»`).
4. **Tier B → Tier C upward leaks & 34-way `更` split:** Remove all direct and transitive Tier C refs from `开` (`界不闭而仍有步际可入`), `及` (`从一态由一步至二以上步际而至其态`, breaking `及→多→量`), `升` (`由步而序从下至上`), `降` (`由步而序从上至下`), `增` (`后步于序大于先步`), `减` (`后步于序小于先步`), reclassify `借` into `Tier C1`, and split all **34** `更` occurrences in `derived[].def_expr` into verb `变`/`换` vs iterative/degree `再`/`愈`/`迭` (noting `聚` → `鞅聚`), eliminating the `Tier B → 更 → 律` leak.
5. **`否则` closed-vocab target:** Replace `否则 → 否+则` with `否则 := 不+然+则` (`否` is outside the closed vocab; `不`, `然`, `则` are all inside; `0`-axiom proved via `StructuralBasis.MinimalGenerators.fouze_iff_not_then`).
6. **Legacy `"role": "map"` → `"invariant"` (`SK1`):** Migrate `29` roots + `124` derived + `5` reduplicatives + `10` structural compounds = **`168`** entries from `"map"` to `"invariant"` (`本`), syncing `VALID_ROLES = {"invariant", "projection", "construction", "orientation"}`.
7. **16 vs 17 FW2 guard count:** Standardize wording to **`16` dual-position FW2 guard slots (`FW2-01..FW2-16`) covering `17` guarded glyphs** (splitting `FW2-15` into `FW2-15a 诚` and `FW2-15b 信`).
8. **`CP1` fiber table (`用, 读, 引, 假`):** Enforce `CharacterPolymorphism.Core.FiberContextDisjoint`: `用` (`RegisterTag` `S2` vs `TierB0` `S1`, with canonical `TacticHead` locked to `施`), `读` (`DeclHead` `U` vs `DomainRoot` `S1`), `引` (`TacticHead` `S1` vs `DomainDerived` `S1` vs `DeclHead` `META`), `假` (`ExprHead` `Suppose` vs `LogicalValue` `⊥`).
9. **189-slot matrix + `unified_wen.py` heads + 42 cross-layer pointers:** Materialize `52` clean `v2.5` substrate + `8` `ROOT` pointers (`合同分界入内序量`) + `34` `DER` pointers + `84` `[NEW-S1]` + `6` `[NEW-NUM]` + `5` `[NEW-S3·FW2]` = `189` slots (explicitly accounting for the `7` additional clean `v2.6` entries `两我汝承用行遇` already in `lexical_substrate`), plus `18` `unified_wen.py` syntactic/register heads (`形关称构类型函系尺监锚令配施前链理公`) in `syntactic_fibers`.
10. **Algebraic `compounds` schema & Check 15 transition:** Upgrade `compounds` to `algebra_ctor ∈ {K1_App, K2_Refine, K3_Sym, K4_Quot, K5_Fix, K6a_FW1, K6b_FW2, K6c_Wall4}` + `idiom_drift` (preserving `legacy_op_type`), and add `TIER_B_PROMOTED` (plus `HOMOGRAPH_SPLIT` for `舍`) to `VALID_WISDOM_STATUS` so promoting the `10` CWM `status="NEW"` process chars passes Check 15 cleanly.

---

## 4. Canonical `RoleSlot` / `Stratum` / `Taint` & Bidirectional Round-Trip (`Lean ⇄ 字集`)

### 4.1 Lossless `RoleSlot` / `Stratum` / `Taint` Embedding Contract

- **`Stratum` & `Taint`:** `DaoliGrammar.Syntax.{Stratum, Taint}` (`s1, s2, s3, u`) embeds bijectively into `DaoliUCIC.TaintLattice` and frozen `daoli-kernel::taint` (`S1 ≤ S2 ≤ S3` + **strictly isolated `U`**, where `join(U, non-U) = none` and `forbidReadingU` blocks `U` in `S1/S2/S3`), preserving `Taint.join` monotonicity, `S1.offers == []`, and `S3` `lean_anchors == []`.
- **`RoleSlot` Hierarchy (`23` ↔ `11` ↔ `8`):**
  - Frozen `daoli-kernel` (`8`): `Any, Premise, Witness, Domain, Value, Proof, Motive, Elim` (`embedRoleSlot` maps bijectively into `DaoliGrammar` `11`: `body, context, agent, domain, patient, means, target, result`).
  - `DaoliGrammar` (`11`) projects onto `8` via `projectRoleSlot` (`subject, scale ↦ Domain`; `rel ↦ Premise`).
  - `daoli/zh_grammar.py` (`23`) projects onto `DaoliGrammar` (`11`) via `project_zh23_to_cgg11`.
  - **Retraction & Lossless Round-Trip Invariant:** `project_cgg_to_kernel ∘ embed_kernel_to_cgg = id_8` holds on all `8` frozen `daoli-kernel` `RoleSlot`s, whereas `embed_kernel_to_cgg ∘ project_cgg_to_kernel` collapses `{subject, rel, scale}` onto `{domain, context}`. Consequently, lossless round-trip (`decode(encode(t)) = some t`) holds on the **Wall 3 intermediate IR** (`zh ⇄ math ⇄ ascii ⇄ Lean`), while lowering into frozen `daoli-kernel` is a sound taint-preserving retraction unless fine subroles are carried via `Term.Const` wrappers.

### 4.2 Canonical Round-Trip & Tamper Test Vectors

`wall3_glyph_algebra.json` specifies **`22` canonical 4-surface round-trip vectors (`RT-01..RT-22`, carrying `surface_zh`, `surface_math`, `surface_ascii`, and `surface_lean`)** spanning `K_1..K_5 + K_6a/b/c`, all `C1–C8` patterns (including `界盲`, `储耗`, `如何`, `友情[S1]`), `CP1` fibers, `如` (`unmapped_yet`), and `东西` (`idiom_drift`), alongside **`6` negative tamper vectors (`TMP-01..TMP-06`)** covering unsplit `当`, `生生` taint erasure, `U`-reading import, `FW1` eternal-from-prefix claims, `Wall 4` unstratified self-certification, and `Rule 2` violations — ready for `test_wall3_roundtrip.py` and M3/M4 implementation.

---

## 5. `100%` Wall 3 Module Coverage Ledger (`wall3_coverage`)

Every censused module in `wall3_census.json` (`97` total = `83` Wall 3 internal `0`-axiom + `12` Wall 3 external `host_lean_only` + `2` Wall 4 `Diagonal`) is explicitly accounted for in `wall3_glyph_algebra.json#wall3_coverage`:
- **`83/83` Wall 3 Internal Modules (`100%` coverage):** Every internal module across `BecomingKernel` (`7`), `BecomingSpine` (`23`), `Becoming` (`1`), `DaoliGrammar` (`28`), `StructuralBasis` (`5`), `BoundaryCalculus` (`1`), `CompilerTarget` (`2`), `DaoliUCIC` (`12`), `DaoliL2` (`3`), and `CharacterPolymorphism.Core` (`1`) maps directly to `K_1..K_5 + K_6a/b/c` and the primitive glyph basis — including explicit mappings for `Becoming.Kernel.PredicateIteration` (`K_5`), `Becoming.Kernel.DissipativeOpen` (`K_2/K_3/Tier C1`), `Becoming.Kernel.Enriched` (`K_4/K_5`), `Becoming.Kernel.FiniteCounting` (`K_1/K_3/K_5`), `DaoliGrammar.FormalChinese.Syntax` (`K_1..K_5 + K_6a/b/c`), and `CompilerTarget` (`K_1..K_6b`).
- **`12` Excluded Wall 3 External Modules (`host_lean_only`):** Explicitly isolated outside the decidable core (`CharacterPolymorphism`, `CharacterPolymorphism.InformationBounds`, `CompilerTarget.Periphery`, `DaoliDSL`, `DaoliL2HostBridge`, `DaoliL2`, `DaoliL2Periphery`, `DaoliNativePeriphery`, `DaoliNativeSynthesis`, `DaoliUCIC`, `DaoliUCIC.CarneiroSoundness`, `DaoliUCIC.ClassicalConsistency`).
- **`2` Excluded Wall 4 Boundary Modules:** `Becoming.Diagonal`, `Becoming.Kernel.Diagonal` (stratified outside single-layer Wall 3 via `K_6c`).
