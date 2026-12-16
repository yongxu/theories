# Fiber 与"字即算子"的旧稿：那里有什么，各自证到哪里

> 2026-12-12，独立读者报告，原样保存。读者：Claude Fable 子代理（只读，78 次工具调用）。它扫了论文、设计稿、`formal/Dao/Core` 的相关模块、《文》的代码、归档与 salvage。综合见 [`../THE-PICTURE-2026-12-12.zh.md`](../THE-PICTURE-2026-12-12.zh.md)。

---

# Sweep of the earlier "Fiber" and "字 as operator" material: what is there and what it establishes

Path abbreviations: `F/` = `<repo-root>/formal/Dao/Core/`, `D/` = `<repo-root>/docs/design/`, `P/` = `<repo-root>/docs/papers/`, `W/` = `<repo-root>/wen/`. "Archive" = `archive/v1-final`; "salvage" = `refs/salvage/20261210-pre-v1-*`. Line numbers are from the files as read today.

## 0. Provenance findings to know first

- **`OperatorFiber.lean` exists only in salvage.** It sits at `experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/OperatorFiber.lean` in salvage `0300`, `0415`, `0559`, `1015` (one identical blob, 552 lines). It is not in the archive tag.
- **The archive's `WENLI-CORE.zh.md` predates the 12-09 operators-and-fibres conversation.** Its last change is 12-09 18:28; the conversation is 18:51–19:08. That version says "淘汰 `纤` → 改 `境`", so window and fibre share one character. The salvage `1015` copy separates `境` (window) from `缕` (fibre) and adds §2.3 on `OperatorFiber`.
- **`SeedMachine.lean` (2,475 lines) is in salvage `0300` and three other salvage refs.** It is not in `1015`, the archive, or main. It holds the only proved "executing a 字 cannot gain information" theorem I found.
- **The 12-09 conversation file is salvage-only; the 12-04 file is in both.** In the 12-04 file only the first paragraph of Message 1 is Ren's own claim; the rest of that message is astra's reply, which he pasted and endorsed ("我问了一下astra…").
- **Paper line anchors have drifted about 4–7 lines from main** in the later parts of the files I checked (for example `blackBoxSealBlindsInternalDrift` is cited at L442 and is at 438). I did not run the papers' verify scripts.

## 1. The picture at its fullest, as one chain

**1. Change.** There is one causal unfolding. What recurs in it is a 机: a step rule `S → A → S → Prop`.
- Ren, 12-09: every structure and every dynamics pattern is an operator, not grammar, and operators appear by themselves because the world is causal.
- `D/operator-fiber-full-picture/01` §2.2 splits that necessity in two. "What persists is closed under the steps" is proved. "The world is rich in useful intermediate closed structures" is conditional on the world.
- `D/wen-compression-tree/BLUEPRINT.zh.md` §1.1 gives the pre-formal form: 展开 against 立界, with two dead ends (everything merged to a point; scrambling chaos with no quotient) and a corridor between.

**2. Window and fibre.** A finite observer reads through `q : 里 → 表`. The fibre of a reading is `q⁻¹(b)`.
- The name moved: `纤` → `境` for both → `境` + `缕` → `境` + `蕴` (`D/dao-ontology-100/04c`; `YunPreimage` at `F/ScaleUnit.lean:424`).
- A predicate sits on a fibre in five ways: empty, all true (定), all false (⊥), mixed (缺), constant on every fibre (略). `略` is `Closed`; `缺` is `FiberSplit` (`F/Observation.lean:36, 103`).

**3. What a 字 is.** Six versions, not reconciled into one object anywhere I read:
- **象 (01 §1).** A 字 names a pair `(q, reduced)` with `q (next s a) = reduced (q s) a`. It takes in inner states, gives out a reading and a dynamics on readings, and projects away the inside of each fibre. It exists iff the dynamics respect the fibres, so finding a 字 is discovery; the glyph is a sticker.
- **State transformer (Wen 4.0).** `T_g : (I | Φ_g(I)) → (I', Δ_g)`, `I' = commit(I, Δ_g)` (`W/spec/wen4_canon_05.json:5`). `Φ_g` is the open precondition under which the character applies; `Δ_g` is the record of what it did.
- **Compiled token (paper 2).** A cached pointer to an intersection of slices: `token x = token y ↔ focusFiber family dims x y` (`F/AttentionAndCompression.lean:308`). It is cheaper than re-reading the slices and blind to anything none of them read.
- **Handle on a compression point (BLUEPRINT §2; `W/crates/daoli-wen-ti`).** A sealed unit with a face and a hidden interior. It earns a character by construction, a proved interface, and reuse leverage `c_def + k·c_ref + c_drift < k·c_inline`. "造一个新字" and "涌现一个子" are said to be the same act (`[论证]`).
- **Sub-character tensor (`D/radical-operator-compendium`).** Glyph ≈ radical (which domain it projects into) ⊗ phonetic root (a domain-free structural image), with 字 = 宀 + 子. Prose and a curated table, kept as a read-only lens.
- **Cognitive operation (12-04, CGG).** Word classes are operations on structure and dynamics (item 3).

**4. Characters into 文.** Five versions:
- Composition is legal iff the predicate read at the end is closed on the fibres of every window on the path (01 §3.2).
- Four-way compatibility of image and domain: fits, needs a mediator, exceeds scale, or disjoint (`CompCompat`, `F/CoproductAndCovering.lean:984`).
- A passage narrows a situation by conjunction (`SitOp.narrow`, `F/SituationOperator.lean:554, 583`). Paper 1 corrected this from the corpus: only 20/104 compositional compounds are pure narrowing; the rest span poles, cycle, conflict, or depend on order.
- A serial flow of operators over a state with a focus stack, using 所 / 者 / 使 / 以 / 于 / 其 (canon JSON:394–452).
- Two characters whose kernels meet only in the diagonal form a portable unit (`F/CompoundDynamics.lean:89`).

Not making sense (不讲理) is a property of the whole system. It is witnessed by a pair (broken fibre), a loop (local agreement, no global section), an infinite run, or self-application. 01 §3.5 adds the two kinds the dialogue missed: free-lunch and same-level self-certification.

**5. Focus, attention, recognition.**
- Focus is the equivalence class under a list of slices. It becomes a point when the joint kernel is trivial and is relative to the cut (`F/AttentionAndCompression.lean:154, 244`). A second mode holds two poles at once.
- `临` (earlier `K`) is not a fifth axis. It is a bounded, reversible rehearsal section inside a macro unit (`LinSection`, `F/ScaleUnit.lean:1754`); in code, `FocusStack` (`W/crates/daoli-seed/src/combinator.rs:103`).
- Recognition: Ren's "内在 isomorphism" was corrected in 01 §0 to a many-to-one factor map, with isomorphism only on the quotient. 05 §1 then kept both readings as two arrows: lossy vertical quotients on the world side and the mind side, and a horizontal read–write isomorphism between the two quotient algebras that must survive intervention.
- A counterexample is a learning signal iff an accessible finer window separates the pair, and a hard wall iff none does (01 §3.6). The class of accessible windows is not formalised.

**6. Above and below.**
- A 子 is one type at every scale (`Zi`, `F/ScaleUnit.lean:160`). Seen from above it is a 蕴; seen from inside it is a 子.
- 母 and 子 are relative positions on one ladder (`D/dao-ontology-100/04b` §1.1).
- Coarse-graining factors as 归 ∘ 契 ∘ 属 (quotient, bijection, embedding) and chains vertically.

**7. 理 / 和 / 生生.**
- 理 is the four constructive sides holding together: closed on fibres, viable under iteration, glued, stratified.
- 和 keeps several fibres unflattened, couples them without draining the shared base, and leaves slack. 齐同 flattens to one ruler; 乱 has difference without connection.
- 03 §1.2 and §1.6 state the limits: one ruler is safe exactly when contexts nest, and 和 does not win automatically.
- Degenerative courses each have a model:
  - a loop sealed against outside feedback stays locked and blind;
  - local growth decoupled from the host's reserve ends host and self in finite time;
  - one-sided flow exhausts where a conjugate pair cycles;
  - a frozen name breaks when the cut drifts.
- 生生 as a rhythm is "extend conservatively and never seal". Choosing it is a stance in `THEWAY.md`, never a theorem.

## 2. Where "a 字 transforms information; sometimes projects; sometimes loses" is made precise

| Where | Type of the action | "Projection" / "loss" formally | Theorem or prose |
|---|---|---|---|
| `F/Observation.lean:103, 203, 258, 331, 357` | a map `q : S → Q` | loss = `FiberSplit q P` (two states, same reading, `P` differs). No decoder through `q` computes `P`; no later coarsening recovers it | Theorems |
| `F/Observation.lean:376, 385`; `F/ScaleUnit.lean:449, 462` | `(q, reduced)` commuting with the step | what survives is exactly what the step preserves on fibres | Theorems (need a section of `q`) |
| `F/SurgicalIntervention.lean:417–445` | apply `h` to both sides of an equation | extraneous roots = collision fibre of `h`; none iff `h` injective; `×0` collapses every fibre | Theorems. This is Ren's 12-09 Message 3 made exact |
| `F/GroupFactorization.lean:205, 255, 281` | an equivariant map | projection = 归 onto the coimage; loss = the kernel relation | Theorem (first isomorphism theorem in setoid form) |
| `F/AttentionAndCompression.lean:308, 451, 471, 686` | `token : S → Code` with `exactFactor` | loss = token collision on a pair that viability splits; pigeonhole forces collisions when codes < states | Theorems |
| `F/CompoundDynamics.lean:69, 177, 429–446` | `encode`; a commutative `sym`; `pack/unpack` | one channel with a non-trivial fibre has no context-free decoder; a symmetric combination loses order; a sealed compound has no lossless unpack | Theorems |
| `F/ImpermanentBecoming.lean:96, 119` | a token against epoch-indexed slices | "is" is exact while the epoch's fibres align with the compiled ones, and breaks when one slice drifts | Theorems |
| `F/Composition.lean:46, 76` | non-expansive map between quasi-metrics | a data-processing inequality as a definition, with closure under composition | Definition + lemma; nothing says a given 字 satisfies it |
| `<repo-root>/formal/Dao/Analysis/Probability.lean:1142, 1235` | Markov kernel; pushforward | KL does not increase; a fibre split gives two laws at TV distance 0 through the window with different target expectations | Theorems (Mathlib) |
| Archive `…/cross-scale-unification/CrossScaleUnification/SplitDivergence.lean:191` | same | `FiberSplit q p` iff some law is invisible to `q` (KL = 0) and visible to `p` (KL > 0) | Theorem (Mathlib). Not found on main under any name I searched |
| `F/CoproductAndCovering.lean:1896, 1903` (+ composition lemmas); `W/crates/daoli-seed/src/yu_functor.rs:33, 287` | 喻: object map, dimension map, two ledgers | projection = the declared discarded set; loss is monotone under composition | Lean: composition laws proved; "preserved dimensions commute" is a field, so assumed. Rust: name membership in declared lists |
| `W/spec/wen4_canon_05.json:5, 628, 730, 748`; `W/crates/daoli-seed/src/sealed_slab.rs:914`; `canon.rs:213`; `ops/mod.rs:1017–1031` | state transformer with a `FullGlyphDelta` | a record: write footprint, pre/post roots, four accounts (ΔΦ, Δ信, Δ变, Δ子), and one of seven polarities (≡ ▼ ▲ ⊕ ⋈ ⚡ ◇) | Executable record, no theorem. For 境 the polarity is computed from fibre-block counts before and after; for 喻 from whether the discard list is empty; elsewhere it is fixed per operator case |
| `D/wen-bootstrapping-seed-design/DESIGN.zh.md:154–173` | sixteen seed atoms | per-atom qualitative fibre change and sign of ΔI (e.g. 化 ≤ 0 with equality iff injective; 境 any sign; 合 ≥ 0; 非 = 0; 施 gains by intervention) | Design contract |
| Salvage `0300` `…/WenLi/SeedMachine.lean:1100–1119, 1195` | `evalSeed : SeedExpr → ContextState → ContextState` | for the fragment with no window join, no surgery, no empirical frame and no shift, the old active window refines the new one, every split persists, and no exact certificate exists over a split | Theorem, 0 axioms, off main. True because that fragment can only push coarsening frames |
| Salvage `…/WenLi/OperatorFiber.lean:52, 63, 329, 346, 361` | `View`; `FiberPreimage` | `缺` iff the fibre holds both a true and a false state; static 象 iff no `缺`; a refining probe splits a `缺` fibre into a 定 part and a ⊥ part | Theorems. The first two are on main as `F/ScaleUnit.lean:479, 462`. The probe theorem's `DebtTel`/`ProbeSubst`/`RefinesView` are not found on main; `wideningRefinesSeparates` (`F/Observation.lean:287`) carries its core |
| `W/cgg/daoli-cgg/src/ir.rs:247, 1697`; archive `…/daoli-grammar/DaoliGrammar/Metatheory.lean:42` | `LossTag {Exact, Coarsened, FiniteWindow h}` with a join | a coarsening package carries a blindness obligation | Rust tag + archived theorem (an instance of the decoder-through-fibres criterion) |
| `W/crates/daoli-wen-ti/src/lib.rs`, `store.rs:38`, `wall.rs` | a sealed `Zi` with face band and interior | the face hash depends only on the face; epistemic taint only joins | Code with tests; no information statement |
| 01 §2.3 and §3.6 | — | "a live 字 is one whose fibre partition is an approximate congruence; a dead one keeps emitting 缺" | Argued; the proposed test (01 §6, O5) is open |

## 3. Noun = structure, verb = dynamics, and a dynamics abstracted into a structure

- **Source.** Ren, 12-04, first paragraph of Message 1 (archive `sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md`).
- **CGG v3.0** (archive `theories/becoming/topics/COGNITIVE-GENERATIVE-GRAMMAR.zh.md`) splits "abstract a dynamics into a structure" into two different operations:
  - **Coarse packaging** (class, continuant, quotient): lossy, tagged `coarsened`, carries a blindness obligation.
  - **Reification**: lift `f : α → β` to an object `DynObj α β`, lossless, iterable as `OrderTower n α`, bounded by the diagonal argument.
- **Where it lives.**
  - On main, as Rust only: `W/cgg/daoli-cgg/src/ir.rs:1370` (`CGGType` with `Dyn`, `Rel`, `Quot`, `Reified`, `Tower`) and `:1416` (`CGGExpr` with `ClassPack`, `ContPack`, `QuotPack`, `Reify`, `Unfold`, `MetaLift`).
  - In the archive, as Lean: `Metatheory.lean:18` (`reify_unfold_id`, proved by `rfl`), `:125` (the river: a shape field stays fixed while a counter changes), `:152` (diagonal wall).
  - `DynObj`, `OrderTower`, `Reify` are not found in `<repo-root>/formal/Dao`.
- **Wen 4.0 combinators** (`F/CoproductAndCovering.lean`) each convert in one direction:
  - 所 turns a verb into the image of its patient (`:1831`).
  - 者 turns a predicate into a carrier (`ZheCarrier`, `:1839, 1847`).
  - 使 / 令 lifts a static predicate into an intervention (`:1870`).
- **Paper 1** models the asymmetry differently: a verb is an open operator whose context is supplied by its argument slots; a noun must carry its own closure to move across contexts, and that takes two channels (`F/CompoundDynamics.lean:69, 89, 133`).
- **The "river" reading on main** is the unit itself: a step relation plus a window plus a guard, whose persisting part is a greatest fixed point (`Zi.ViableBasin`, `F/ScaleUnit.lean:190`; `Triple.body`, `F/Unit.lean:52`). That is a structure defined by a dynamics. No statement on main calls it nominalisation.
- **名** as a compact sub-unit whose code tracks the macro 象: `structMingTracksMacroXiang`, `F/ScaleUnit.lean:2106`.

## 4. Scales: what carries "system, system above, subsystems", and what it needs

| Statement | Location | Needs |
|---|---|---|
| Fibre of a composite window is the disjoint union of lower fibres over an upper fibre | `F/ScaleUnit.lean:623`; `F/GroupFactorization.lean:396` | nothing |
| A split inside a lower fibre cannot be healed by coarsening above | `F/ScaleUnit.lean:637` | nothing |
| Merging two opposite-fate middle readings creates a split above even if the lower level is closed | `:649` | the predicate factors through the lower window |
| Static closure at the top iff closed at both levels | `:681` | lower window surjective |
| Dynamic closure composes, but is not necessary below: an oscillation contained in the upper fibre is shielded | `:702, 718` | finite witness for the asymmetry |
| 子–蕴 duality: macro-coherent iff no fibre splits fate and the step respects fibres | `:521` | a section of the horizon; decidable fate |
| A reading shared with a drained state is rejected by every sound certificate on readings | `:545` | — |
| A coupled web of units yields a macro unit of the same type | `:1038, 1118, 1174, 1387` | horizon a congruence for the joint step; guard closed on fibres; pooled draw ≤ pooled supply; a global section; strata differ; initial storage ≥ floor |
| Each of three premises fails on a finite web that meets the others | `:1475, 1537, 1589` | — |
| Global section iff pairwise-agreeing local sections; a fixed-point-free loop forbids one | `:812, 864` | locality of admissibility; a home patch per claim |
| Quotient–bijection–embedding factorisation, third-isomorphism lift, law transfer along an embedding, and its failure through an ambient side channel | `F/GroupFactorization.lean:255, 409, 461, 592` | transfer needs the readout to be isolated, not only injective |
| The rehearsal section's depth and width are bounded by storage minus floor | `F/ScaleUnit.lean:1754, 2217` | the bound is assumed as `LinWithinHeadroom` |
| Main's repair of the web construction: a framed web whose reading-kernel equals the body under three premises, with a countermodel per premise | `F/MacroUnit.lean:115, 323, 362, 526` | exact horizon, pooled budget, local steps glue |

`F/MacroUnit.lean:6–12` already records why the repair was needed: in `toMacroZi` the atlas enters only as "some global section exists", which mentions neither state nor move, so it cannot select moves.

## 5. What each piece establishes against what is told

| Piece | Strongest true statement | Status |
|---|---|---|
| Fibre-split family (`Observation`) | a certificate closed under the window cannot be sound and complete for a predicate that splits a fibre; a wider window that certifies it must separate that pair | Proved as stated |
| 象 exists iff dynamics respect fibres | exact, given a section | Proved as stated |
| Extraneous-root lemmas | exact | Proved as stated |
| 归 ∘ 契 ∘ 属 | first isomorphism theorem, equivariant, without `Quot` | Proved as stated |
| Horizontal read–write isomorphism (`F/SurgicalIntervention.lean:189`) | exact conjugacy iff both quotients are passive-closed, surgically closed, write-isolated and conjugate | Proved for the exact case. The "local, approximate" version in the prose is not proved |
| Passive closure does not give surgical closure (`:315`) | the rooster model: closed under watching, split by `do` | Proved. It closes the gap that `D/operator-fiber-full-picture/04` objection 1 listed as open |
| `focusEmergesAtIntersection` | if the joint kernel is trivial the focus fibre is identity; one slice alone cannot certify | Proved; "emergence" is the hypothesis. Nothing says real slices are orthogonal |
| `compressionPreservesExactFocusAtUnitCost` | token equality equals the focus fibre (a structure field); one lookup costs less than two or more slice reads under the defined cost functions | Proved; the leverage is an accounting identity |
| `cachedCompressionInducesAutomatedInattention` | instance of the fibre-split theorem | Proved. The drift hypothesis is used only for the last conjunct; `_hd : d ∈ C.dims` is unused |
| "Conflict / stale token spawns a new axis" (`F/CompoundDynamics.lean:378`; `F/AttentionAndCompression.lean:826`; `F/Openness.lean:578, 665`) | given a decidable probe already sound for the live predicate, adjoining it gives a conservative, non-sealed extension that separates the pair | Proved, weaker than told: the new coordinate is the supplied probe |
| `openGenerativeRhythmInvariance` (`F/IntersubjectiveField.lean:519`) | a finite chain of such extensions is conservative and non-sealed | Proved; "North Star" is prose |
| Intersubjective trilemma (`:380, 397, 418`) | one slice list is blind to a split another sees; each silo is blind; the joint list refines both | Proved. In `:418` closure of the shared base on the joint fibre is a hypothesis and is returned as a conclusion |
| Crossed contexts refute a scalar order (`:480`) | no total preorder is safe in two crossed contexts | Proved as stated |
| `ziComposeEmergesMacroZi` | the constructed macro unit is retentive, coherent and viable under the six hypotheses in item 4 | Proved, weaker than told: no emergence is derived; the atlas is a state-independent gate (main says so) |
| Rehearsal capacity "is a theorem of P2 × P3" | rearrangement of `LinWithinHeadroom`, plus one inhabited example | Proved, weaker than told |
| `monadicShiftCollision`, `binaryKernelIntersectionSeparates`, `binaryMinimalityWitness` | fibre-split instance; injectivity of the pair restated; four states need two bits | Proved as stated |
| "Why nouns are disyllabic" | uniform-address arithmetic with S = 1300, V = 10000: load 100/13 at one syllable, 1/169 at two; paper notes V = 20000 misses the threshold | Argued on a simplified model |
| CCD1 audit (N = 210), figures as quoted in paper 1 | 5 of 6 hypotheses pass; H6 defeated (15/60 everyday nouns non-compositional; 21/180 across S1–S4); pure narrowing 20/104; order-asymmetric 24/30 | Measured. I did not open `results.json` |
| Fixation lock; decoupled proliferation (`F/ImpermanentBecoming.lean:518, 734`) | a loop that does not read a variable stays locked and blind to it; a run that drains the host by ≥ 1 per step reaches 0 at step = initial reserve, and the sub-unit that needs the host is then not viable | Proved as stated; "cancer" is a reading, and paper 4 says so |
| `pureChaosDestroysSlicePolicy`; corridor witness (`:408, 483`) | one-step statement under an explicit hypothesis; one finite model | Proved; "the exact condition for intelligence" is prose |
| Non-commuting cuts (`:198, 249`) | no static pair-valued map reproduces both orders | Proved; paper 4 fences it from physics |
| `minimalCausalQuotientUniversal` (`F/CausalCompression.lean:249`) | a realisation of causal equivalence, if one is given, is the coarsest causally closed quotient | Proved; existence of the realisation is assumed |
| `noUltimateStaticCodebook` (`:979`) | conjunction of pigeonhole, diagonal, and finite-prefix lemma | Proved; "optimal compression is a seed plus a growing tree" is prose |
| `FullGlyphDelta` and the seven polarities | the engine emits a record per character | Executable. `AGENTS.md` reads the fidelity ledger as 82 of 256 theorems checking the written sentence |
| Per-atom ΔI table (`DESIGN.zh.md:154`) | — | Design contract; the quantitative bridge (`SeedInfoBridge`) was not found in main, the archive, or the roughly 40 salvage refs searched by filename |
| `meta2a_evalSeed_internal_dpi` | item 2 | Proved in salvage, off main |
| CGG reification | `unfold (reify f) = f` by `rfl`; river toy | Proved in archive; content is definitional |
| Radical ⊗ phonetic-root tensor | curated atlas: 214 radicals, 28 roots with cognate flags | Prose; no pre-registered test found in what I read |
| "Live 字 = approximate congruence" | — | Argued; test open |
| 和 / 齐同 / 乱 and the three clocks | archive `HarmonyCore` regimes are stipulated witnesses that separate the three properties | Argued. 03 §1.1 says the separation is by construction, and §1.6 item 6 says it is untested on real systems |

## 6. In the fullest version and not on main's centre (`JointKernel`, `Unit`)

The centre is one process, one window, one guard, and a memoryless reader. `F/Unit.lean:15–21` says the body gives no exact process on readings, says nothing about channels or ledgers, and that `ofZi` forgets nine of the twelve `Zi` fields. Against that, the fullest version had:

1. **象 as an object**: the reduced dynamics on readings. On the centre it appears only as the side condition `AsWhole` (`F/Unit.lean:65`).
2. **Intervention**: 施, write isolation, the passive / global-action / surgical ladder, and the two-carrier read–write isomorphism. On main in `SurgicalIntervention`, `GroupFactorization`, `CausalCompression`; not in the centre.
3. **The ledger**: storage, supply, draw, floor, headroom. In `ScaleUnit.Zi`; forgotten by `ofZi`.
4. **A 字 as a transformer** with precondition, delta and polarity, and composition of such transformers. In Wen code and the canon JSON only.
5. **Several windows**: slice lists, focus as intersection, cut-relativity, refinement, non-commuting cuts, time-indexed windows. The centre has one window; `AGENTS.md` already says the finer-window question is not an instance of the operator.
6. **Gluing**: atlas, local sections, holonomy. Likewise stated as not an instance; `MacroUnit` connects it to the body under three premises.
7. **Two-channel portability and order-sensitive composition** (`CompoundDynamics`).
8. **Reification** (noun from verb, towers) and the three orders of 名 with label-swap invariance. Label-swap survives on main in `SituationOperator`; `ExactName` / `InternalName` are archive-only.
9. **Archive or salvage only**: the `IsSystemReasonable` four-direction specification and `EmergentZi` with its five criteria (salvage); `HarmonyCore` (regimes, comma, entrainment, small gain) and `FourWallEnvelope` (archive, not found by name on main); the KL–split biconditional (archive).
10. **Open everywhere**: the class of accessible windows, ε-approximate 象, a test of the live-字 criterion, and any pre-registered test of 和 on real systems.

What the centre has that the fullest version did not: the four nested sets with exact criteria for when they coincide (`ReachLift`, `RecallLift`); progress as part of the guard; the distinction between the largest readable invariant and what the reader knows now; and small literal units where the body holds its seed and the guard can be lost (`F/LosableUnit.lean`).

## What I read and what I did not

**Read in full or at the statement level**
- Papers: the six paper READMEs; abstracts of papers 1–6; paper 1 §1–3; paper 2 §5; paper 4 §4.2; paper 5 §2.
- Design:
  - `operator-fiber-full-picture/01` (all but §4);
  - `03` §0–1.6;
  - `04` §0, §1.1 and objection 1;
  - `05` §0–1;
  - `ULTIMATE-FORM` chapters 1–2 and §3.1–3.2;
  - `dao-ontology-100/01` §0–2, `04` §0, `04b` §0–1.1, `04c` §5;
  - `wenli-4-plus-k-study/REPORT` verdict;
  - `DESIGN.zh.md` §1.1, §2.1, §2.3, §4.3;
  - `BLUEPRINT` intro, part 1, tier 3–4 tables, MDL note, part 7;
  - radical compendium preface, one root table, §5.2, JSON shape.
- Lean on main: module docstrings and main statements of the nine listed modules, plus `JointKernel`, `Unit`, `MacroUnit`, `LivingUnit`, `LosableUnit`, `LandedCatch`, and parts of `Openness`, `SituationOperator`, `CoproductAndCovering`, `Composition`, `Analysis/Probability`.
- Wen: `daoli-seed` (`sealed_slab.rs`, `canon.rs`, `combinator.rs`, `yu_functor.rs`, one branch of `ops/mod.rs`), `daoli-wen4-elab/src/ast.rs`, `daoli-wen-ti` (`lib.rs`, `store.rs`, `wall.rs`), `cgg/daoli-cgg/src/ir.rs`, `spec/wen4_canon_05.json`.
- Archive and salvage: `OperatorFiber.lean`, `SeedMachine.lean` (statements), both conversations, `WENLI-CORE` (salvage copy §1, §2, §4, plus the diff against the archive copy), the CGG topic doc, CGG `Metatheory.lean` (four theorems), `SplitDivergence.lean` (one theorem).

**Headings only**
- `operator-fiber-full-picture/02`.
- `dao-ontology-100/02`, `03`, `05`.
- `chinese-compound-dynamics` (content taken from paper 1).
- `wen-bootstrapping-seed-design/01`–`04`.
- `wenli-4-plus-k-study/01`–`03`.
- Papers 3, 5 and 6 beyond their abstracts.

**Not read**
- `F/MarginTransfer.lean`, `StorageEscape.lean`, `TimeEnvelope.lean`, `AdaptiveHorizons.lean`.
- Any file under `empirical/`.
- The `.wen4` / `.wenc` / `.wenz` sources.

**Inferred, not read**
- That `SeedInfoBridge` was never written (filename search only).
- That the live engine's per-character record is not on the kernel's checked path. I did not trace the call graph.
