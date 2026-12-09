# `WenLi` (`文理`) — Unified 8-Module `0`-Axiom `Init`-Only Lean 4 Package

`WenLi` unifies the Four Intrinsic Laws (`境 · 衡 · 迭 · 格`), the 3-stage internal `名` and 2-edge Anti-Cyc schema (`StructEdge [S1]` vs `CalibratedEdge [S2]`), the Eightfold Taxonomy (`道 · 律 · 愿 · 法 · 术 · 器 · 验 · 名`), zero-duplication sealing directly onto `DaoliUCIC`, downward bridge theorems to `Becoming.Kernel.*` / `DaoliNativeKernel` / `DaoliGrammar.FiniteBasisRefinement` (`WFB1.TriState`), and the complete 6-case `CliffScene` + eightfold `IronChainCase` + `SeamLoop` suite.

## Modules

1. **[`WenLi/Laws.lean`](WenLi/Laws.lean)** — Purified `境` (`View`, `pullback`, `StrictDescent` via `Eq.rec` 0-`funext`, `RefinesView`, `joinView`, `GluedView`), `衡` (`SigmaV ⊣ pullback ⊣ PiV`, L1 `EpistemicStatus {ding, lue, que}`, L2a `DingV`/`LueV`/`QueV`/`EmptyV`/`FalseV`, L2b `StepRetired` + `Footprint`, contravariant-sound `DebtTel` + `ProbeSubst` `debt_probe_sound_under_neg`, Walls 1–2 as `View` splits), `迭` (`Lfp`/`StepReach`, `GfpViable`, `step_overwrite_consistent`), `格` (`ModeBase := li n | yan | yuan | du`, `ModeEffect` wrapping `DaoliUCIC.TaintEffect`, `StrictQuote v n := v < n`, Lawvere diagonal `破格`/`出格`).
2. **[`WenLi/Naming.lean`](WenLi/Naming.lean)** — 3-stage internal `名` (`InternalName` with `unfold(quote e) = e`, `ExactName := LueV`, `PublicLabel` with `label_swap_preserves_truth`) and the 2-edge Anti-Cyc schema (`StructNode`/`StructEdge [S1]` with neutral `LifeNode` vs empirical `CalibratedEdge [S2]` with `calibratedEdge_shift_reopens_que`).
3. **[`WenLi/Taxonomy.lean`](WenLi/Taxonomy.lean)** — Complete unification of all eightfold taxonomy theorems (`道·律·愿·法·术·器·验·名`, `名可名，非常名`, `道可道，非常道`, `独 ⊭`, `刻舟求剑`, `器必有毁`, `君子不器`, `验 ⊭`, pairwise non-collapse) plus `eightfold_cycle_feedback` (`验 → 律/境/名`, `器必有毁 → 法`).
4. **[`WenLi/Sealing.lean`](WenLi/Sealing.lean)** — Direct zero-duplication bridge onto `DaoliUCIC.{LevelAlgebra,TaintLattice,Syntax}` proving `Embed_n`, `Seal`, `seal_embed_id`, `embed_seal_id`, `closeCleanS1DebtWithPi`, Wall-4 soundness, and non-sealability of all five barriers (`S2`, `S3`, `U`, `QueV`, `StepRetired`).
5. **[`WenLi/UCICDerivation.lean`](WenLi/UCICDerivation.lean)** — Honest constructive `0`-axiom comprehension CwF model & 7-constructor μCIC bridge from `境 · 衡 · 迭 · 格`: notes that `Laws.lean`'s `SigmaV ⊣ pullback ⊣ PiV` is `Sort 0` (`Prop`), lifts that adjunction pattern to a proof-relevant `Type u` comprehension CwF (`TelExt`/`displayView`/`sectionMap`, `PiFam`/`piTranspose`/`piCounit`/`piApp`/`letSection` + definitional `β`/`η`/`ζ`), constructs a syntactic-to-semantic interpretation on the typed core fragment `TypedCoreCtx`/`TypedCoreTerm` covering all 7 `DaoliUCIC.Term` forms (`TypedCoreTerm.toUCIC`, `evalCoreCtx`/`evalCoreTerm`, `evalCoreTerm_beta_sound`/`eta_sound`/`zeta_sound`, `rfl`, `0` axioms), proves exhaustive 7-arm `termLawOrigin` + clean-`S1` `CoreTerm` smart constructors on untyped `DaoliUCIC.Term`, and anchors `DeclKind.{inductive, ctor, recursor}` to `StepReach` (`迭`) initial-algebra induction (`stepReach_ind`, `stepReach_ind_base`, `stepReach_ind_step`). Full untyped μCIC typechecker soundness remains in `DaoliUCIC.CarneiroSoundness`.
6. **[`WenLi/Pillars.lean`](WenLi/Pillars.lean)** — Downward bridge theorems (0 edits to targets) connecting `WenLi` to `Becoming.Kernel.*`, `Becoming.FinitePrefixFirewall`, `Becoming.EvaluativeIndependence`, `DaoliNativeKernel`, and `DaoliGrammar.FiniteBasisRefinement` (`EpistemicStatus ↔ WFB1.TriState` exact bijection).
7. **[`WenLi/Cases.lean`](WenLi/Cases.lean)** — Unified `CliffScene` proving all 6 cases (`AncientPine`, `FlyingBird`, `StoneBird`, `ClippedWingBird`, `Penguin`, `BrokenIronChain`), all 9 eightfold `IronChainCase` theorems, `TianXingJian`, and the `Becoming.SeamLoop` dual-clock guard.
8. **[`WenLi.lean`](WenLi.lean)** — Root aggregator importing all seven submodules.

## Verification

```bash
# Fast hash check (EXACT_LEAN=0)
python3 -B -O check_wen_li.py --check-only

# Full -j 1 Lean 4.30.0-rc2 build + 100% #print axioms == [] audit
python3 -B -O check_wen_li.py

# 14/14 negative tamper suite (100% must fail compilation/audit)
python3 -B -O test_wen_li_tampers.py
```

## Honest Boundaries (`验 ⊭` · `独 ⊭` · Rule 2)

- Machine-checked receipts verify formal syntax, proofs, and zero-axiom discipline (`#print axioms == []`), never eternal physical safety on external systems (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
- Pure dynamics (`S1`) never entails normative choice (`S3`, `独 ⊭`).
- Empirical `CalibratedEdge`s (`S2`) stay strictly outside the clean `S1` `DCERT\x01` core.
