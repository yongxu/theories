# Grand Unification Architecture — One Window Order, Two Invariants, Four Pillars

*Direction C (`grand-unify`, Track C `CrossScaleUnification`), Grand Unification Frontier Swarm, 6 December 2026. Phase 1: Lean written as text, no Lean process run. Source: [Ren's 6 December directives](../../sources/15-codex-theory-conversations/2026-12-06-grand-unification-coordinator-and-opus-fable.md). Lean: [`cross-scale-unification/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification.lean). This page is the formal blueprint (`理 ⊢`). The reader's map of complexity obstructions is `RP3`'s bilingual `theories/becoming/topics/COMPLEXITY-AND-OBSTRUCTIONS-MAP{.zh}.md` (`公 ⇄`, landed on `main` at `a2ffe2e2fd`); this page does not repeat it (see [Complementarity](#complementarity-with-rp3)).*

## The question

`KRW1`, `RG1`, `BGK1`, `WG1`, `WF1`, `WH1`, `RG2` and `OGP1` each proved a wall: some observer, monitor, circuit, policy, macro scale or protocol cannot see something. Are these one theorem?

## The answer in one paragraph

Several of them are cases of one kernel theorem, and that theorem was already on `main`. In this package three walls are routed through `Becoming.Kernel.Modal.agree_refutes_closed_cert` at a named window: `KRW1`'s `SC2` composition gap (via `RG1`'s `rg_fiber_split_refutes_macro_cert`, at the window `FiberRel g`), `BGK1`'s light cone, and `WG1`'s lag window. `OGP1` gluing and `RG2` are open or deferred hooks, not instances proved here; `WF1` and `WH1` sit on the quantitative side (Pillar 2). A **window** is a map `q : S → Q` (or an agreement relation) through which something sees a state. Windows are ordered by fibre inclusion: `q₂` is coarser than `q₁` when `q₁ s = q₁ t → q₂ s = q₂ t`. Two quantities are monotone along this order:

- **Qualitative.** What can be read off the window. `P` is read off `q` exactly when `P` is constant on `q`-fibres (`Becoming.Kernel.Modal.reads_off_iff_fibers`); a wall is a **split pair** (`FiberSplit q P`), and `Becoming.Kernel.Modal.agree_refutes_closed_cert` says no certificate closed under the window (`Closed`) is exact for a split property.
- **Quantitative.** Relative entropy of push-forwards. It cannot increase under coarse-graining (`ProbabilityCore.RelativeEntropyDPI.divergence_push_le`). This package states its conditioning remainder exactly, and on the Donsker–Varadhan axis for finite `θ > 0` only.

The bridge theorem `fiber_split_kl_witness` joins the two in one direction: **every split pair yields a distribution at which the coarse divergence is zero and the property's divergence is not.** So the qualitative walls lie in the zero set of the quantitative order. The converse is not stated in Lean here. The three walls named above are instances of one kernel theorem at different windows.

```mermaid
flowchart TD
  W["Window order: q1 finer than q2 iff fibres of q1 lie in fibres of q2"]
  Q["Qualitative invariant: readability; wall = FiberSplit; Modal.Closed + agree_refutes_closed_cert"]
  K["Quantitative invariant: KL of push-forwards; DV axis, finite theta > 0 here"]
  B["Bridge: fiber_split_kl_witness (split implies witness)"]
  W --> Q
  W --> K
  Q --> B
  K --> B
  Q --> P1["Pillar 1: StrongComposeKW = ComposedKW + block-map pullback (rfl); strong iff standard off FiberRel g; SC2 gap yields FiberSplit of g"]
  K --> P2["Pillar 2: conditioning ledger, theta in (0, inf) (KRW1 SC5, WF1 Dirac; RG1 and KRW1 theta-infinity ends not yet joined; WH1 open)"]
  Q --> P3["Pillar 3: KRW1 SC2 gap, BGK1 light cone, WG1 lag window via agree_refutes_closed_cert; OGP1, RG2 hooks open"]
  Q --> P4["Pillar 4: non-entailment crown (Finite / Eternal, Dynamics / Orientation, complexity boundaries)"]
```

## The four pillars

| Pillar | Module | Proved here | Old results that become cases |
|---|---|---|---|
| **1. Strong composition through the block map** (`strongComposeKW_eq_blockSpin_pullback` by `rfl`; `strongAccepts_iff_composed_not_fiberRel` `↔`; gap ⇒ `FiberSplit`) | [`CompositionAsRenormalization`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/CompositionAsRenormalization.lean), root | `strongComposeKW_eq_blockSpin_pullback` (`rfl`, a definitional identity); `pullRel_accepts_closed` (pullback ⇒ `Closed (FiberRel fa)`, one direction); `strongAccepts_iff_composed_not_fiberRel` (`↔`); `composed_gap_iff_fiber` (`↔`); `composed_gap_fiberSplit` (gap ⇒ split, one direction); `blockSpin_fiberSplit_iff` (`↔`); `imageRG`; `composed_gap_refutes_block_cert`; root `composed_gap_blind_up_the_tower` | `KRW1`'s `SC2` witness = `sc2_witness_splits_andTwo_fiber`, and at an input meeting the promise, `sc2_valid_gap_is_fiberRel_pair`; `RG1`'s `rg_fiber_split_refutes_macro_cert` applied at the window `FiberRel g` |
| **2. One conditioning identity, Donsker–Varadhan for finite `θ > 0`** (`KRW1` `SC5`, `WF1` cases; `RG1` named, not called) | [`ConditioningLedger`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/ConditioningLedger.lean) | `kl_supported_chain_rule`; `log_inv_mass_le_kl`; `exp_neg_kl_le_mass`; `kl_condLaw_eq_log_inv_mass`; `kl_exceeds_of_small_mass`; `dv_conditioning_gap_eq` (`0 < θ`); `dv_conditioning_le` (`0 < θ`) | `KRW1` `SC5` = `kl_support_density_uniform_case`; `WF1` Dirac identity = `kl_dirac_eq_log_inv_mass`; `WF1` Wall B2 = `kl_exceeds_of_small_mass` |
| **3. Three walls as one kernel theorem at three windows** (`KRW1` `SC2` gap, `BGK1`, `WG1` via `Modal.agree_refutes_closed_cert`; `OGP1`, `RG2` open hooks) | [`WindowOrder`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/WindowOrder.lean), [`SplitDivergence`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/SplitDivergence.lean), `CompositionAsRenormalization` | `fiberSplit_coarsen`; `readable_refine`; `rg_comp_preserves_fiberSplit`; `lightCone_blind_to_split_target`; `lag_window_closed`; `lag_window_wall_via_kernel`; `composed_gap_refutes_block_cert`; bridge `push_massShift`, `fiber_split_kl_witness`, `fiberSplit_kl_witness` (split ⇒ witness, one direction) | `KRW1` `SC2` wall; `BGK1` light-cone wall; `WG1` lockstep wall; blindness up composite projections (`RG1` `rg_comp`) |
| **4. Unified epistemic & complexity non-entailment crown** | none new (a ledger over `main`) | nothing new; collects the landed non-entailments and states which window each sits at | Firewall 1 (`Finite ⊭ Eternal`), Firewall 2 (`Dynamics ⊭ Orientation`), `QNC^0 ≠ NC^0 ⊭ P ≠ BQP`, `OGP ⊭ P ≠ NP`, the strong/standard composition boundary |

35 theorems and 6 definitions across 5 modules (`CompositionAsRenormalization` 10 + 4 defs, `ConditioningLedger` 14 + 1, `WindowOrder` 6, `SplitDivergence` 4 + 1, root 1). Imports only packages landed on `main` (`KRWComposition` #111, `ScaleRenormalization` #109, `OpenCarrierEmergence` #110, `QuantumShallowAdvantage` #112, `ProbabilityCore`, `Becoming` through them); no `UniversalKernel`. Every external name the Lean uses was checked by text search against those packages; no Lean process has run on this package yet, so none of it is compiled (Phase 2).

### Pillar 1 — Strong composition read through the block map

Strong composition asks a protocol to answer the outer relation on the coarse-grained words as well as finding a differing micro-bit. That is a statement about the block map `evalBlocks g : BlockWord m k → Word m`, a block-spin coarse-graining (one macro-bit per block). `RG1`'s vocabulary is `FiberRel proj` (same image under `proj`), `FiberSplit proj P`, and closure `Closed (FiberRel proj)` from `Becoming.Kernel.Modal`; there is no `FiberClosed` identifier in `RG1`.

- `strongComposeKW_eq_blockSpin_pullback` (`rfl`): `KW_f ⊛ KW_g` is `KW_{f ⋄ g}` strengthened by `KW_f` pulled back along `evalBlocks g`. This is a definitional identity, not a characterization.
- `pullRel_accepts_closed` (one direction): any pulled-back acceptance condition is `Closed (FiberRel fa)` in its first argument. With `fa = evalBlocks g` this is the outer factor of strong acceptance; the inner-bit factor is not closed.
- `strongAccepts_iff_composed_not_fiberRel` (`↔`): an output is accepted by `KW_f ⊛ KW_g` iff it is accepted by `KW_{f ⋄ g}` and the two named blocks are not `FiberRel g`-related.
- `composed_gap_iff_fiber` (`↔`): an output accepted by `KW_{f ⋄ g}` and refused by `KW_f ⊛ KW_g` is exactly a bit where the two blocks differ while `FiberRel g` relates them. `composed_gap_fiberSplit` (gap ⇒ split, one direction) turns it into a `FiberSplit` of `g`, and `blockSpin_fiberSplit_iff` (`↔`) lifts it to the block map. The converse (a split of `g` gives a gap at some input meeting `f`'s promise) is not stated: it needs `f` to be sensitive at that block.
- `sc2_valid_gap_is_fiberRel_pair`: the landed `SC2` witness (`f = XOR_2`, `g = AND_2`) sits at a pair meeting the promise of `KW_f ⊛ KW_g`, and the standard-accepted output names two `FiberRel AND_2`-related blocks; `sc2_witness_splits_andTwo_fiber` is its fibre split.
- `imageRG U proj` is a stride-`1` `RGMorphism` whose projection is `proj` itself. So `composed_gap_refutes_block_cert` is `RG1`'s fibre wall at the window `FiberRel g`, and `U` is a free parameter the proof never uses. Likewise the root theorem `composed_gap_blind_up_the_tower` is coarsening blindness (`fiberSplit_coarsen`, via `rg_comp_preserves_fiberSplit`) along the composite projection `R.proj ∘ evalBlocks g`: a statement about composing maps, with no renormalization dynamics acting inside it.

*Where it stops:* this is about the relations, not their complexities. Every strong protocol solves the standard relation (`solves_composedKW_of_strong`); no complexity gap and nothing about the KRW conjecture is claimed. `RG1`'s `Gfp` equivalence `rg_macro_pullback_exact_iff_fiber_closed` is not used.

### Pillar 2 — One conditioning identity; Donsker–Varadhan for finite `θ`

One identity with an exact remainder: for `q` supported in `E ⊆ S` and `π > 0` on `E`, `P = π(E)`,

`KL_S(q ‖ π) = KL_E(q ‖ π / P) + log (1 / P)`  (`kl_supported_chain_rule`).

The remainder is the divergence from the conditioned law, so `log (1 / P)` is tight exactly at conditioning (`kl_condLaw_eq_log_inv_mass`). `KRW1`'s `SC5` density lemma (uniform prior), `WF1`'s Dirac identity (singleton `E`) and the vanishing-prior wall (small mass) are cases. For every finite `θ > 0` (the Lean premise is `0 < θ`), entering `E` lowers the Donsker–Varadhan objective by exactly `(1/θ) log (1/P)`, with remainder `(1/θ) KL(π|_E ‖ π_θ)` (`dv_conditioning_gap_eq`). The `θ → ∞` end is **not** stated or called in `ConditioningLedger`: on `main` it is proved as the minimax limit in `ScaleRenormalization.PhaseTransitionAndRG.rg_dv_averaging_to_minimax_axis` and as the min-entropy drift `log (1/p)` in `KRWComposition.min_entropy_heavy_branch_drift`. Joining those to `dv_conditioning_gap_eq` in Lean is a Phase 2 step.

How the four fronts sit on one axis:

| Front | Object on the axis | Status |
|---|---|---|
| `KRW1` | `SC5` density lemma; `θ`-Rényi and min-entropy heavy-branch drift | on `main`; `SC5` re-derived here as a case; the drift theorems are not called here |
| `RG1` | `rg_dv_averaging_to_minimax_axis`: `riskSensitiveValue` monotone in `θ`, averaging at `0⁺`, minimax as `θ → ∞`, exact gap `dv_gap_eq_kl` | on `main`; `dv_conditioning_gap_eq` calls `ProbabilityCore`'s `dv_gap_eq_kl` at the conditioned law for `0 < θ`, the same gap the `RG1` axis carries; the `RG1` theorem itself is not imported or called here |
| `WF1` | PAC-Bayes Dirac identity, Wall B2 | **deferred hook**: not on `main`; stated here as `kl_dirac_eq_log_inv_mass`, `kl_exceeds_of_small_mass` |
| `WH1` | measure-theoretic Donsker–Varadhan | **open hook**: not on `main`; the measure form of the chain rule is not stated here |

*Where it stops:* the identity is algebra on `ProbabilityCore.klDiv`; Donsker–Varadhan enters only in the two `θ` corollaries, both for finite `θ > 0`. All statements are on finite carriers.

### Pillar 3 — Three walls as one kernel theorem at three windows

A certificate `Closed` under a window's agreement cannot be exact for a property the window splits (`agree_refutes_closed_cert`). In this package three walls are routed through that theorem: `KRW1`'s `SC2` gap at the window `FiberRel g` (`composed_gap_refutes_block_cert`, through `RG1`'s `rg_fiber_split_refutes_macro_cert`), `BGK1`'s light cone (`lightCone_blind_to_split_target`) and `WG1`'s lag window (`lag_window_wall_via_kernel`). On `main`, `Becoming.FinitePrefixFirewall` also calls it, and `ParamIndep` is `Closed` at the window `Prod.fst` (`Becoming.Kernel.Modal.paramIndep_iff_closed`); this package does not invoke `ParamIndep` or the finite-prefix firewall, and restates neither.

- `fiberSplit_coarsen`, `readable_refine`: blindness passes to every coarser window, readability to every finer one (qualitative data processing).
- `rg_comp_preserves_fiberSplit`: blindness persists along composite projections of `RG1` morphisms (`fiberSplit_coarsen` at `R₂.proj ∘ R₁.proj`; the dynamics are not used).
- `lightCone_blind_to_split_target`: `BGK1`'s `eval_closed_under_lightCone` fed to the kernel theorem.
- `lag_window_closed`, `lag_window_wall_via_kernel`: `WG1`'s lockstep wall routed through the kernel theorem.
- Bridge (`SplitDivergence`, one direction): moving half the mass of `t` to `s` inside one fibre leaves the window's push-forward unchanged and moves the property's (`fiber_split_kl_witness`), so every wall of this pillar yields a zero of the window's divergence that the property still sees. The converse is not stated in Lean.

*Where it stops:* naming a window is not a theorem about it; each instance here is a short proof routed through the kernel, and the landed originals stay until their owners retire them. **Gluing (`OGP1`) is an open hook, not proved:** overlap-gap stability (`δ`-step-stable dynamics across a forbidden band) is a connectivity invariant, not a window. The join to attempt is that a window-closed readout of a shattered solution space is stable, so an overlap gap refutes it by the same kernel theorem; that is not stated here. `RG2`'s bilateral `ℤ`-tower (in a worktree) would inherit `rg_comp_preserves_fiberSplit` at each level; **deferred hook**.

### Pillar 4 — The non-entailment crown

The crown adds no new `⊭` theorem. (Gate 3a, in `tools/research/tests/test_anti_drift_gates.py`, rejects any public theorem named `*not_entails*`, `*never_entails*` or `*firewall*` whose signature mentions only primitive types or whose conclusion is `True`; the crown adds no theorem of any name.) It reads the landed ones as one family: each says a conclusion is not fixed by what a given window sees.

| Boundary | Window | Where it is proved | What it does and does not say |
|---|---|---|---|
| Firewall 1, `Finite ⊭ Eternal` (`验`) | finite prefix | `Becoming.FinitePrefixFirewall` | a sound finite monitor refutes or stays undecided; it never certifies the eternal premise |
| Firewall 2, `Dynamics ⊭ Orientation` (`独`) | `Prod.fst` (dynamics, forgetting the evaluative parameter) | `Becoming.Kernel.Modal.ParamIndep.*`, `paramIndep_iff_closed` | a law invariant under the parameter cannot entail a target that fails at a counter-parameter |
| `QNC^0 ≠ NC^0 ⊭ P ≠ BQP` | a Boolean world parameter | `BGK1` (`QuantumShallowAdvantage`) | the proved shallow-circuit separation does not depend on that parameter; it is **not** a statement that the open conjecture is independent of anything |
| `OGP ⊭ P ≠ NP` | a Boolean world parameter | `OGP1` (claimed; open hook) | same reading as above once landed |
| Strong vs standard composition | the block map `evalBlocks g` | `KRW1` (`strong_vs_std_compose_gap_witness`, `solves_composedKW_of_strong`), Pillar 1 | strong acceptance entails standard acceptance; standard acceptance does **not** entail strong acceptance (the `SC2` gap). No complexity gap is claimed |

A note on the last row: the coordinator's label `StrongComp ⊭ StdComp` points the wrong way at the level of relations, since every strong output is a standard one. The proved boundary is `StdComp ⊭ StrongComp` for acceptance at one input, and it is exactly a fibre split (Pillar 1). At the level of complexity neither direction is claimed.

## Complementarity with RP3

`RP3`'s `COMPLEXITY-AND-OBSTRUCTIONS-MAP{.zh}.md` is the reader's bilingual map (`公 ⇄`) of complexity barriers and obstructions: what each landed theorem says in controlled English and Chinese. This page is the formal blueprint (`理 ⊢`) of one joining theorem under them. They share no text: the map points at the Lean names listed here; this page points at the map for the reader's account and for the complexity barriers that no theorem here touches.

## Hooks for the converging fronts

| Front | Status | Hook |
|---|---|---|
| `BGK1` `QuantumShallowAdvantage` | on `main` (#112) | **proved:** `eval_closed_under_lightCone` is the window instance (Pillar 3) |
| `wkst-quantum` (Direction A) `QuantitativeLeakageBGK` | Phase 1 | **deferred:** `leaky_perfect_win_requires_leakage` uses `SC5` at the uniform prior; `log_inv_mass_le_kl` gives the bound for any input prior positive on the won set. The Håstad random restriction is a window; parity is split by every restriction leaving a free variable |
| `o1st-attack` (Direction B) `KRW2` | Phase 1 (Python) | **deferred:** conditioning a transcript law on a leaf of mass `P` is `kl_condLaw_eq_log_inv_mass`; `dv_conditioning_gap_eq` is the exact single-step identity a PAC-Bayes trajectory invariant can sum |
| `WF1` `PACBayes` | not on `main` | **deferred:** `kl_dirac_eq_log_inv` is the singleton case of `kl_condLaw_eq_log_inv_mass`; Wall B2 is `kl_exceeds_of_small_mass` |
| `WH1` `MeasureDonskerVaradhan` | not on `main` | **open:** the measure form of the chain rule and of `fiber_split_kl_witness` (Markov-kernel DPI as the window order on kernels) |
| `RG2` `BilateralTower` | in a worktree | **deferred:** `rg_comp_preserves_fiberSplit` is the tower-monotonicity a bilateral `ℤ`-tower inherits at each level |
| `OGP1` overlap-gap gluing | claimed | **open:** see Pillar 3; stability is a connectivity invariant, not yet a window |

Adapter rule for incoming siblings: a sibling package joins by importing `CrossScaleUnification` (or the one module it needs) from its own package, never the reverse, until it lands on `main`; this package then adds the instance as a case in a later row.

**Retirement candidates for their owners (Rule 4, not touched here):** `KRWComposition.kl_support_density_lower_bound` (a case of `exp_neg_kl_le_mass`), `WF1`'s `kl_dirac_eq_log_inv` (a case of `kl_condLaw_eq_log_inv_mass`), `OpenCarrierEmergence.lag_window_lockstep_wall` (an instance of the kernel theorem).

## Elegance review (Fable 5.2, 6 December, from the summary only)

The review's verdict on the first draft: "one real idea (windows ordered by factorization), one real identity (the chain rule), and a lot of renaming." Changes made in response:

- Dropped the proposed "strong = standard iff `g`'s fibres split no bit" theorem: it is injectivity of `g` in disguise and says nothing about the KW promise.
- Kept the non-entailments as a ledger: Pillar 4 adds no theorem and only reads the landed ones by their windows; the strong/standard row states the direction that is proved.
- Weakened the chain rule's premise from full support to positivity on `E`, and stopped calling it a Donsker–Varadhan result.
- Adopted the reviewer's organizing principle (window order with two monotone invariants) and its missing theorem: a fibre split is a data-processing gap (`fiber_split_kl_witness`).
- Kept `strongComposeKW_eq_blockSpin_pullback` and `composed_gap_iff_fiber` but present them as an identity and a lemma, not headline results.

## Referee audit (Fable 5.2, 6 December, on `19a230e90e`)

An independent read of the Lean against this page found five places where the page claimed more than the Lean states. Changes made:

- **Pillar 1.** The labels `StrongComposeKW ↔ FiberClosed` and `SC2 ↔ FiberSplit` named no Lean theorem (`FiberClosed` is not an `RG1` identifier; the pullback theorem is an `rfl`; `composed_gap_fiberSplit` goes one way; the `SC2` corollary did not mention `f` or the promise). The labels are gone. Added `pullRel_accepts_closed` (pullback ⇒ `Closed (FiberRel fa)`), `strongAccepts_iff_composed_not_fiberRel` (a pointwise `↔` with `FiberRel g`, about one output at one input, not the dropped "strong = standard iff `g` is injective") and `sc2_valid_gap_is_fiberRel_pair` (the `SC2` gap at a pair meeting the promise of `KW_{XOR_2} ⊛ KW_{AND_2}`). Each statement on this page now carries its direction.
- **Pillar 2.** The page said `θ ∈ (0, ∞]` and placed the `θ = ∞` end in this pillar. `ConditioningLedger` assumes `0 < θ` throughout; the `θ → ∞` end is proved on `main` in `RG1` and `KRW1` and is not called here.
- **Pillar 3.** The page said `BGK1 × KRW1 × WG1 × OGP1` via `Modal.Closed + ParamIndep`. `ParamIndep` is not invoked and `OGP1` is an open hook. The pillar now names the three walls routed through `agree_refutes_closed_cert` here (`KRW1` `SC2`, `BGK1`, `WG1`).
- **RG words without RG content.** `imageRG U g` has projection `g`, so `composed_gap_refutes_block_cert` and `composed_gap_blind_up_the_tower` are coarsening blindness along `g` and along composed maps; `U` does no work. The Lean docstrings and this page now say so, and the root module no longer claims "no duplicated mathematics". `SplitDivergence` no longer says a split pair is "exactly" a zero of coarse divergence: only split ⇒ witness is proved.
- **Gate claim.** The page said Gates 2–4 ran on this package. The live gate tests only scan `lakefile.toml` packages, so they had not seen it. `--scan-only` now calls the gate functions directly on this package's files, with positive controls (see below). The Gate 3a sentence in Pillar 4 now says what that gate rejects.

## Verification

**Phase 1 (done, zero Lean processes; nothing is compiled):**

- `python3 -B -O check_cross_scale_unification.py --scan-only --with-tampers`: lexical, forbidden-token, import, market-word, path-leak, underscore-premise and `*firewall*`-name scans of all 5 modules, plus the 7 static tamper controls.
- `python3 -B -O test_cross_scale_unification_tampers.py --static-only`: the same 7 static controls.
- Anti-drift Gates 2, 3a, 3b, 3c and 4: `--scan-only` loads `tools/research/tests/test_anti_drift_gates.py` and calls its gate functions (`scan_theorems`, `scan_declarations`, `find_underscore_premises`, `find_empty_firewall2`, `find_tuple_conjunctions`, `find_new_firewall_boilerplate`) directly on this package's 5 files, because the live gate tests only scan packages listed in `lakefile.toml` and this one is not yet. Gate 4 is mirrored with the gate module's `LIMITATION_RE`, `LAYER_TAG_ONLY_RE` and `_checker_scope` on the checker's `SCOPE`, since the package has no `periphery-manifest.json` entry yet. Result: 35 theorems and 41 declarations scanned, no findings; a planted offender fires each of Gates 2, 3a, 3b and 3c (positive controls). `test_anti_drift_gates.py` itself was not run as a test file.

**Phase 2 (needs a `CC1` solo `-j 1` slot from the coordinator):**

1. Add a `[[lean_lib]] name = "CrossScaleUnification"`, `srcDir = "cross-scale-unification"` stanza to `lakefile.toml` (shared file; lander's step).
2. `python3 -B -O check_cross_scale_unification.py` builds the 5 modules `-j1` with `LEAN_NUM_THREADS=1`, audits axioms `⊆ {propext, Classical.choice, Quot.sound}`, unused premises and environment flags, runs the 4 semantic walls and all 20 mandatory tampers, and writes `cross-scale-unification-verification.json`.
3. Fix compile errors in place. The statements are meant to stay as written; any statement that has to change is recorded on this page with its reason.
