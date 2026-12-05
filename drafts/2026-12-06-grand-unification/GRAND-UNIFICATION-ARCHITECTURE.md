# Grand Unification Architecture — One Window Order, Two Invariants, Four Pillars

*Direction C (`grand-unify`, Track C `CrossScaleUnification`), Grand Unification Frontier Swarm, 6 December 2026. Phase 1: Lean written as text, no Lean process run. Source: [Ren's 6 December directives](../../sources/15-codex-theory-conversations/2026-12-06-grand-unification-coordinator-and-opus-fable.md). Lean: [`cross-scale-unification/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification.lean). This page is the formal blueprint (`理 ⊢`). The reader's map of complexity obstructions is `RP3`'s bilingual `theories/becoming/topics/COMPLEXITY-AND-OBSTRUCTIONS-MAP{.zh}.md` (`公 ⇄`, landed on `main` at `a2ffe2e2fd`); this page does not repeat it (see [Complementarity](#complementarity-with-rp3)).*

## The question

`KRW1`, `RG1`, `BGK1`, `WG1`, `WF1`, `WH1`, `RG2` and `OGP1` each proved a wall: some observer, monitor, circuit, policy, macro scale or protocol cannot see something. Are these one theorem?

## The answer in one paragraph

Most of them are, and the theorem was already in the kernel. A **window** is a map `q : S → Q` (or an agreement relation) through which something sees a state. Windows are ordered by fibre inclusion: `q₂` is coarser than `q₁` when `q₁ s = q₁ t → q₂ s = q₂ t`. Two quantities are monotone along this order:

- **Qualitative.** What can be read off the window. `P` is read off `q` exactly when `P` is constant on `q`-fibres (`Becoming.Kernel.Modal.reads_off_iff_fibers`); a wall is a **split pair** (`FiberSplit q P`), and `Becoming.Kernel.Modal.agree_refutes_closed_cert` says no certificate closed under the window (`Closed`) is exact for a split property.
- **Quantitative.** Relative entropy of push-forwards. It cannot increase under coarse-graining (`ProbabilityCore.RelativeEntropyDPI.divergence_push_le`), and its exact remainders live on one Donsker–Varadhan axis `θ ∈ (0, ∞]`.

The bridge theorem `fiber_split_kl_witness` joins the two: **a split pair is a place where the coarse divergence is zero and the property's divergence is not.** The qualitative walls are the zero set of the quantitative order, and the frontier walls are instances of one kernel theorem at different windows.

```mermaid
flowchart TD
  W["Window order: q1 finer than q2 iff fibres of q1 lie in fibres of q2"]
  Q["Qualitative invariant: readability; wall = FiberSplit; Modal.Closed + ParamIndep"]
  K["Quantitative invariant: KL of push-forwards; DV theta axis"]
  B["Bridge: fiber_split_kl_witness"]
  W --> Q
  W --> K
  Q --> B
  K --> B
  Q --> P1["Pillar 1: StrongComposeKW = block-spin pullback; SC2 gap = FiberSplit of g"]
  K --> P2["Pillar 2: conditioning ledger on the DV theta axis (KRW1 SC5, RG1 axis, WF1 Dirac, WH1 hook)"]
  Q --> P3["Pillar 3: locality blindness (BGK1 light cone, WG1 lag window, RG1 tower; OGP1 gluing hook)"]
  Q --> P4["Pillar 4: non-entailment crown (Finite / Eternal, Dynamics / Orientation, complexity boundaries)"]
```

## The four pillars

| Pillar | Module | Proved here | Old results that become cases |
|---|---|---|---|
| **1. Composition = spatial renormalization** (`StrongComposeKW ↔ FiberClosed`, `SC2 ↔ FiberSplit`) | [`CompositionAsRenormalization`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/CompositionAsRenormalization.lean), root | `strongComposeKW_eq_blockSpin_pullback` (`rfl`); `composed_gap_iff_fiber`; `composed_gap_fiberSplit`; `blockSpin_fiberSplit_iff`; `imageRG`; `composed_gap_refutes_block_cert`; root `composed_gap_blind_up_the_tower` | `KRW1`'s `SC2` witness = `sc2_witness_splits_andTwo_fiber`; `RG1`'s `rg_fiber_split_refutes_macro_cert` applied to the block map |
| **2. One Donsker–Varadhan `θ ∈ (0, ∞]` master axis** (`KRW1 × RG1 × WF1 × WH1`) | [`ConditioningLedger`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/ConditioningLedger.lean) | `kl_supported_chain_rule`; `log_inv_mass_le_kl`; `exp_neg_kl_le_mass`; `kl_condLaw_eq_log_inv_mass`; `kl_exceeds_of_small_mass`; `dv_conditioning_gap_eq`; `dv_conditioning_le` | `KRW1` `SC5` = `kl_support_density_uniform_case`; `WF1` Dirac identity = `kl_dirac_eq_log_inv_mass`; `WF1` Wall B2 = `kl_exceeds_of_small_mass` |
| **3. One locality-blindness & gluing schema** (`BGK1 × KRW1 × WG1 × OGP1` via `Modal.Closed` + `ParamIndep`) | [`WindowOrder`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/WindowOrder.lean), [`SplitDivergence`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/SplitDivergence.lean) | `fiberSplit_coarsen`; `readable_refine`; `rg_comp_preserves_fiberSplit`; `lightCone_blind_to_split_target`; `lag_window_closed`; `lag_window_wall_via_kernel`; bridge `push_massShift`, `fiber_split_kl_witness`, `fiberSplit_kl_witness` | `BGK1` light-cone wall; `WG1` lockstep wall; `RG1` tower blindness |
| **4. Unified epistemic & complexity non-entailment crown** | none new (a ledger over `main`) | nothing new; collects the landed non-entailments and states which window each sits at | Firewall 1 (`Finite ⊭ Eternal`), Firewall 2 (`Dynamics ⊭ Orientation`), `QNC^0 ≠ NC^0 ⊭ P ≠ BQP`, `OGP ⊭ P ≠ NP`, the strong/standard composition boundary |

32 theorems and 6 definitions across 5 modules (`CompositionAsRenormalization` 7 + 4 defs, `ConditioningLedger` 14 + 1, `WindowOrder` 6, `SplitDivergence` 4 + 1, root 1). Imports only packages landed on `main` (`KRWComposition` #111, `ScaleRenormalization` #109, `OpenCarrierEmergence` #110, `QuantumShallowAdvantage` #112, `ProbabilityCore`, `Becoming` through them); no `UniversalKernel`. Every external name the Lean uses was checked by text search against those packages.

### Pillar 1 — Composition is spatial renormalization

Strong composition asks a protocol to answer the outer relation on the coarse-grained words as well as finding a differing micro-bit. That is a statement about the block map `evalBlocks g : BlockWord m k → Word m`, which is a block-spin coarse-graining (one macro-bit per block).

- `strongComposeKW_eq_blockSpin_pullback` (`rfl`): `KW_f ⊛ KW_g` is `KW_{f ⋄ g}` strengthened by `KW_f` pulled back along `evalBlocks g`. A pulled-back acceptance condition is closed under the fibres of the block map; this is the sense of `StrongComposeKW ↔ FiberClosed` (in `RG1`'s vocabulary `Closed (FiberRel proj)`, the condition of `rg_macro_pullback_exact_iff_fiber_closed`; that `Gfp` equivalence itself is not used).
- `composed_gap_iff_fiber`: an output accepted by `KW_{f ⋄ g}` and refused by `KW_f ⊛ KW_g` is exactly a bit where the two blocks differ inside one fibre of `g`. `composed_gap_fiberSplit` turns it into a `FiberSplit` of `g`, and `blockSpin_fiberSplit_iff` lifts it to the block map. This is `SC2 ↔ FiberSplit`.
- `imageRG` makes every coarse map a stride-`1` `RGMorphism` onto its image, so `composed_gap_refutes_block_cert` is `RG1`'s fibre wall verbatim, and the root theorem `composed_gap_blind_up_the_tower` keeps the gap invisible at every scale above the block map (`rg_comp_preserves_fiberSplit`).

*Where it stops:* this is about the relations, not their complexities. Every strong protocol solves the standard relation (`solves_composedKW_of_strong`); no complexity gap and nothing about the KRW conjecture is claimed.

### Pillar 2 — One Donsker–Varadhan axis

One identity with an exact remainder: for `q` supported in `E ⊆ S` and `π > 0` on `E`, `P = π(E)`,

`KL_S(q ‖ π) = KL_E(q ‖ π / P) + log (1 / P)`  (`kl_supported_chain_rule`).

The remainder is the divergence from the conditioned law, so `log (1 / P)` is tight exactly at conditioning (`kl_condLaw_eq_log_inv_mass`). `KRW1`'s `SC5` density lemma (uniform prior), `WF1`'s Dirac identity (singleton `E`) and the vanishing-prior wall (small mass) are cases. On the axis `θ ∈ (0, ∞)`, entering `E` lowers the Donsker–Varadhan objective by exactly `(1/θ) log (1/P)`, with remainder `(1/θ) KL(π|_E ‖ π_θ)` (`dv_conditioning_gap_eq`). The `θ = ∞` end is `log (1/P)` itself, the term in `KRW1`'s heavy-branch drift (`FrontierBridge`, `(1 + 1/θ) log (1/p_b)` sharpening to `log (1/p_b)`).

How the four fronts sit on one axis:

| Front | Object on the axis | Status |
|---|---|---|
| `KRW1` | `SC5` density lemma; `θ`-Rényi heavy-branch drift | on `main`; `SC5` re-derived here as a case |
| `RG1` | `rg_dv_averaging_to_minimax_axis`: `riskSensitiveValue` monotone in `θ`, averaging at `0⁺`, minimax at `∞`, exact gap `dv_gap_eq_kl` | on `main`; `dv_conditioning_gap_eq` is `dv_gap_eq_kl` evaluated at the conditioned law, the same gap the `RG1` axis carries |
| `WF1` | PAC-Bayes Dirac identity, Wall B2 | **deferred hook**: not on `main`; stated here as `kl_dirac_eq_log_inv_mass`, `kl_exceeds_of_small_mass` |
| `WH1` | measure-theoretic Donsker–Varadhan | **open hook**: not on `main`; the measure form of the chain rule is not stated here |

*Where it stops:* the identity is algebra on `ProbabilityCore.klDiv`; Donsker–Varadhan enters only in the `θ`-axis corollaries. All statements are on finite carriers.

### Pillar 3 — One locality-blindness & gluing schema

Light cones (`BGK1`), bounded histories (`WG1`), block maps (`KRW1`), macro projections (`RG1`), finite prefixes and the dynamics component `Prod.fst` are windows, and each wall is `agree_refutes_closed_cert` at that window: a certificate `Closed` under the window's agreement cannot be exact for a property the window splits. `ParamIndep` is the same closure at the window `Prod.fst` (`Becoming.Kernel.Modal.paramIndep_iff_closed`).

- `fiberSplit_coarsen`, `readable_refine`: blindness passes to every coarser window, readability to every finer one (qualitative data processing).
- `rg_comp_preserves_fiberSplit`: blindness persists up `RG1` towers.
- `lightCone_blind_to_split_target`: `BGK1`'s `eval_closed_under_lightCone` fed to the kernel theorem.
- `lag_window_closed`, `lag_window_wall_via_kernel`: `WG1`'s lockstep wall routed through the kernel theorem.
- Bridge (`SplitDivergence`): moving half the mass of `t` to `s` inside one fibre leaves the window's push-forward unchanged and moves the property's (`fiber_split_kl_witness`), so every wall of this pillar is a zero of Pillar 2's divergence that a property still sees.

*Where it stops:* naming a window is not a theorem about it; each instance here is a short proof routed through the kernel, and the landed originals stay until their owners retire them. **Gluing (`OGP1`) is an open hook, not proved:** overlap-gap stability (`δ`-step-stable dynamics across a forbidden band) is a connectivity invariant, not a window. The join to attempt is that a window-closed readout of a shattered solution space is stable, so an overlap gap refutes it by the same kernel theorem; that is not stated here. `RG2`'s bilateral `ℤ`-tower (in a worktree) would inherit `rg_comp_preserves_fiberSplit` at each level; **deferred hook**.

### Pillar 4 — The non-entailment crown

The crown adds no new `⊭` theorem (an empty non-entailment over primitives is exactly what Gate 3a forbids). It reads the landed ones as one family: each says a conclusion is not fixed by what a given window sees.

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

## Verification

**Phase 1 (done, zero Lean processes):**

- `python3 -B -O check_cross_scale_unification.py --scan-only --with-tampers`: lexical, forbidden-token, import, market-word, path-leak, underscore-premise and `*firewall*`-name scans of all 5 modules, plus the 7 static tamper controls.
- `python3 -B -O test_cross_scale_unification_tampers.py --static-only`: the same 7 static controls.
- Anti-drift Gates 2, 3a, 3b, 3c (functions of `tools/research/tests/test_anti_drift_gates.py` run on this package's files) and Gate 4 (checker `SCOPE` ≥ 80 characters with explicit limitations): no findings.

**Phase 2 (needs a `CC1` solo `-j 1` slot from the coordinator):**

1. Add a `[[lean_lib]] name = "CrossScaleUnification"`, `srcDir = "cross-scale-unification"` stanza to `lakefile.toml` (shared file; lander's step).
2. `python3 -B -O check_cross_scale_unification.py` builds the 5 modules `-j1` with `LEAN_NUM_THREADS=1`, audits axioms `⊆ {propext, Classical.choice, Quot.sound}`, unused premises and environment flags, runs the 4 semantic walls and all 20 mandatory tampers, and writes `cross-scale-unification-verification.json`.
3. Fix compile errors in place; none of the statements should need to change.
