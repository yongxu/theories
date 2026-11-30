# CL6 transport • vertical composition through a moving lower path

## Construction

At a fine block start use the actual lower reading as the first middle state. The supplied start₁ and epoch_compat start the two simulations there. Advance through the complete lower blocks. Absorption at Δ₁ bounds their accumulated boundary error. On the remaining i′ fine steps the lower excursion ends near sim₁.mid q₁ i′. Push that estimate through the monotone modulus. Transport compares this pushed path point to the chosen composite path at the exact elapsed time. The upper excursion pays for the distance from π₂ q₁ to sim₂.mid q j. All distances keep their indicated direction.

The composite uses sim₁.Epoch, sim₂.EpochQ, sim₂.α, sim₂.β and the supplied mid. Its boundary slack is sim₂.ε + μ₂ Δ₁ and its excursion slack is sim₂.η + (μ₂ (sim₁.β Δ₁ + sim₁.η) + ρ). With restart at upper block starts, compatible epochs, a monotone modulus bounding the upper projection, and lower boundary absorption at Δ₁, compTransport proves that the transport inequality suffices. CL5 argues by hand that its doubling example admits a composite although the additive transport inequality fails for every fixed ρ.

## Evaluated instance

Use the Boolean discrete distance at both levels. The fine state is (phase, x), with projection x. From phase 0 the step flips x and enters phase 1. From phase 1 it holds x and returns to phase 0. Its epoch at t requires phase = t mod 2, which each fine step preserves. All middle and upper epochs are True. The lower stride is 2k. Its macro step is Boolean complement F. Its path sends q to q at offset zero and F q at offset one. Two fine steps flip the start reading. One fine step from phase zero flips it. Complement is an isometry, so both fields hold at every initial radius with identity gains and zero slacks.

The upper projection is identity, the upper stride is 3k, its macro step is F³ = F and its path is F iterated j times. The same isometry supplies its two fields. Take μ₂ = id, Δ₁ = ρ = 0. At j ∈ {0,1,2}, i′ ∈ {0,1}, set mid(q,2j+i′) = F^(j+i′)(q), and extend arbitrarily at other offsets. The two arguments in the old distance both undergo F^i′, so transport is an equality for either independent choice of q₁ and q. All starts satisfy start₁ and epoch_compat; zero absorbs. At matched starts the composite boundary and every excursion have error zero.

Finite evaluation before implementation (both fine starts, all 24 transport cases, all four unary Boolean maps):

| Start x | Fine readings at offsets 0 through 6 |
| --- | --- |
| 0 | 0, 1, 1, 0, 0, 1, 1 |
| 1 | 1, 0, 0, 1, 1, 0, 0 |

The maximum of left minus right in transport is 0. In the order constant 0, identity, complement, constant 1, the pairs (g⁶ 0, g⁶ 1) evaluate to (0,0), (0,1), (0,1), (1,1). Coarsening a unit composite to this same stride and two-state macro via LaxSim.coarsen requires the final transition g⁶. No such g yields (1,0). The identical obstruction at power two excludes a coarsening for the lower level. This distinction uses the held macro process and alphabets.

Also, for *any* block-start lower simulation with the specified projection, distance, lower stride and fine epoch, its excursion from phase zero with matched reading at radius zero forces 1 ≤ β₁ 0 + η₁. By monotonicity this persists for every Δ₁. Any Lipschitz modulus for the identity projection in this distance satisfies 1 ≤ μ₂ 1. Thus every choice of the remaining compPath parameters has composite excursion slack at least one at those held data. The witness and finite evaluation are recorded here as a mathematical instance, outside the Lean API.

## Exact Lean interfaces

These statements are in namespace Becoming, open Generative. The direct bound in compBound is the pivot-free form from the CL5 attack. compOf and compTransport choose their respective pivots locally.

```lean
def PathLaxSim.compTransport {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : PathLaxSim P R₁ π₁ σ₁ M₁) (sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂)
    (start₁ : ∀ k s, sim₁.Epoch (σ₁ (σ₂ k)) s → sim₁.EpochQ (σ₂ k) (π₁ s))
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (transport : ∀ k j i' q₁ q, j < σ₂ (k + 1) - σ₂ k →
      i' < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k + j) →
      M₂.d (π₂ (sim₁.mid q₁ i')) (mid q (i' + (σ₁ (σ₂ k + j) - σ₁ (σ₂ k)))) ≤
        M₂.d (π₂ q₁) (sim₂.mid q j) + ρ) :
    PathLaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂
```

```lean
def PathLaxSim.compBound {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₂ : Nat → Nat} {M₂ : SlackDist Q₂}
    (sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂)
    (σ : Nat → Nat) (strict : Strict σ) (Epoch : Nat → S → Prop)
    (epoch_step : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s')
    (start : ∀ k s, Epoch (σ k) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (mid : Q₂ → Nat → Q₂) (Bl X : Nat)
    (bound_block : ∀ k s s' w, Epoch (σ k) s → w.length = σ (k + 1) - σ k → Trace P s w s' →
      ∃ w₁ q₁', w₁.length = σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧
        M₂.d (π₂ (π₁ s')) (π₂ q₁') ≤ Bl)
    (bound_ex : ∀ k s u w, Epoch (σ k) s → w.length < σ (k + 1) - σ k → Trace P s w u →
      ∃ w₁ q₁', w₁.length < σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧
        ∀ q, sim₂.EpochQ k q → M₂.d (π₂ (π₁ u)) (mid q w.length) ≤
          M₂.d (π₂ q₁') (sim₂.mid q w₁.length) + X) :
    PathLaxSim P R₂ (fun s => π₂ (π₁ s)) σ M₂
```

```lean
theorem PathLaxSim.advance_blocks {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : PathLaxSim P R π σ M) :
    ∀ (m j₀ : Nat) {s : S} {q : Q} {r : Nat} {w : List A} {t : S},
      sim.Epoch (σ j₀) s → sim.EpochQ j₀ q → M.d (π s) q ≤ r →
      σ (j₀ + m) - σ j₀ ≤ w.length → Trace P s w t →
      ∃ u w_rem wR q_m,
        w_rem.length + (σ (j₀ + m) - σ j₀) = w.length ∧
        wR.length = m ∧
        Trace R q wR q_m ∧
        Trace P u w_rem t ∧
        sim.Epoch (σ (j₀ + m)) u ∧
        sim.EpochQ (j₀ + m) q_m ∧
        M.d (π u) q_m ≤ LaxSim.slack sim.α sim.ε m r
```

```lean
private theorem PathLaxSim.macro_excursion_split {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {P : Process S A} {R₁ : Process Q₁ B₁}
    {π₁ : S → Q₁} {σ₁ σ₂ : Nat → Nat} {M₁ : SlackDist Q₁}
    (sim₁ : PathLaxSim P R₁ π₁ σ₁ M₁) (strict₂ : Strict σ₂)
    {k : Nat} {s u : S} {w₁ : List A}
    (epS : sim₁.Epoch (σ₁ (σ₂ k)) s)
    (epStart : sim₁.EpochQ (σ₂ k) (π₁ s))
    (w₁_lt : w₁.length < σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k))
    (tr : Trace P s w₁ u) :
    ∃ (i : Nat) (s_i : S) (w_rem : List A) (w₁' : List B₁) (q₁' : Q₁),
      i < σ₂ (k + 1) - σ₂ k ∧
      w₁'.length = i ∧
      Trace R₁ (π₁ s) w₁' q₁' ∧
      w_rem.length + (σ₁ (σ₂ k + i) - σ₁ (σ₂ k)) = w₁.length ∧
      w_rem.length < σ₁ (σ₂ k + i + 1) - σ₁ (σ₂ k + i) ∧
      Trace P s_i w_rem u ∧
      sim₁.Epoch (σ₁ (σ₂ k + i)) s_i ∧
      sim₁.EpochQ (σ₂ k + i) q₁' ∧
      M₁.d (π₁ s_i) q₁' ≤ LaxSim.slack sim₁.α sim₁.ε i 0
```

```lean
private theorem PathLaxSim.macro_block_bound {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {P : Process S A} {R₁ : Process Q₁ B₁}
    {π₁ : S → Q₁} {σ₁ σ₂ : Nat → Nat} {M₁ : SlackDist Q₁}
    (sim₁ : PathLaxSim P R₁ π₁ σ₁ M₁) (strict₂ : Strict σ₂) :
    ∀ k s s' w,
      sim₁.Epoch (σ₁ (σ₂ k)) s → sim₁.EpochQ (σ₂ k) (π₁ s) →
      w.length = σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k) → Trace P s w s' →
      ∃ w₁ q₁', w₁.length = σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧ M₁.d (π₁ s') q₁' ≤
        LaxSim.slack sim₁.α sim₁.ε (σ₂ (k + 1) - σ₂ k) 0
```

```lean
private theorem path_comp_distance {Q : Type u} (M : SlackDist Q) {x p y : Q} {b e ρ : Nat}
    (first : M.d x p ≤ e) (second : M.d p y ≤ b + ρ) :
    M.d x y ≤ b + (e + ρ)
```

```lean
private def PathLaxSim.toLax {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : PathLaxSim P R π σ M)
    (proj : ∀ k s, sim.Epoch (σ k) s → sim.EpochQ k (π s))
    (ge : ∀ r, r ≤ sim.β r) (constant : ∀ q i, sim.mid q i = q) :
    LaxSim P R π σ M
```

## Existing declarations and rebuild

All retained public signatures stay byte-identical. Move the existing LaxSim.advance_blocks below toPath so its proof calls PathLaxSim.advance_blocks. PathLaxSim.compOf calls compBound, paying for its grid-point pivot by the triangle inequality. LaxSim.compPath calls compTransport at sim₁.toPath using lower epoch projection and upper placement. LaxSim.comp calls compPath at sim₂.toPath and constant mid, then supplies the block-start fields. LaxSim.comp_toPath must retain its original rfl body.

Private replacements, with their exact new signatures above:

- path_comp_excursion_sum → path_comp_distance, the triangle and its slack rearrangement used by both callers.
- LaxSim.macro_excursion_place and its projection LaxSim.macro_excursion_split → PathLaxSim.macro_excursion_split. One decomposition accepts the lower macro epoch at the current start and retains the remainder equation. The old projection would discard the transport offset.
- LaxSim.macro_block_bound → PathLaxSim.macro_block_bound. It returns the iterated boundary slack from a given start epoch. Absorbing and bounded-stride additive callers discharge their own bounds.
- LaxSim.compOfPath folds into private LaxSim.compOf (same signature). That additive constructor calls PathLaxSim.compOf and uses the same private PathLaxSim.toLax adapter as LaxSim.comp. LaxSim.compAdditive keeps its signature and its original boundary and excursion bounds, and calls both generalized decomposition lemmas. No downstream source edits.

Rebuild the edited Becoming.MultiScaleViability with the five requested consumers Becoming.LaxChain, Becoming.CausalAbstraction, Becoming.MultiScaleTowerBridge, Becoming.LaxCoarsening and Becoming.StrideTube in one scratch invocation. CL5 priced the prior landing cone at 62 modules. The full current reverse import closure is listed below for costing; the focused build only verifies its specified targets and their dependencies.

## Falsifiers

Reject a radius increase, a reversed distance, a start epoch assumed at every fine state without evidence, or a decomposition that loses the local-to-global offset. Reject the witness if a Boolean sixth power equals complement, either path incurs a positive error from a matched start, or transport fails for independent middle and upper states. Reject a changed existing public signature, loss of comp_toPath by rfl, any changed importer, warning, missing axiom report, nonempty authored axiom report or environment entry outside the allowed generated injEq cases.

## Package reverse import closure

66 modules including the edited module and package root (source import scan).

Becoming, Becoming.ActiveInquiryLoop, Becoming.AdaptiveLoops, Becoming.AffectedPartyVerification, Becoming.AlignmentSpine, Becoming.BlanketCouplings, Becoming.CausalAbstraction, Becoming.CausalConeDownstream, Becoming.CausalConeScopeBridge, Becoming.DescriptionComplexity, Becoming.DescriptionPairing, Becoming.DownstreamConcernAndMediatedReturn, Becoming.DynamicSiteCapDiscovery, Becoming.EndogenousDetectionRace, Becoming.EndogenousEmergence, Becoming.EndogenousHeadroomDP, Becoming.EndogenousOrder, Becoming.EndogenousTurning, Becoming.Equilibria, Becoming.EvolutionaryDrawdown, Becoming.ExtensionOverExchange, Becoming.FamilyLaxViability, Becoming.HaltingGap, Becoming.HandoffOptionEntry, Becoming.InternalModel, Becoming.InternalModelSufficiency, Becoming.LaxChain, Becoming.LaxChainWitness, Becoming.LaxCoarsening, Becoming.LockedReserve, Becoming.LockedReserveCases, Becoming.MasterSpine, Becoming.MultiScaleTowerBridge, Becoming.MultiScaleViability, Becoming.OpenComposition, Becoming.OpenEndedComposition, Becoming.OpenGamesOneShot, Becoming.OpenLaxComposition, Becoming.OplaxHistoryBridges, Becoming.PacedStock, Becoming.PerformativeRecognition, Becoming.PolyComposition, Becoming.PolyCompositionCore, Becoming.PooledEnvelopes, Becoming.PremiseRecognition, Becoming.PremisesTogether, Becoming.PulseSiteCapDiscovery, Becoming.RecognitionRaceBridges, Becoming.Reconfiguration, Becoming.SchemeFamily, Becoming.SchemeUniversal, Becoming.ScopeDynamics, Becoming.SealedLaxComposition, Becoming.SeamLoop, Becoming.SeamLoopSwitchoverBridge, Becoming.SelectionHorizon, Becoming.ShortDescriptions, Becoming.SpineLockedReserve, Becoming.StrainWorldConeBridge, Becoming.StrideTube, Becoming.StridedLaxComposition, Becoming.UnifiedDrawdown, Becoming.UnifiedDrawdownBridges, Becoming.WhatLasts, Becoming.WitnessRefinement, Becoming.WitnessRefinementRuns
