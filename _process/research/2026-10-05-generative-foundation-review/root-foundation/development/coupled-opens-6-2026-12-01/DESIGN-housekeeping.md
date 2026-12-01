# CL6 housekeeping design

The coarsening of a unit-stride simulation uses agreement of every macro transition with the chosen step, time independence of the macro epoch and preservation of that epoch by the step. Given held-step witnesses for both factors, `HeldStep.compose` constructs one for their product. Given witnesses for the cluster and hidden substrate and the hypotheses of `hideEnv`, `HeldStep.hideEnv` constructs one for the sealed part. The four new methods let callers use these witnesses directly for the existing paths and comparisons. For an open component, the enclosing substrate supplies time independence of its fine and macro epochs. The clock is `fun k => (n + 1) * k`, including the unit case.

## Retirement and protected names

The all-files search `rg --hidden --no-ignore --follow -n -g '*.lean' laxSim_trace_epoch experiments` found one definition in 11,970 Lean files and no callers. The result records have no occurrence. Delete this exact forwarding theorem in `Becoming.PolyComposition`. Its body already calls the more general, universe-polymorphic `LaxSim.epoch_trace`.

```lean
theorem laxSim_trace_epoch {S A Q B : Type}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) :
    ∀ {t : Nat} {s u : S} {w : List A},
      sim.Epoch t s → Trace P s w u → sim.Epoch (t + w.length) u :=
  sim.epoch_trace
```

Keep both identity helpers in ThreePartWitness. The record polynomial-dynamic-interfaces-and-coupled-laxity.json, lines 762–763, anchors both qualified names. The conclusion of close_coarsen_absorb_iff also spells out both qualified names. Either finding stops the move. Aliases would perpetuate both names.

## New declarations

All four live in Becoming.StridedLaxComposition in the namespace Becoming.PolyComposition. Move the two existing HeldStep structures, verbatim, to precede their first constructor. Their composition and sealing laws stay in place. The following are the complete new signatures.

```lean
def SubstrateLaxSim.HeldStep.coarsenPath {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat}
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX}
    {stepQ : QX → (Ext → Nat) → QX}
    (held : simX.HeldStep stepQ)
    (n : Nat) :
    SubstratePathSim G envDraw jointAdm (heldMacro stepQ (n + 1)) πX (fun k => (n + 1) * k) MX
```

```lean
def OpenSubLaxSim.HeldStep.coarsenPath {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX}
    {stepA : QA → QX → QA}
    (held : simA.HeldStep stepA)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (n : Nat) :
    OpenSubPathSim C tol obs (heldMacroOpen stepA (n + 1)) πA drawQA (fun k => (n + 1) * k) MA MX
      πX EpochX EpochQX
```

```lean
theorem OpenSubLaxSim.HeldStep.coarseGe {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX}
    {stepA : QA → QX → QA}
    (held : simA.HeldStep stepA)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (n : Nat) :
    OpenSubPathSim.CoarseGe (held.coarsenPath epochX_free epochQX_free n) simA n
```

```lean
theorem OpenSubLaxSim.HeldStep.coarseLe {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX}
    {stepA : QA → QX → QA}
    (held : simA.HeldStep stepA)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (n : Nat) :
    OpenSubPathSim.CoarseLe (held.coarsenPath epochX_free epochQX_free n) simA n
```

| Existing input | Substrate constructor | Open constructor |
|---|---|---|
| Determinacy | held.det | held.det |
| Own macro epoch at a different time | held.epochQX_free | held.epochQ_free |
| Own step preserves the macro epoch | held.epochQ_step | held.epochQ_step |
| Outer fine epoch at a different time | — | epochX_free |
| Outer macro epoch at a different time | — | epochQX_free |

## Calls and compatibility

* Both old coarsenPath definitions keep their explicit arguments, names and result types. Each builds the three-field proof and calls HeldStep.coarsenPath. Move the existing construction to that method, substituting the three projections. Preserve every computational field and both held_chain calls.
* Move the reflexivity proofs from OpenSubLaxSim.coarsenPath_coarseGe and coarsenPath_coarseLe to HeldStep.coarseGe and HeldStep.coarseLe. Each old theorem calls its corresponding method. In coarsened_closed_absorb_unit_drift and coarsened_closing_of_unit, assemble the component witness once and use it for both its path and its comparison.
* In coarsened_closed_absorb_unit_of_reflect and coarsened_closing_of_coarseLe, construct the proof-local substrate path through HeldStep. In close_coarsen_absorb_iff, name the two bundled paths once in the proof of the left equivalence and take the full forward closing from coarsened_closing_of_unit.
* SealedStrideWitness.simX240Path, SealedStrideWitness.sealedRootPath, NestedStrideWitness.nestTopPath and SealedStrideWitness.envRootPath call the new methods with the existing witnesses. Their inferred types must match the old types. The sealed, nested and environment examples exercise laws through product and hiding.
* No other public signature or proof needs an edit. The remaining arithmetic, drift, list and tree statements that mention the old constructors reduce to the same bundled paths through the old names. Their loose argument lists are part of the protected signatures. Duplicating each theorem merely to change its spelling would add a second interface without eliminating another proof.
* The sole deletion is listed above. There are no old-to-new renames or surviving statement changes. Compare source signatures byte for byte, including relocated structures and the names/types of their fields. Compare the four inferred path result types by the old result type of coarsenPath instantiated at the same simulation, step, outer epochs and n.

## Rebuild cost and falsifiers

The requested focused build targets are Becoming.PolyComposition, Becoming.OpenLaxComposition, Becoming.SealedLaxComposition and Becoming.StridedLaxComposition, together in one queued call. In the current package the other transitive importers of PolyComposition are Becoming.ActiveInquiryLoop, Becoming.DownstreamConcernAndMediatedReturn, Becoming.EndogenousEmergence, Becoming.EndogenousOrder, Becoming.Equilibria, Becoming.ExtensionOverExchange, Becoming.MasterSpine, Becoming.OpenGamesOneShot, Becoming.OplaxHistoryBridges and the Becoming root. Those belong to the integration rebuild. This is 13 package modules including PolyComposition, plus the root.

Retain the trace theorem if a Lean caller exists. Retain either identity helper at its old name if a record or surviving statement needs it (both did). Reject any rewire that changes a surviving signature, adds a premise, loses an outer epoch hypothesis or breaks the existing definitional reductions, including gain at n = 0. Reject warnings, failed builds, nonempty source axiom reports, missing audited modules or environment axiom lines other than generated .injEq [propext]. Only the housekeeping overlay is in scope.
