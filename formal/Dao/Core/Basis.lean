import Dao.Core.Unfolding
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Boundaries
import Dao.Core.FiniteLog
import Dao.Core.JointKernel
import Dao.Core.Unit
import Dao.Core.ScaleUnit
import Dao.Core.MacroUnit

/-!
# Zero-Copy Minimal Generating Basis (`Dao.Core.Basis`)

Re-exports the six existing Rank-0 primitives with zero duplicate `structure`/`inductive`
declarations, zero `@[pillar]`/`@[refines]` tags, and strictly `#[]` axioms (`Init`-only):
`Process`, `Closed`, `Gfp`, `Lfp`, `OrderedScale`, and `HorizonAtlas`.
Provides one-line `abbrev` adapters and direct master delegators for Rank-3 pullbacks.
-/

namespace Dao.Core.Basis

-- 1. Re-exports of the 6 generating primitives and core laws (zero new structs).
export Dao.Core.Unfolding (Process detProcess stepRel Enabled Trace Run Reach Invariant)
export Dao.Core.Observation (Box Closed FiberSplit ExactSummary agreeRefutesClosedCert
  closedIffProcessInvariant readsOffIffFibers)
export Dao.Core.Persistence (Gfp Lfp Diamond guardBoxOp BestSound ViabilityKernel OrderedScale
  natOrderedScale RightCancellative Interchange natOrderedScaleRightCancellative
  natOrderedScaleInterchange lfpBoxNonrecurrent lfpBoxNotGfpDiamond OpenFuture)
export Dao.Core.Boundaries (ParamIndep)
export Dao.Core.ScaleUnit (HorizonAtlas AtlasLocal LocalSection GlobalSection
  PairwiseOverlapAgree twistHolonomyRefutesGlobalSection)

universe u v w x y z q

-- 2. One-line `abbrev` adapters.
abbrev fiberRel {S : Type u} {O : Type v} (q : S → O) : S → S → Prop := fun x y => q x = q y
abbrev kernelOf {S : Type u} (R : S → S → Prop) (G : S → Prop) : S → Prop := BestSound R G
abbrev restrictedSplit {Tr : Type u} {Q : Type v} (p : Tr → Q) (D Safe : Tr → Prop) : Prop :=
  FiberSplit (fun x : {t // D t} => p x.1) (fun x => Safe x.1)
abbrev splitAt {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (q : S → O) (G : S → Prop) : S → Prop :=
  kernelOf (fun a b => stepRel P a b ∨ fiberRel q a b) G
abbrev detOf {S : Type u} {A : Type v} (f : S → A → S) : Process S A := ⟨fun s a t => t = f s a⟩
abbrev atlasStep := Dao.Core.MacroUnit.FramedWeb

-- 3. Direct master delegators (`#[]` zero axioms).

/-- Lift a `FiniteLog.PrefixSplit` at horizon `T` into `restrictedSplit`. -/
theorem restrictedSplitOfPrefixSplit {Tr : Type u} {Q : Type v}
    {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    (hSplit : Dao.Core.FiniteLog.PrefixSplit prefixOf D Safe T) :
    restrictedSplit (prefixOf T) D Safe :=
  match hSplit with
  | ⟨g, b, hg, hb, hEq, hSafe, hBad⟩ => ⟨⟨g, hg⟩, ⟨b, hb⟩, hEq, hSafe, hBad⟩

/-- A `restrictedSplit` refutes every `fiberRel p`-closed certificate on `D`. -/
theorem restrictedSplitRefutesClosedCert {Tr : Type u} {Q : Type v}
    {p : Tr → Q} {D Safe : Tr → Prop} (hSplit : restrictedSplit p D Safe)
    (cert : Tr → Prop) (hClosed : Closed (fiberRel p) cert) :
    ¬ ((∀ x, D x → Safe x → cert x) ∧ (∀ x, D x → cert x → Safe x)) :=
  fun ⟨hComp, hSound⟩ =>
    match hSplit with
    | ⟨_, _, hEq, hYes, hNo⟩ =>
      (agreeRefutesClosedCert (Agree := fiberRel (fun x : {t // D t} => p x.1))
        (PropU := fun x => Safe x.1) hEq hYes hNo (fun x => cert x.1)
        (fun x hx y hxy => hClosed x.1 hx y.1 hxy)).2.2
        ⟨fun x hx => hComp x.1 x.2 hx, fun x hx => hSound x.1 x.2 hx⟩

/-- Every sound Boolean alarm on `p` stays silent on some unsafe admitted element. -/
theorem restrictedSplitPassesBad {Tr : Type u} {Q : Type v}
    {p : Tr → Q} {D Safe : Tr → Prop} (hSplit : restrictedSplit p D Safe)
    (alarm : Q → Bool) (hSound : ∀ x, D x → Safe x → alarm (p x) = false) :
    ∃ b, D b ∧ ¬ Safe b ∧ alarm (p b) = false :=
  match hSplit with
  | ⟨g, b, hEq, hYes, hNo⟩ =>
    ⟨b.1, b.2, hNo, (congrArg alarm hEq).symm.trans (hSound g.1 g.2 hYes)⟩

/-- `splitAt` equals `JointKernel` via `BestSound` at step-or-fiber. -/
theorem splitAtIffJointKernel {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    splitAt P q G s ↔ Dao.Core.JointKernel.JointKernel P q G s :=
  (Dao.Core.JointKernel.jointKernelIffBestSound P q G s).symm

/-- `splitAt P q G` lies inside `G` and is closed under steps and fibers. -/
theorem splitAtSound {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (q : S → O) (G : S → Prop) :
    Closed (stepRel P) (splitAt P q G) ∧
      Closed (fiberRel q) (splitAt P q G) ∧ (∀ s, splitAt P q G s → G s) :=
  let hBest := Dao.Core.Persistence.bestSoundFor (fun a b => stepRel P a b ∨ fiberRel q a b) G
  ⟨fun s hs t hSt => hBest.1 s hs t (Or.inl hSt),
   fun s hs t hEq => hBest.1 s hs t (Or.inr hEq), hBest.2⟩

/-- `ViabilityKernel P G` collapses onto `splitAt P q G` iff it is `fiberRel q`-closed. -/
theorem splitAtExactIffClosed {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (q : S → O) (G : S → Prop) :
    (∀ s, ViabilityKernel P G s → splitAt P q G s) ↔
      Closed (fiberRel q) (ViabilityKernel P G) :=
  ⟨fun h => (Dao.Core.JointKernel.jointKernelExactIff P q G).mp
      fun s hs => (splitAtIffJointKernel P q G s).mp (h s hs),
   fun hCl s hs => (splitAtIffJointKernel P q G s).mpr
      ((Dao.Core.JointKernel.jointKernelExactIff P q G).mpr hCl s hs)⟩

/-- Modal step closure gives `Invariant` and reachability preservation. -/
theorem closedStepReaches {S : Type u} {A : Type v} {P : Process S A} {I : S → Prop}
    (hCl : Closed (stepRel P) I) {s t : S} (hPath : Reach P s t) (hs : I s) : I t :=
  (closedIffProcessInvariant.mp hCl).reach hPath hs

/-- Right-cancellation on any `OrderedScale` carrying `RightCancellative`. -/
theorem orderedScaleCancel {V : Type u} {M : OrderedScale V} (hC : RightCancellative M)
    {a b c : V} (h : M.le (M.add a c) (M.add b c)) : M.le a b :=
  hC h

/-- Evaluative parameter independence firewall delegated to `Boundaries.ParamIndep.notEntails`. -/
theorem paramIndepWall {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop}
    (entails : ∀ d v, law d v → Target v) {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V} :
    ¬ law d v :=
  Dao.Core.Boundaries.ParamIndep.notEntails ind entails fails

/-- Glued macro-unit theorem expressed over `atlasStep` (`MacroUnit.FramedWeb`) and `splitAt`. -/
theorem macroAtlasGlue {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v}
    {MacroOut : Type y} {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u}
    {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : atlasStep Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hP1 : Dao.Core.MacroUnit.ExactHorizon W)
    (hP2 : Dao.Core.MacroUnit.PooledBudget W)
    (hP3 : Dao.Core.MacroUnit.LocalStepsGlue W)
    (g : MacroOut → Prop) (s : JointS) :
    (ViabilityKernel (Dao.Core.MacroUnit.macroProcess W)
        (fun z => (Dao.Core.MacroUnit.macroFloor W z ∧ g z) ∧
          Dao.Core.JointKernel.CanStep (Dao.Core.MacroUnit.macroProcess W) z)
        (W.macroHorizon s) ↔
      Dao.Core.MacroUnit.AboveFloor W s ∧
        ViabilityKernel (Dao.Core.MacroUnit.gluedProcess W)
          (fun x => g (W.macroHorizon x)) s) ∧
    (splitAt (Dao.Core.MacroUnit.gluedProcess W) W.macroHorizon
        (fun x => (Dao.Core.MacroUnit.AboveFloor W x ∧ g (W.macroHorizon x)) ∧
          Dao.Core.JointKernel.CanStep (Dao.Core.MacroUnit.gluedProcess W) x) s ↔
      Dao.Core.MacroUnit.AboveFloor W s ∧
        ViabilityKernel (Dao.Core.MacroUnit.gluedProcess W)
          (fun x => g (W.macroHorizon x)) s) :=
  ⟨Dao.Core.MacroUnit.webMacroKernelExact W hP1 hP2 hP3 g s,
   (splitAtIffJointKernel (Dao.Core.MacroUnit.gluedProcess W) W.macroHorizon _ s).trans
     (Dao.Core.MacroUnit.webMacroBody W hP1 hP2 hP3 g s).2⟩

end Dao.Core.Basis
