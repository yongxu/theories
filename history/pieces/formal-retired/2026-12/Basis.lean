/-!
RETIREMENT-RECORD
id: RET-01
retired_date: 2026-12-20
former_path: formal/Dao/Core/Basis.lean
source_ref: refs/salvage/formal-retired/20261220-lean-spine-refactor
source_commit: 4f3fbe59a149a9286cca49e6e536cf504827ac50
retired_reason: Overclaiming umbrella barrel pulling 13 Core modules (0 active Core consumers); split/kernel modules imported directly.
superseded_by: formal/Dao/Core/Kernel/*
extracted_witnesses:
  - Dao.Core.Kernel.Unfolding.enabledNotDeterminedByStepRel
  - Dao.Core.Kernel.Fixpoint.gfpRejectsStepOutState
  - Dao.Core.Kernel.Fixpoint.natLtLfpNonrecurrentWitness
  - Dao.Core.Dissipation.OrderedScale.boolOrScaleNotRightCancellative
reactivation: see history/pieces/formal-retired/REACTIVATION.md
-/

import Dao.Core.Unfolding
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Boundaries
import Dao.Core.FiniteLog
import Dao.Core.JointKernel
import Dao.Core.ScaleUnit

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

universe u v w

-- 2. One-line `abbrev` adapters.
abbrev fiberRel {S : Type u} {O : Type v} (q : S → O) : S → S → Prop := fun x y => q x = q y
abbrev kernelOf {S : Type u} (R : S → S → Prop) (G : S → Prop) : S → Prop := BestSound R G
abbrev restrictedSplit {Tr : Type u} {Q : Type v} (p : Tr → Q) (D Safe : Tr → Prop) : Prop :=
  FiberSplit (fun x : {t // D t} => p x.1) (fun x => Safe x.1)
abbrev splitAt {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (q : S → O) (G : S → Prop) : S → Prop :=
  kernelOf (fun a b => stepRel P a b ∨ fiberRel q a b) G
abbrev detOf {S : Type u} {A : Type v} (f : S → A → S) : Process S A := ⟨fun s a t => t = f s a⟩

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

end Dao.Core.Basis
