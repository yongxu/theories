import Dao.Core.ScaleUnit

/-!
Scratch check (round 1, pillars): P1 × P3 and P3 × P4, and gluing as dynamics.
Term-mode; `cases` used once.
-/

namespace PillarsScratch

open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Openness
open Dao.Core.ScaleUnit

universe u v w

section GlueIsClosed

variable {Patch : Type u} {Claim : Type v} {Val : Type w}

/-- P1 × P3. A global section exists iff some family of local sections is flat, that is,
closed on the fibres of the window that forgets the patch. -/
theorem globalSectionIffFlatStaticXiang {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c) :
    GlobalSection A ↔
      ∃ σ : (k : Patch) → LocalSection A k,
        StaticXiang (patchForgetHorizon A) (FlatSectionPred σ) :=
  ⟨fun ⟨g, hg⟩ =>
     ⟨fun k => ⟨g, hg k⟩,
      fun p (hp : g p.claim = p.val) p' (hEq : (p.claim, p.val) = (p'.claim, p'.val)) =>
        show g p'.claim = p'.val from
          (congrArg (fun z => g z.1) hEq).symm.trans (hp.trans (congrArg Prod.snd hEq))⟩,
   fun ⟨σ, hClosed⟩ =>
     HorizonAtlas.pairwiseAgreeImpliesGlobal hLoc home hCov σ
       (fun k₁ k₂ c h1 h2 =>
         (hClosed ⟨k₁, c, (σ k₁).sec c, h1⟩ rfl ⟨k₂, c, (σ k₁).sec c, h2⟩ rfl).symm)⟩

end GlueIsClosed

section DiagonalIsALoop

variable {A : Type u} {B : Type v}

/-- One patch, one claim, one constraint: the value equals its own image under `f`. -/
def diagAtlas (f : B → B) : HorizonAtlas Unit Unit B where
  covers _ _ := True
  admissible _ g := g () = f (g ())

def diagTwist (f : B → B) (moves : Moves Eq f) : TwistHolonomy (diagAtlas f) where
  base := ()
  loop := .cons ⟨(), trivial, trivial, f, fun _ hg => hg⟩ (.nil ())
  noFixpoint := fun b h => moves b h

/-- P3 × P4. With `same := Eq`, the Lawvere gap is the one-patch case of the holonomy theorem. -/
theorem gapUnsaidViaHolonomy {f : B → B} (moves : Moves Eq f) (ψ : A → A → B) :
    ¬ Says Eq ψ (gap f ψ) :=
  fun ⟨a, h⟩ =>
    twistHolonomyRefutesGlobalSection (diagTwist f moves) ⟨fun _ => ψ a a, fun _ => h a⟩

end DiagonalIsALoop

section GluingAsDynamics

variable {Patch : Type u} {Claim : Type v} {Val : Type w}

/-- The joint step is a global section of the atlas of local constraints at the current state. -/
def gluedProcess (At : (Claim → Val) → HorizonAtlas Patch Claim Val) :
    Process (Claim → Val) Unit where
  step g _ g' := ∀ k, (At g).admissible k g'

theorem gluedLiveIff (At : (Claim → Val) → HorizonAtlas Patch Claim Val) (g : Claim → Val) :
    (∃ a t, (gluedProcess At).step g a t) ↔ GlobalSection (At g) :=
  ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨(), t, h⟩⟩

/-- Under continued operation the gluing condition is in the guard by a theorem. -/
theorem gluedLiveKernelIff (At : (Claim → Val) → HorizonAtlas Patch Claim Val)
    (G : (Claim → Val) → Prop) (g : Claim → Val) :
    ViabilityKernel (gluedProcess At)
        (fun x => G x ∧ ∃ a t, (gluedProcess At).step x a t) g ↔
      ViabilityKernel (gluedProcess At) (fun x => G x ∧ GlobalSection (At x)) g :=
  ⟨ViabilityKernel.mono (fun x hx => ⟨hx.1, (gluedLiveIff At x).mp hx.2⟩),
   ViabilityKernel.mono (fun x hx => ⟨hx.1, (gluedLiveIff At x).mpr hx.2⟩)⟩

end GluingAsDynamics

/-- The Möbius three-unit web: each unit alone can take a step, each pair can, the three cannot.
It is in the invariance kernel of the trivial guard and outside the kernel of continued operation. -/
theorem mobiusWebSafeDeadlock (g : TriClaim → Bool) :
    (∀ k : TriPatch, ∃ g', mobiusAtlas.admissible k g') ∧
    PairwiseOverlapConsistent mobiusAtlas ∧
    ViabilityKernel (gluedProcess (fun _ => mobiusAtlas)) (fun _ => True) g ∧
    ¬ ViabilityKernel (gluedProcess (fun _ => mobiusAtlas))
        (fun x => True ∧ ∃ a t, (gluedProcess (fun _ => mobiusAtlas)).step x a t) g :=
  have hNo : ¬ GlobalSection mobiusAtlas := mobiusTricycleLocallyValidNoGlobal.2.2.1
  ⟨fun k => match mobiusLocalTriviality.1 k with | ⟨⟨sec, hsec⟩⟩ => ⟨sec, hsec⟩,
   mobiusPairwiseOverlapConsistent,
   fun _ _ => trivial,
   fun h => hNo ((gluedLiveIff (fun _ => mobiusAtlas) g).mp
     (h g (Reach.refl (gluedProcess (fun _ => mobiusAtlas)) g)).2)⟩

end PillarsScratch

#print axioms PillarsScratch.globalSectionIffFlatStaticXiang
#print axioms PillarsScratch.gapUnsaidViaHolonomy
#print axioms PillarsScratch.gluedLiveKernelIff
#print axioms PillarsScratch.mobiusWebSafeDeadlock
