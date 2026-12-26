import Dao.Core.ScaleUnit

/-!
Scratch check (round 1, pillars):
(1) the repaired sufficiency statement as a pipeline of three premises, each used once;
(2) the P2 countermodel of `ScaleUnit` has a state in `ViableBasin` that stops after one step
    (machine check of the hand computation in the dossier §3.2).
Tactics used in (2): `decide`, `rw`, `cases`, `rcases`, `subst` (truth check, not Core style).
-/

namespace PillarsScratch

open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.ScaleUnit

universe u v w

section Pipeline

variable {S : Type u} {A : Type v} {Q : Type w}

/-- Three premises, three jobs.
`hInv` (P2): the readable floor is kept by every step (what a pooled budget gives).
`hLive` (P3): at every floor state some joint step exists (what gluing gives).
`hExact` (P1): the window is an exact projection.
Conclusion: continued operation inside the floor, both below and above the window. -/
theorem persistencePipeline {P : Process S A} {Qp : Process Q A} {q : S → Q}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r)
    (floor : Q → Prop)
    (hInv : ∀ s a t, P.step s a t → floor (q s) → floor (q t))
    (hLive : ∀ s, floor (q s) → ∃ a t, P.step s a t)
    (s : S) (h0 : floor (q s)) :
    ViabilityKernel P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) s ∧
    ViabilityKernel Qp (fun z => floor z ∧ ∃ a r, Qp.step z a r) (q s) :=
  have hMicro : ViabilityKernel P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) s :=
    ViabilityCert.kernel (K := fun x => floor (q x))
      ⟨fun x hx => ⟨hx, hLive x hx⟩, fun x a y hStep hx => hInv x a y hStep hx⟩ h0
  have hTr := (localExactIffTraceExact (P := P) (Q := Qp) (q := q)).mp hExact
  ⟨hMicro,
   fun r ⟨w, tr⟩ =>
     match (hTr s w r).mp tr with
     | ⟨t, trP, hq⟩ =>
       match hMicro t ⟨w, trP⟩ with
       | ⟨hFloor, a, t', hStep⟩ =>
         Eq.subst (motive := fun z => floor z ∧ ∃ a r, Qp.step z a r) hq
           ⟨hFloor, a, q t', (hExact t a (q t')).mpr ⟨t', hStep, rfl⟩⟩⟩

end Pipeline

/-- In the P2 countermodel of `ScaleUnit`, the state `(1, 3)` is in `ViableBasin`, the pooled
net-supply premise fails there, and the only successor `(0, 2)` has no step. -/
theorem brokenPillarTwoSafeDeadlock :
    brokenPillarTwoWeb.toMacroZi.ViableBasin (1, 3) ∧
    ¬ (brokenPillarTwoWeb.pooledDraw (1, 3) () ≤ brokenPillarTwoWeb.pooledSupply (1, 3) ()) ∧
    brokenPillarTwoWeb.toMacroZi.step (1, 3) () (0, 2) ∧
    (∀ a t, ¬ brokenPillarTwoWeb.toMacroZi.step (0, 2) a t) := by
  have hGlue : GlobalSection brokenPillarTwoWeb.atlas := pillarTwoDrainDefeatsMacroZi.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (gfpStepViabilityIffCert brokenPillarTwoWeb.toMacroZi.toProcess
      brokenPillarTwoWeb.toMacroZi.guard (1, 3)).mpr
      ⟨fun x => x = (1, 3) ∨ x = (0, 2), Or.inl rfl, ?_, ?_⟩
    · intro x hx
      rcases hx with hx | hx
      · subst hx
        exact ⟨(by decide : (2 : Nat) ≤ 4), hGlue⟩
      · subst hx
        exact ⟨(by decide : (2 : Nat) ≤ 2), hGlue⟩
    · intro x a y hStep hx
      rcases hx with hx | hx
      · subst hx
        exact Or.inr hStep.2.2
      · subst hx
        exact absurd hStep.1.1 (by decide)
  · exact (by decide : ¬ ((2 : Nat) ≤ 0))
  · exact ⟨⟨Nat.le_refl 1, (by decide : (1 : Nat) ≤ 3)⟩, hGlue, rfl⟩
  · intro a t hStep
    exact absurd hStep.1.1 (by decide)

end PillarsScratch

#print axioms PillarsScratch.persistencePipeline
#print axioms PillarsScratch.brokenPillarTwoSafeDeadlock
