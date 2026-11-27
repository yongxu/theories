import Becoming.StrainWorldCore
import Becoming.CausalConeDownstream

/-!
# Strain-World & Unguided-Loop Causal-Cone Bridges (`Becoming.StrainWorldConeBridge`)

AI-written (Explanatory Compression Wave 3 / ECW3, 27 November 2026). Pure `Init` + `Becoming` core
bridge module (`0` axioms, constructive `Init`-only kernel).

Severs `Becoming.CausalConeDownstream -> Becoming.EndogenousEmergence` by hosting the `UnguidedLoop`
and `StrainWorld` causal-cone adapters (`embedUnguided`, `extractUnguided`,
`embedUnguided_roundTrip`, `extractUnguided_roundTrip`, `upstreamOfStrain`,
`strainWorld_upOrbit_eq_closedOrbit`, `strainWorld_coneOrbit_eq_closedOrbit`) together with
`EndogenousDetectionRace.{loopOrbit, loopOrbit_strainWorld}` inside their exact original namespaces.
-/

namespace Becoming

namespace CausalConeDownstream

/-- Lossless embedding of `EndogenousEmergence.UnguidedLoop` at `Dist = Unit`. -/
def embedUnguided {S Obs Act : Type} (L : EndogenousEmergence.UnguidedLoop S Obs Act) :
    AdaptiveMech S Obs Act Unit where
  init := L.init
  act := L.act
  update s y _ := L.update s y

/-- Inverse extraction from `AdaptiveMech S Obs Act Unit` back to `UnguidedLoop`. -/
def extractUnguided {S Obs Act : Type} (M : AdaptiveMech S Obs Act Unit) :
    EndogenousEmergence.UnguidedLoop S Obs Act where
  init := M.init
  act := M.act
  update s y := M.update s y ()

theorem embedUnguided_roundTrip {S Obs Act : Type}
    (L : EndogenousEmergence.UnguidedLoop S Obs Act) :
    (extractUnguided (embedUnguided L)).init = L.init ∧
    (∀ s, (extractUnguided (embedUnguided L)).act s = L.act s) ∧
    (∀ s y, (extractUnguided (embedUnguided L)).update s y = L.update s y) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem extractUnguided_roundTrip {S Obs Act : Type}
    (M : AdaptiveMech S Obs Act Unit) :
    (embedUnguided (extractUnguided M)).init = M.init ∧
    (∀ s, (embedUnguided (extractUnguided M)).act s = M.act s) ∧
    (∀ s y (d : Unit), (embedUnguided (extractUnguided M)).update s y d = M.update s y d) :=
  ⟨rfl, fun _ => rfl, fun _ _ d => by cases d; rfl⟩

/-- Lift an `EndogenousEmergence.StrainWorld` to `UpstreamLaw`, observing NEW stock `u'`. -/
def upstreamOfStrain (W : EndogenousEmergence.StrainWorld) :
    UpstreamLaw Nat Nat EndogenousEmergence.EmergenceAct where
  stepU := W.stepStock
  obs _ a u' := W.sense u' a

theorem strainWorld_upOrbit_eq_closedOrbit {S : Type}
    (W : EndogenousEmergence.StrainWorld)
    (L : EndogenousEmergence.UnguidedLoop S Nat EndogenousEmergence.EmergenceAct)
    (x₀ : Nat) :
    ∀ t : Nat,
      upOrbit (upstreamOfStrain W) (embedUnguided L) (fun _ => ()) x₀ t =
        EndogenousEmergence.closedOrbit W L x₀ t
  | 0 => rfl
  | t + 1 => by
    show upStep (upstreamOfStrain W) (embedUnguided L)
        (upOrbit (upstreamOfStrain W) (embedUnguided L) (fun _ => ()) x₀ t) () =
      EndogenousEmergence.closedLoopStep W L (EndogenousEmergence.closedOrbit W L x₀ t)
    rw [strainWorld_upOrbit_eq_closedOrbit W L x₀ t]
    rfl

theorem strainWorld_coneOrbit_eq_closedOrbit {D S : Type}
    (W : EndogenousEmergence.StrainWorld)
    (E : ConeExtension (upstreamOfStrain W) D)
    (L : EndogenousEmergence.UnguidedLoop S Nat EndogenousEmergence.EmergenceAct)
    (x₀ : Nat) (d₀ : D) (t : Nat) :
    ((coneOrbit E (embedUnguided L) (fun _ => ()) x₀ d₀ t).u,
     (coneOrbit E (embedUnguided L) (fun _ => ()) x₀ d₀ t).s) =
      EndogenousEmergence.closedOrbit W L x₀ t :=
  (coneOrbit_proj_eq_upOrbit E (embedUnguided L) (fun _ => ()) (fun _ => ()) x₀ d₀ t
    (fun _ _ => rfl)).trans (strainWorld_upOrbit_eq_closedOrbit W L x₀ t)

end CausalConeDownstream

namespace EndogenousDetectionRace

open EndogenousEmergence CausalConeDownstream

/-- Closed-loop orbit of an `UnguidedLoop` in any `CausalConeDownstream.UpstreamLaw`. -/
abbrev loopOrbit {U S Obs Act : Type} (Lw : UpstreamLaw U Obs Act) (L : UnguidedLoop S Obs Act)
    (u₀ : U) : Nat → U × S :=
  upOrbit Lw (embedUnguided L) (fun _ => ()) u₀

/-- Exact bridge from `loopOrbit (upstreamOfStrain W)` to `EndogenousEmergence.closedOrbit`. -/
theorem loopOrbit_strainWorld {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (x₀ : Nat) (t : Nat) :
    loopOrbit (upstreamOfStrain W) L x₀ t = closedOrbit W L x₀ t :=
  strainWorld_upOrbit_eq_closedOrbit W L x₀ t

end EndogenousDetectionRace

end Becoming
