import CompilerTarget
import SeeingTheWay.NonDualityAndWay

/-!
# Daoli Compiler Target Way (`CompilerTarget.Way`)

Strictly **`0`-axiom** (`[]`, `Type 0`) downstream wrapper for `SeeingTheWay.NonDualityAndWay`
(`«见道».«跨种同道收敛»`), preserving `hSub`, `hNoSelfOther : StandpointInvariant sig`,
and `hRev : Daoli.Native.«可撤» P Q π x₀ c₀`.
-/

namespace Daoli.Target.Way

open SeeingTheWay Becoming Generative ConstructiveSynthesis.ReflectiveCapture

abbrev «同观» {Agent World : Type} (obs_rel : Agent → World → World → Prop) :
    Agent → World → World → Prop := obs_rel

scoped notation:max "同观[" r "]" => Daoli.Target.Way.«同观» r

/-- The 10-conjunction conclusion of `SeeingTheWay.cross_species_dao_convergence`. -/
abbrev «十合见道结论» {World Context Agent A C B : Type} {Obs View : Agent → Type}
    (F : DaoField World Context) (_Z : ∀ i, SelectionPressure World (View i))
    (M : ∀ i, Mind World (Obs i)) (obs_rel : Agent → World → World → Prop)
    (x₀ : World) (rel : World → World → Prop) (center : Agent → World)
    (sig : Agent → Nat → World → Prop) (P : Process World A) (Q : Process C B)
    (π : C → World) (targets : (World → Prop) → Prop) (c₀ : C) : Prop :=
  (∀ i x, sightDomain (M i) x ↔ Dao F x) ∧
  (∀ i j x, sightDomain (M i) x ↔ sightDomain (M j) x) ∧
  (∀ i, MaximalSoundClosed F (sightDomain (M i))) ∧
  ((∀ x, Dao F x ↔ CommonSight 同观[obs_rel] (Dao F) x) ∧
    ∀ k, finiteTom 同观[obs_rel] k (Dao F) x₀) ∧
  (∀ i t,
    F.step (coOrbit (M i).act x₀ t) (coOrbit (M i).act x₀ (t + 1)) ∧
    Dao F (coOrbit (M i).act x₀ t) ∧ viableAll F (coOrbit (M i).act x₀ t)) ∧
  (∀ i t y, «所闭» F.step (coOrbit (M i).act x₀ t) y → Dao F y) ∧
  (∀ p y, Dao F (center p) → WithinClosure rel (center p) y → Dao F y) ∧
  ((∀ u, Reach P x₀ u → Dao F u) ∧ (∀ c, Reach Q c₀ c → Dao F (π c))) ∧
  (Unrestricted sig ∧
    ∀ (Cweb : Type) (W : Web World Cweb) (p q : Agent) (l l' : Nat → Cweb → Nat),
      W.Retains sig p l l' ↔ W.Retains sig q l l') ∧
  OpenFuture Q (liftTargets π targets) c₀

theorem «跨种同道收敛» {World Context Agent A C B : Type} {Obs View : Agent → Type}
    (F : DaoField World Context) (Z : ∀ i, SelectionPressure World (View i))
    (M : ∀ i, Mind World (Obs i)) (obs_rel : Agent → World → World → Prop)
    (x₀ : World) (hInit : Dao F x₀)
    (hPass : ∀ i, PainResonancePassThrough F (Z i) (M i))
    (hObsCompat : ∀ i x y, 同观[obs_rel] i x y → (M i).obs x = (M i).obs y)
    (rel : World → World → Prop) (center : Agent → World) (sig : Agent → Nat → World → Prop)
    (hRelEdge : ∀ x y, rel x y → F.step x y)
    (hCov : ∀ g, ∃ q, WithinClosure rel (center q) g)
    (hSub : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))
    (hNoSelfOther : StandpointInvariant sig)
    (P : Process World A) (Q : Process C B) (π : C → World)
    (targets : (World → Prop) → Prop) (c₀ : C)
    (hPStep : ∀ s a t, P.step s a t → F.step s t)
    (hProjInit : π c₀ = x₀)
    (hQStep : ∀ c₁ b c₂, Q.step c₁ b c₂ → F.step (π c₁) (π c₂))
    (hOpen : OpenFuture P targets x₀)
    (hRev : Daoli.Native.«可撤» P Q π x₀ c₀) :
    «十合见道结论» F Z M obs_rel x₀ rel center sig P Q π targets c₀ :=
  SeeingTheWay.cross_species_dao_convergence F Z M obs_rel x₀ hInit hPass hObsCompat rel center sig
    hRelEdge hCov hSub hNoSelfOther P Q π targets c₀ hPStep hProjInit hQStep hOpen hRev

end Daoli.Target.Way

namespace Daoli.EN.TargetWay

abbrev coObservation := @Daoli.Target.Way.«同观»
abbrev SeeingTheWayBundle := @Daoli.Target.Way.«十合见道结论»
abbrev cross_species_way_converges := @Daoli.Target.Way.«跨种同道收敛»

end Daoli.EN.TargetWay
