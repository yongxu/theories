import CompilerTarget
import SeeingTheWay.NonDualityAndWay

/-!
# Daoli Compiler Target Way (`CompilerTarget.Way`)

Strictly **`0`-axiom** (`[]`, `Type 0`) downstream wrapper for `SeeingTheWay.NonDualityAndWay`
(`«见道».«跨种同道收敛»`), preserving `hSub`, `hNoSelfOther : StandpointInvariant sig`,
and `hRev : Daoli.Native.«可撤» P Q π x₀ c₀`.
-/

namespace Daoli.Target.Way

open «见道» Becoming Generative ConstructiveSynthesis.ReflectiveCapture

abbrev «同观» {Agent World : Type} (obs_rel : Agent → World → World → Prop) :
    Agent → World → World → Prop := obs_rel

scoped notation:max "同观[" r "]" => Daoli.Target.Way.«同观» r

/-- The 10-conjunction conclusion of `«见道».«跨种同道收敛»`. -/
abbrev «十合见道结论» {World Context Agent A C B : Type} {Obs View : Agent → Type}
    (F : «道场» World Context) (_Z : ∀ i, «择压» World (View i))
    (M : ∀ i, «心智» World (Obs i)) (obs_rel : Agent → World → World → Prop)
    (x₀ : World) (rel : World → World → Prop) (center : Agent → World)
    (sig : Agent → Nat → World → Prop) (P : Process World A) (Q : Process C B)
    (π : C → World) (targets : (World → Prop) → Prop) (c₀ : C) : Prop :=
  (∀ i x, «见域» (M i) x ↔ «道» F x) ∧
  (∀ i j x, «见域» (M i) x ↔ «见域» (M j) x) ∧
  (∀ i, «极闭» F («见域» (M i))) ∧
  ((∀ x, «道» F x ↔ «共见» 同观[obs_rel] («道» F) x) ∧
    ∀ k, «重测» 同观[obs_rel] k («道» F) x₀) ∧
  (∀ i t,
    F.«缘» («共行轨» (M i).«行» x₀ t) («共行轨» (M i).«行» x₀ (t + 1)) ∧
    «道» F («共行轨» (M i).«行» x₀ t) ∧ «齐活» F («共行轨» (M i).«行» x₀ t)) ∧
  (∀ i t y, «所闭» F.«缘» («共行轨» (M i).«行» x₀ t) y → «道» F y) ∧
  (∀ p y, «道» F (center p) → WithinClosure rel (center p) y → «道» F y) ∧
  ((∀ u, Reach P x₀ u → «道» F u) ∧ (∀ c, Reach Q c₀ c → «道» F (π c))) ∧
  (Unrestricted sig ∧
    ∀ (Cweb : Type) (W : Web World Cweb) (p q : Agent) (l l' : Nat → Cweb → Nat),
      W.Retains sig p l l' ↔ W.Retains sig q l l') ∧
  OpenFuture Q (liftTargets π targets) c₀

theorem «跨种同道收敛» {World Context Agent A C B : Type} {Obs View : Agent → Type}
    (F : «道场» World Context) (Z : ∀ i, «择压» World (View i))
    (M : ∀ i, «心智» World (Obs i)) (obs_rel : Agent → World → World → Prop)
    (x₀ : World) (hInit : «道» F x₀)
    (hPass : ∀ i, «痛痒穿透» F (Z i) (M i))
    (hObsCompat : ∀ i x y, 同观[obs_rel] i x y → (M i).«观» x = (M i).«观» y)
    (rel : World → World → Prop) (center : Agent → World) (sig : Agent → Nat → World → Prop)
    (hRelEdge : ∀ x y, rel x y → F.«缘» x y)
    (hCov : ∀ g, ∃ q, WithinClosure rel (center q) g)
    (hSub : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))
    (hNoSelfOther : StandpointInvariant sig)
    (P : Process World A) (Q : Process C B) (π : C → World)
    (targets : (World → Prop) → Prop) (c₀ : C)
    (hPStep : ∀ s a t, P.step s a t → F.«缘» s t)
    (hProjInit : π c₀ = x₀)
    (hQStep : ∀ c₁ b c₂, Q.step c₁ b c₂ → F.«缘» (π c₁) (π c₂))
    (hOpen : OpenFuture P targets x₀)
    (hRev : Daoli.Native.«可撤» P Q π x₀ c₀) :
    «十合见道结论» F Z M obs_rel x₀ rel center sig P Q π targets c₀ :=
  «见道».«跨种同道收敛» F Z M obs_rel x₀ hInit hPass hObsCompat rel center sig
    hRelEdge hCov hSub hNoSelfOther P Q π targets c₀ hPStep hProjInit hQStep hOpen hRev

end Daoli.Target.Way

namespace Daoli.EN.TargetWay

abbrev coObservation := @Daoli.Target.Way.«同观»
abbrev SeeingTheWayBundle := @Daoli.Target.Way.«十合见道结论»
abbrev cross_species_way_converges := @Daoli.Target.Way.«跨种同道收敛»

end Daoli.EN.TargetWay
