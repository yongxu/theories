import OrderRoutes

/-! Cut off everything outside the causal past of a
chosen event. No excluded intermediate reflection can contribute
to reception by any deadline still visible there. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

variable {X : Type*} {R : X → X → Prop} {Q : Set X}
    {L : List (Set X)} {x y z : X}

def pastOf (R : X → X → Prop) (z : X) (Q : Set X) := {x ∈ Q | R x z}

variable (chain : ∀ {x y z : X}, R x y → R y z → R x z)
include chain

theorem route_reaches (u : Route R Q L x y) : R x y := by
  induction L generalizing x with
  | nil => exact u
  | cons M L ih =>
    obtain ⟨v,_,⟨m,_,h,i⟩,a⟩ := u
    exact chain h (chain i (ih a))

theorem cuts (o : R y z) (L : List (Set X)) :
    Route R (pastOf R z Q) (L.map (pastOf R z)) x y ↔ Route R Q L x y := by
  induction L generalizing x with
  | nil => exact Iff.rfl
  | cons M L ih =>
    rw [List.map_cons]
    constructor
    · rintro ⟨v,⟨i,_⟩,⟨m,⟨j,_⟩,h,k⟩,q⟩
      exact ⟨v,i,⟨m,j,h,k⟩,(ih (x := v)).mp q⟩
    rintro ⟨v,i,⟨m,j,h,k⟩,q⟩
    have a := chain (route_reaches chain q) o
    exact ⟨v,⟨i,a⟩,⟨m,⟨j,chain k a⟩,h,k⟩,(ih (x := v)).mpr q⟩

theorem first_inside {D : X → X → Prop} {U : List (Set X)} {v w : X}
    (a : First R D Q L x v) (b : First R D Q U y w) (h : R v z) (i : ¬ R w v) :
    Earlier R (pastOf R z Q) (L.map (pastOf R z)) x (U.map (pastOf R z)) y :=
  ⟨v,⟨a.1,h⟩,(cuts (R := R) (Q := Q) chain h _).mpr a.2.2.1,
    fun j => i (b.2.2.2 _ a.1 ((cuts (R := R) (Q := Q) chain h _).mp j))⟩

end
end Radar.Radiation.Signal
