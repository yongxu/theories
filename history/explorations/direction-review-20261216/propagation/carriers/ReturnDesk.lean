import StationProbes
import ReturnTest

/-! Primitive data: local counts indexed by actual transmissions
and a separate joint receiver. No vector action on the preparations
is supplied. A candidate action can be checked on a finite list of
station pairs per detector. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

open Module
local notation "W" => (ℝ × V)
local notation "N" => (Module.finrank ℝ V)
variable {w f : ℕ → G → ℝ}

variable {P Q : Type*} {B : Stations a}

structure Desk (D : Travel G) (w : ℕ → G → ℝ) (P Q : Type*) where
  read : P → Q → ℕ → G → ℝ
  counter : ∀ p q, D.Counter w (read p q)
  joint : P → ℝ
  prob : ∀ p, 0 ≤ joint p ∧ joint p ≤ 1
  keep : P
  reset : P

namespace Desk
variable (R : Desk D w P Q)

def LocalZero {n : ℕ} (k : ℕ) (p : Fin n → P) :=
  ∀ q l x, D.ticks x ≤ l →
    (k:ℝ)*R.read R.keep q l x + ∑ i, R.read (p i) q l x =
      ((k:ℝ)+n)*R.read R.reset q l x

def Stable (ε : ℝ) :=
  0 ≤ ε ∧ ∀ (n k : ℕ) (p : Fin n → P), R.LocalZero k p →
    |(k:ℝ)*R.joint R.keep + ∑ i, R.joint (p i) - ((k:ℝ)+n)*R.joint R.reset| ≤ ((k:ℝ)+n)*ε

def Contrast (ε : ℝ) := 8*(R.joint R.reset + ε) < 3*R.joint R.keep

def Calibrated (B : Stations a) (p : P) (F : V →ₗ[ℝ] V) :=
  ∀ q, R.read p q 1 0 = R.read R.keep q 1 0 ∧
    ∀ i, B.tilt D w (R.read p q) (B.axes i) =
      B.tilt D w (R.read R.keep q) (F (B.axes i))

def Controls [FiniteDimensional ℝ V] (B : Stations a) :=
  R.Calibrated B R.reset 0 ∧
  ∀ F : V →ₗ[ℝ] V, (∀ x, ‖F x‖ = ‖x‖) →
    (LinearMap.det F = 1 ∨ N = 1) → ∃ p, R.Calibrated B p F

theorem through (B : Stations a) : R.Calibrated B R.keep LinearMap.id :=
  fun _ => ⟨rfl,fun _ => rfl⟩

variable {R} {p : P} {F : V →ₗ[ℝ] V}

theorem Calibrated.action (h : R.Calibrated B p F)
    (r : D.Coordinates a) (b : D.Fair w) (q : Q) (s : D.ticks x ≤ k) :
    R.read p q k x = w k x * R.read R.keep q 1 0 +
      B.tilt D w (R.read R.keep q) (F (a x)) := by
  have t : B.tilt D w (R.read p q) = (B.tilt D w (R.read R.keep q)).comp F :=
    B.axes.ext (fun i => (h q).2 i)
  rw [(R.counter p q).predict b r B s,(h q).1,t,LinearMap.comp_apply]

end Desk

end
end Relay.Travel
