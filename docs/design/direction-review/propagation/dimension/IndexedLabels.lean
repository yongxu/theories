import Denominators

/-! The two tests have the same spatial address. A single
multiplier is used across the entire table. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

variable {J : Type*} [Finite J]

theorem labels (i : J → ℕ) (k : Set J → ℕ) :
    ∃ (s : ℝ) (p : J → Grid 3) (u : Set J → Grid 3) (d : Set J → ℤ),
      0 < s ∧ (∀ j, grid 3 (p j) = s • point (i j)) ∧
      (∀ A, grid 3 (u A) = s • axis (k A)) ∧
      (∀ A, (d A:ℝ) = s * distance (k A)) := by
  obtain ⟨a,ha,e⟩ := shared (fun j => point (i j)) (fun _ => 0) (fun j => point_fits (i j))
  obtain ⟨b,hb,h⟩ := shared (fun A => axis (k A)) (fun A => distance (k A))
    (fun A => axis_fits (k A))
  have g (j : J) : Fits 0 (point (i j)) (a*b) := (e j).mult (dvd_mul_right _ _)
  have q (A : Set J) : Fits (distance (k A)) (axis (k A)) (a*b) :=
    (h A).mult (dvd_mul_left _ _)
  choose da p tt p' using g
  choose d u t z using q
  exact ⟨(↑(a*b:ℕ) : ℝ),p,u,d,by positivity,p',z,t⟩

end
end Relay.Deadline
