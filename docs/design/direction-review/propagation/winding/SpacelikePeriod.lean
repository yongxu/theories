import NullPlane

/-! Identify all integer translates of one spacelike vector.
The central observer's rest coordinates need not make the
identification simultaneous. -/
namespace Radar.Gradiometer.Cylinder
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d B : ℝ} (hd : 0 < d) (hB : 0 < B)

abbrev Turns := Multiplicative ℤ

def period (e : V) (d B : ℝ) (n : Turns) : W :=
  point e (2*d*n.toAdd) (-(2*d*B)*n.toAdd)

theorem sum (e : V) (d B : ℝ) (m n : Turns) :
    period e d B (m*n) = period e d B m + period e d B n := by
  rw [period,period,period,add]
  change point e (2*d*((m.toAdd+n.toAdd : ℤ) : ℝ))
    (-(2*d*B)*((m.toAdd+n.toAdd : ℤ) : ℝ)) = _
  rw [Int.cast_add,mul_add,mul_add]

include hd hB p in
theorem spacelike (n : Turns) (ne : n ≠ 1) : ¬ Future (period e d B n) := by
  rw [period,causal p]
  rintro ⟨i,j⟩
  have m : 0 < 2*d*B := by positivity
  have le : 0 ≤ (n.toAdd : ℝ) :=
    nonneg_of_mul_nonneg_right i (by positivity : 0 < 2*d)
  rw [neg_mul,neg_nonneg] at j
  have eq : (n.toAdd : ℝ) = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right j m) le
  have z : n.toAdd = 0 := by exact_mod_cast eq
  exact ne (Multiplicative.toAdd.injective z)

def circle (p : g.Basis3 e a b) (hd : 0 < d) (hB : 0 < B) : Cover (space V) g Turns where
  convex := convex_univ
  step n := translate (period e d B n)
  metric _ := iso g _
  id x _ := by
    change x + point e (2*d*(0:ℤ)) (-(2*d*B)*(0:ℤ)) = x
    simp [point]
  mul h n x _ := by
    change x + period e d B (h*n) = x + period e d B n + period e d B h
    rw [sum]
    abel
  apart n m x _ := by
    change ¬ Future (x + period e d B n - x)
    rw [add_sub_cancel_left]
    exact spacelike p hd hB n m

theorem criterion (u v w x : ℝ) :
    (circle p hd hB).Reach (point e u v) (point e w x) ↔
    ∃ n : ℤ, u ≤ w + 2*d*n ∧ v ≤ x - 2*d*B*n := by
  rw [(circle p hd hB).straight (p := p) (mem_univ _) (mem_univ _)]
  have eq (n : Turns) :
      Future (((circle p hd hB).step n).atPoint (point e w x) - point e u v) ↔
      u ≤ w + 2*d*n.toAdd ∧ v ≤ x - 2*d*B*n.toAdd := by
    change Future (point e w x + period e d B n - point e u v) ↔ _
    rw [period,add,sub,causal p,sub_nonneg,sub_nonneg,neg_mul,← sub_eq_add_neg]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n.toAdd,(eq n).mp h⟩
  · rintro ⟨n,h⟩
    exact ⟨Multiplicative.ofAdd n,(eq _).mpr h⟩

end
end Radar.Gradiometer.Cylinder
