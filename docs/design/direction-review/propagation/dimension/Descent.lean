import Coordinates
import HalfTurn

/-! Near the identity an isometry has no antipodal vector. Pair off
its reflections by reducing its active range one direction at a time.
The ambient space need not be finite-dimensional or complete. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

abbrev Active (P : V →ₗ[ℝ] V) := LinearMap.range (P - LinearMap.id)

def NoFlip (P : V →ₗ[ℝ] V) := ∀ x, P x = -x → x = 0

theorem bisect_equal {u v : V} (same : g.dot u u = g.dot v v) (n : u+v ≠ 0) :
    g.mirror (unit (u+v)) u = -v := by
  have length : 2 * g.dot (u+v) u = ‖u+v‖^2 := by
    rw [← g.square]
    simp only [map_add,LinearMap.add_apply,same,g.sym v u]
    ring
  have k : 2 * (‖u+v‖⁻¹ * g.dot (u+v) u) * ‖u+v‖⁻¹ = 1 := by
    have pos := norm_ne_zero_iff.mpr n
    field_simp
    linarith
  rw [mirror_apply,unit,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul,k,one_smul]
  abel

theorem mirror_axis (x : V) : g.mirror (unit x) x = -x := by
  by_cases h : x = 0
  · simp [h]
  · have eq := congrArg (g.mirror (unit x)) (recover x)
    rw [map_smul,g.reversed (g.dot_unit h),smul_neg,recover] at eq
    exact eq.symm

variable {g} {P Q : V →ₗ[ℝ] V} {x : V}

theorem moved_normal (p : ∀ a b, g.dot (P a) (P b) = g.dot a b)
    (m : x ∈ Active P) {v : V} (f : P v = v) : g.dot x v = 0 := by
  obtain ⟨y,rfl⟩ := m
  have e := p y v
  rw [f] at e
  rw [LinearMap.sub_apply,LinearMap.id_apply,map_sub,LinearMap.sub_apply,e,sub_self]

/-- A correction fixes x and cannot introduce an antipode. -/
theorem correct (p : ∀ a b, g.dot (P a) (P b) = g.dot a b)
    (n : x ≠ 0) (noflip : NoFlip P) :
    let Q := (g.pair (unit (P x+x)) (unit x)).comp P
    (∀ a b, g.dot (Q a) (Q b) = g.dot a b) ∧ Q x = x ∧ NoFlip Q := by
  intro Q
  let a := unit (P x+x)
  let b := unit x
  have nz : P x+x ≠ 0 := by
    intro eq
    exact n (noflip x (eq_neg_of_add_eq_zero_left eq))
  have aa : g.dot a a = 1 := g.dot_unit nz
  have bb : g.dot b b = 1 := g.dot_unit n
  have iso (v w : V) : g.dot (Q v) (Q w) = g.dot v w :=
    (g.isometry bb _ _).trans ((g.isometry aa _ _).trans (p _ _))
  have fix : Q x = x := by
    change g.mirror (unit x) (g.mirror (unit (P x+x)) (P x)) = x
    rw [g.bisect_equal (p _ _) nz,map_neg,g.mirror_axis,neg_neg]
  refine ⟨iso,fix,?_⟩
  intro y eq
  have orth := iso x y
  rw [fix,eq,map_neg] at orth
  have by0 : g.dot b y = 0 := g.unit_normal (by linarith : g.dot x y = 0)
  change g.mirror b (g.mirror a (P y)) = -y at eq
  have py := congrArg (g.mirror b) eq
  rw [g.twice bb,map_neg,g.fixed by0,mirror_apply] at py
  let c := (2*g.dot a (P y)) * ‖P x+x‖⁻¹
  have help : P y - c • (P x+x) = -y := by
    unfold a at py
    rw [unit,smul_smul] at py
    exact py
  have vanish : y - c • x = 0 := by
    apply noflip
    rw [map_sub,map_smul]
    rw [smul_add] at help
    calc
      _ = (P y - (c • P x + c • x)) + c • x := by abel
      _ = _ := by rw [help]; abel
  have same : Q y = y := by
    rw [sub_eq_zero.mp vanish,map_smul,fix]
  rw [show Q y = -y from eq] at same
  have r := congrArg (fun z => g.dot y z) same
  simp only [map_neg,g.square] at r
  exact norm_eq_zero.mp (by nlinarith)

theorem drops (p : ∀ a b, g.dot (P a) (P b) = g.dot a b)
    (m : x ∈ Active P) (n : x ≠ 0) (noflip : NoFlip P) :
    Active ((g.pair (unit (P x+x)) (unit x)).comp P) < Active P := by
  let T := (g.pair (unit (P x+x)) (unit x)).comp P
  have c := correct p n noflip
  have sub : Active T ≤ Active P := by
    have px : P x+x ∈ Active P := by
      have y : P x-x ∈ Active P := ⟨x,rfl⟩
      convert (Active P).add_mem ((Active P).add_mem y m) m using 1
      abel
    have ma : unit (P x+x) ∈ Active P := (Active P).smul_mem _ px
    have mb : unit x ∈ Active P := (Active P).smul_mem _ m
    rintro _ ⟨y,rfl⟩
    have hy : P y-y ∈ Active P := ⟨y,rfl⟩
    simp only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,pair,mirror_apply]
    rw [sub_right_comm,sub_right_comm (P y)]
    exact (Active P).sub_mem ((Active P).sub_mem hy ((Active P).smul_mem _ ma))
      ((Active P).smul_mem _ mb)
  refine lt_of_le_of_ne sub ?_
  intro eq
  have r := moved_normal c.1 (show x ∈ Active T from eq.symm ▸ m) c.2.1
  rw [g.square] at r
  exact n (norm_eq_zero.mp (by nlinarith))

end
end Radar.Metric
