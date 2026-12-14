import LightScreen

/-! Normalize common changes of measuring unit. The image of
the retained ray may be stretched independently. The induced map
is specified on the transverse readings and extended by fixing e. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

local notation "W" => ℝ × V
variable {z w : ℝ × V} (ee : g.dot e e = 1)

open Real

def Keeps (F : Chart V) (e : V) :=
  ∃ r : ℝ, 0 < r ∧ F.act (1,e) = r • ((1,e) : W)

def stretch (g : Metric V) (F : Chart V) :=
  √(g.tensor (F.act (1,0)) (F.act (1,0)))

def foot (g : Metric V) (e : V) : End V := LinearMap.id - (g.dot e).smulRight e

def viewed (g : Metric V) (F : Chart V) (e : V) : End V :=
  (g.stretch F)⁻¹ • ((screen e).comp (F.map.comp (LinearMap.inr ℝ ℝ V)))

def induced (g : Metric V) (F : Chart V) (e : V) : End V :=
  (g.viewed F e).comp (g.foot e) + (g.dot e).smulRight e

theorem foot_apply (g : Metric V) (e x : V) : g.foot e x = x - g.dot e x • e := rfl

theorem viewed_apply (g : Metric V) (F : Chart V) (e x : V) :
    g.viewed F e x = (g.stretch F)⁻¹ • screen e (F.act (0,x)) := rfl

theorem induced_apply (g : Metric V) (F : Chart V) (e x : V) :
    g.induced F e x = g.viewed F e (g.foot e x) + g.dot e x • e := rfl

theorem induced_side {x : V} (F : Chart V) (p : g.dot e x = 0) :
    g.induced F e x = g.viewed F e x := by simp [induced_apply,foot_apply,p]

theorem stretch_pos (g : Metric V) {F : Chart V} (h : F.Reflects) : 0 < g.stretch F :=
  sqrt_pos.mpr (g.positive_scale F h)

variable {F : Chart V} (h : F.Reflects) (k : Keeps F e)

include h k in
theorem same_side (p : g.tensor (1,e) z = 0) : g.tensor (1,e) (F.act z) = 0 := by
  obtain ⟨r,t,w⟩ := k
  have eq := g.change_form F h (1,e) z
  rw [w,map_smul,LinearMap.smul_apply,smul_eq_mul,p,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left t.ne'

include ee

theorem foot_perp (x : V) : g.dot e (g.foot e x) = 0 := by
  rw [foot_apply,map_sub,map_smul,smul_eq_mul,ee,mul_one,sub_self]

theorem induced_axis (F : Chart V) : g.induced F e e = e := by
  simp [induced_apply,foot_apply,ee]

include h k

theorem viewed_perp (p : g.dot e u = 0) : g.dot e (g.viewed F e u) = 0 := by
  rw [viewed_apply,map_smul,smul_eq_mul,screen_perp ee
    (same_side h k (by simp [tensor_apply,p] : g.tensor (1,e) (0,u) = 0)),mul_zero]

theorem viewed_iso (p : g.dot e u = 0) (q : g.dot e v = 0) :
    g.dot (g.viewed F e u) (g.viewed F e v) = g.dot u v := by
  have pos := g.stretch_pos h
  have t : g.tensor (F.act (1,0)) (F.act (1,0)) = g.stretch F ^2 :=
    (sq_sqrt (g.positive_scale F h).le).symm
  have j : g.tensor (1,e) (0,u) = 0 := by simp [tensor_apply,p]
  have l : g.tensor (1,e) (0,v) = 0 := by simp [tensor_apply,q]
  simp only [viewed_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [screen_metric ee (same_side h k j) (same_side h k l),g.change_form F h,t,
    show g.tensor (0,u) (0,v) = -g.dot u v by simp [tensor_apply]]
  field_simp

theorem induced_iso (x y : V) :
    g.dot (g.induced F e x) (g.induced F e y) = g.dot x y := by
  have i := foot_perp ee x
  have j := foot_perp ee y
  have l := viewed_perp ee h k i
  have r := viewed_perp ee h k j
  rw [induced_apply,induced_apply]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    g.sym _ e,viewed_iso ee h k i j,l,r,ee]
  simp only [foot_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,g.sym x e,ee]
  ring

omit h in
theorem induced_screen (p : Beside e z) :
    g.induced F e (screen e z) = (g.stretch F)⁻¹ • screen e (F.act z) := by
  have perp := screen_perp ee ((beside_iff ee).mp p)
  rw [induced_side F perp,viewed_apply]
  have q : screen e (F.act z) = screen e (F.act (0,screen e z)) := by
    obtain ⟨c,_,u⟩ := k
    apply screen_iff.mpr
    refine ⟨z.1*c,?_⟩
    conv => lhs; rw [split_ray e z,map_add,F.linear,u,smul_smul]
  rw [q]

end
end Radar.Metric
