import SlabProtocol

/-! Convert the coordinate derivative of the raised
field into its orthonormal frame derivative. The derivative
index acquires one factor of the inverse length. Both remaining
indices pick up the same scalar correction, which cancels. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

open Optics
variable [FiniteDimensional ℝ V] {x : ℝ × V}
local notation "F" => (model g K d)
local notation "C" => (correction g ((-s*(Ruler.rate F x)) • K))

theorem from_coordinates (i : x ∈ interval g K) (u v : W) :
    (scene p d).Ω x u v = (F).rate x • C u v -
      ((F).rate x * g.tensor ((-s*(F).rate x) • K) u) • v := by
  change (F).frame.omega p x u v = _
  rw [(gradient d g K).omega p i]
  simp only [B,correction,map_smul,LinearMap.smul_apply,smul_eq_mul]
  module

theorem components (i : x ∈ interval g K) (v : W) :
    ContDiffAt ℝ ∞ (fun y => (scene p d).field y v) x := by
  have m : (fun y => (scene p d).field y v) =
      fun y => (F).rate y ^ 2 • polar g K A v := by
    funext y
    simp only [scene,raised,field,model,inv_pow,LinearMap.smul_apply]
  rw [m]
  exact (((F).smooth _ i).pow 2).smul contDiffAt_const

theorem covariant (i : x ∈ interval g K) {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
    (h : Data g (factor g K s) (field g K A) x P) (u v : W) :
    (F).frame.D u (fun y => (scene p d).field y v) x =
      (F).rate x • P v u - (scene p d).Ω x u ((scene p d).field x v) +
        (scene p d).field x ((scene p d).Ω x u v) := by
  obtain ⟨J,l,k⟩ := h
  rw [(factor_gradient d i).unique l] at k
  have m := (components p d i v).differentiableAt (by simp)
  have a : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have z := m.hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)
  have b : fderiv ℝ (fun y => (scene p d).field y v) x u =
      P v u - C u ((scene p d).field x v) + (scene p d).field x (C u v) :=
    z.unique (k u v)
  rw [LocalFrame.D,(F).vec i,map_smul,b,from_coordinates p d i,from_coordinates p d i,
    map_sub,map_smul ((scene p d).field x),map_smul ((scene p d).field x)]
  module

theorem slab_free (i : x ∈ interval g K) :
    Vacuum (scene p d).frame ((scene p d).Ω x) g x (scene p d).field := by
  obtain ⟨_,_,P,h,j,w⟩ := maxwell d (beam_axes p.ee p.ea p.aa) i
  refine ⟨(compatible p d).1 x i,fun v => (components p d i v).differentiableAt (by simp),
    fun v => (F).rate x • P v,?_,?_,?_⟩
  · intro u v w
    rw [show (scene p d).frame = (F).frame from rfl,
      (F).frame.D_pair p (components p d i v) (contDiffAt_const (c := w)),
      covariant p d i h]
    have b : (F).frame.D u (fun _ => w) x = 0 := by simp [LocalFrame.D]
    rw [b,map_zero,add_zero,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply]
    have a : g.tensor ((scene p d).Ω x u ((scene p d).field x v)) w +
        g.tensor ((scene p d).field x v) ((scene p d).Ω x u w) = 0 :=
      (F).frame.metric p x _ _ _
    linarith
  · intro u v w
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,← mul_add,j u v w,mul_zero]
  intro v
  rw [map_smul,w,smul_zero]

end
end Radar.Radiation.Signal
