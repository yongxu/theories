import BrightCut
import RecoverBlock

/-! Read the same label in an orthonormal frame.
The inverse needs only the three spatial observations. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

open Spin
open scoped ComplexOrder
variable {e a b : V}

def asMatrix (g : Metric V) (e a b : V) : W →ₗ[ℝ] Spin.Op where
  toFun z := matrix z.1 (g.dot e z.2) (g.dot a z.2) (g.dot b z.2)
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,Spin.add]
  map_smul' r x := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,
    RingHom.id_apply,Spin.scale]

theorem block (g : Metric V) (e a b : V) (x : W) :
    asMatrix g e a b x = matrix x.1 (g.dot e x.2) (g.dot a x.2) (g.dot b x.2) := rfl

theorem total_weight (g : Metric V) (e a b : V) (x : W) :
    (asMatrix g e a b x).trace = (x.1 : ℂ) := total _ _ _ _

variable (h : g.Basis3 e a b)
include h

theorem coordinates (x y : V) :
    g.dot x y = g.dot e x*g.dot e y + g.dot a x*g.dot a y + g.dot b x*g.dot b y := by
  conv_lhs => rw [h.covers x]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem dot_sum (x : V) :
    g.dot x x = g.dot e x^2 + g.dot a x^2 + g.dot b x^2 := by
  rw [coordinates h,pow_two,pow_two,pow_two]

theorem unchanged (x y : W) : asMatrix g e a b x = asMatrix g e a b y ↔ x = y := by
  rw [block,block,faithful]
  constructor
  · rintro ⟨i,j,k,l⟩
    apply Prod.ext i
    exact (h.covers _).trans (by rw [j,k,l];exact (h.covers _).symm)
  rintro rfl
  simp

theorem represents (A : Spin.Op) : A.IsHermitian ↔ ∃ x, asMatrix g e a b x = A := by
  constructor
  · intro p
    obtain ⟨t,z,x,y,rfl⟩ := Spin.onto p
    refine ⟨(t,z • e + x • a + y • b),?_⟩
    simp [block,h.ee,h.aa,h.bb,h.ea,h.eb,h.ab,g.sym a e,g.sym b e,g.sym b a]
  rintro ⟨x,rfl⟩
  exact hermitian _ _ _ _

theorem sharp_trace (i : Future x) (p : Sharp f u) :
    (asMatrix g e a b (ray u) * asMatrix g e a b x).trace = (f x : ℂ) := by
  rw [p.value g i,block,block,pairing,component,coordinates h u x.2]
  simp only [ray]
  congr 1
  ring

end
end Radar.Carrier
