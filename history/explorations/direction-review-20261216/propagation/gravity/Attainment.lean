import Stability
import SharpCount

/-! A simultaneous worst case for this specific design of nine rays. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)
  (e a b : V)

def exampleWeights : Coefficients := ![-1/2,-1/2,-1/2,0,0,0,5/2,5/2,5/2]

def worstForm := g.basisFamily e a b exampleWeights

def polynomial (r s t : ℝ) := -(r+s+t) + 5*(r*s+r*t+s*t)

theorem worst_value (x : V) :
    g.worstForm e a b (1,x) (1,x) = polynomial (g.dot e x) (g.dot a x) (g.dot b x) := by
  simp [worstForm,basisFamily,family_value,cross_apply,exampleWeights,polynomial]
  ring

variable {g e a b}

theorem Basis3.samples_attained (p : g.Basis3 e a b) (i : Fin 9) :
    |g.worstForm e a b (rays e a b i) (rays e a b i)| = 1 := by
  fin_cases i <;> norm_num [rays,worst_value,polynomial,mix,map_smul,p.ee,p.aa,p.bb,
    p.ea,p.eb,p.ab,g.sym a e,g.sym b e,g.sym b a]

theorem Basis3.attained (p : g.Basis3 e a b) :
    ∃ (Q : Form (ℝ × V)) (x : V), (∀ z w, Q z w = Q w z) ∧ g.dot x x = 1 ∧
      (∀ i, |Q (rays e a b i) (rays e a b i)| = 1) ∧ |Q (1,x) (1,x)| = 5 + Real.sqrt 3 := by
  let x := (-(Real.sqrt 3)/3) • (e+a+b)
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨g.worstForm e a b,x,family_symmetric _ _ _ _ exampleWeights,?_,
    p.samples_attained,?_⟩
  · simp [x,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      p.ee,p.aa,p.bb,p.ea,p.eb,p.ab,g.sym a e,g.sym b e,g.sym b a]
    nlinarith
  · rw [worst_value]
    have eq : polynomial (g.dot e x) (g.dot a x) (g.dot b x) = 5 + Real.sqrt 3 := by
      simp [polynomial,x,map_smul,p.ee,p.aa,p.bb,p.ea,p.eb,p.ab,g.sym a e,g.sym b e,g.sym b a]
      nlinarith
    rw [eq,abs_of_pos (by positivity)]

end
end Radar.Metric
