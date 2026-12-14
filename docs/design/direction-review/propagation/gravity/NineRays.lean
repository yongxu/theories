import NullForm
import Coordinates
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Nine future null directions in a measured orthonormal frame.
Six opposed rays isolate the diagonal and time-space components.
Three oblique rays isolate the remaining off-diagonal components. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b : V}

def mix (x y : V) := (3/5:ℝ) • x + (4/5:ℝ) • y

def rays (e a b : V) : Fin 9 → ℝ × V :=
  ![(1,e),(1,-e),(1,a),(1,-a),(1,b),(1,-b),
    (1,mix e a),(1,mix e b),(1,mix a b)]

theorem mix_unit {x y : V} (xx : g.dot x x = 1) (yy : g.dot y y = 1)
    (xy : g.dot x y = 0) : g.dot (mix x y) (mix x y) = 1 := by
  norm_num [mix,map_add,LinearMap.add_apply,map_smul,g.sym y x,xx,yy,xy]

theorem Basis3.lightlike (p : g.Basis3 e a b) (i : Fin 9) :
    (rays e a b i).1 = 1 ∧ g.tensor (rays e a b i) (rays e a b i) = 0 := by
  have u := mix_unit p.ee p.aa p.ea
  have v := mix_unit p.ee p.bb p.eb
  have w := mix_unit p.aa p.bb p.ab
  fin_cases i <;> simp [rays,tensor_apply,p.ee,p.aa,p.bb,u,v,w]

variable (Q : Form (ℝ × V))

theorem axis_pair (sym : ∀ z w, Q z w = Q w z) (x : V)
    (r : Q (1,x) (1,x) = 0) (s : Q (1,-x) (1,-x) = 0) :
    Q (1,0) (0,x) = 0 ∧ Q (0,x) (0,x) = -Q (1,0) (1,0) := by
  rw [show ((1,x):ℝ × V) = (1,0)+(0,x) by simp] at r
  rw [show ((1,-x):ℝ × V) = (1,0)-(0,x) by simp] at s
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
    sym (0,x) (1,0)] at r s
  constructor <;> linarith

theorem oblique (sym : ∀ z w, Q z w = Q w z) {x y : V}
    (t : Q (1,0) (1,0) = 0)
    (u : Q (1,0) (0,x) = 0 ∧ Q (0,x) (0,x) = -Q (1,0) (1,0))
    (v : Q (1,0) (0,y) = 0 ∧ Q (0,y) (0,y) = -Q (1,0) (1,0))
    (s : Q (1,mix x y) (1,mix x y) = 0) : Q (0,x) (0,y) = 0 := by
  have id : ((1,mix x y) : ℝ × V) = (1,0) + (3/5:ℝ) • ((0,x) : ℝ × V) +
      (4/5:ℝ) • ((0,y) : ℝ × V) := by ext <;> simp [mix]
  rw [id] at s
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    sym (0,x) (1,0),sym (0,y) (1,0),sym (0,y) (0,x),u.1,u.2,v.1,v.2,t] at s
  linarith

theorem Basis3.expand_four (p : g.Basis3 e a b) (z : ℝ × V) :
    z = z.1 • ((1,0) : ℝ × V) + g.dot e z.2 • ((0,e) : ℝ × V) +
      g.dot a z.2 • ((0,a) : ℝ × V) + g.dot b z.2 • ((0,b) : ℝ × V) := by
  apply Prod.ext
  · simp
  · simpa using p.covers z.2

theorem Basis3.nine_zero (p : g.Basis3 e a b)
    (sym : ∀ z w, Q z w = Q w z) (clock : Q (1,0) (1,0) = 0)
    (dark : ∀ i, Q (rays e a b i) (rays e a b i) = 0) : Q = 0 := by
  have x := axis_pair Q sym e (dark 0) (dark 1)
  have y := axis_pair Q sym a (dark 2) (dark 3)
  have z := axis_pair Q sym b (dark 4) (dark 5)
  have xy := oblique Q sym clock x y (dark 6)
  have xz := oblique Q sym clock x z (dark 7)
  have yz := oblique Q sym clock y z (dark 8)
  have col (u : ℝ × V) (t : Q (1,0) u = 0) (i : Q (0,e) u = 0)
      (j : Q (0,a) u = 0) (k : Q (0,b) u = 0) (w : ℝ × V) : Q w u = 0 := by
    rw [p.expand_four w]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,t,i,j,k,mul_zero,add_zero]
  have T := col _ clock ((sym _ _).trans x.1) ((sym _ _).trans y.1) ((sym _ _).trans z.1)
  have X := col _ x.1 (by simp [x.2,clock]) ((sym _ _).trans xy) ((sym _ _).trans xz)
  have Y := col _ y.1 xy (by simp [y.2,clock]) ((sym _ _).trans yz)
  have Z := col _ z.1 xz yz (by simp [z.2,clock])
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change Q u v = 0
  rw [p.expand_four v]
  simp only [map_add,map_smul,T u,X u,Y u,Z u,smul_zero,add_zero]

theorem Basis3.nine (p : g.Basis3 e a b) (sym : ∀ z w, Q z w = Q w z) :
    (∀ i, Q (rays e a b i) (rays e a b i) = 0) ↔ Q = Q (1,0) (1,0) • g.tensor := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply p.nine_zero
    · intro z w
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,sym z w,g.tensor_symm z w]
    · simp [g.clock_unit]
    · intro i
      simp [h,(p.lightlike i).2]
  · intro h i
    have eq := LinearMap.congr_fun (LinearMap.congr_fun h (rays e a b i)) (rays e a b i)
    simpa [(p.lightlike i).2] using eq

end
end Radar.Metric
