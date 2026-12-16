import MeterSample

/-! Avoid pre-aligning events, observers or initial clock scales.
The fixed plane form in each adapted chart remains a hypothesis.
The measured initial amplitude is the coefficient of the
normalized ordinary differential equation. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

theorem Sample.normalize {T c r : ℝ} {f u : ℝ → ℝ} (p : Sample T c j f u) (pos : 0 < r) :
    Sample T (c*r^3) j (fun t => f t/r) (fun t => u t/r^2) := by
  refine ⟨fun t i => div_pos (p.positive t i) pos,?_,?_⟩
  · intro t i
    convert (p.stretch t i).const_mul r using 1
    · ext s
      rw [inv_div,div_eq_mul_inv]
    have z := pos.ne'
    field_simp
  · intro t i
    convert (p.slope t i).div_const (r^2) using 1
    have z := pos.ne'
    field_simp

def transfer (j r : ℝ) (y : ℝ × ℝ) := (r*y.1^2*y.2,j*r*y.1^5)

theorem Sample.motion {T c : ℝ} {f u : ℝ → ℝ} (p : Sample T c j f u)
    (t : ℝ) (i : t ∈ Icc 0 T) :
    HasDerivAt (fun z => (f z,u z)) (transfer j c (f t,u t)) t := by
  have m := p.positive t i
  have r := (p.stretch t i).inv (inv_pos.mpr m).ne'
  convert r.prodMk (p.slope t i) using 1
  · funext z
    simp
  simp only [transfer]
  have n := m.ne'
  field_simp

theorem Sample.record {T c : ℝ} {f u l w : ℝ → ℝ} (p : Sample T c j f u)
    (q : Sample T c j l w) (start : f 0 = l 0) (slope : u 0 = w 0) :
    EqOn f l (Icc 0 T) := by
  have h := unique_motion (show ContDiff ℝ 1 (transfer j c) by unfold transfer; fun_prop)
    p.motion q.motion (Prod.ext start slope)
  exact fun _ i => congrArg Prod.fst (h i)

def mark (A : Ruler (ℝ × V)) (e a b : V) (x : W) :=
  (A.grad e a b x).1 / A.rate x^2

variable {v : ℝ × V} {c : A.frame.FreeFall p x v} {T : ℝ}

def signal (c : A.frame.FreeFall p x v) :=
  c.stress (light A g (1,e) (0,a))

def strength (_ : A.frame.FreeFall p x v) :=
  g.tensor (1,e) v * A.rate x^2

def ratio (c : A.frame.FreeFall p x v) (t : ℝ) := A.rate (c.pos t)/A.rate x
def change (c : A.frame.FreeFall p x v) (t : ℝ) := (A.grad e a b (c.pos t)).1/A.rate x^2

theorem at_launch (c : A.frame.FreeFall p x v) : signal c 0 = strength c ^ 2 := by
  rw [signal,Illuminated.earlier,strength]
  ring

theorem positive_strength (c : A.frame.FreeFall p x v) (h : x ∈ A.region)
    (time : g.tensor v v = 1) (future : 0 < v.1) : 0 < strength c :=
  mul_pos (future_pos p.ee time future) (pow_pos (A.positive _ h) _)

theorem Illuminated.normalized (t : Illuminated A p j) (nz : j ≠ 0)
    (h : x ∈ A.region) (r : Runs c T) : Sample T (strength c) j (ratio c) (change c) := by
  have m := (t.sample (A.gradient p) nz r).normalize (A.positive _ h)
  have u : g.tensor (1,e) v / A.rate x * A.rate x^3 = strength c := by
    have n := (A.positive _ h).ne'
    unfold strength
    field_simp
  rw [u] at m
  exact m

theorem Illuminated.signal_at (t : Illuminated A p j) (nz : j ≠ 0)
    (h : x ∈ A.region) (r : Runs c T) (z : ℝ) (i : z ∈ Icc 0 T) :
    signal c z = strength c ^ 2 * ratio c z ^ 6 := by
  have m := (A.positive _ h).ne'
  rw [signal,t.later (A.gradient p) nz r z i,strength,ratio]
  field_simp

end
end Radar.Radiation
