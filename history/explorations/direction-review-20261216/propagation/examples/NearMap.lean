import ChartEnergy
import Measurements

/-! A local change of description need only be defined near
the launch event. Neither the far boundary nor a global chart map
is part of the comparison. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {y v w : ℝ × V} {c : A.frame.FreeFall p x v} {q : H.frame.FreeFall p y w} {T : ℝ}

variable {U : Ruler (ℝ × V)}

structure Part (U A : Ruler (ℝ × V)) : Prop where
  inside : U.region ⊆ A.region
  rate : U.rate = A.rate

theorem Part.inherit_test (cut : Part U A) (left : Illuminated A p j) : Illuminated U p j := by
  have f := A.gradient p
  have d : U.Gradient g (A.grad e a b) := ⟨fun y i => f.1 y (cut.inside i),
    fun y i z => by rw [cut.rate,f.2 y (cut.inside i)]⟩
  intro z i n
  have m := left z (cut.inside i) n
  have eq : light U g (1,e) (0,a) = light A g (1,e) (0,a) := by unfold light; rw [cut.rate]
  dsimp only at m ⊢
  rw [f.focus p (cut.inside i) _ (p.lightlike n).1 (p.lightlike n).2] at m
  rw [eq,d.focus p i _ (p.lightlike n).1 (p.lightlike n).2,cut.rate]
  exact m

def components (g : Metric V) (e a : V) (A : Ruler (ℝ × V)) (u : W) :=
  A.rate u^2 • Maxwell.polar g (1,e) (0,a)

structure NearMap (g : Metric V) (A H : Ruler (ℝ × V)) (x y v w : W) where
  small : Ruler (ℝ × V)
  part : Part small A
  launch : x ∈ small.region
  C : Overlap small.frame H.frame
  calibrated : C.Calibrated g
  atPoint : C.atPoint x = y
  velocity : C.matrix x v = w

def NearMap.carries (m : NearMap g A H x y v w) (e a : V) :=
  m.C.SameField g (components g e a m.small) (components g e a H)

theorem inside_ball {f : (ℝ × V) → ℝ × V} (h : x ∈ A.region) (z : f x ∈ H.region)
    (d : ContinuousAt f x) :
    ∃ U, Part U A ∧ x ∈ U.region ∧ MapsTo f U.region H.region := by
  obtain ⟨ε,i,t⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (A.opened.mem_nhds h) (d (H.opened.mem_nhds z)))
  let U : Ruler (ℝ × V) := {
    region := Metric.ball x ε
    opened := Metric.isOpen_ball
    connected := (convex_ball x ε).isPreconnected
    rate := A.rate
    positive := fun _ a => A.positive _ (t a).1
    smooth := fun _ a => A.smooth _ (t a).1 }
  exact ⟨U,⟨fun _ a => (t a).1,rfl⟩,Metric.mem_ball_self i,fun _ a => (t a).2⟩

end
end Radar.Radiation
