import FromTransmission
import SmoothConnection

/-! One operational medium per event. The input tying these local
systems together is a smooth moving calibration. Timelike and null
vectors are obtained in the chart, and so are the paths tested by
checking every tangent. No inference from one local cone to a
preferred global causal order is made. -/
namespace Radar.LocalFrame
noncomputable section
open Relay Set
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (F : LocalFrame U (ℝ × V)) (g : Radar.Metric V)

def metricAt (x : U) : Form U :=
  g.tensor.compl₁₂ (F.back x).toLinearMap (F.back x).toLinearMap

theorem metric_read (x v w : U) :
    F.metricAt g x v w = g.tensor (F.back x v) (F.back x w) := rfl

def causal (x v : U) := 0 ≤ (F.back x v).1 ∧ 0 ≤ F.metricAt g x v v

theorem causal_iff (x v : U) : F.causal g x v ↔ Future (F.back x v) :=
  (g.future_iff _).symm

theorem one_time {x u v : U} (h : F.causal g x u) (p : 0 < F.metricAt g x u u)
    (q : F.metricAt g x u v = 0) (n : v ≠ 0) : F.metricAt g x v v < 0 := by
  have ne : F.back x v ≠ 0 := by
    intro z
    exact n (by rw [← F.onto x v,z,map_zero])
  exact g.oriented.index_one ((F.causal_iff g _ _).mp h) p q ne

/-- Allow finite concatenation. Each piece includes both endpoint
tangents of a differentiable extension. -/
inductive Joined (region : Set U) (test : U → U → Prop) : U → U → Prop
  | segment (c d : ℝ → U)
      (inside : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ region)
      (regular : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt c (d t) t)
      (go : ∀ t ∈ Icc (0:ℝ) 1, test (c t) (d t)) :
      Joined region test (c 0) (c 1)
  | join {x y z} : Joined region test x y → Joined region test y z → Joined region test x z

theorem Joined.agree {region : Set U} {r t : U → U → Prop}
    (eq : ∀ x ∈ region, ∀ v, r x v ↔ t x v) {x y : U} (path : Joined region r x y) :
    Joined region t x y := by
  induction path with
  | segment c d i s h =>
    exact .segment c d i s (fun t ht => (eq _ (i t ht) _).mp (h t ht))
  | join _ _ l r => exact .join l r

variable {G W I O T : Type*} [AddCommGroup G] {S : Survey W I O} {L : U → Lab W}
  {P : U → G → T → Port S} (M : ∀ x : U, Medium (L x) (P x)) (a : U → G →+ V)

def signals (x v : U) :=
  (M x).EventuallyCovers (a x) (F.back x v).1 (F.back x v).2

theorem signal_iff (comp : ∀ x ∈ F.region, Comparable (L x) (P x))
    (sync : ∀ x ∈ F.region, (M x).clock.gauge.Reciprocal)
    (full : ∀ x ∈ F.region, Submodule.span ℝ (range (a x)) = ⊤)
    (size : ∀ x ∈ F.region, ∀ z, ‖a x z‖ = (M x).clock.gauge.radar.time z)
    (x : U) (h : x ∈ F.region) (v : U) :
    F.signals M a x v ↔ F.causal g x v :=
  ((M x).eventual (a x) (comp x h) (sync x h) (full x h) (size x h) _ _).trans
    (F.causal_iff g x v).symm

theorem paths (comp : ∀ x ∈ F.region, Comparable (L x) (P x))
    (sync : ∀ x ∈ F.region, (M x).clock.gauge.Reciprocal)
    (full : ∀ x ∈ F.region, Submodule.span ℝ (range (a x)) = ⊤)
    (size : ∀ x ∈ F.region, ∀ z, ‖a x z‖ = (M x).clock.gauge.radar.time z)
    (x y : U) :
    Joined F.region (F.signals M a) x y ↔ Joined F.region (F.causal g) x y := by
  have eq := F.signal_iff g M a comp sync full size
  exact ⟨Joined.agree eq,Joined.agree fun z hz v => (eq z hz v).symm⟩

end
end Radar.LocalFrame
