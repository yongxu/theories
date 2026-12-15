import NineStamps
import Unbent

/-! The first direct return on the explicit cylinder is separated
in time from each of the three logged responses. -/
namespace Radar.Gradiometer.Cylinder
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d B : ℝ} (hd : 0 < d) (hB : 0 < B)

theorem once_around (s : ℝ) :
    Direct (space V).flat.frame p ((central p).pos s)
      (((circle p hd hB).step (Multiplicative.ofAdd (-1))).atPoint
        ((central p).pos (s+2*d))) := by
  let n : Turns := Multiplicative.ofAdd (-1)
  let Q := circle p hd hB
  let r := 2*d+2*d*B
  have pos : 0 < r := by unfold r; positivity
  have eq : (Q.step n).atPoint ((central p).pos (s+2*d)) - (central p).pos s =
      point e 0 r := by
    rw [origin,origin]
    change point e _ _ + point e (2*d*((-1:ℤ):ℝ)) (-(2*d*B)*((-1:ℤ):ℝ)) -
      point e s s = _
    rw [add,sub]
    unfold r
    congr 1 <;> norm_num
    ring
  apply straight_light (Q := Q) (C := central p) (n := n) (mem_univ _) (mem_univ _)
  · rw [eq]
    intro a
    have m := congrArg Prod.fst a
    change (0+r)/2 = (0:ℝ) at m
    linarith
  · rw [eq,causal p]
    exact ⟨le_rfl,pos.le⟩
  · rw [eq,square p,zero_mul]

theorem earliest (s : ℝ) (i : s < t) (a : t < s+2*d) (b : 1 ≤ B)
    (n : Turns) :
    ¬ Direct (space V).flat.frame p ((central p).pos s)
      (((circle p hd hB).step n).atPoint ((central p).pos t)) := by
  by_cases no : n = 1
  · rw [no,(circle p hd hB).id _ (mem_univ _)]
    exact no_direct (C := central p) ((space V).flat_gradient g) (mem_univ _) (mem_univ _) i
  rintro ⟨X,U,h,k,m⟩
  have path : LocalFrame.Joined (space V).flat.region ((space V).flat.frame.causal g)
      (X 0) (X 1) := by
    apply LocalFrame.Joined.segment X (fun v => (space V).flat.frame.vec (X v) (U v))
      (fun _ w => (m _ w).1) (fun _ w => (m _ w).2.2.2.2.1)
    intro r j
    rw [LocalFrame.causal_iff,LocalFrame.retract]
    exact (m _ j).2.1
  rw [h,k] at path
  have f := needed p (A := (space V).flat) path
  rw [origin,origin] at f
  change Future (point e t t + period e d B n - point e s s) at f
  rw [period,add,sub,causal p] at f
  have j : n.toAdd ≠ 0 := fun eq => no (Multiplicative.toAdd.injective eq)
  rcases lt_or_gt_of_ne j with v|v
  · have z : (n.toAdd:ℝ) ≤ -1 := by exact_mod_cast (show n.toAdd ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*d),f.1,a]
  · have z : 1 ≤ (n.toAdd:ℝ) := by exact_mod_cast (show 1 ≤ n.toAdd by omega)
    linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*d*B),
      mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*d),f.2,a]

variable (h : d ∈ Ioo (0:ℝ) 1)
include h

theorem same_times_different_light :
    let T := arrival d
    let t := 2*d-T
    let Q := circle p h.1 (boost_positive h)
    let C := central p
    let R := remote p d (boost_positive h)
    let Y := falling p 0
    let Z := falling p (mirror d)
    Three p Q C R d T ∧
    (First (Y.pos (-T)) Z (-d) ∧ First (Z.pos (-d)) Y 0 ∧ Log Y Z d T) ∧
    (0 < t ∧ t < d) ∧
    (∃ n, Direct (space V).flat.frame p (C.pos (-T)) ((Q.step n).atPoint (C.pos t))) ∧
    ¬ Direct (Ruler.curved p).frame p (Y.pos (-T)) (Y.pos t) := by
  have i := later_than_first h
  have j := sooner h
  have pos := h.1
  have m : 2*d - arrival d ∈ window := by
    constructor <;> linarith [(fits h).2,pi_pos]
  refine ⟨(tuned p h).2.2.1,⟨(prior_at p h).2.1,(prior_at p h).2.2,curved_record p h⟩,
    ⟨by linarith,by linarith⟩,⟨Multiplicative.ofAdd (-1),?_⟩,?_⟩
  · have g := once_around p h.1 (boost_positive h) (-arrival d)
    rw [show -arrival d+2*d=2*d-arrival d by ring] at g
    exact g
  · exact no_direct (C := falling p 0) (Ruler.curved_gradient p)
      (prior_at p h).1 m (by linarith)

end
end Radar.Gradiometer.Cylinder
