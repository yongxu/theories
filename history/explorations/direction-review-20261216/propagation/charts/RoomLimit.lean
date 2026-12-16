import OrderDimension
import ConeBounds

/-! An endpoint experiment in a chart equipped with the norm
distance. Move just the receiving endpoint anywhere in a small
ball. All cells must tolerate the same radius r while staying
within K*r of the starting point. No coordinates, tangent frame
or velocity of the moving events occur in the test. -/
namespace Radar.CausalCuts
open Filter Set Topology
variable {U : Type*} [PseudoMetricSpace U]

def Cell (R : U → U → Prop) (x : U) (K r : ℝ) (u v : U) (yes : Prop) :=
  dist u x < K*r ∧ dist v x < K*r ∧ R x u ∧ R x v ∧
  ∀ w, dist w v < r → (R u w ↔ yes)

def Rooms (R : U → U → Prop) (x : U) (K r : ℝ) (I : Type*) :=
  ∃ p : I → U, ∀ A : Set I, ∃ y z, ∀ i,
    Cell R x K r (p i) y (i ∈ A) ∧ Cell R x K r z (p i) (i ∈ A)

def LocalTest (R : U → U → Prop) (x : U) (I : Type*) :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ r in 𝓝[>] (0:ℝ), Rooms R x K r I

def LocalExact (R : U → U → Prop) (x : U) (n : ℕ) :=
  LocalTest R x (Fin n) ∧ ¬LocalTest R x (Fin (n+1))

end Radar.CausalCuts

/-! Flatten two nearby endpoints with a common error budget.
There is no bound on the number of segments or choices of paths. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

def FitsWindow (F : LocalFrame U (W)) (g : Metric V) (x : U) (K a r : ℝ) :=
  ∀ u v, dist u x < K*r → dist v x < K*r →
    (F.Reaches g x u → F.Reaches g u v → -(a*r) ≤ slack (F.back x (v-u))) ∧
    (a*r ≤ slack (F.back x (v-u)) → F.Reaches g u v)

theorem Tight.windows (short : F.Tight g) (i : x ∈ F.region)
    {K a : ℝ} (k : 0 < K) (p : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), F.FitsWindow g x K a r := by
  let C := 1 + ‖F.back x‖ * (2*K)
  have cp : 0 < C := by unfold C; positivity
  let b := a/C
  have bp : 0 < b := div_pos p cp
  obtain ⟨e,j,t⟩ := inner_path i g bp
  obtain ⟨f,l,w⟩ := Metric.mem_nhds_iff.mp (short.outer i bp)
  have tend : Tendsto (fun r : ℝ => K*r) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => K*r) := by fun_prop
    simpa using (c.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,tend.eventually (gt_mem_nhds j),
    tend.eventually (gt_mem_nhds l)] with r rp m n
  intro u v s h
  have bound : b*‖F.back x (v-u)‖ ≤ a*r := by
    have z : ‖v-u‖ ≤ 2*K*r := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right v u x]
    have q : ‖F.back x (v-u)‖ ≤ C*r := by
      apply ((F.back x).le_opNorm _).trans
      unfold C
      linarith [mul_le_mul_of_nonneg_left z (norm_nonneg (F.back x)),show 0 < r from rp]
    have q' := mul_le_mul_of_nonneg_left q bp.le
    rwa [← mul_assoc,show b*C = a from div_mul_cancel₀ _ cp.ne'] at q'
  refine ⟨fun q y => (neg_le_neg bound).trans ?_,fun q => ?_⟩
  · exact (w (Metric.mem_ball.mpr (h.trans n))) u q y
  exact t u (Metric.mem_ball.mpr (s.trans m)) v (Metric.mem_ball.mpr (h.trans m)) (bound.trans q)

end
end Radar.LocalFrame

/-! A common tolerance on the arrival event removes the
zero-margin ambiguity even when all labels change with scale. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts

omit [NormedSpace ℝ U] in
theorem wider {K r : ℝ} (p : 0 < r) (u : dist y x < K*r) :
    dist y x < (K+1)*r := by linarith

omit [NormedSpace ℝ U] in
theorem around {K r : ℝ} (u : dist y x < K*r) (v : dist z y < r) :
    dist z x < (K+1)*r := by linarith [dist_triangle z y x]

theorem FitsWindow.read {K r a : ℝ} (pr : 0 < r) (pa : 0 < a)
    (step : a*‖F.vec x (1,0)‖ < 1)
    (t : F.FitsWindow g x (K+1) (a/2) r)
    {yes : Prop} (q : Cell (F.Reaches g) x K r u v yes) :
    Early (F.back x u) (F.back x v) ↔ yes := by
  obtain ⟨l,d,o,_,s⟩ := q
  let τ := a*r
  let e := F.vec x (1,0)
  have h : 0 < a*r := mul_pos pa pr
  have small : ‖τ • e‖ < r := by
    rw [norm_smul_of_nonneg h.le]
    unfold e
    linarith [mul_lt_mul_of_pos_right step pr]
  have advance : dist (v + τ • e) v < r := by simpa [dist_eq_norm] using small
  have retard : dist (v + (-τ) • e) v < r := by simpa [dist_eq_norm] using small
  have write (b : ℝ) : slack (F.back x (v + b • e - u)) =
      lead (F.back x u) (F.back x v) + b := by
    rw [show v + b • e - u = (v-u)+b • e by abel,map_add,map_smul,map_sub]
    unfold e
    rw [F.retract,slack_move,slack_lead]
  rw [Early]
  constructor
  · intro b
    apply (s _ advance).mp
    apply (t _ _ (wider pr l) (around d advance)).2
    rw [write]
    unfold τ
    linarith
  intro b
  have w := (t _ _ (wider pr l) (around d retard)).1 o ((s _ retard).mpr b)
  rw [write] at w
  unfold τ at w
  linarith

end
end Radar.LocalFrame

/-! Any arbitrarily small robust incidence table fits the
single tangent order. Nothing is assumed about convergence of the labels. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts

theorem Tight.flat_table {I : Type*} [Finite I] (short : F.Tight g) (i : x ∈ F.region)
    (room : LocalTest (F.Reaches g) x I) : Allows (Flat (V := V)) I := by
  obtain ⟨K,k,t⟩ := room
  let a := (1+‖F.vec x (1,0)‖)⁻¹
  have p : 0 < a := by unfold a; positivity
  have s : a*‖F.vec x (1,0)‖ < 1 := by
    unfold a
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have d := short.windows i (show 0 < K+1 by linarith) (half_pos p)
  obtain ⟨r,h,w,rp⟩ := (t.and_eventually (d.and self_mem_nhdsWithin)).exists
  obtain ⟨e,A⟩ := h
  apply convention.mp
  refine ⟨fun j => F.back x (e j),?_⟩
  intro T
  obtain ⟨y,z,f⟩ := A T
  exact ⟨⟨F.back x y,fun j => w.read rp p s (f j).1⟩,
    ⟨F.back x z,fun j => w.read rp p s (f j).2⟩⟩

end
end Radar.LocalFrame
