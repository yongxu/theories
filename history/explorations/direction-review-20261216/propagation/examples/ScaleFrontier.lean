import NoFrontier
import TransportZero

/-! A continuous geometric coefficient cannot pass through zero
on a connected patch if its reciprocal drives the norm of a
solution of a regular linear system. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set
variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Set U} {B : U → Y} {f : U → ℝ} {P : U → U → Y →L[ℝ] Y} {x y : U}

theorem stay_positive (op : IsOpen S) (conn : IsPreconnected S)
    (obs : ∀ z ∈ S, ContinuousAt f z)
    (reg : ∀ z ∈ S, ∀ v, ContinuousAt (P v) z)
    (sol : ∀ z ∈ S, 0 < f z → DifferentiableAt ℝ B z ∧
      ∀ v, fderiv ℝ B z v = P v z (B z))
    (lower : ∀ z ∈ S, 0 < f z → 1 ≤ ‖B z‖ ^ 2 * f z)
    (i : x ∈ S) (start : 0 < f x) (j : y ∈ S) : 0 < f y := by
  have segment (a b : U) (seg : ∀ z ∈ Icc (0:ℝ) 1, a + z • (b-a) ∈ S)
      (h : 0 < f a) : 0 < f b := by
    let v := b-a
    let c (t : ℝ) := a+t • v
    have d (t : ℝ) : HasDerivAt c v t := by
      simpa [c] using (((hasDerivAt_id' t).smul_const v).const_add a)
    have eq (t) (s : t ∈ Icc (0:ℝ) 1) (p : 0 < (f ∘ c) t) :
        HasDerivAt (B ∘ c) ((P v ∘ c) t ((B ∘ c) t)) t ∧ 1 ≤ ‖(B ∘ c) t‖ ^ 2 * (f ∘ c) t := by
      obtain ⟨smooth,law⟩ := sol (c t) (seg _ s) p
      refine ⟨?_,lower _ (seg _ s) p⟩
      rw [Function.comp_apply,Function.comp_apply,← law v]
      exact smooth.hasFDerivAt.comp_hasDerivAt _ (d t)
    have result := no_frontier
      (fun t s => ((obs (c t) (seg t s)).comp (d t).continuousAt).continuousWithinAt)
      (fun t s => ((reg (c t) (seg t s) v).comp (d t).continuousAt).continuousWithinAt)
      eq (by simpa [c] using h)
    simpa [c,v] using result
  let same (y z : U) := 0 < f y ↔ 0 < f z
  have localEq (a) (r : a ∈ S) : ∀ᶠ t in 𝓝[S] a, same a t := by
    obtain ⟨ε,b,u⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds r)
    have p := Metric.mem_ball_self b (x := a)
    have w := convex_ball a ε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a b)] with t q
    exact ⟨segment a t (fun _ k => u (w.add_smul_sub_mem p q k)),
      segment t a (fun _ k => u (w.add_smul_sub_mem q p k))⟩
  exact (conn.induction₂ same localEq (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) i j).mp start

end
end Radar.Radiation
