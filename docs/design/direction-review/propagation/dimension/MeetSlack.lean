import GuardedCosts

/-! Any table of strict comparisons in the limit admits a finite
realization with a prescribed reserve on each accepted message. -/
namespace Relay.Guard
noncomputable section
open Filter Topology Set Radar.CausalCuts
variable {G J : Type*} [AddCommGroup G]
local notation "Label" => ℤ × G
variable {q : G → ℝ} {c : Gauge G} {b : ℝ}

theorem Tracks.reserve (h : Tracks q c) (b : ℝ) (X Y : Label)
    {yes : Prop} (eq : Under c X Y ↔ yes) :
    ∀ᶠ m : ℕ in atTop, WithSlack q b (m • X) (m • Y) yes := by
  let x := Y.2-X.2
  have l : Tendsto (fun m : ℕ => (q (m • x)+b)/m) atTop (𝓝 (c.time x)) := by
    have t : Tendsto (fun m : ℕ => b/(m:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_div,add_zero] using (h.limit x).add t
  simp only [WithSlack,Prod.smul_snd,Prod.smul_fst,← smul_sub,nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast,← mul_sub]
  by_cases z : yes
  · have a : c.time x < (Y.1:ℝ)-X.1 := eq.mpr z
    filter_upwards [eventually_gt_atTop (0:ℕ),l.eventually (gt_mem_nhds a)] with m p t
    exact ⟨fun _ => (div_lt_iff₀' (Nat.cast_pos.mpr p)).mp t,fun n => (n z).elim⟩
  have a : (Y.1:ℝ)-X.1 ≤ c.time x := not_lt.mp (eq.not.mpr z)
  refine Eventually.of_forall (fun m => ⟨fun t => (z t).elim,fun _ => ?_⟩)
  have u := h.lower (m • x)
  rw [c.copies] at u
  exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg m)).trans u

theorem Tracks.complete [Finite J] (h : Tracks q c) (b : ℝ)
    (a : Allows (Under c) J) : Tested q b J := by
  classical
  obtain ⟨p,e⟩ := a
  choose y k using fun A => (e A).1
  choose z l using fun A => (e A).2
  have r : ∀ᶠ m : ℕ in atTop, ∀ (A : Set J) (i : J),
      WithSlack q b (m • p i) (m • y A) (i ∈ A) ∧
      WithSlack q b (m • z A) (m • p i) (i ∈ A) := by
    simp only [eventually_all]
    exact fun A i => (h.reserve b _ _ (k A i)).and (h.reserve b _ _ (l A i))
  obtain ⟨m,t⟩ := r.exists
  exact ⟨fun i => m • p i,fun A => m • y A,fun A => m • z A,t⟩

theorem Tracks.iff [Finite J] (h : Tracks q c) {d : ℕ} (lag : Ahead q c d) :
    Tested q d J ↔ Allows (Under c) J :=
  ⟨h.sound lag,h.complete d⟩

end
end Relay.Guard
