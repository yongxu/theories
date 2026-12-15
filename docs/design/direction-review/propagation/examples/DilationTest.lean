import CompareWords

/-! A fixed pair of finite routes can reverse its early
order exactly at algebraic dilations, with a suitable choice of
the pair. For a fixed finite collection only finitely many
dilations are even candidates. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Filter Topology Set Polynomial

def leads (F : ℝ → ℝ) (M : ℝ) (w v : List Bool) :=
  ∀ᶠ t in 𝓝[>] 0, arrivalOf F M w t < arrivalOf F M v t

variable {M s : ℝ} {F G : ℝ → ℝ} {w v : List Bool}
variable (i : 1 < M)

theorem sooner_unique (m : sooner M w v) (n : sooner M v w) : False := by
  rcases m with a|⟨a,b⟩ <;> rcases n with c|⟨c,d⟩
  · exact (lt_asymm a c)
  · exact a.ne c.symm
  · exact c.ne a.symm
  exact lt_asymm b d

include i

theorem stable_order (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s))) (k : off M w v) :
    ∀ᶠ t in 𝓝[>] 0, arrivalOf F M w t < arrivalOf F M v t ↔ sooner M w v := by
  by_cases z : w = v
  · subst v
    exact .of_forall fun _ => iff_of_false (lt_irrefl _) (fun f => sooner_unique f f)
  rcases apart k z with a|a
  · exact (earlier i h a).mono fun _ f => iff_of_true f a
  exact (earlier i h a).mono fun _ f => iff_of_false f.not_gt (sooner_unique a)

theorem status (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s))) (k : off M w v) :
    leads F M w v ↔ sooner M w v := by
  refine ⟨fun l => ?_,earlier i h⟩
  obtain ⟨_,a,b⟩ := ((stable_order i h k).and l).exists
  exact a.mp b

theorem reverse_iff
    (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+(1:ℝ))))
    (g : Tendsto (correctionAt G 1) (𝓝[>] 0) (𝓝 (1+(-1:ℝ)))) :
    (∃ w v, leads F M w v ∧ leads G M v w) ↔ IsAlgebraic ℤ M := by
  constructor
  · rintro ⟨w,v,f,k⟩
    by_contra m
    have a : Transcendental ℤ M := m
    exact sooner_unique ((status i h (generic a)).mp f) ((status i g (generic a)).mp k)
  intro k
  obtain ⟨w,v,a,b,j⟩ := critical i k
  rcases lt_or_gt_of_ne j with l|l
  · exact ⟨w,v,third_order i h a b (by linarith),third_order i g a.symm b.symm (by linarith)⟩
  exact ⟨v,w,third_order i h a.symm b.symm (by linarith),third_order i g a b (by linarith)⟩

omit i in
theorem finite_trial (S : Set (List Bool)) (h : S.Finite) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ M ∉ T, ∀ w ∈ S, ∀ v ∈ S, off M w v := by
  let T := ⋃ w ∈ S, ⋃ v ∈ S, {x : ℝ | ¬off x w v}
  refine ⟨T,h.biUnion (fun w _ => h.biUnion (fun v _ => exceptional w v)),?_⟩
  intro M j w u v k a b
  by_contra z
  exact j (mem_iUnion₂.mpr ⟨w,u,mem_iUnion₂.mpr ⟨v,k,fun f => z (f a b)⟩⟩)

theorem common_window (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s)))
    {S : Set (List Bool)} (l : S.Finite) (o : ∀ w ∈ S, ∀ v ∈ S, off M w v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ, ∀ w ∈ S, ∀ v ∈ S,
       arrivalOf F M w t < arrivalOf F M v t ↔ sooner M w v := by
  have k : ∀ᶠ t in 𝓝[>] 0, ∀ w ∈ S, ∀ v ∈ S,
      arrivalOf F M w t < arrivalOf F M v t ↔ sooner M w v := by
    exact (eventually_all_finite l).mpr fun w u =>
      (eventually_all_finite l).mpr fun v k => stable_order i h (o w u v k)
  obtain ⟨δ,j,m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp k
  exact ⟨δ,j,fun _ i => m i⟩

end
end Radar.Radiation.Signal.Menu
