import WhenKnown

/-! Uniform lower bounds on the equal-weight mean over every pair of
short and long signals. The controller can use the signal again when acting. -/
set_option autoImplicit false
namespace InTime
open Composite JointDecision.Attempts LateRead
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {S : Type}

def separated (short long : Set S) : Prop := ∀ s, s ∈ short → s ∉ long

def feasible (d : Two G) (short long : Set S) (k r : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : S → Fixed Y) (f g : S → Y → Plan G),
    ∀ s ∈ short, ∀ t ∈ long, r ≤ mixed d (M s) (M t) k (f s) (g t)

open Classical in
theorem signalValue (fr : d.Free) (short long : Set S) (hs : short.Nonempty) (hl : long.Nonempty)
    {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    IsGreatest {r | feasible d short long k r}
      (if separated short long then informed k else optimum k) := by
  by_cases hsep : separated short long
  · rw [if_pos hsep]
    constructor
    · obtain ⟨f, g, hfg⟩ := earlyExact fr k
      refine ⟨Fin 3, inferInstance, fun s => if s ∈ short then meter true else meter false,
        fun _ => f, fun _ => g, ?_⟩
      intro s hs' t ht'
      have hnt : t ∉ short := fun ht => hsep t ht ht'
      simp only [if_pos hs', if_neg hnt]
      exact hfg.ge
    · rintro r ⟨Y, inst, M, f, g, h⟩
      obtain ⟨s, hs'⟩ := hs
      obtain ⟨t, ht'⟩ := hl
      exact le_trans (h s hs' t ht') (earlyUpper fr (M s) (M t) lo hi (f s) (g t))
  · rw [if_neg hsep]
    constructor
    · obtain ⟨f, g, hfg⟩ := lateExact fr lo hi
      exact ⟨Bool, inferInstance, fun _ => project far, fun _ => f, fun _ => g, fun _ _ _ _ => hfg.ge⟩
    · rintro r ⟨Y, inst, M, f, g, h⟩
      obtain ⟨s, hs', hl'⟩ : ∃ s, s ∈ short ∧ s ∈ long :=
        Classical.byContradiction fun hc => hsep fun s hs' hl' => hc ⟨s, hs', hl'⟩
      exact le_trans (h s hs' s hl') (lateUpper fr (M s) lo hi (f s) (g s))

open Classical in
theorem gainFromSignal (fr : d.Free) (short long : Set S) (hs : short.Nonempty) (hl : long.Nonempty)
    {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    (∃ r, feasible d short long k r ∧ optimum k < r) ↔ 0 < k ∧ separated short long := by
  have hval := signalValue fr short long hs hl lo hi
  constructor
  · rintro ⟨r, hfeas, hgt⟩
    have h := lt_of_lt_of_le hgt (hval.2 hfeas)
    by_cases hsep : separated short long
    · rw [if_pos hsep] at h
      exact ⟨(gainIff lo).1 h, hsep⟩
    · rw [if_neg hsep] at h
      exact (lt_irrefl _ h).elim
  · rintro ⟨hk, hsep⟩
    have hinf := hval.1
    rw [if_pos hsep] at hinf
    exact ⟨informed k, hinf, (gainIff lo).2 hk⟩

end
end InTime
