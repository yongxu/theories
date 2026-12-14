import Detour

namespace Release
open Matrix Equiv
noncomputable section
variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype V]

def More (B C : Matrix I V ℝ) :=
  (∀ y, Can B y → Can C y) ∧ ∃ y, Can C y ∧ ¬Can B y

variable {B C : Matrix I V ℝ} {s : Net I V} {i j : I}

omit [DecidableEq V] in
theorem lone {u : V → ℝ} (nz : (B *ᵥ u) i ≠ 0)
    (z : ∀ k, k ≠ i → (B *ᵥ u) k = 0) : Single B i := by
  refine ⟨((B *ᵥ u) i)⁻¹ • u,?_⟩
  rw [mulVec_smul]
  funext k
  by_cases ne : k = i
  · subst k
    simp [nz]
  · simp [z k ne,Pi.single_eq_of_ne ne]

omit [DecidableEq V] in
theorem more_iff (e : SameElse B C i) : More B C ↔ Single C i ∧ ¬Single B i := by
  constructor
  · rintro ⟨keep,⟨_,⟨u,rfl⟩,no⟩⟩
    obtain ⟨v,h⟩ := keep _ ⟨u,rfl⟩
    have yes : Single C i := by
      apply lone (u := u-v)
      · rw [mulVec_sub,h,Pi.sub_apply,sub_ne_zero]
        intro eq
        apply no
        refine ⟨u,?_⟩
        funext k
        by_cases ne : k = i
        · subst k; exact eq.symm
        · exact e _ _ ne
      · intro k ne
        rw [mulVec_sub,h,Pi.sub_apply,e u k ne,sub_self]
    exact ⟨yes,(gain_iff e yes).mp ⟨_,⟨u,rfl⟩,no⟩⟩
  · rintro ⟨yes,no⟩
    refine ⟨?_,⟨_,yes,no⟩⟩
    rintro _ ⟨u,rfl⟩
    exact (exact_outputs e yes _).mpr ⟨u,fun _ _ => rfl⟩

omit [Fintype V] in
/-- Any nonzero response of a formerly null input must involve an old
endpoint with nonzero weight. This follows from the carrier's own row. -/
theorem endpoint {w : V → ℝ} (p : BalancedAt s w)
    (live : w (meet s i j i).1 + w (meet s i j i).2 ≠ 0) :
    w (s i).1 ≠ 0 := by
  intro z
  have transfer (x : V) (zero : w x = 0) : w (op s j x) = 0 := by
    simp only [op,swap_apply_def]
    split
    · next a => rw [a] at zero; linarith [p j]
    · split
      · next a => rw [a] at zero; linarith [p j]
      · exact zero
  apply live
  rw [here]
  exact add_eq_zero_iff_eq_neg.mpr (by
    dsimp only
    rw [transfer _ z,transfer (s i).2 (by linarith [p i]),neg_zero])

/-- No coloring or preparatory path is assumed in this equivalence.
It concerns strict inclusion of the two sets of achievable outputs. -/
theorem criterion (v : Valid s) (i j : I) :
    More (table s) (table (meet s i j)) ↔
      Bypass s i ∧ ∃ w, BalancedAt s w ∧
        w (meet s i j i).1 + w (meet s i j i).2 ≠ 0 := by
  have helper {w : V → ℝ} (p : BalancedAt s w)
      (nz : w (meet s i j i).1 + w (meet s i j i).2 ≠ 0) :
      Single (table s) i ↔ ¬Bypass s i := by
    let z := fun x => (w (s i).1)⁻¹ * w x
    have h : BalancedAt s z := by
      intro k
      simp only [z,← mul_add,p k,mul_zero]
    exact single_iff v h (inv_mul_cancel₀ (endpoint p nz))
  rw [more_iff (only s i j)]
  constructor
  · rintro ⟨⟨w,h⟩,no⟩
    have rest (k : I) (ne : k ≠ i) : (table s *ᵥ w) k = 0 := by
      rw [only s i j w k ne,h,Pi.single_eq_of_ne ne]
    have z : (table s *ᵥ w) i = 0 := by
      by_contra p
      exact no (lone p rest)
    have p : BalancedAt s w := by
      intro k
      rw [← read s v]
      exact (eq_or_ne k i).elim (fun a => a.symm ▸ z) (rest k)
    have nz : w (meet s i j i).1 + w (meet s i j i).2 ≠ 0 := by
      rw [← read _ (v.meet_valid i j),h,Pi.single_eq_same]; norm_num
    exact ⟨Classical.byContradiction fun n => no ((helper p nz).mpr n),w,p,nz⟩
  · rintro ⟨path,w,p,nz⟩
    refine ⟨lone (u := w) ?_ ?_,fun g => (helper p nz).mp g path⟩
    · rw [read _ (v.meet_valid i j)]; exact nz
    · intro k ne; rw [← only s i j w k ne,dark v p]; rfl

end
end Release
