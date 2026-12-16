import Loop

/-! A new output is tested against *every* old preparation, keeping input
and output sets fixed. No rank calculation or choice of basis is needed. -/
namespace Release
open Matrix
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype V]

def Can (B : Matrix I V ℝ) (y : I → ℝ) := ∃ u, B *ᵥ u = y
def Single (B : Matrix I V ℝ) (i : I) := Can B (Pi.single i 1)
def SameElse (B C : Matrix I V ℝ) (i : I) :=
  ∀ u : V → ℝ, ∀ k, k ≠ i → (B *ᵥ u) k = (C *ᵥ u) k

variable {B C : Matrix I V ℝ} {i : I}

theorem set_one (can : Single C i) (u : V → ℝ) (x : ℝ) :
    Can C (Function.update (C *ᵥ u) i x) := by
  obtain ⟨v,h⟩ := can
  refine ⟨u + (x - (C *ᵥ u) i) • v,?_⟩
  rw [mulVec_add,mulVec_smul,h]
  funext k
  by_cases e : k = i
  · subst k; simp
  · simp [e,Pi.single_eq_of_ne]

/-- A reachable isolated output is enough to add an arbitrary independent
coordinate. Conversely there is no change in what the other rows can do. -/
theorem exact_outputs (same : SameElse B C i) (can : Single C i) (y : I → ℝ) :
    Can C y ↔ ∃ u : V → ℝ, ∀ k, k ≠ i → (B *ᵥ u) k = y k := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,same u⟩
  · rintro ⟨u,h⟩
    have eq : Function.update (C *ᵥ u) i (y i) = y := by
      funext k
      by_cases m : k = i
      · subst k; simp
      · rw [Function.update_of_ne m,← same u k m,h k m]
    exact eq ▸ set_one can u (y i)

theorem gain_iff (same : SameElse B C i) (can : Single C i) :
    (∃ y, Can C y ∧ ¬Can B y) ↔ ¬Single B i := by
  constructor
  · rintro ⟨y,g,h⟩ old
    apply h
    exact (exact_outputs (B := B) (fun _ _ _ => rfl) old y).mpr
      ((exact_outputs same can y).mp g)
  · exact fun h => ⟨_,can,h⟩

variable [Fintype I]

omit [DecidableEq I] in
/-- This remains an obstruction even if an arbitrary number of the old
self-updates and arbitrary real inputs are allowed. -/
theorem original_only (B : Matrix I V ℝ) (n : Nat) (y : I → ℝ) :
    Can (Return.update^[n] B) y → Can B y := by
  induction n with
  | zero => exact id
  | succ n ih =>
    rintro ⟨u,rfl⟩
    apply ih
    let A := Return.update^[n] B
    refine ⟨(3/2:ℝ) • u - (1/4:ℝ) • ((Aᵀ * A) *ᵥ u),?_⟩
    rw [Function.iterate_succ_apply' Return.update n,Return.raw,sub_mulVec,smul_mulVec,
      smul_mulVec,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_mulVec]

omit [DecidableEq I] in
theorem quiet (B : Matrix I V ℝ) {u : V → ℝ} (zero : B *ᵥ u = 0) (n : Nat) :
    (Return.update^[n] B) *ᵥ u = 0 := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    rw [Function.iterate_succ_apply',Return.loss,ih,mulVec_zero,smul_zero]

/-- The previously unavailable output enters the actual earlier update. -/
theorem receive {u : V → ℝ} {w : ℝ} (sent : C *ᵥ u = Pi.single i w)
    {k : I} (ne : k ≠ i) :
    (Return.update C *ᵥ u) k = -Return.response C k i * w / 2 := by
  rw [Return.update,sub_mulVec,smul_mulVec,smul_mulVec,← mulVec_mulVec,sent,mulVec_single]
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.single_eq_of_ne ne,smul_eq_mul]
  change (3/2:ℝ) * 0 - 1/2 * (Return.response C k i * w) = _
  ring

end
end Release
