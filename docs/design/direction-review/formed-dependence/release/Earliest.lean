import InitialLimit
import Remnant

namespace Release
open Matrix Finset Equiv
noncomputable section
variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype V] {s t : Net I V}

omit [DecidableEq I] in
theorem no_null (all : AllPairs s) (size : 3 ≤ Fintype.card V)
    {w : V → ℝ} (p : BalancedAt s w) : w = 0 := by
  have eq {a b : V} (ne : a ≠ b) : w a + w b = 0 := by
    obtain ⟨i,h⟩ := all a b ne
    have e := p i
    rcases h with h|h <;> rw [h] at e <;> dsimp at e <;> linarith
  funext a
  have big : 1 < (univ.erase a).card := by
    rw [card_erase_of_mem (mem_univ a),card_univ]; omega
  obtain ⟨b,m,c,q,ne⟩ := one_lt_card.mp big
  change w a = 0
  linarith [eq (mem_erase.mp m).1,eq (mem_erase.mp q).1,eq ne]

theorem early {n : Nat} (v : Valid s) (all : AllPairs s) (size : 4 ≤ Fintype.card V)
    (path : Run s n t) (short : n < 2) {w : V → ℝ} (p : BalancedAt t w) : w = 0 := by
  cases path with
  | start => exact no_null all (by omega) p
  | @step n t r i j =>
    obtain rfl : n = 0 := by omega
    cases r
    apply no_null all (by omega)
    intro k
    by_cases e : k = i
    · subst k
      by_contra off
      apply blocked v all size i
      apply lone (u := w)
      · rw [read s v]; exact off
      · intro j' h
        rw [only s i j w j' h,dark (v.meet_valid i j) p]; rfl
    · have h := p k
      rwa [away _ e] at h

theorem delay {n : Nat} (v : Valid s) (all : AllPairs s) (size : 4 ≤ Fintype.card V)
    (path : Run s n t) {i j : I} (h : More (table t) (table (meet t i j))) : 2 ≤ n := by
  by_contra! short
  obtain ⟨_,w,p,nz⟩ := (criterion (path.valid v) _ _).mp h
  have eq := early v all size path short p
  rw [eq] at nz
  exact nz (zero_add _)

end
namespace Example
noncomputable section

/-- A pure common action is possible after a *single* encounter.
It does not preserve the whole old output set. -/
theorem earlier : Pure first (table first *ᵥ (-drive)) (swap 1 3) := by
  have val : table first *ᵥ (-drive) = Pi.single 5 1 := by
    funext i
    rw [read first (valid.meet_valid _ _)]
    by_cases e : i = 5
    · subst i
      rw [Pi.single_eq_same]
      change -(drive 1) + -(drive 3) = 1
      norm_num [drive,w,show (1:V) ≠ 2 by decide,show (3:V) ≠ 0 by decide,show (3:V) ≠ 2 by decide]
    · have z := quiet_at i
      rw [show ready = meet first 5 2 from rfl,away _ e] at z
      rw [Pi.single_eq_of_ne e]
      simp only [drive,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
      linarith
  rw [val]
  exact emits first 5

theorem first_not_more : ¬More (table seed) (table first) := by
  intro h
  have d := delay valid full (by decide) .start (i := 4) (j := 1) h
  omega

/-- The two lower bounds are attained along a single history. -/
theorem timing :
    (∀ n (u : V → ℝ) g, ¬Pure seed (Return.update^[n] (table seed) *ᵥ u) g) ∧
    Pure first (table first *ᵥ (-drive)) (swap 1 3) ∧
    (∀ {n t}, Run seed n t → ∀ i j, More (table t) (table (meet t i j)) → 2 ≤ n) ∧
    (Run seed 2 ready ∧ More (table ready) (table openRow)) :=
  ⟨cannot_start valid full (by unfold Once; decide) (by decide),earlier,
   fun path _ _ => delay valid full (by decide) path,prepare_run,extra⟩

end
end Example
end Release
