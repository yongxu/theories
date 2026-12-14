import LastCall
import Meter

/-! Score actual terminal states. For each outcome we can optimize over
one index to attempt, or one index to omit, even with adaptive feedback. -/
set_option autoImplicit false
namespace InTime
open JointDecision.Attempts Composite LateRead Finset
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {Y : Type} [Fintype Y]

def chances (M : Fixed Y) (k : ℝ) (o : Y) (i : Fin 3) :=
  prob k (M.E o) (phase i)

/-- Histories have prior 1/3. A plan can depend on the reported outcome,
and subsequent choices on success/failure of each encounter. -/
def score (d : Two G) (M : Fixed Y) (k : ℝ) (m : Nat) (act : Y → Plan G) :=
  (∑ o, ∑ i ∈ wins d m (act o), chances M k o i) / 3

def slots (pick : Bool) : Nat := if pick then 1 else 2
def targets (pick : Bool) (j : Fin 3) : Finset (Fin 3) :=
  if pick then {j} else univ.erase j

theorem fits (pick : Bool) (j : Fin 3) : (targets pick j).card = slots pick := by
  cases pick <;> simp [targets, slots]

private theorem pad (pick : Bool) (S : Finset (Fin 3)) (b : S.card ≤ slots pick) :
    ∃ j, S ⊆ targets pick j := by
  cases pick
  · have miss : ∃ j, j ∉ S := by
      by_contra! h
      have eq : S = univ := eq_univ_of_forall h
      simp [eq, slots] at b
    obtain ⟨j, hj⟩ := miss
    refine ⟨j, fun i hi => mem_erase.mpr ⟨?_, mem_univ _⟩⟩
    exact fun e => hj (e ▸ hi)
  · exact card_le_one_iff_subset_singleton.mp b

def column (M : Fixed Y) (k : ℝ) (pick : Bool) (o : Y) (j : Fin 3) :=
  if pick then chances M k o j else (∑ i, chances M k o i) - chances M k o j

theorem columnEq (M : Fixed Y) (k : ℝ) (pick : Bool) (o : Y) (j : Fin 3) :
    (∑ i ∈ targets pick j, chances M k o i) = column M k pick o j := by
  cases pick
  · exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ j))
  · exact sum_singleton _ _

/-- Every response rule expressed as a choice of lists has an implementation.
The implementation is correct for all histories, including those of zero weight. -/
theorem execute (fr : d.Free) (M : Fixed Y) (k : ℝ) (pick : Bool) (choose : Y → Fin 3) :
    ∃ act : Y → Plan G, (∀ o, wins d (slots pick) (act o) = targets pick (choose o)) ∧
      score d M k (slots pick) act = (∑ o, column M k pick o (choose o)) / 3 := by
  choose act ok using fun o => implement fr _ _ (fits pick (choose o)).le
  refine ⟨act, ok, ?_⟩
  simp_rw [score, ok, columnEq]

theorem envelope (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (pick : Bool) (act : Y → Plan G) (bound : Y → ℝ)
    (cap : ∀ o j, column M k pick o j ≤ bound o) :
    score d M k (slots pick) act ≤ (∑ o, bound o) / 3 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro o _
  obtain ⟨j, sub⟩ := pad pick _ (capacity fr _ (act o))
  refine le_trans ?_ (cap o j)
  rw [← columnEq]
  exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ => LateRead.nonneg _ (M.psd o) _ lo hi

theorem total (M : Fixed Y) (k : ℝ) : ∑ o, ∑ i, chances M k o i = 3 := by
  rw [sum_comm]
  simp [chances, totalProb]

private def cap (M : Fixed Y) (k : ℝ) (pick : Bool) (o : Y) :=
  if pick then (1+k)*a (M.E o) else (∑ i, chances M k o i) - (1-k)*a (M.E o)

/-- No restriction on the finite number of outcomes or the feedback trees. -/
theorem knownUpper (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (pick : Bool) (act : Y → Plan G) :
    score d M k (slots pick) act ≤ ((slots pick : ℝ) + k) / 3 := by
  have b (o : Y) (j : Fin 3) : column M k pick o j ≤ cap M k pick o := by
    obtain ⟨l, r⟩ := abs_le.mp (LateRead.support _ (M.psd o) (phase j))
    cases pick <;> simp only [column, cap, Bool.false_eq_true, if_false, if_true]
    · apply sub_le_sub_left
      rw [chances, probForm]
      linarith only [mul_le_mul_of_nonneg_left l lo]
    · rw [chances, probForm]
      linarith only [mul_le_mul_of_nonneg_left r lo]
  apply le_trans (envelope fr M lo hi pick act _ b)
  have norm : (∑ o, a (M.E o)) = 1 := totalMass M ContactEcho.bath
  cases pick <;> simp only [cap, slots, Bool.false_eq_true, if_false, if_true,
    sum_sub_distrib, ← mul_sum, total, norm] <;> norm_num
  linarith

theorem knownExact (fr : d.Free) (k : ℝ) (pick : Bool) :
    ∃ act : Fin 3 → Plan G, (∀ o, wins d (slots pick) (act o) = targets pick o) ∧
      score d (meter pick) k (slots pick) act = ((slots pick : ℝ) + k) / 3 := by
  obtain ⟨act, ok, eq⟩ := execute fr (meter pick) k pick id
  refine ⟨act, ok, eq.trans ?_⟩
  have diag (o : Fin 3) : chances (meter pick) k o o =
      weight o * (1 + (if pick then k else -k)) := diagonal pick k o
  unfold column
  simp only [id, diag]
  cases pick <;> simp only [slots, Bool.false_eq_true, if_false, if_true,
    sum_sub_distrib, ← sum_mul, total, weights] <;> push_cast <;> ring

end
end InTime
