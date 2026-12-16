import Consequences
import WhenKnown

/-! One fixed read. Can a high average also leave the long case
solvable on every positive-probability branch? -/
set_option autoImplicit false
namespace InTime
open Composite JointDecision.Attempts LateRead Finset
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {Y : Type} [Fintype Y]

/-- If an outcome excludes a pure input, its visible vector is forced.
This includes outcomes of zero mass. -/
private theorem forced (M : Fixed Y) (o : Y) (i : Fin 3)
    (miss : chances M 1 o i = 0) :
    x (M.E o) = -a (M.E o) * (phase i).x ∧
    y (M.E o) = -a (M.E o) * (phase i).y := by
  let E := M.E o
  have norm : x E ^ 2 + y E ^ 2 ≤ a E ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ x E ^ 2 + y E ^ 2 by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (radial E (M.psd o)) 2
  rw [chances, probForm, one_mul, dot] at miss
  let v := phase i
  have bound : (x E + a E * v.x)^2 + (y E + a E * v.y)^2 ≤ 0 := by
    change a E + (x E * v.x + y E * v.y) = 0 at miss
    linarith only [norm, congrArg (a E * ·) miss, congrArg (a E ^ 2 * ·) v.circle]
  have zero := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (le_antisymm bound (by positivity))
  exact ⟨by linarith only [sq_eq_zero_iff.mp zero.1],
    by linarith only [sq_eq_zero_iff.mp zero.2]⟩

/-- The best surviving weight is bounded by 8/5 times the effect mass,
regardless of which of the three inputs was excluded. -/
private theorem maxAfterExclusion (M : Fixed Y) (o : Y)
    (small : (possible M 1 o).card ≤ 2) (j : Fin 3) :
    chances M 1 o j ≤ 8/5 * a (M.E o) := by
  have omitted : ∃ i, i ∉ possible M 1 o := by
    by_contra! h
    rw [eq_univ_of_forall h] at small
    norm_num at small
  obtain ⟨i, miss⟩ := omitted
  rw [possibleIff] at miss
  obtain ⟨hx, hy⟩ := forced M o i (le_antisymm (le_of_not_gt miss)
    (LateRead.nonneg _ (M.psd o) _ zero_le_one le_rfl))
  have pos := (abs_nonneg _).trans (LateRead.support _ (M.psd o) horizontal)
  rw [chances, probForm, dot, hx, hy]
  fin_cases i <;> fin_cases j <;>
    norm_num [phase, Matrix.cons_val_two, port, ContactRepair.mark, AfterLoss.alone] <;>
    linarith only [pos]

/-- Charge three slots for the hearing and lag for the read. The long
deadline leaves two attempts. The short one leaves a single attempt. -/
theorem shortBound (fr : d.Free) (M : Fixed Y) (lag : Nat)
    (ok : inTime d M 1 (3 + lag + 2) (fun _ => lag)) (f : Y → Plan G) :
    score d M 1 1 f ≤ 8/15 := by
  have h := envelope fr M zero_le_one le_rfl true f (fun o => 8/5 * a (M.E o))
    (fun o => maxAfterExclusion M o ((slack fr M 1 lag 2).mp ok o))
  rw [← mul_sum, show ∑ o, a (M.E o) = 1 from totalMass M ContactEcho.bath] at h
  norm_num [slots] at h
  exact h

/-- The long script itself must work, not merely some other script
using the same meter. -/
def coversTwo (d : Two G) (M : Fixed Y) (k : ℝ) (g : Y → Plan G) :=
  ∀ o i, 0 < chances M k o i → reacts d powers 2 (history i) (g o)

theorem timely (fr : d.Free) (M : Fixed Y) {k : ℝ} (g : Y → Plan G)
    (safe : coversTwo d M k g) (lag : Nat) :
    inTime d M k (3 + lag + 2) (fun _ => lag) := by
  rw [slack fr]
  intro o
  apply le_trans _ (capacity fr _ (g o))
  exact card_le_card fun i hi => (winIff ..).mpr (safe o i ((possibleIff ..).mp hi))

theorem guardedBound (fr : d.Free) (M : Fixed Y) (f g : Y → Plan G)
    (safe : coversTwo d M 1 g) : mixed d M M 1 f g ≤ 23/30 := by
  have h := shortBound fr M 1 (timely fr M g safe 1) f
  have u := knownUpper fr M zero_le_one le_rfl false g
  norm_num [slots] at u
  unfold mixed
  linarith

theorem guardedExact (fr : d.Free) :
    ∃ f g, coversTwo d (meter false) 1 g ∧
      score d (meter false) 1 1 f = 8/15 ∧
      mixed d (meter false) (meter false) 1 f g = 23/30 := by
  obtain ⟨g, hit, two⟩ := knownExact fr 1 false
  obtain ⟨f, _, one⟩ := execute fr (meter false) 1 true ![1, 0, 0]
  norm_num [slots, column, chances, excludeTable, Fin.sum_univ_three, Matrix.cons_val_two] at one
  norm_num [slots] at two
  refine ⟨f, g, ?_, one, ?_⟩
  · intro o i pos
    rw [← winIff, show wins d 2 (g o) = targets false o from hit o]
    have mem := (possibleIff ..).mpr pos
    rw [exclude] at mem
    exact mem
  · unfold mixed
    rw [one, two]
    norm_num

theorem costOfGuarantee : (23:ℝ)/30 < optimum 1 := by
  unfold optimum
  have : (2:ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5:ℝ)]
  linarith

end
end InTime
