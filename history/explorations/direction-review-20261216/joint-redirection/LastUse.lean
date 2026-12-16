import LaterActions

/-!
At the last possible contact a single realized trace need not answer
what two incompatible branches of the continuation could answer.
-/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] {s t : Stock I K} {a d i j : I}

def Quiet (s : Stock I K) := ∀ k, ¬ active s k

theorem oneLeft (h : ∀ k, active s k → k = i) : Quiet s := by
  rintro k ⟨l,m⟩
  exact m.1 ((h k ⟨l,m⟩).trans (h l ⟨k,m.rev⟩).symm)

theorem sizeZero (h : Raw.size s i = 0) : s i = 0 := by
  rw [Raw.size,gain,neg_neg] at h
  funext k
  have b := Finset.single_le_sum (f := fun r => s i r * s i r)
    (fun r _ => mul_self_nonneg _) (Finset.mem_univ k)
  rw [h] at b
  exact mul_self_eq_zero.mp (le_antisymm b (mul_self_nonneg _))

variable [DecidableEq I]

def LastUse (s : Stock I K) := ∀ i j, Meets s i j →
  Quiet (retain s i j) ∧ Quiet (pay s i j)

theorem clears (thin : ∀ k, Raw.size s k ≤ 1) (hit : Meets s i j) :
    retain s i j j = 0 ∧ pay s i j j = 0 := by
  have lt := Raw.spentAt (show Raw.small s from fun k => (thin k).trans (by decide))
    hit.2 (by have := thin i;omega)
  have eq : retain s i j j = 0 := sizeZero (by
    have := Raw.nonneg (retain s i j) j
    have := thin j
    omega)
  exact ⟨eq,by funext k;rw [pay,if_neg hit.1.symm,eq]⟩

theorem lastUse (thin : ∀ k, Raw.size s k ≤ 1)
    (few : ∀ k, active s k → k = a ∨ k = d) : LastUse s := by
  intro i j hit
  have last {k : I} (h : active s k) (notj : k ≠ j) : k = i := by
    have ij := hit.1
    rcases few i ⟨j,hit⟩ with e|e <;> rcases few j ⟨i,hit.rev⟩ with f|f <;>
      rcases few k h with g|g <;> grind
  obtain ⟨l,r⟩ := clears thin hit
  constructor
  · apply oneLeft (i := i)
    intro k on
    apply last (Classical.byContradiction fun off => (staysOut off hit).1 on)
    rintro rfl
    obtain ⟨p,m⟩ := on
    exact no_meeting l p m
  · apply oneLeft (i := i)
    intro k on
    apply last (Classical.byContradiction fun off => (staysOut off hit).2 on)
    rintro rfl
    obtain ⟨p,m⟩ := on
    exact no_meeting r p m

end JointDecision.Field
