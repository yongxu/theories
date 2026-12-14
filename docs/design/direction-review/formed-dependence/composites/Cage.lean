import Follow
import Mathlib.Data.Finset.Powerset

/-! With a period, every history stays in the same bounded set, even
if a scheduler can name arbitrary elements of an infinite ambient group. -/
namespace Composite.Two
open Finset
variable {G : Type*} [Group G] {d : Two G} {m : Nat}

theorem period_of_repeat (rep : ¬d.Free) : ∃ k : Nat, 0 < k ∧ d.r^k = 1 := by
  have sub {i j : Nat} (lt : i < j) (eq : d.r^i = d.r^j) :
      ∃ k : Nat, 0 < k ∧ d.r^k = 1 := by
    refine ⟨j-i,by omega,?_⟩
    apply mul_left_cancel (a := d.r^i)
    rw [← pow_add,Nat.add_sub_of_le lt.le,mul_one,eq]
  unfold Free Function.Injective at rep
  push Not at rep
  obtain ⟨i,j,eq,ne⟩ := rep
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact sub lt eq
  · exact sub lt eq.symm

def word (d : Two G) (z : G) := ∃ i : Nat, z = d.r^i ∨ z = d.f i

variable (pos : 0 < m) (period : d.r^m = 1)
include period in
theorem reduce (i : Nat) : d.r^i = d.r^(i%m) := by
  conv_lhs => rw [← Nat.mod_add_div i m,pow_add,pow_mul,period,one_pow,mul_one]

include period pos in
theorem product {x y : G} (hx : d.word x) (hy : d.word y) : d.word (x*y) := by
  obtain ⟨i,h⟩ := hx
  obtain ⟨j,g⟩ := hy
  have inv : (d.r^j)⁻¹ = d.r^(m-j%m) := by
    apply inv_eq_of_mul_eq_one_right
    rw [reduce period j,← pow_add,Nat.add_sub_of_le (Nat.mod_lt j pos).le,period]
  rcases h with rfl|rfl <;> rcases g with rfl|rfl
  · exact ⟨i+j,Or.inl (pow_add _ _ _).symm⟩
  · exact ⟨i+j,Or.inr (by rw [f,f,pow_add,mul_assoc])⟩
  · exact ⟨i+(m-j%m),Or.inr (by rw [f,mul_assoc,reverse_power,inv,f,pow_add,mul_assoc])⟩
  · refine ⟨i+(m-j%m),Or.inl ?_⟩
    rw [f,f,mul_assoc,← mul_assoc d.a,reverse_power,inv,mul_assoc _ d.a d.a,d.aa,mul_one,pow_add]

variable [DecidableEq G]

def cage (d : Two G) (m : Nat) :=
  (range m).image (fun i => d.r^i) ∪ (range m).image d.f

theorem cage_size (d : Two G) (m : Nat) : (d.cage m).card ≤ 2*m := by
  rw [cage,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le))

include period pos in
theorem confined (L : Script G) : run d.seed L ⊆ d.cage m := by
  have closed (s : State G) (a : ∀ z ∈ s, d.word z) :
      ∀ z ∈ run s L, d.word z := by
    induction L generalizing s with
    | nil => exact a
    | cons pair L ih =>
      obtain ⟨x,y⟩ := pair
      apply ih
      intro z h
      rw [step] at h
      split at h
      · next on =>
        by_cases eq : z = x*y
        · rw [eq]; exact product pos period (a x on.1) (a y on.2.1)
        · exact a _ ((other _ eq).mp h)
      · exact a _ h
  have init : ∀ z ∈ d.seed, d.word z := by
    simp only [seed,mem_insert,mem_singleton]
    rintro _ (rfl|rfl)
    · exact ⟨0,Or.inr d.zero.symm⟩
    · exact ⟨1,Or.inr d.one.symm⟩
  intro z h
  obtain ⟨i,e⟩ := closed d.seed init z h
  have ix : i%m ∈ range m := mem_range.mpr (Nat.mod_lt _ pos)
  rcases e with rfl|rfl
  · exact mem_union_left _ (mem_image.mpr ⟨_,ix,(reduce period i).symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,ix,by rw [f,f,← reduce period i]⟩)

include period pos in
theorem bound (L : Script G) : (run d.seed L).card ≤ 2*m :=
  (card_le_card (confined pos period L)).trans (cage_size d m)

theorem infinite_of_all {view : State G → Nat → Prop}
    (all : ∀ n, d.Carries view n) : d.Free := by
  by_contra rep
  obtain ⟨k,p,e⟩ := period_of_repeat rep
  obtain ⟨L,_,_,size,_⟩ := all (2*k) (fun _ => false)
  have := bound p e L
  omega

theorem unlimited : (∀ n, d.Carries d.can_cut n) ↔ d.Free :=
  ⟨infinite_of_all,fun fr => fr.carries_cut⟩

theorem unbounded_scan : (∀ n, d.Carries d.reading n) ↔ d.Free :=
  ⟨infinite_of_all,fun fr => fr.carries⟩

include period pos in
/-- In the periodic case even the exact states lie in one finite
family, for all scripts and all readouts, without cost restrictions. -/
theorem finite_states : ∃ K : Finset (State G), K.card ≤ 2^(2*m) ∧
    ∀ L, run d.seed L ∈ K := by
  refine ⟨(d.cage m).powerset,?_,fun L => mem_powerset.mpr (confined pos period L)⟩
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (cage_size d m)

end Composite.Two
