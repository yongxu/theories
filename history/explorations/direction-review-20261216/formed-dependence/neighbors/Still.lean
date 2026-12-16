import Capacity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

open Finset Intrinsic
noncomputable section
open scoped Classical

namespace Intrinsic.System
variable {S I : Type*} [Fintype S] [Fintype I]

def mixture (p : I → S) (w : I → ℤ) (s : S) := ∑ i, if s = p i then w i else 0

omit [Fintype S] in
theorem coefficient {p : I → S} (inj : Function.Injective p) (w : I → ℤ) (i : I) :
    mixture p w (p i) = w i := by
  unfold mixture
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact if_pos rfl
  · exact fun j _ ne => if_neg (fun h => ne (inj h.symm))

/-- A vanishing signed sum over each predecessor gives a stationary pattern
on terminal alternatives. Neither a metric nor the neighbors are inputs. -/
theorem still (D : System S) (p : I → S) (w : I → ℤ)
    (endpt : ∀ i y, ¬D.step (p i) y)
    (balance : ∀ x, (∑ i, if D.step x (p i) then w i else 0) = 0) :
    D.evolve (mixture p w) = mixture p w := by
  funext a
  have mix : (∑ y, D.kernel a y * mixture p w y) = ∑ i, D.kernel a (p i) * w i := by
    simp only [mixture,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (p i) (mem_univ _),if_pos rfl]
    exact fun y _ ne => by rw [if_neg ne,mul_zero]
  have top (i : I) : count (D.Above a (p i)) = 0 := by
    apply sum_eq_zero
    exact fun y _ => if_neg (fun g => endpt i y g.2)
  rw [evolve,mix]
  suffices ∑ i, D.kernel a (p i) * w i = 0 by rw [this,add_zero]
  simp only [kernel,top,sub_zero]
  simp only [count,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  by_cases e : D.step x a
  · simpa only [Below,e,true_and,ite_mul,one_mul,zero_mul] using balance x
  · simp [Below,e]

end Intrinsic.System

namespace Alternatives.Pattern
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

/-- An arbitrary choice of disjoint pairs to prepare a signed disturbance.
These pairs are not part of the growth or response laws. -/
abbrev Pairs (ι α : Type*) := (ι × Bool) ↪ α

def pick (p : Pairs ι α) (s : ι → Bool) := univ.image fun i => p (i,s i)
def sign (s : ι → Bool) : ℤ := ∏ i, if s i then (-1 : ℤ) else 1
def flip (i : ι) (s : ι → Bool) (j : ι) := if j = i then !(s j) else s j

omit [DecidableEq ι] in
theorem member (p : Pairs ι α) (s : ι → Bool) (i : ι) (b : Bool) :
    p (i,b) ∈ pick p s ↔ s i = b := by
  constructor
  · intro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    obtain ⟨rfl,e⟩ := Prod.mk.inj (p.injective eq)
    exact e
  · rintro rfl
    exact mem_image_of_mem _ (mem_univ i)

omit [DecidableEq ι] in
theorem size (p : Pairs ι α) (s : ι → Bool) : (pick p s).card = Fintype.card ι := by
  have inj : Function.Injective (fun i => p (i,s i)) :=
    fun _ _ e => (Prod.mk.inj (p.injective e)).1
  rw [pick,card_image_of_injective _ inj,card_univ]

theorem opposite (i : ι) (s : ι → Bool) : sign (flip i s) = -sign s := by
  let g (s : ι → Bool) (j : ι) := if s j then (-1 : ℤ) else 1
  have same : ∏ j ∈ univ.erase i, g (flip i s) j = ∏ j ∈ univ.erase i, g s j := by
    apply prod_congr rfl
    intro j m
    simp [g,flip,(mem_erase.mp m).1]
  have e : g (flip i s) i = -g s i := by cases h : s i <;> simp [g,flip,h]
  change ∏ j, g (flip i s) j = -(∏ j, g s j)
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (g s) (mem_univ i),same,e,neg_mul]

variable {k : Nat} (p : Pairs ι α) (r : Fintype.card ι = k+1)

def point (p : Pairs ι α) (r : Fintype.card ι = k+1) (s : ι → Bool) :
    (capacity α k).State := ⟨pick p s,(size p s).trans r |>.le⟩

omit [DecidableEq ι] in
theorem inj : Function.Injective (point p r) := by
  intro s t e
  have eq : pick p s = pick p t := congrArg Subtype.val e
  funext i
  exact (member p s i (t i)).mp (eq.symm ▸ (member p t i (t i)).mpr rfl)

/-- Missing one member leaves exactly two ways to complete a signed choice. -/
theorem balance (x : (capacity α k).State) :
    (∑ s, if (capacity α k).system.step x (point p r s) then sign s else 0) = 0 := by
  let Q (s : ι → Bool) := (capacity α k).system.step x (point p r s)
  by_cases h : ∃ s, Q s
  swap
  · exact sum_eq_zero (fun s _ => if_neg (fun e => h ⟨s,e⟩))
  obtain ⟨s,a,n,g⟩ := h
  change pick p s = insert a x.val at g
  obtain ⟨i,_,e⟩ := mem_image.mp (show a ∈ pick p s by rw [g]; simp)
  subst a
  have avoid (b : Bool) : p (i,b) ∉ x.val := by
    intro m
    have z := (member p s i b).mp (g.symm ▸ mem_insert_of_mem (b := p (i,s i)) m)
    exact n (z.symm ▸ m)
  have toggle (t : ι → Bool) (q : Q t) : Q (flip i t) := by
    obtain ⟨a,na,ga⟩ := q
    change pick p t = insert a x.val at ga
    have eq := (mem_insert.mp (ga ▸ (member p t i (t i)).mpr rfl)).resolve_right (avoid _)
    subst a
    refine ⟨p (i,flip i t i),avoid _,?_⟩
    change pick p (flip i t) = _
    ext b
    constructor
    · intro m
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      by_cases ji : j = i
      · subst j; simp
      rw [show flip i t j = t j from if_neg ji]
      have l : p (j,t j) ∈ insert (p (i,t i)) x.val := ga ▸ (member p t j _).mpr rfl
      exact mem_insert_of_mem ((mem_insert.mp l).resolve_left
        (fun z => ji (Prod.mk.inj (p.injective z)).1))
    · intro m
      rcases mem_insert.mp m with rfl|m
      · exact (member p _ _ _).mpr rfl
      have l : b ∈ pick p t := ga.symm ▸ mem_insert_of_mem m
      obtain ⟨j,_,rfl⟩ := mem_image.mp l
      exact (member p _ _ _).mpr (if_neg (fun z : j = i => by subst j; exact avoid _ m))
  have inv : Function.Involutive (flip i) := by
    intro t
    funext j
    by_cases e : j = i <;> simp [flip,e]
  let f (t : ι → Bool) := if Q t then sign t else 0
  have z : (∑ t, f t) = ∑ t, -f t := by
    apply Fintype.sum_bijective _ inv.bijective
    intro t
    have iff : Q (flip i t) ↔ Q t :=
      ⟨fun h => inv t ▸ toggle _ h,toggle _⟩
    by_cases qt : Q t <;> simp [f,iff,opposite,qt]
  rw [sum_neg_distrib] at z
  change (∑ t, f t) = 0
  omega

def mode := System.mixture (point p r) sign

theorem visible : mode p r (point p r (fun _ => false)) = 1 := by
  rw [mode,System.coefficient (inj p r)]
  simp [sign]

theorem persists [Fintype (capacity α k).State] :
    (capacity α k).system.evolve (mode p r) = mode p r :=
  System.still _ _ _ (fun s => Capacity.terminal (a := point p r s) ((size p s).trans r))
    (balance p r)

include r in
omit [DecidableEq ι] in
theorem separation :
    ((pick p (fun _ => true)) \ (pick p (fun _ => false))).card = k+1 := by
  have eq : pick p (fun _ => true) \ pick p (fun _ => false) = pick p (fun _ => true) := by
    ext a
    rw [mem_sdiff,and_iff_left_iff_imp]
    intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact fun h => Bool.false_ne_true ((member p (fun _ => false) _ _).mp h)
  rw [eq,size,r]

omit [DecidableEq ι] in
/-- Two opposite corners of the same pattern can communicate in exactly
k+1 updates when one is excited on its own. -/
theorem delay [Fintype (capacity α k).State] :
    let s := point p r (fun _ => false)
    let t := point p r (fun _ => true)
    (∀ n < k+1, (capacity α k).system.pulse t n s = 0) ∧
      0 < (capacity α k).system.pulse t (k+1) s := by
  intro s t
  have h : (capacity α k).Same s t := fun i =>
    iff_of_false (Capacity.full (a := s) ((size p _).trans r) i)
      (Capacity.full (a := t) ((size p _).trans r) i)
  have e : (t.val \ s.val).card = k+1 := separation p r
  exact e ▸ ((capacity α k).arrival Capacity.stable s t).1 h

end Alternatives.Pattern
end
