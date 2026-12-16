import AmountPrice
import Mathlib.Data.Finset.Max

/-!
For fixed total n+1, keep only the cuts actually used by admissible
thresholds. Losing A instead of B reflects a cut across the allocation
interval. No assumption of contiguity of the menu.
-/
namespace ThresholdMenu

open SharedYield Dao.Core.Observation
open Support (Mask present)
open NamedRecovery (Notice)

variable {n : Nat}

def question (s : Mask) (T : Nat → Prop)
    (c : Notice Bool × Mask × Subtype T) (i : Fin n) :=
  c.2.2.val ≤ value s i c.1 c.2.1

/-- The start (allocation index zero) plus boundaries distinguished
by either single withdrawal. Zero is counted only if Fin n is inhabited. -/
def cut (T : Nat → Prop) (i : Fin n) :=
  i.val = 0 ∨ T (i.val+1) ∨ T (n+1-i.val)

def sameSide (T : Nat → Prop) (i j : Fin n) :=
  ∀ b : Fin n, cut T b → (b ≤ i ↔ b ≤ j)

theorem side (s : Mask) (T : Nat → Prop) (i j : Fin n) :
    (∀ c, question s T c i ↔ question s T c j) ↔ sameSide T i j := by
  constructor
  · intro h b hit
    rcases hit with z|a|a
    · omega
    · have eq := h (id,s,⟨b.val+1,a⟩)
      simp only [question,withdrawB] at eq
      omega
    · have other (x : Fin n) : value s x (!·) s = n-x.val := by
        rw [amount,if_pos ((Support.presentIff s s).mpr (fun _ e => e)),share]
        simp
      have eq := h ((!·),s,⟨n+1-b.val,a⟩)
      simp only [question,other] at eq
      omega
  · rintro h ⟨d,x,k,hk⟩
    simp only [question,amount,share]
    have a : k ≤ i.val + 1 ↔ k ≤ j.val + 1 := by
      by_cases inside : 2 ≤ k ∧ k ≤ n
      · have ok : T (k - 1 + 1) := by rwa [show k - 1 + 1 = k by omega]
        have eq := h ⟨k-1,by omega⟩ (Or.inr (Or.inl ok))
        change (k-1 ≤ i.val ↔ k-1 ≤ j.val) at eq
        omega
      · omega
    have b : k ≤ n - i.val ↔ k ≤ n - j.val := by
      by_cases inside : 2 ≤ k ∧ k ≤ n
      · have ok : T (n+1-(n+1-k)) := by rwa [show n+1-(n+1-k) = k by omega]
        have eq := h ⟨n+1-k,by omega⟩ (Or.inr (Or.inr ok))
        change (n+1-k ≤ i.val ↔ n+1-k ≤ j.val) at eq
        omega
      · omega
    cases d false <;> cases d true <;> cases present s x <;> simp <;> omega

variable (T : Nat → Prop) [DecidablePred T]

instance : DecidablePred (cut (n := n) T) := fun i => by unfold cut; infer_instance

def candidates (i : Fin n) := Finset.univ.filter (fun b => cut T b ∧ b ≤ i)

theorem populated (i : Fin n) : (candidates T i).Nonempty :=
  ⟨⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Or.inl rfl,by show 0 ≤ i.val; exact Nat.zero_le _⟩⟩

def label (i : Fin n) : Subtype (cut T : Fin n → Prop) :=
  ⟨(candidates T i).max' (populated T i),
    (Finset.mem_filter.mp (Finset.max'_mem (candidates T i) (populated T i))).2.1⟩

theorem below (i : Fin n) : (label T i).val ≤ i :=
  (Finset.mem_filter.mp (Finset.max'_mem (candidates T i) (populated T i))).2.2

theorem range (i b : Fin n) (h : cut T b) : b ≤ (label T i).val ↔ b ≤ i :=
  ⟨fun e => le_trans e (below T i),fun e =>
    Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,e⟩)⟩

theorem all (n : Nat) : Function.Surjective (label (n := n) T) := by
  intro b
  exact ⟨b.val,Subtype.ext (le_antisymm (below T b.val)
    ((range T b.val b.val b.property).mpr (le_refl _)))⟩

theorem represents (i j : Fin n) : sameSide T i j ↔ label T i = label T j := by
  constructor
  · intro h
    apply Subtype.ext
    apply le_antisymm
    · exact (range T j _ (label T i).property).mpr
        ((h _ (label T i).property).mp (below T i))
    · exact (range T i _ (label T j).property).mpr
        ((h _ (label T j).property).mpr (below T j))
  · intro eq b hit
    rw [← range T i b hit,← range T j b hit,eq]

theorem price (s whole : Mask) (n : Nat) (M : Type) [Fintype M] :
    (∃ say : Fin n → M, ExactSummary (question s T) (AmountPrice.report s whole say)) ↔
      Fintype.card (Subtype (cut T : Fin n → Prop)) ≤ Fintype.card M := by
  simp only [AmountPrice.noHelp]
  apply Revocable.alphabet _ _ (all T n)
  intro say
  refine (WenBridges.ExactSummaryIffFibers.daoFromWen _ _ _ _ say).trans ?_
  exact ⟨fun h x y e => (represents T x y).mp ((side s T x y).mp (h x y e)),
         fun h x y e => (side s T x y).mpr ((represents T x y).mpr (h x y e))⟩

#print axioms side
#print axioms range
#print axioms all
#print axioms represents
#print axioms price

end ThresholdMenu
