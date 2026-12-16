import IntegratedComparison

/-!
Even a single finite tree with no shared non-leaf result can witness
the need for a given multiple. Occurrences of a named input are still
pinned to the same value. No constant is supplied.
-/
set_option autoImplicit false
namespace JointDecision.Field.Currents.FiniteTest
open Intrinsic.Formation

abbrev Test := Tree (NamedPorts Port Bool)
def leaf (i : Bool) : Test := .node (.inl i) fun i => nomatch i
def takeOne (r : Result) (a b : Test) : Test :=
  .node (.inr r) fun i => if (show Bool from i) then a else b

def start (i : Bool) : ℕ → Test
  | 0 => leaf i
  | n+1 => takeOne .left (start i n) (leaf (!i))

def untilTie (i : Bool) (n : ℕ) := takeOne .still (start i n) (leaf (!i))

variable {f : Bool → ℤ} {z : ℤ} {i : Bool} {n : ℕ}

theorem atLeaf : Builds (pins rule f) (leaf i) z ↔ z = f i := by
  unfold leaf
  rw [builds_empty_ports _ (fun j => nomatch j)]
  rfl

theorem atDifference (a : Test) (r : Result) :
    Builds (pins rule f) (takeOne r a (leaf i)) z ↔
    Builds (pins rule f) a (z + f i) ∧ shows r z := by
  rw [takeOne,Builds]
  constructor
  · rintro ⟨v,⟨val,sign⟩,kids⟩
    have d : v false = f i := atLeaf.mp (kids false)
    have e : v true = z + f i := by change z = v true - v false at val;omega
    exact ⟨e ▸ (show Builds (pins rule f) a (v true) from kids true),sign⟩
  · rintro ⟨b,s⟩
    refine ⟨inputs (z+f i) (f i),⟨(add_sub_cancel_right _ _).symm,s⟩,?_⟩
    rintro (_|_)
    · exact atLeaf.mpr rfl
    · exact b

theorem remaining (h : Builds (pins rule f) (start i n) z) :
    f i = z + n*f (!i) ∧ (n ≠ 0 → 0 < z) := by
  induction n generalizing z with
  | zero => simp [start,atLeaf] at h; simp [h]
  | succ n ih =>
    rw [start,atDifference] at h
    refine ⟨?_,fun _ => h.2⟩
    rw [(ih h.1).1,Nat.cast_succ];ring

theorem first (eq : f (!i) = 1) (pos : 0 < z) (h : f i = z + n) :
    Builds (pins rule f) (start i n) z := by
  induction n generalizing z with
  | zero => rw [start,atLeaf];omega
  | succ n ih =>
    rw [start,atDifference]
    exact ⟨ih (by omega) (by omega),pos⟩

theorem works (n : ℕ) (i : Bool) :
    ∃ f, Possible (pins rule f) (untilTie i n) := by
  let f : Bool → ℤ := fun j => if j = i then n+1 else 1
  have e : f (!i) = 1 := by cases i <;> simp [f]
  have a : f i = n+1 := by simp [f]
  refine ⟨f,0,?_⟩
  rw [untilTie,atDifference]
  exact ⟨first e (by omega) (by omega),rfl⟩

theorem needs (h : Possible (pins rule f) (untilTie i n)) :
    ∃ c : ℤ, 0 < c ∧ f i - f (!i) = c * n := by
  obtain ⟨z,h⟩ := h
  rw [untilTie,atDifference] at h
  have eq : z = 0 := h.2
  have res := remaining h.1
  by_cases zero : n = 0
  · subst n; simp at res; exact ⟨1,by decide,by simp [res,eq]⟩
  exact ⟨f (!i),by have := res.2 zero;omega,by rw [res.1,eq];ring⟩

end JointDecision.Field.Currents.FiniteTest
