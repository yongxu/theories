import TwoDeliveries
import MissingEvidence

/-! Partial reports and material differences can substitute for
each other. The controller is handed the surviving reports but
NOT the tag denoting whether the additional product is present.
All actual dependence on that product is through trial contacts. -/
set_option autoImplicit false
namespace JointDecision.Hidden.Delivery
open Composite Finset Attempts InTime.Missing
universe u v w x
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n : ℕ} {W : Type v} {I : Type w} {V : Type x}

def available (tag result : W → Bool) (see : W → I → V) (allow : (I → Prop) → Prop)
    (n : ℕ) :=
  (∀ w l, allow l → cost (tag w) ≤ n) ∧
  (∀ w v, tag w = tag v → result w ≠ result v →
    ∀ l, allow l → ∃ i, ¬ l i ∧ see w i ≠ see v i)

def able (d : Two G) (P : Finset ℕ) (i j n : ℕ)
    (tag result : W → Bool) (see : W → I → V) (allow : (I → Prop) → Prop) :=
  possible see allow fun w tree => finish (givenStock d P i j (tag w)) n tree =
    want d P i j (result w)

def safely (d : Two G) (P : Finset ℕ) (i j n : ℕ)
    (tag result : W → Bool) (see : W → I → V) (allow : (I → Prop) → Prop) :=
  possible see allow fun w tree => leavesOnly d.a (givenStock d P i j (tag w))
    (want d P i j (result w)) n tree

theorem weaker {tag result : W → Bool} {see : W → I → V} {allow : (I → Prop) → Prop}
    (ok : safely d P i j n tag result see allow) : able d P i j n tag result see allow := by
  obtain ⟨f,works⟩ := ok
  exact ⟨f,fun w l hl => (works w l hl).1⟩

variable (fr : d.Free) (ne : i ≠ j)
include fr ne

theorem requireBoth {tag result : W → Bool} {see : W → I → V} {allow : (I → Prop) → Prop}
    (ok : able d P i j n tag result see allow) : available tag result see allow n := by
  classical
  obtain ⟨f,works⟩ := ok
  refine ⟨fun w l hl => necessary fr ne _ _ (works w l hl),?_⟩
  intro w v sameStock diff l valid
  by_contra! failure
  have eq := InTime.Missing.same.mpr (show l = l ∧ ∀ i, ¬l i → see w i = see v i from
    ⟨rfl,failure⟩)
  have left := works w l valid
  dsimp only at left
  rw [sameStock,eq] at left
  exact diff (distinctResults fr ne (left.symm.trans (works v l valid)))

variable (mi : i ∈ P) (mj : j ∈ P) (g : gap P i j)
include mi mj g

theorem useBoth {tag result : W → Bool} {see : W → I → V} {allow : (I → Prop) → Prop}
    (ok : available tag result see allow n) : safely d P i j n tag result see allow := by
  classical
  letI : Nonempty (Plan G) := ⟨.stop⟩
  unfold safely
  rw [commonAction]
  intro w l valid
  let sameView (v : W) := ∀ i, ¬l i → see w i = see v i
  let goal (b : Bool) := decide (∃ u, sameView u ∧ tag u = b ∧ result u = true)
  have correct (v : W) (visible : sameView v) : goal (tag v) = result v := by
    cases e : result v
    · apply decide_eq_false
      rintro ⟨u,old,same,ru⟩
      obtain ⟨k,live,different⟩ := ok.2 u v same (by rw [ru,e];decide) l valid
      exact different ((old k live).symm.trans (visible k live))
    exact decide_eq_true ⟨v,visible,rfl,e⟩
  by_cases time : 2 ≤ n
  · obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    obtain ⟨tree,yes⟩ := anyPair fr ne g mi mj (goal true) (goal false) m
    refine ⟨tree,fun v hv => ?_⟩
    rw [← correct v hv]
    have e (b : Bool) : (if b then goal true else goal false) = goal b := by cases b <;> rfl
    simpa only [e] using yes (tag v)
  have allPlain (v : W) : tag v = false := by
    cases e : tag v
    · rfl
    have h := ok.1 v l valid
    rw [e] at h
    exact (time h).elim
  have b := ok.1 w l valid
  rw [allPlain] at b
  change 1 ≤ n at b
  have n1 : n = 1 := by omega
  subst n
  obtain ⟨tree,yes⟩ := plain fr ne g (goal false) 0
  refine ⟨tree,fun v hv => ?_⟩
  rw [← correct v hv,allPlain]
  exact yes

theorem combined (tag result : W → Bool) (see : W → I → V) (allow : (I → Prop) → Prop)
    (n : ℕ) :
    (able d P i j n tag result see allow ↔ available tag result see allow n) ∧
    (safely d P i j n tag result see allow ↔ available tag result see allow n) :=
  ⟨⟨requireBoth fr ne,fun h => weaker (useBoth fr ne mi mj g h)⟩,
   ⟨fun h => requireBoth fr ne (weaker h),useBoth fr ne mi mj g⟩⟩

end JointDecision.Hidden.Delivery
