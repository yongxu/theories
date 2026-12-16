import Frontier

/-!
# CutDemand: Simultaneous Ready-Layer Extension from Joint Frontier Records

Given a downward-closed cut `A` on a diagram `D : Diagram P N` and a local relational
formation law `R : Law P V` — with no finiteness, single-root reachability,
well-foundedness, determinacy, or nonemptiness assumptions on `V`, `N`, or port types
`P` — this module characterizes when an arbitrary set `U` of ready nodes can start
simultaneously above `A` directly in terms of the joint frontier invariant
`jointLower R (D.atCut ha R)`.

- `D.Ready A n` holds when `n` lies outside `A` while every immediate prerequisite
  `D.src n i` already belongs to `A`, so each port `i` maps into `D.Frontier A`
  (`D.sources h i`).
- `D.Admits R x n` asserts that `n` is ready at `A` and that `R` permits at least one
  output at `n` from the frontier inputs `fun i => x (D.sources h i)`.
- `D.ready_closed ha hr` shows that adjoining any set `U` of ready nodes to a closed
  cut `A` yields a downward-closed cut `fun n => A n ∨ U n`.
- `D.admits_of_simulates` transfers `D.Admits R x n` to `D.Admits R y n` along any
  local forward simulation `B` of `R` matching `x` with `y` across `D.Frontier A`.
- `D.add_set_iff` proves that `A ∪ U` admits a realized frontier tuple under `R` if and
  only if a **single** joint frontier tuple `x` in `jointLower R (D.atCut ha R)`
  simultaneously satisfies `D.Admits R x n` for every `n` in `U`. Individual feasibility
  of each `n ∈ U` separately (`∀ n, U n → ∃ x, jointLower R (D.atCut ha R) x ∧ D.Admits R x n`)
  does not suffice for joint feasibility: all demands in `U` must be met by the same
  tuple `x` (hence transferred along a single simulation to a single realized tuple in
  `D.atCut ha R`).
- `D.add_one_iff` specializes `D.add_set_iff` to a single node `U := fun m => m = n`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S V N : Type u} {P : S → Type u}

/-- Node `n` is ready at cut `A` when `n` is not yet in `A` while all of its immediate
prerequisites already lie in `A`. -/
def Ready (D : Diagram P N) (A : N → Prop) (n : N) : Prop :=
  ¬ A n ∧ ∀ i, A (D.src n i)

/-- Every immediate prerequisite port of a ready node `n` lies in `D.Frontier A`. -/
def sources (D : Diagram P N) {A : N → Prop} {n : N} (h : D.Ready A n)
    (i : P (D.op n)) : D.Frontier A :=
  ⟨D.src n i, h.2 i, n, h.1, i, rfl⟩

/-- Frontier tuple `x` admits ready node `n` under `R` when `R` permits at least one
output at `n` from the frontier values at `D.sources h`. -/
def Admits (D : Diagram P N) (R : Law P V) {A : N → Prop}
    (x : D.Frontier A → V) (n : N) : Prop :=
  ∃ h : D.Ready A n, ∃ v, R (D.op n) (fun i => x (D.sources h i)) v

/-- Adjoining any set `U` of nodes ready at a closed cut `A` produces a closed cut
`fun n => A n ∨ U n`. -/
theorem ready_closed (D : Diagram P N) {A U : N → Prop}
    (ha : D.Closed A) (hr : ∀ n, U n → D.Ready A n) :
    D.Closed (fun n => A n ∨ U n) := by
  intro n hn i
  cases hn with
  | inl hA => exact Or.inl (ha n hA i)
  | inr hU => exact Or.inl ((hr n hU).2 i)

/-- A local simulation `B` of `R` matching `x` with `y` pointwise on `D.Frontier A`
preserves single-step admissibility at every node `n`. -/
theorem admits_of_simulates (D : Diagram P N) {R : Law P V} {A : N → Prop}
    {B : V → V → Prop} (hB : Simulates R R B) {x y : D.Frontier A → V}
    (hxy : ∀ j, B (x j) (y j)) {n : N} (hx : D.Admits R x n) :
    D.Admits R y n := by
  rcases hx with ⟨h, v, hv⟩
  rcases hB (D.op n) (fun i => x (D.sources h i)) (fun i => y (D.sources h i)) v hv
    (fun i => hxy (D.sources h i)) with ⟨w, hw, _⟩
  exact ⟨h, w, hw⟩

/-- Splice an assignment `f` on `A` with an assignment `g` on `U` into an assignment on
`{n // A n ∨ U n}`. -/
private noncomputable def spliceVal {A U : N → Prop}
    (f : {n // A n} → V) (g : {n // U n} → V) (n : {n // A n ∨ U n}) : V :=
  open Classical in
  if hA : A n.val then
    f ⟨n.val, hA⟩
  else
    g ⟨n.val, Or.elim n.property (fun h => False.elim (hA h)) id⟩

private theorem spliceVal_of_A {A U : N → Prop}
    (f : {n // A n} → V) (g : {n // U n} → V)
    (n : {n // A n ∨ U n}) (hA : A n.val) :
    spliceVal f g n = f ⟨n.val, hA⟩ := by
  unfold spliceVal
  rewrite [dif_pos hA]
  rfl

private theorem spliceVal_of_not_A {A U : N → Prop}
    (f : {n // A n} → V) (g : {n // U n} → V)
    (n : {n // A n ∨ U n}) (hA : ¬ A n.val) (hU : U n.val) :
    spliceVal f g n = g ⟨n.val, hU⟩ := by
  unfold spliceVal
  rewrite [dif_neg hA]
  rfl

/-- Simultaneous extension criterion for a ready set `U` above a closed cut `A`:
`A ∪ U` is realizable under `R` iff a single joint frontier tuple `x` in
`jointLower R (D.atCut ha R)` simultaneously admits every node in `U`. -/
theorem add_set_iff (D : Diagram P N) {A U : N → Prop}
    (ha : D.Closed A) (R : Law P V) (hr : ∀ n, U n → D.Ready A n) :
    (∃ y, D.atCut (D.ready_closed ha hr) R y) ↔
      ∃ x, jointLower R (D.atCut ha R) x ∧ ∀ n, U n → D.Admits R x n := by
  constructor
  · rintro ⟨_, f, hf, _⟩
    let x : D.Frontier A → V := fun j => f ⟨j.val, Or.inl j.property.1⟩
    have hx : D.atCut ha R x :=
      ⟨fun n => f ⟨n.val, Or.inl n.property⟩,
        fun n => hf ⟨n.val, Or.inl n.property⟩,
        fun _ => rfl⟩
    refine ⟨x, ⟨x, hx, fun _ _ _ h => h⟩, fun n hn => ?_⟩
    exact ⟨hr n hn, f ⟨n, Or.inr hn⟩, hf ⟨n, Or.inr hn⟩⟩
  · rintro ⟨x, hx, hadm⟩
    rcases (jointLower_iff R (D.atCut ha R) x).mp hx with ⟨y0, hy0, B, hB, hxy0⟩
    have hadm0 :
        ∀ n : {n // U n},
          ∃ v, R (D.op n.val) (fun i => y0 (D.sources (hr n.val n.property) i)) v := by
      intro n
      rcases D.admits_of_simulates hB hxy0 (hadm n.val n.property) with ⟨_, v, hv⟩
      exact ⟨v, hv⟩
    rcases hy0 with ⟨f, hf, hy0f⟩
    rcases Classical.axiomOfChoice hadm0 with ⟨g, hg⟩
    refine ⟨fun j => spliceVal f g ⟨j.val, j.property.1⟩, spliceVal f g, ?_, fun _ => rfl⟩
    intro n
    refine Or.elim n.property (fun hA => ?_) (fun hU => ?_)
    · have hargs :
          (fun i => spliceVal f g ⟨D.src n.val i, D.ready_closed ha hr n.val n.property i⟩) =
            fun i => f ⟨D.src n.val i, ha n.val hA i⟩ :=
        funext fun i => spliceVal_of_A f g
          ⟨D.src n.val i, D.ready_closed ha hr n.val n.property i⟩ (ha n.val hA i)
      rw [hargs, spliceVal_of_A f g n hA]
      exact hf ⟨n.val, hA⟩
    · have hargs :
          (fun i => spliceVal f g ⟨D.src n.val i, D.ready_closed ha hr n.val n.property i⟩) =
            fun i => y0 (D.sources (hr n.val hU) i) :=
        funext fun i =>
          (spliceVal_of_A f g
            ⟨D.src n.val i, D.ready_closed ha hr n.val n.property i⟩ ((hr n.val hU).2 i)).trans
            (hy0f (D.sources (hr n.val hU) i)).symm
      rw [hargs, spliceVal_of_not_A f g n (hr n.val hU).1 hU]
      exact hg ⟨n.val, hU⟩

/-- Single-node specialization of `add_set_iff`: node `n` is ready at `A` and `A ∪ {n}`
admits a realized cut tuple under `R` iff some tuple `x` in `jointLower R (D.atCut ha R)`
admits `n`. -/
theorem add_one_iff (D : Diagram P N) {A : N → Prop}
    (ha : D.Closed A) (R : Law P V) (n : N) :
    ((D.Ready A n) ∧ (∃ hc : D.Closed (fun m => A m ∨ m = n), ∃ y, D.atCut hc R y)) ↔
      (∃ x, jointLower R (D.atCut ha R) x ∧ D.Admits R x n) := by
  constructor
  · rintro ⟨hready, _, y, hy⟩
    have hr : ∀ m, m = n → D.Ready A m := by
      intro m hm
      rw [hm]
      exact hready
    rcases (D.add_set_iff (U := fun m => m = n) ha R hr).mp ⟨y, hy⟩ with ⟨x, hx, hadm⟩
    exact ⟨x, hx, hadm n rfl⟩
  · rintro ⟨x, hx, ⟨hready, v, hv⟩⟩
    have hr : ∀ m, m = n → D.Ready A m := by
      intro m hm
      rw [hm]
      exact hready
    refine ⟨hready, D.ready_closed (U := fun m => m = n) ha hr, ?_⟩
    refine (D.add_set_iff (U := fun m => m = n) ha R hr).mpr ⟨x, hx, ?_⟩
    intro m hm
    rw [hm]
    exact ⟨hready, v, hv⟩

end Intrinsic.Formation.Diagram
