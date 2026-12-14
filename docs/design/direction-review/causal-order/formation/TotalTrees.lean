import Wiring

/-!
# TotalTrees: One-Value Completion Preserving Diagram Sharing Constraints

Given an unfolding diagram `W : Diagram P M` with unfolding `w : M → Tree P`,
`W.treeCompletion w : Law P (Option M)` adjoins a single extra value `none` to
the node carrier `M`:

- On `some m`, a step is permitted exactly when all input ports carry `some (f i)`
  and `W.incidence a f m` holds, so `some m` builds precisely `w m`
  (`builds_treeCompletion_some`).
- On `none`, a step is permitted whenever the inputs do not simultaneously align
  with `some (f i)` for a node `m` whose unfolding is `Tree.node a (fun i => w (f i))`,
  so `none` builds precisely the trees outside the image of `w`
  (`builds_treeCompletion_none`).

Consequently, this specific relational law makes every formation tree possible
(`possible_treeCompletion`), while on any unfolding diagram `D` whose node
unfoldings are all possible under `W.incidence`, feasibility under
`W.treeCompletion w` remains equivalent to `D.MapsTo W`
(`feasible_treeCompletion_iff`), preserving all original sharing constraints.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S : Type u} {P : S → Type u} {M N : Type u}

/-- One-value completion of `W.incidence` on `Option M`: `some m` retains the
exact incidence steps of `W`, while `none` is allowed whenever the inputs are
not all `some (f i)` assembling the unfolding `w m` of some node `m`. -/
def treeCompletion (W : Diagram P M) (w : M → Tree P) : Law P (Option M)
  | a, g, some m =>
      ∃ f : P a → M, g = (fun i => some (f i)) ∧ W.incidence a f m
  | a, g, none =>
      ¬ ∃ (f : P a → M) (m : M), g = (fun i => some (f i)) ∧ Tree.node a (fun i => w (f i)) = w m

private theorem builds_treeCompletion_some_iff_incidence (W : Diagram P M) (w : M → Tree P)
    (t : Tree P) (m : M) :
    Builds (W.treeCompletion w) t (some m) ↔ Builds W.incidence t m := by
  induction t generalizing m with
  | node a f ih =>
    rw [builds_node, builds_node]
    constructor
    · rintro ⟨g, hstep, hkids⟩
      rw [treeCompletion] at hstep
      rcases hstep with ⟨k, rfl, hinc⟩
      exact ⟨k, hinc, fun i => (ih i (k i)).mp (hkids i)⟩
    · rintro ⟨k, hinc, hkids⟩
      refine ⟨fun i => some (k i), ?_, fun i => (ih i (k i)).mpr (hkids i)⟩
      rw [treeCompletion]
      exact ⟨k, rfl, hinc⟩

/-- Under `W.treeCompletion w`, `some m` builds a tree `t` if and only if `t` is
the unfolding `w m`. -/
theorem builds_treeCompletion_some (W : Diagram P M) {w : M → Tree P} (hw : W.Unfolds w)
    (t : Tree P) (m : M) :
    Builds (W.treeCompletion w) t (some m) ↔ t = w m :=
  (builds_treeCompletion_some_iff_incidence W w t m).trans (W.builds_incidence_iff hw t m)

private theorem builds_treeCompletion_none_and_possible (W : Diagram P M) {w : M → Tree P}
    (hw : W.Unfolds w) (t : Tree P) :
    (Builds (W.treeCompletion w) t none ↔ ¬ ∃ m, t = w m) ∧ Possible (W.treeCompletion w) t := by
  induction t with
  | node a f ih =>
    have hnone :
        Builds (W.treeCompletion w) (.node a f) none ↔ ¬ ∃ m, Tree.node a f = w m := by
      rw [builds_node]
      constructor
      · rintro ⟨g, hstep, hkids⟩ ⟨m, hm⟩
        rw [treeCompletion] at hstep
        have hsome : ∀ i, ∃ k : M, g i = some k := by
          intro i
          generalize hgi : g i = v
          cases v with
          | none =>
            have hfi : ∃ k, f i = w k :=
              (W.possible_incidence_iff hw (f i)).mp
                (hereditary_possible W.incidence
                  ((W.possible_incidence_iff hw (.node a f)).mpr ⟨m, hm⟩) i)
            have hkid : Builds (W.treeCompletion w) (f i) none :=
              (congrArg (Builds (W.treeCompletion w) (f i)) hgi).mp (hkids i)
            exact False.elim (((ih i).1.mp hkid) hfi)
          | some k =>
            exact ⟨k, rfl⟩
        rcases Classical.axiomOfChoice hsome with ⟨k, hk⟩
        have hf : (fun i => w (k i)) = f := funext fun i =>
          ((W.builds_treeCompletion_some hw (f i) (k i)).mp
            ((congrArg (Builds (W.treeCompletion w) (f i)) (hk i)).mp (hkids i))).symm
        exact hstep ⟨k, m, funext hk, (congrArg (Tree.node a) hf).trans hm⟩
      · intro hnot
        have hpos : ∀ i, ∃ v, Builds (W.treeCompletion w) (f i) v := fun i => (ih i).2
        rcases Classical.axiomOfChoice hpos with ⟨g, hkids⟩
        refine ⟨g, ?_, hkids⟩
        rw [treeCompletion]
        rintro ⟨k, m, rfl, hnode⟩
        have hf : f = fun i => w (k i) := funext fun i =>
          (W.builds_treeCompletion_some hw (f i) (k i)).mp (hkids i)
        exact hnot ⟨m, (congrArg (Tree.node a) hf).trans hnode⟩
    refine ⟨hnone, ?_⟩
    cases Classical.em (∃ m, Tree.node a f = w m) with
    | inl h =>
      rcases h with ⟨m, hm⟩
      exact ⟨some m, (W.builds_treeCompletion_some hw (.node a f) m).mpr hm⟩
    | inr h =>
      exact ⟨none, hnone.mpr h⟩

/-- Under `W.treeCompletion w`, `none` builds a tree `t` if and only if `t` is
not the unfolding of any node in `W`. -/
theorem builds_treeCompletion_none (W : Diagram P M) {w : M → Tree P} (hw : W.Unfolds w)
    (t : Tree P) :
    Builds (W.treeCompletion w) t none ↔ ¬ ∃ m, t = w m :=
  (builds_treeCompletion_none_and_possible W hw t).1

/-- Every formation tree is possible under `W.treeCompletion w`. -/
theorem possible_treeCompletion (W : Diagram P M) {w : M → Tree P} (hw : W.Unfolds w)
    (t : Tree P) :
    Possible (W.treeCompletion w) t :=
  (builds_treeCompletion_none_and_possible W hw t).2

/-- On any unfolding diagram `D` whose node unfoldings are all possible under
`W.incidence`, feasibility under `W.treeCompletion w` coincides with `D.MapsTo W`. -/
theorem feasible_treeCompletion_iff (W : Diagram P M) {w : M → Tree P} (hw : W.Unfolds w)
    (D : Diagram P N) {s : N → Tree P} (hs : D.Unfolds s)
    (hrep : ∀ n, Possible W.incidence (s n)) :
    D.Feasible (W.treeCompletion w) ↔ D.MapsTo W := by
  constructor
  · rintro ⟨v, hv⟩
    have hsome : ∀ n, ∃ m : M, v n = some m := by
      intro n
      generalize hvn : v n = u
      cases u with
      | none =>
        have hbuild : Builds (W.treeCompletion w) (s n) none :=
          (congrArg (Builds (W.treeCompletion w) (s n)) hvn).mp (D.runs_builds hs hv n)
        exact False.elim
          (((W.builds_treeCompletion_none hw (s n)).mp hbuild)
            ((W.possible_incidence_iff hw (s n)).mp (hrep n)))
      | some m =>
        exact ⟨m, rfl⟩
    rcases Classical.axiomOfChoice hsome with ⟨g, hg⟩
    have hv_eq : v = fun n => some (g n) := funext hg
    subst hv_eq
    refine ⟨g, fun n => ?_⟩
    have hstep : W.treeCompletion w (D.op n) (fun i => some (g (D.src n i))) (some (g n)) := hv n
    rw [treeCompletion] at hstep
    rcases hstep with ⟨k, hk, hinc⟩
    have hk_eq : k = fun i => g (D.src n i) := funext fun i =>
      Option.some.inj (congrFun hk i).symm
    rw [← hk_eq]
    exact hinc
  · rintro ⟨g, hg⟩
    refine ⟨fun n => some (g n), fun n => ?_⟩
    show W.treeCompletion w (D.op n) (fun i => some (g (D.src n i))) (some (g n))
    rw [treeCompletion]
    exact ⟨fun i => g (D.src n i), rfl, hg n⟩

end Intrinsic.Formation.Diagram
