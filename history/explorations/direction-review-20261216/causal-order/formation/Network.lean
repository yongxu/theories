import Assembly

/-!
# Network: Formation Diagrams, Unfolding, and Realizable Runs

A `Diagram P N` presents a formation network over node set `N`: each node `n`
applies a constructor `op n : S` to prerequisite nodes `src n i : N` indexed by
its port type `P (op n)`, culminating at a designated `root : N`.

- Reachability `D.At n p` traces backward from `D.root` along input ports to the
  prerequisites contributing to the root; `D.Rooted` asserts every node lies on
  such a backward trace, and `D.NoSharing` asserts each reachable node has a
  unique address from the root.
- `D.Unfolds t` states that `t : N → Tree P` solves the unfolding equation of
  `D`. Existence of an unfolding is equivalent to well-foundedness of the
  prerequisite relation `D.Earlier` (`unfolds_iff`) — forbidding infinite
  backward dependency chains rather than merely finite cycles — and when an
  unfolding exists it is unique (`unfolds_unique`).
- Any run `D.Runs R v` builds the unfolded tree at every node (`runs_builds`),
  so feasibility of `D` implies possibility of the root tree
  (`possible_of_feasible`). For a hereditary predicate `L` on a rooted
  unfolding diagram, feasibility under `literal L` coincides with `L (t D.root)`
  (`feasible_literal`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- A formation diagram with nodes `N`, designated outcome `root`, constructor
assignment `op`, and prerequisite wiring `src` for arbitrary port types `P`. -/
structure Diagram {S : Type u} (P : S → Type u) (N : Type u) where
  root : N
  op : N → S
  src : ∀ n, P (op n) → N

/-- Path address from `root` to a prerequisite node, recording each traversed
constructor-port pair with the deepest step at the head. -/
abbrev Addr {S : Type u} (P : S → Type u) := List (Sigma P)

private def Child {S : Type u} {P : S → Type u} : Tree P → Tree P → Prop
  | s, .node _ f => ∃ i, f i = s

private theorem wf_child {S : Type u} {P : S → Type u} :
    WellFounded (Child (P := P)) :=
  WellFounded.intro fun tr => by
    induction tr with
    | node a f ih =>
      refine Acc.intro (r := Child) (Tree.node a f) fun s hs => ?_
      rw [Child] at hs
      rcases hs with ⟨i, rfl⟩
      exact ih i

variable {S : Type u} {P : S → Type u} {N V : Type u}

namespace Diagram

variable (D : Diagram P N)

/-- `D.At n p` holds when node `n` is reached from `D.root` by following
prerequisite ports along address `p`. -/
inductive At : N → Addr P → Prop where
  | root : At D.root []
  | down {n : N} {p : Addr P} (h : At n p) (i : P (D.op n)) :
      At (D.src n i) (⟨D.op n, i⟩ :: p)

/-- Every node of `D` is reachable backward from `D.root`. -/
def Rooted : Prop := ∀ n, ∃ p, D.At n p

/-- No node reachable from `D.root` is reached along two distinct addresses. -/
def NoSharing : Prop := ∀ ⦃n p q⦄, D.At n p → D.At n q → p = q

/-- `t` unfolds `D` into formation trees along every node's constructor and
prerequisite ports. -/
def Unfolds (t : N → Tree P) : Prop :=
  ∀ n, t n = .node (D.op n) (fun i => t (D.src n i))

/-- `v` is a run of formation law `R` over `D`: every node's value is permitted
by `R` from the values of its prerequisites. -/
def Runs (R : Law P V) (v : N → V) : Prop :=
  ∀ n, R (D.op n) (fun i => v (D.src n i)) (v n)

/-- `D` is feasible under `R` when at least one run exists. -/
def Feasible (R : Law P V) : Prop := ∃ v, D.Runs R v

/-- Immediate prerequisite relation: `m` feeds into some input port of `n`. -/
def Earlier (m n : N) : Prop := ∃ i, D.src n i = m

/-- `D` admits an unfolding into well-founded formation trees if and only if its
prerequisite dependency relation `D.Earlier` is well-founded (no infinite
backward prerequisite chains; finite acyclic diagrams are a special case). -/
theorem unfolds_iff : (∃ t, D.Unfolds t) ↔ WellFounded D.Earlier := by
  constructor
  · rintro ⟨t, ht⟩
    have hsub : Subrelation D.Earlier (InvImage Child t) := by
      intro m n hmn
      rcases hmn with ⟨i, rfl⟩
      show Child (t (D.src n i)) (t n)
      rw [ht n, Child]
      exact ⟨i, rfl⟩
    exact Subrelation.wf hsub (InvImage.wf t wf_child)
  · intro hwf
    let step : ∀ n, (∀ m, D.Earlier m n → Tree P) → Tree P :=
      fun n rec => .node (D.op n) (fun i => rec (D.src n i) ⟨i, rfl⟩)
    exact ⟨hwf.fix step, fun n => WellFounded.fix_eq hwf step n⟩

/-- Any two unfoldings of `D` coincide pointwise. -/
theorem unfolds_unique {s t : N → Tree P} (hs : D.Unfolds s) (ht : D.Unfolds t) : s = t := by
  funext n
  refine (D.unfolds_iff.mp ⟨s, hs⟩).induction (C := fun m => s m = t m) n ?_
  intro m ih
  have hkids : (fun i => s (D.src m i)) = (fun i => t (D.src m i)) :=
    funext fun i => ih (D.src m i) ⟨i, rfl⟩
  exact (hs m).trans ((congrArg (Tree.node (D.op m)) hkids).trans (ht m).symm)

/-- On an unfolding diagram, every run of `R` witnesses `Builds R` at every node. -/
theorem runs_builds {t : N → Tree P} (ht : D.Unfolds t) {R : Law P V} {v : N → V}
    (hv : D.Runs R v) (n : N) : Builds R (t n) (v n) := by
  refine (D.unfolds_iff.mp ⟨t, ht⟩).induction (C := fun m => Builds R (t m) (v m)) n ?_
  intro m ih
  rw [ht m, Builds]
  exact ⟨fun i => v (D.src m i), hv m, fun i => ih (D.src m i) ⟨i, rfl⟩⟩

/-- Feasibility of an unfolding diagram under `R` implies that its root
unfolding is possible under `R`. -/
theorem possible_of_feasible {t : N → Tree P} (ht : D.Unfolds t) {R : Law P V}
    (h : D.Feasible R) : Possible R (t D.root) :=
  let ⟨v, hv⟩ := h
  ⟨v D.root, D.runs_builds ht hv D.root⟩

/-- A hereditary predicate holding at `D.root` propagates along backward
reachability `D.At` to every reachable prerequisite node. -/
theorem live_of_at {L : Tree P → Prop} (hL : Hereditary L) {t : N → Tree P}
    (ht : D.Unfolds t) (hr : L (t D.root)) {n : N} {p : Addr P} (h : D.At n p) :
    L (t n) := by
  induction h with
  | root => exact hr
  | @down m _ _ i ih =>
    rw [ht m] at ih
    exact hL ih i

/-- On a rooted unfolding diagram, feasibility under the literal law of a
hereditary predicate `L` holds if and only if `L` holds of the root unfolding. -/
theorem feasible_literal {L : Tree P → Prop} (hL : Hereditary L) (hroot : D.Rooted)
    {t : N → Tree P} (ht : D.Unfolds t) : D.Feasible (literal L) ↔ L (t D.root) := by
  constructor
  · intro h
    exact (possible_literal hL (t D.root)).mp (D.possible_of_feasible ht h)
  · intro hr
    refine ⟨t, fun n => ?_⟩
    obtain ⟨p, hp⟩ := hroot n
    have htn : L (t n) := D.live_of_at hL ht hr hp
    rw [ht n] at htn
    exact ⟨htn, ht n⟩

end Diagram

end Intrinsic.Formation
