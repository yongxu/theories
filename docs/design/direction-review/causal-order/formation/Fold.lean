import Assembly

/-!
# Fold: Step-by-Step Update Criterion for Tree Readouts

This module establishes the general mother lemma characterizing when a readout
`q : Tree P → Q` on formation trees can be updated step-by-step via a bottom-up
fold `foldTree step`.

- Empty constructor signatures `S` and empty formation histories `Tree P` are
  permitted; no `Inhabited` or `Nonempty` assumption on `Q` is required.
- In `updates_iff`, the witnessing transition `step` is uniquely determined on
  realizable input tuples (those of the form `fun i => q (f i)`), unconstrained
  on unused / unrealizable tuples, and extracted via `Classical.choose` with no
  claim of computability.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u v

variable {S : Type u} {P : S → Type u} {Q : Type v}

/-- Bottom-up fold over a formation tree using a local step function
    `step : ∀ a : S, (P a → Q) → Q`. -/
def foldTree (step : ∀ a : S, (P a → Q) → Q) : Tree P → Q
  | .node a f => step a (fun i => foldTree step (f i))

/-- Reduction rule for `foldTree` on a node constructor. -/
@[simp] theorem foldTree_node (step : ∀ a : S, (P a → Q) → Q) (a : S) (f : P a → Tree P) :
    foldTree step (.node a f) = step a (fun i => foldTree step (f i)) :=
  rfl

/-- A readout `q : Tree P → Q` updates step-by-step when there exists a local
    transition `step` whose bottom-up fold agrees with `q` on every tree. -/
def Updates (q : Tree P → Q) : Prop :=
  ∃ step : ∀ a : S, (P a → Q) → Q, ∀ t, foldTree step t = q t

/-- Step-by-step updateability characterization: a readout `q : Tree P → Q` can be
    computed by some bottom-up `foldTree step` if and only if `q` is a congruence
    on every node constructor (agreeing on nodes whenever it agrees pointwise on
    their children).

    In the reverse direction, `step` is uniquely determined on realizable input
    records `fun i => q (f i)` and unconstrained on unrealizable records; no
    `Inhabited`/`Nonempty` assumption on `Q` is needed (an unrealizable record
    forces `P a` to be nonempty, providing a value `r i : Q`), and no
    computability of `step` is claimed. -/
theorem updates_iff (q : Tree P → Q) :
    Updates q ↔
      ∀ (a : S) (f g : P a → Tree P),
        (∀ i, q (f i) = q (g i)) → q (.node a f) = q (.node a g) := by
  constructor
  · intro ⟨step, hstep⟩ a f g he
    rw [← hstep (.node a f), ← hstep (.node a g), foldTree_node, foldTree_node]
    exact congrArg (step a) (funext fun i => (hstep (f i)).trans ((he i).trans (hstep (g i)).symm))
  · intro h
    have hex : ∀ (a : S) (r : P a → Q),
        ∃ z : Q, ∀ f : P a → Tree P, (∀ i, q (f i) = r i) → z = q (.node a f) := by
      intro a r
      by_cases hreal : ∃ f : P a → Tree P, ∀ i, q (f i) = r i
      · cases hreal with
        | intro f₀ hf₀ =>
          exact ⟨q (.node a f₀), fun f hf => h a f₀ f (fun i => (hf₀ i).trans (hf i).symm)⟩
      · have hne : Nonempty (P a) :=
          Classical.byContradiction fun hne =>
            hreal ⟨fun i => False.elim (hne (Nonempty.intro i)),
                   fun i => False.elim (hne (Nonempty.intro i))⟩
        cases hne with
        | intro i₀ =>
          exact ⟨r i₀, fun f hf => False.elim (hreal ⟨f, hf⟩)⟩
    let step : ∀ a : S, (P a → Q) → Q := fun a r => Classical.choose (hex a r)
    refine ⟨step, ?_⟩
    intro t
    induction t with
    | node a f ih =>
      rw [foldTree_node]
      exact Classical.choose_spec (hex a (fun i => foldTree step (f i))) f (fun i => (ih i).symm)

/-- Convenience projection from `Updates q` to node congruence. -/
theorem Updates.node {q : Tree P → Q} (h : Updates q) {a : S} {f g : P a → Tree P}
    (he : ∀ i, q (f i) = q (g i)) : q (.node a f) = q (.node a g) :=
  (updates_iff q).mp h a f g he

end Intrinsic.Formation
