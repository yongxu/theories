import Resumption
import UseSets
import RootedFit

/-!
# HistoryUse: Question-Free History Indistinguishability on Fixed Open Diagrams

This module reconnects fixed-diagram replacement and realizable use-set boundaries
(`FixedDiagram`, `UseSets`, `RootedFit`) back to the question-free inquiry
`inquiry (Possible R) (Possible R)` over all feasible formation histories
`Made (Possible R)` (`Resumption`), without presupposing atomic questions or
external readouts:

- `same_replacement_iff`: across all carriers `V : Type u` and all formation laws
  `R : Law P V`, replacing feasible history `x` by feasible history `y` on a fixed
  well-founded open diagram `E` whenever `⟨x, hx⟩` and `⟨y, hy⟩` are
  indistinguishable under `inquiry (Possible R) (Possible R)` holds universally
  if and only if `E.Fits hw x y`.
- `forced_iff_rooted`: on any well-founded rooted open diagram `E` (with or
  without open inputs), `E.Forced hw x` coincides with `E.OnePath`
  (independently of `x`).
- `same_of_all_possible`: tree-completeness (`∀ t, Possible R t`) implies that
  all feasible histories in `Made (Possible R)` are pairwise `Same` in
  `inquiry (Possible R) (Possible R)`. The converse does not hold in general:
  knowing only that all feasible histories are pairwise `Same` does not suffice
  to assert tree-completeness.
- `rooted_use_sets`: on a well-founded rooted open diagram `E` with at least one
  open input, a history predicate `L : Tree P → Prop` is the `E`-usable set of some
  tree-complete law `R` if and only if `E.NoSharing` together with uniqueness of
  open-input nodes forces `∀ x, L x`. (By `same_of_all_possible`, every such
  tree-complete witness automatically makes all `Made (Possible R)` pairwise
  `Same`, so stating pairwise `Same` in the witness is redundant.)
- `closed_rooted_use_sets`: on a well-founded rooted open diagram `E` with no
  open inputs (`∀ n, E.op n ≠ none`), a history predicate `L : Tree P → Prop` is
  realized as the `E`-usable set of some tree-complete law `R` if and only if
  either `∀ x, L x` or `¬ E.NoSharing ∧ ∀ x, ¬L x`.

## Possibility Boundary (Scope Clarification)

`rooted_use_sets` is a **possibility boundary**, not a mechanism claim:
- In the existential direction, the witnessing carrier `V` and formation law
  `R : Law P V` are allowed to depend on the target predicate `L` (and may be
  nondeterministic).
- Nothing here claims that a single fixed law `R` automatically generates arbitrary
  distinctions during execution, nor elevates history non-identifiability into a
  universal physical mechanism; it characterizes only what question-free history
  indistinguishability cannot rule out on a fixed rooted open diagram.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S N : Type u} {P : S → Type u}

/-- On a fixed well-founded open diagram `E`, universal protection of replacing a
feasible history `x` by a feasible history `y` whenever they are indistinguishable
in the question-free inquiry `inquiry (Possible R) (Possible R)` coincides with
`E.Fits hw x y`. -/
theorem same_replacement_iff (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x y : Tree P) :
    (∀ (V : Type u) (R : Law P V) (hx : Possible R x) (hy : Possible R y),
        (inquiry (Possible R) (Possible R)).Same ⟨x, hx⟩ ⟨y, hy⟩ →
          MayUse R (Builds R x) E → MayUse R (Builds R y) E) ↔ E.Fits hw x y := by
  refine Iff.trans ?_ (E.fixed_replacement_iff hw x y)
  constructor
  · intro h V R heq hmay
    rcases hmay with ⟨v, hv, hfeas⟩
    have hx : Possible R x := ⟨v, hv⟩
    have hy : Possible R y := (equiv_now heq).mp hx
    have hsame : (inquiry (Possible R) (Possible R)).Same ⟨x, hx⟩ ⟨y, hy⟩ :=
      (same_iff_equiv (hereditary_possible R) ⟨x, hx⟩ ⟨y, hy⟩).mpr heq
    exact h V R hx hy hsame ⟨v, hv, hfeas⟩
  · intro h V R hx hy hsame hmay
    have heq : Equiv (Possible R) x y :=
      (same_iff_equiv (hereditary_possible R) ⟨x, hx⟩ ⟨y, hy⟩).mp hsame
    exact h V R heq hmay

/-- On any well-founded rooted open diagram `E` (with or without open inputs),
`E.Forced hw x` holds if and only if `E.OnePath`. -/
theorem forced_iff_rooted (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (hr : E.Rooted) (x : Tree P) :
    E.Forced hw x ↔ E.OnePath := by
  refine (E.forced_iff hw x).trans ?_
  constructor
  · intro h
    have hall : ∀ t : Tree P, Possible (addressLaw P) t :=
      fun t => ⟨[], builds_addressLaw t []⟩
    rcases h (Addr P) (addressLaw P) hall with ⟨q, _, hfeas⟩
    exact ⟨q, hfeas⟩
  · intro hone V R hall
    cases Classical.em (∃ n, E.op n = none) with
    | inl ho =>
      have hroot : (E.fed x).Rooted := E.rooted_fed hr ho x
      have hns : (E.fed x).NoSharing := (E.noSharing_fed_iff x hroot).mpr hone
      have hfeas : (E.fed x).Feasible R :=
        ((E.fed x).feasible_iff_of_noSharing hroot hns (E.unfolds_fed hw x)).mpr
          (hall (E.fedTrees hw x (E.fed x).root))
      exact (E.feasible_fed x R).mp hfeas
    | inr hno' =>
      have hno : ∀ n, E.op n ≠ none := fun n hn => hno' ⟨n, hn⟩
      have hns : E.NoSharing := ((E.onePath_iff hr).mp hone).1
      rcases E.unfolds_iff.mpr hw with ⟨s, hs⟩
      have hstep : ∀ (o : Option S) (f : OpenPorts P o → Tree (OpenPorts P)),
          o ≠ none → (∀ i, ∃ t : Tree P, liftTree t = f i) →
          ∃ t : Tree P, liftTree t = .node o f := by
        intro o f ho hkids
        cases o with
        | none => exact False.elim (ho rfl)
        | some a =>
          rcases Classical.axiomOfChoice hkids with ⟨g, hg⟩
          refine ⟨.node a g, ?_⟩
          rw [liftTree]
          exact congrArg (Tree.node (some a)) (funext fun i => hg i)
      have hlift : ∀ n, ∃ t : Tree P, liftTree t = s n := by
        intro n
        refine hw.induction (C := fun m => ∃ t : Tree P, liftTree t = s m) n ?_
        intro m ih
        rw [hs m]
        exact hstep (E.op m) (fun i => s (E.src m i)) (hno m)
          (fun i => ih (E.src m i) ⟨i, rfl⟩)
      rcases hall x with ⟨v, hv⟩
      rcases hlift E.root with ⟨t, ht⟩
      rcases hall t with ⟨w, hw_t⟩
      have hpos : Possible (pin R v) (s E.root) := by
        rw [← ht]
        exact ⟨w, (builds_liftTree R v t w).mpr hw_t⟩
      exact ⟨v, hv, (E.feasible_iff_of_noSharing hr hns hs).mpr hpos⟩

/-- Tree-completeness (`∀ t, Possible R t`) implies that every pair of feasible
histories in `Made (Possible R)` is indistinguishable under the question-free
inquiry `inquiry (Possible R) (Possible R)`.

This implication is one-way: knowing only that all feasible histories in
`Made (Possible R)` are pairwise `Same` does not suffice to assert
tree-completeness `∀ t, Possible R t`. -/
theorem same_of_all_possible {V : Type u} {R : Law P V}
    (hall : ∀ t, Possible R t) (a b : Made (Possible R)) :
    (inquiry (Possible R) (Possible R)).Same a b :=
  (same_iff_equiv (hereditary_possible R) a b).mpr
    (fun c => ⟨fun _ => hall (plug c b.val), fun _ => hall (plug c a.val)⟩)

/-- Exact possibility boundary for `E`-usable history sets on a well-founded rooted
open diagram `E` with at least one open input: a predicate `L : Tree P → Prop` is
realized as `fun x => MayUse R (Builds R x) E` by some tree-complete law `R` if
and only if `E.NoSharing` with a unique open-input node forces `∀ x, L x`.
(Pairwise `Same` across `Made (Possible R)` follows from tree-completeness by
`same_of_all_possible`, while pairwise `Same` alone does not imply
tree-completeness.)

This is a possibility boundary where the existential witness `(V, R)` is allowed to
depend on `L`; it does not assert that a fixed law `R` automatically generates
arbitrary distinctions in execution, nor that non-identifiability is a universal
physical mechanism. -/
theorem rooted_use_sets (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (hr : E.Rooted) (ho : ∃ n, E.op n = none) (L : Tree P → Prop) :
    (∃ (V : Type u) (R : Law P V), (∀ t, Possible R t) ∧
      (∀ x, MayUse R (Builds R x) E ↔ L x)) ↔
    ((E.NoSharing ∧ ∀ m n, E.op m = none → E.op n = none → m = n) → ∀ x, L x) := by
  refine (E.possible_use_sets hw L).trans ?_
  constructor
  · rintro ⟨hforced, _⟩ hns x
    exact hforced x ((E.forced_iff_rooted hw hr x).mpr ((E.onePath_iff hr).mpr hns))
  · intro h
    constructor
    · intro x hf
      exact h ((E.onePath_iff hr).mp ((E.forced_iff_rooted hw hr x).mp hf)) x
    · intro x y hLx hfit
      rcases (E.fits_iff_rooted hw hr ho x y).mp hfit with hxy | hone
      · rw [← hxy]
        exact hLx
      · exact h ((E.onePath_iff hr).mp hone) y

/-- Exact possibility boundary for `E`-usable history sets on a well-founded rooted
open diagram `E` with no open inputs (`∀ n, E.op n ≠ none`): a predicate
`L : Tree P → Prop` is realized as `fun x => MayUse R (Builds R x) E` by some
tree-complete law `R` if and only if either `∀ x, L x` or
`¬ E.NoSharing ∧ ∀ x, ¬L x`. -/
theorem closed_rooted_use_sets (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (hr : E.Rooted) (hn : ∀ n, E.op n ≠ none) (L : Tree P → Prop) :
    (∃ (V : Type u) (R : Law P V), (∀ t, Possible R t) ∧ (∀ x, MayUse R (Builds R x) E ↔ L x)) ↔
      (∀ x, L x) ∨ (¬ E.NoSharing ∧ ∀ x, ¬L x) := by
  refine (E.possible_use_sets hw L).trans ?_
  constructor
  · rintro ⟨hforced, hclosed⟩
    cases Classical.em (∃ x, L x) with
    | inl hex =>
      rcases hex with ⟨x, hLx⟩
      exact Or.inl fun y => hclosed x y hLx (E.fits_of_no_open hw hn x y)
    | inr hnone =>
      cases Classical.em E.NoSharing with
      | inl hns =>
        exact Or.inl fun x =>
          hforced x ((E.forced_iff_rooted hw hr x).mpr
            ((E.onePath_iff hr).mpr ⟨hns, fun m _ hm _ => False.elim (hn m hm)⟩))
      | inr hnotns =>
        exact Or.inr ⟨hnotns, fun x hLx => hnone ⟨x, hLx⟩⟩
  · intro h
    rcases h with hall | ⟨hnotns, hnone⟩
    · exact ⟨fun x _ => hall x, fun _ y _ _ => hall y⟩
    · constructor
      · intro x hf
        exact False.elim (hnotns ((E.onePath_iff hr).mp ((E.forced_iff_rooted hw hr x).mp hf)).1)
      · intro x _ hLx _
        exact False.elim (hnone x hLx)

end Intrinsic.Formation.Diagram
