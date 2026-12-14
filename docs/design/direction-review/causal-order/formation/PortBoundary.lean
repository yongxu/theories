import Substitution

/-!
# PortBoundary: Universal Compositionality Boundary for Arbitrary Port Signatures

This module proves the exact universal boundary for `Compositional` over arbitrary
(possibly infinite) port signatures `P : S → Type u`, without decidability, finite
branching, observers, or readouts:

  `(∀ L : Tree P → Prop, Hereditary L → Compositional L) ↔ (Nonempty (Tree P) → FinitePorts P)`

When `Tree P` is nonempty, well-foundedness yields a zero-input constructor `b`
(`exists_leaf`) and leaf `t₀ = leaf b hb`. The uniform hereditary predicate
`FinSupport t₀` requires all children to be accepted and only finitely many ports to
differ from `t₀`: all feasible histories agree in every single-hole context, yet
`Compositional` fails at every constructor `a` with no finite port list.

Scope note: this characterizes when *every* hereditary law on `P` is compositional;
it does not claim that a given individual hereditary language on an infinite-port
signature must fail compositionality (e.g. `fun _ => True` is always compositional).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u}

/-- The constructor at the root of a formation tree. -/
def Tree.root {P : S → Type u} : Tree P → S
  | .node a _ => a

/-- Canonical zero-input leaf tree at a constructor `b` with empty port type. -/
def leaf {P : S → Type u} (b : S) (hb : P b → False) : Tree P :=
  .node b (fun i => False.elim (hb i))

/-- Any node at an inhabited port constructor is distinct from any zero-input leaf. -/
theorem node_ne_leaf {P : S → Type u} {a b : S} (hb : P b → False)
    (f : P a → Tree P) (i : P a) : Tree.node a f ≠ leaf b hb := by
  intro h
  have hab : a = b := congrArg Tree.root h
  exact hb (cast (congrArg P hab) i)

/-- Well-foundedness of `Tree P`: whenever any tree exists, some constructor has no ports. -/
theorem exists_leaf {P : S → Type u} : Nonempty (Tree P) → ∃ b : S, P b → False
  | ⟨t⟩ => by
    induction t with
    | node a _ ih =>
      by_cases h : Nonempty (P a)
      · cases h with
        | intro i => exact ih i
      · exact ⟨a, fun i => h ⟨i⟩⟩

/-- `Tree P` is nonempty iff some constructor has an empty port type. -/
theorem nonempty_tree_iff_exists_leaf {P : S → Type u} :
    Nonempty (Tree P) ↔ ∃ b : S, P b → False :=
  ⟨exists_leaf, fun ⟨b, hb⟩ => ⟨leaf b hb⟩⟩

/-- Uniform predicate relative to `t₀`: all children satisfy `FinSupport t₀` and the ports
differing from `t₀` admit a finite covering list. No decidability is assumed. -/
def FinSupport {P : S → Type u} (t₀ : Tree P) : Tree P → Prop
  | .node a f =>
    (∃ l : List (P a), ∀ i : P a, f i ≠ t₀ → i ∈ l) ∧ ∀ i, FinSupport t₀ (f i)

@[simp] theorem finSupport_node {P : S → Type u} (t₀ : Tree P) (a : S) (f : P a → Tree P) :
    FinSupport t₀ (.node a f) ↔
      (∃ l : List (P a), ∀ i : P a, f i ≠ t₀ → i ∈ l) ∧ ∀ i, FinSupport t₀ (f i) :=
  Iff.rfl

theorem hereditary_finSupport {P : S → Type u} (t₀ : Tree P) : Hereditary (FinSupport t₀) :=
  fun _ _ h i => ((finSupport_node t₀ _ _).mp h).2 i

theorem finSupport_leaf {P : S → Type u} (b : S) (hb : P b → False) :
    FinSupport (leaf b hb) (leaf b hb) :=
  (finSupport_node (leaf b hb) b (fun i => False.elim (hb i))).mpr
    ⟨⟨[], fun i _ => False.elim (hb i)⟩, fun i => False.elim (hb i)⟩

theorem finSupport_const {P : S → Type u} {t₀ : Tree P} (ht₀ : FinSupport t₀ t₀) (a : S) :
    FinSupport t₀ (.node a (fun _ => t₀)) :=
  (finSupport_node t₀ a (fun _ => t₀)).mpr
    ⟨⟨[], fun _ hne => False.elim (hne rfl)⟩, fun _ => ht₀⟩

/-- Replacing one child in a frame preserves `FinSupport t₀` by adjoining `e.port` to the
finite witness list. -/
theorem finSupport_put_imp {P : S → Type u} {t₀ : Tree P} (e : Frame P) {x y : Tree P}
    (hxy : FinSupport t₀ x → FinSupport t₀ y)
    (hx : FinSupport t₀ (e.put x)) : FinSupport t₀ (e.put y) := by
  unfold Frame.put at hx ⊢
  rw [finSupport_node] at hx ⊢
  cases hx with
  | intro hfin hkids =>
    cases hfin with
    | intro l hl =>
      refine ⟨⟨e.port :: l, fun i hne => ?_⟩, fun i => ?_⟩
      · by_cases hi : i = e.port
        · rw [hi]; exact List.Mem.head l
        · rw [replace_other e.rest y hi] at hne
          have hne' : replace e.rest e.port x i ≠ t₀ := by
            rw [replace_other e.rest x hi]; exact hne
          exact List.Mem.tail e.port (hl i hne')
      · by_cases hi : i = e.port
        · rw [hi, replace_self]
          have hx' := hkids e.port
          rw [replace_self] at hx'
          exact hxy hx'
        · rw [replace_other e.rest y hi]
          have hi' := hkids i
          rw [replace_other e.rest x hi] at hi'
          exact hi'

/-- Under `FinSupport t₀`, agreeing on immediate feasibility forces contextual equivalence
across every single-hole path context. -/
theorem finSupport_equiv_of_iff {P : S → Type u} {t₀ x y : Tree P}
    (hxy : FinSupport t₀ x ↔ FinSupport t₀ y) :
    Equiv (FinSupport t₀) x y := by
  intro c
  induction c generalizing x y with
  | nil => exact hxy
  | cons e c ih => exact ih ⟨finSupport_put_imp e hxy.mp, finSupport_put_imp e hxy.mpr⟩

/-- Under `FinSupport t₀`, all feasible trees are mutually contextually equivalent. -/
theorem finSupport_equiv_of_live {P : S → Type u} {t₀ x y : Tree P}
    (hx : FinSupport t₀ x) (hy : FinSupport t₀ y) :
    Equiv (FinSupport t₀) x y :=
  finSupport_equiv_of_iff ⟨fun _ => hy, fun _ => hx⟩

/-- Compositional `FinSupport (leaf b hb)` forces every constructor `a` to have a finite
port list (replacing all `t₀` children at `a` by `t₁ = .node a (fun _ => t₀)`). -/
theorem finite_port_of_compositional_finSupport {P : S → Type u}
    {b : S} (hb : P b → False) (a : S)
    (hcomp : Compositional (FinSupport (leaf b hb))) :
    ∃ l : List (P a), ∀ i : P a, i ∈ l := by
  let t₀ : Tree P := leaf b hb
  let t₁ : Tree P := .node a (fun _ => t₀)
  have ht₀ : FinSupport t₀ t₀ := finSupport_leaf b hb
  have ht₁ : FinSupport t₀ t₁ := finSupport_const ht₀ a
  have hnode : Equiv (FinSupport t₀) t₁ (.node a (fun _ => t₁)) :=
    hcomp a (fun _ => t₀) (fun _ => t₁) (fun _ => finSupport_equiv_of_live ht₀ ht₁)
  have hbad : FinSupport t₀ (.node a (fun _ => t₁)) := (equiv_now hnode).mp ht₁
  cases ((finSupport_node t₀ a (fun _ => t₁)).mp hbad).1 with
  | intro l hl =>
    exact ⟨l, fun i => hl i (node_ne_leaf hb (fun _ => t₀) i)⟩

/-- On any nonempty signature with an infinite-port constructor `a`, a single hereditary
law makes all feasible histories agree in every single-hole context while violating
`Compositional`. -/
theorem exists_hereditary_all_live_equiv_not_compositional {P : S → Type u}
    (hne : Nonempty (Tree P)) {a : S} (hinf : ¬ ∃ l : List (P a), ∀ i : P a, i ∈ l) :
    ∃ L : Tree P → Prop,
      Hereditary L ∧
      (∀ x y, L x → L y → Equiv L x y) ∧
      ¬ Compositional L := by
  cases exists_leaf hne with
  | intro b hb =>
    exact ⟨FinSupport (leaf b hb),
      hereditary_finSupport (leaf b hb),
      fun _ _ hx hy => finSupport_equiv_of_live hx hy,
      fun hcomp => hinf (finite_port_of_compositional_finSupport hb a hcomp)⟩

/-- On an empty tree domain, every predicate is vacuously compositional. -/
theorem compositional_of_empty_trees {P : S → Type u}
    (hempty : ¬ Nonempty (Tree P)) (L : Tree P → Prop) : Compositional L :=
  fun a f _ _ => False.elim (hempty ⟨Tree.node a f⟩)

/-- Universal compositionality boundary across all signatures: every hereditary predicate
on `Tree P` is compositional iff whenever `Tree P` is nonempty, `FinitePorts P` holds.
Does not claim that a given individual hereditary language on an infinite-port signature
must fail compositionality. -/
theorem universal_composition_iff (P : S → Type u) :
    (∀ L : Tree P → Prop, Hereditary L → Compositional L) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall hne a
    apply Classical.byContradiction
    intro hinf
    cases exists_hereditary_all_live_equiv_not_compositional hne hinf with
    | intro L h => exact h.2.2 (hall L h.1)
  · intro hfin L _ a f g heq
    exact compositional_of_finitePorts (hfin ⟨Tree.node a f⟩) a f g heq

/-- Specialization of `universal_composition_iff` to nonempty tree signatures. -/
theorem universal_composition_iff_of_nonempty {P : S → Type u} (hne : Nonempty (Tree P)) :
    (∀ L : Tree P → Prop, Hereditary L → Compositional L) ↔ FinitePorts P :=
  ⟨fun h => (universal_composition_iff P).mp h hne,
   fun h => (universal_composition_iff P).mpr (fun _ => h)⟩

end Intrinsic.Formation
