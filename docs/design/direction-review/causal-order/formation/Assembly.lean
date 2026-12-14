/-!
# Assembly: Intrinsic Formation Trees and Realizing Laws

This module defines the minimal combinatorial substrate for intrinsic formation,
without presupposing observers, queries, rewards, clocks, decidability, finite
branching, or initial states.

- A formation tree `Tree P` is a well-founded tree indexed by a family of port
  types `P : S → Type u`. Each constructor `a : S` carries an arbitrary port
  type `P a` (possibly empty, allowing zero-input spontaneous appearance, or
  infinite, allowing infinitely branching well-founded trees).
- A formation law `Law P V` relates input values `P a → V` at constructor `a`
  to an output value `V`, with no readout or success label baked in.
- `Builds R t v` holds when `t` can be assembled bottom-up under `R` to produce
  `v`, and `Possible R t` asserts that some value is produced.

The representation theorem `hereditary_iff_exists_determinate` shows that a
predicate `L : Tree P → Prop` is `Possible R` for some (determinate) law `R`
if and only if `L` is `Hereditary` (closed under passing to children). This is
only an existence representation for feasibility: the witnessing law `literal L`
retains the entire formation tree as its value carrier, providing an upper-bound
representation rather than claiming any minimal reading or state space.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Well-founded formation trees over constructors `S` with arbitrary port types
`P : S → Type u`. Empty `P a` represents zero-input (spontaneous) formation;
arbitrary `P a` permits infinite branching while remaining well-founded. -/
inductive Tree {S : Type u} (P : S → Type u) : Type u where
  | node (a : S) (kids : P a → Tree P)

/-- A relational formation law over carrier `V`: at constructor `a : S`, assigns
which output values `v : V` may form from port-indexed input values `P a → V`. -/
abbrev Law {S : Type u} (P : S → Type u) (V : Type u) := ∀ a : S, (P a → V) → V → Prop

variable {S : Type u} {P : S → Type u} {V : Type u}

/-- Bottom-up realizability of a formation tree `t` at value `v` under law `R`. -/
def Builds (R : Law P V) : Tree P → V → Prop
  | .node a f, v => ∃ g : P a → V, R a g v ∧ ∀ i, Builds R (f i) (g i)

@[simp] theorem builds_node (R : Law P V) (a : S) (f : P a → Tree P) (v : V) :
    Builds R (.node a f) v ↔ ∃ g : P a → V, R a g v ∧ ∀ i, Builds R (f i) (g i) :=
  Iff.rfl

/-- Zero-input nodes (where `P a` is empty) form directly from `R a` without
requiring prior inputs or presupposed initial states. -/
theorem builds_empty_ports (R : Law P V) {a : S} (ha : P a → False)
    (f : P a → Tree P) (v : V) :
    Builds R (.node a f) v ↔ R a (fun i => False.elim (ha i)) v := by
  rw [Builds]
  constructor
  · intro ⟨g, hR, _⟩
    have hg : g = fun i => False.elim (ha i) := funext fun i => False.elim (ha i)
    rw [hg] at hR
    exact hR
  · intro hR
    exact ⟨fun i => False.elim (ha i), hR, fun i => False.elim (ha i)⟩

/-- A formation tree `t` is possible under `R` when `R` builds at least one value for it. -/
def Possible (R : Law P V) (t : Tree P) : Prop := ∃ v, Builds R t v

/-- Downward closure of a tree predicate: whenever a node satisfies `L`, every
immediate sub-formation `f i` also satisfies `L`. -/
def Hereditary (L : Tree P → Prop) : Prop :=
  ∀ ⦃a : S⦄ ⦃f : P a → Tree P⦄, L (.node a f) → ∀ i, L (f i)

/-- Every law has a hereditary feasibility predicate `Possible R`. -/
theorem hereditary_possible (R : Law P V) : Hereditary (Possible R) := by
  intro _ _ ⟨_, hv⟩ i
  rw [Builds] at hv
  cases hv with
  | intro g hg => exact ⟨g i, hg.2 i⟩

/-- A formation law is determinate when each constructor and tuple of input values
determines at most one output value. -/
def Determinate (R : Law P V) : Prop :=
  ∀ ⦃a : S⦄ ⦃g : P a → V⦄ ⦃v w : V⦄, R a g v → R a g w → v = w

/-- Any determinate law builds at most one value for a given formation tree. -/
theorem builds_unique {R : Law P V} (hR : Determinate R) {t : Tree P} {v w : V}
    (hv : Builds R t v) (hw : Builds R t w) : v = w := by
  induction t generalizing v w with
  | node _ _ ih =>
    rw [Builds] at hv hw
    cases hv with
    | intro g₁ h₁ =>
      cases hw with
      | intro g₂ h₂ =>
        have hg : g₁ = g₂ := funext fun i => ih i (h₁.2 i) (h₂.2 i)
        rw [hg] at h₁
        exact hR h₁.1 h₂.1

/-- The literal law on `Tree P`: records the full tree history as its output value
whenever the assembled node belongs to `L`. This serves as an upper-bound carrier
for realizing `L`, not a minimal reading. -/
def literal (L : Tree P → Prop) : Law P (Tree P) :=
  fun a f v => L (.node a f) ∧ v = .node a f

/-- The literal law of any tree predicate is determinate. -/
theorem determinate_literal (L : Tree P → Prop) : Determinate (literal L) :=
  fun _ _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm

/-- For a hereditary predicate `L`, `literal L` builds `v` from `t` if and only if
`L t` holds and `v` is literally `t`. -/
theorem builds_literal {L : Tree P → Prop} (hL : Hereditary L) (t v : Tree P) :
    Builds (literal L) t v ↔ L t ∧ v = t := by
  induction t generalizing v with
  | node _ f ih =>
    rw [Builds]
    constructor
    · intro ⟨g, hlit, hkids⟩
      have hg : g = f := funext fun i => ((ih i (g i)).mp (hkids i)).2
      rw [hg] at hlit
      exact hlit
    · intro ⟨ht, hv⟩
      exact ⟨f, ⟨ht, hv⟩, fun i => (ih i (f i)).mpr ⟨hL ht i, rfl⟩⟩

/-- For a hereditary predicate `L`, `Possible (literal L)` coincides with `L`. -/
theorem possible_literal {L : Tree P → Prop} (hL : Hereditary L) (t : Tree P) :
    Possible (literal L) t ↔ L t := by
  constructor
  · intro ⟨v, hv⟩
    exact ((builds_literal hL t v).mp hv).1
  · intro ht
    exact ⟨t, (builds_literal hL t t).mpr ⟨ht, rfl⟩⟩

/-- Existence representation of feasibility: a predicate `L : Tree P → Prop` is
hereditary if and only if it is the `Possible` set of some determinate formation
law (witnessed in the forward direction by the full-history upper bound `literal L`). -/
theorem hereditary_iff_exists_determinate (L : Tree P → Prop) :
    Hereditary L ↔ ∃ (V : Type u) (R : Law P V), Determinate R ∧ ∀ t, Possible R t ↔ L t := by
  constructor
  · intro hL
    exact ⟨Tree P, literal L, determinate_literal L, possible_literal hL⟩
  · intro ⟨_, R, _, hiff⟩ a f h i
    exact (hiff (f i)).mp (hereditary_possible R ((hiff (.node a f)).mpr h) i)

end Intrinsic.Formation
