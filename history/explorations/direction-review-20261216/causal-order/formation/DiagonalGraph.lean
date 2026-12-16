import SharedSubstitution
import Diagonal

/-!
# DiagonalGraph: Single-Step Reconvergence Diagrams and Exact Determinate Boundaries

This module realizes `DiagonalUse` directly as a concrete two-node open-input diagram
`diagDiagram P a : Diagram (OpenPorts P) (Option PUnit.{u+1})` for any constructor
`a : S` over an arbitrary port signature `P : S → Type u`, and uses it to establish
two exact cross-signature boundaries:

1. **Single-step diagonal diagram (`diagDiagram`):** node `none` is the shared open
   source (`op = none`, no incoming ports) and `some PUnit.unit` is the root applying
   `some a` with every port wired back to `none`. For every `a`, `diagDiagram P a` is
   well-founded (`diagDiagram_wf`), rooted whenever `P a` is nonempty
   (`diagDiagram_rooted`), violates `NoSharing` whenever `P a` has two distinct ports
   (`diagDiagram_not_noSharing`), and satisfies
   `MayUse R X (diagDiagram P a) ↔ DiagonalUse R X a` (`mayUse_diagDiagram_iff`).
2. **Fork-equivalence boundary on `diagDiagram` (`diagDiagram_forkSame_boundary`):**
   combining `mayUse_diagDiagram_iff` with `diagonal_boundary`, `ForkSame` trees agree
   on `diagDiagram P a` for all laws `R` and constructors `a` if and only if every
   constructor has at most one port whenever `Tree P` is nonempty.
3. **Exact determinate shared-substitution boundary (`determinate_mayUse_boundary`):**
   under `Determinate R`, `Equiv (Possible R)` implies `MayUse` agreement across all
   well-founded open-input diagrams for every determinate law `R` on `P` if and only
   if `Nonempty (Tree P) → FinitePorts P`. Sufficiency is
   `equiv_iff_mayUse_of_determinate_finitePorts`; necessity is already forced by the
   single-step diagonal diagrams `diagDiagram P a` (`finitePorts_of_determinate_diagDiagram`)
   via `FinSupport` and `literal`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u}

/-! ### Part 1: Single-Step Diagonal Diagram and `DiagonalUse` Equivalence -/

/-- Single-step diagonal (self-reconvergence) open diagram at constructor `a : S`:
`none` is the shared open input (`op = none`, no prerequisites), and `some PUnit.unit`
is the root applying `some a` with every port wired back to `none`. -/
def diagDiagram (P : S → Type u) (a : S) : Diagram (OpenPorts P) (Option PUnit.{u+1}) where
  root := some PUnit.unit
  op := fun n => Option.casesOn (motive := fun _ => Option S) n none (fun _ => some a)
  src := fun n =>
    Option.casesOn
      (motive := fun n =>
        OpenPorts P (Option.casesOn (motive := fun _ => Option S) n none (fun _ => some a)) →
          Option PUnit.{u+1})
      n (fun i : OpenPorts P none => nomatch i) (fun _ _ => none)

/-- Canonical unfolding of `diagDiagram P a`: the open source unfolds to `inputSlot P`
and the root unfolds to `.node (some a) (fun _ => inputSlot P)`. -/
def diagUnfold (P : S → Type u) (a : S) : Option PUnit.{u+1} → Tree (OpenPorts P)
  | none => inputSlot P
  | some _ => .node (some a) (fun _ => inputSlot P)

theorem diagDiagram_unfolds (P : S → Type u) (a : S) :
    (diagDiagram P a).Unfolds (diagUnfold P a) := by
  intro n
  cases n with
  | none =>
    change Tree.node (P := OpenPorts P) none (fun i : OpenPorts P none => nomatch i) =
      Tree.node (P := OpenPorts P) none (fun i => diagUnfold P a ((diagDiagram P a).src none i))
    exact congrArg (Tree.node (P := OpenPorts P) none)
      (funext fun i : OpenPorts P none => nomatch i)
  | some _ =>
    rfl

/-- For every constructor `a : S`, `diagDiagram P a` has a well-founded prerequisite
relation (witnessed by `diagUnfold P a`). -/
theorem diagDiagram_wf (P : S → Type u) (a : S) :
    WellFounded (diagDiagram P a).Earlier :=
  (diagDiagram P a).unfolds_iff.mp ⟨diagUnfold P a, diagDiagram_unfolds P a⟩

/-- Whenever `P a` is nonempty, the open source `none` is backward-reachable from the
root, so `diagDiagram P a` is `Rooted`. -/
theorem diagDiagram_rooted (P : S → Type u) {a : S} (h : Nonempty (P a)) :
    (diagDiagram P a).Rooted := by
  rcases h with ⟨i⟩
  intro n
  cases n with
  | none =>
    exact ⟨[⟨some a, i⟩], Diagram.At.down (D := diagDiagram P a) Diagram.At.root i⟩
  | some u =>
    cases u
    exact ⟨[], Diagram.At.root⟩

/-- Whenever `a` has two distinct ports `i ≠ j`, the shared open source `none` is
reached along two distinct addresses from the root, refuting `NoSharing`. -/
theorem diagDiagram_not_noSharing (P : S → Type u) {a : S} {i j : P a} (hij : i ≠ j) :
    ¬ (diagDiagram P a).NoSharing := by
  intro hns
  have hi : (diagDiagram P a).At none [⟨some a, i⟩] :=
    Diagram.At.down (D := diagDiagram P a) Diagram.At.root i
  have hj : (diagDiagram P a).At none [⟨some a, j⟩] :=
    Diagram.At.down (D := diagDiagram P a) Diagram.At.root j
  have hpq : ([⟨some a, i⟩] : Addr (OpenPorts P)) = [⟨some a, j⟩] := hns hi hj
  have hsig : (⟨some a, i⟩ : Sigma (OpenPorts P)) = ⟨some a, j⟩ :=
    congrArg
      (fun l : Addr (OpenPorts P) =>
        match l with | x :: _ => x | [] => (⟨some a, i⟩ : Sigma (OpenPorts P)))
      hpq
  have hheq : HEq i j := by
    have h : ∀ {p q : Sigma (OpenPorts P)}, p = q → HEq p.2 q.2 := by
      intro p q h
      cases h
      exact HEq.rfl
    exact h hsig
  exact hij (eq_of_heq hheq)

/-- Exact correspondence between general diagram feasibility `MayUse` on `diagDiagram P a`
and single-step diagonal reuse `DiagonalUse R X a`. -/
theorem mayUse_diagDiagram_iff {P : S → Type u} {V : Type u}
    (R : Law P V) (X : V → Prop) (a : S) :
    MayUse R X (diagDiagram P a) ↔ DiagonalUse R X a := by
  constructor
  · rintro ⟨v, hvX, f, hrun⟩
    have hnone : f none = v := hrun none
    have hsome : R a (fun _ => f none) (f (some PUnit.unit)) := hrun (some PUnit.unit)
    rw [hnone] at hsome
    exact ⟨v, hvX, f (some PUnit.unit), hsome⟩
  · rintro ⟨v, hvX, w, hR⟩
    let f : Option PUnit.{u+1} → V := fun n =>
      match n with
      | none => v
      | some _ => w
    refine ⟨v, hvX, f, fun n => ?_⟩
    cases n with
    | none => exact rfl
    | some _ => exact hR

/-! ### Part 2: Exact `ForkSame` Boundary on `diagDiagram` -/

/-- Exact signature boundary for `ForkSame` trees on the single-step diagonal diagram:
agreeing on all families of independent downstream requirements forces agreement on
`diagDiagram P a` across all laws `R` and constructors `a` if and only if every port
type is subsingleton whenever `Tree P` is nonempty. -/
theorem diagDiagram_forkSame_boundary (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V) (t u : Tree P),
      ForkSame R (Builds R t) (Builds R u) →
      ∀ a : S, MayUse R (Builds R t) (diagDiagram P a) ↔
        MayUse R (Builds R u) (diagDiagram P a)) ↔
    (Nonempty (Tree P) → ∀ a (i j : P a), i = j) := by
  refine Iff.trans ?_ (diagonal_boundary P)
  constructor
  · intro h V R t u hfork a
    exact (mayUse_diagDiagram_iff R (Builds R t) a).symm.trans
      ((h V R t u hfork a).trans (mayUse_diagDiagram_iff R (Builds R u) a))
  · intro h V R t u hfork a
    exact (mayUse_diagDiagram_iff R (Builds R t) a).trans
      ((h V R t u hfork a).trans (mayUse_diagDiagram_iff R (Builds R u) a).symm)

/-! ### Part 3: Exact Determinate Boundary Across Arbitrary Signatures -/

/-- Under a determinate law `R` and a possible tree `t` (essential when `P a` is empty,
where `.node a (fun _ => t)` can be possible even if `t` is not), `DiagonalUse` from
`Builds R t` at constructor `a` coincides with possibility of `.node a (fun _ => t)`. -/
theorem diagonalUse_builds_iff_possible_of_determinate {P : S → Type u} {V : Type u}
    {R : Law P V} (hd : Determinate R) {t : Tree P} (ht : Possible R t) (a : S) :
    DiagonalUse R (Builds R t) a ↔ Possible R (.node a (fun _ => t)) := by
  constructor
  · rintro ⟨v, hv, w, hR⟩
    exact ⟨w, (builds_node R a (fun _ => t) w).mpr ⟨fun _ => v, hR, fun _ => hv⟩⟩
  · rintro ⟨w, hw⟩
    rcases (builds_node R a (fun _ => t) w).mp hw with ⟨g, hR, hkids⟩
    rcases ht with ⟨v, hv⟩
    have hg : g = fun _ => v := funext fun i => builds_unique hd (hkids i) hv
    rw [hg] at hR
    exact ⟨v, hv, w, hR⟩

/-- Necessity via `FinSupport` and `literal`: under determinate laws, agreement on the
single-step diagonal diagrams `diagDiagram P a` for contextually equivalent trees already
forces `FinitePorts P` whenever `Tree P` is nonempty. -/
theorem finitePorts_of_determinate_diagDiagram (P : S → Type u)
    (h : ∀ (V : Type u) (R : Law P V), Determinate R → ∀ t u, Equiv (Possible R) t u →
      ∀ a : S, MayUse R (Builds R t) (diagDiagram P a) ↔
        MayUse R (Builds R u) (diagDiagram P a)) :
    Nonempty (Tree P) → FinitePorts P := by
  intro hne a
  rcases exists_leaf hne with ⟨b, hb⟩
  let t₀ : Tree P := leaf b hb
  let L : Tree P → Prop := FinSupport t₀
  let R : Law P (Tree P) := literal L
  let t₁ : Tree P := .node a (fun _ => t₀)
  have hL : Hereditary L := hereditary_finSupport t₀
  have hd : Determinate R := determinate_literal L
  have ht₀L : L t₀ := finSupport_leaf b hb
  have ht₁L : L t₁ := finSupport_const ht₀L a
  have hpos : ∀ x, Possible R x ↔ L x := possible_literal hL
  have ht₀ : Possible R t₀ := (hpos t₀).mpr ht₀L
  have ht₁ : Possible R t₁ := (hpos t₁).mpr ht₁L
  have heqL : Equiv L t₀ t₁ := finSupport_equiv_of_live ht₀L ht₁L
  have heqR : Equiv (Possible R) t₀ t₁ := fun c =>
    (hpos (plug c t₀)).trans ((heqL c).trans (hpos (plug c t₁)).symm)
  have hdiag₀ : DiagonalUse R (Builds R t₀) a :=
    (diagonalUse_builds_iff_possible_of_determinate hd ht₀ a).mpr ht₁
  have hmay₀ : MayUse R (Builds R t₀) (diagDiagram P a) :=
    (mayUse_diagDiagram_iff R (Builds R t₀) a).mpr hdiag₀
  have hmay₁ : MayUse R (Builds R t₁) (diagDiagram P a) :=
    (h (Tree P) R hd t₀ t₁ heqR a).mp hmay₀
  have hdiag₁ : DiagonalUse R (Builds R t₁) a :=
    (mayUse_diagDiagram_iff R (Builds R t₁) a).mp hmay₁
  have hpos₁ : Possible R (.node a (fun _ => t₁)) :=
    (diagonalUse_builds_iff_possible_of_determinate hd ht₁ a).mp hdiag₁
  have hbad : L (.node a (fun _ => t₁)) := (hpos (.node a (fun _ => t₁))).mp hpos₁
  rcases ((finSupport_node t₀ a (fun _ => t₁)).mp hbad).1 with ⟨l, hl⟩
  exact ⟨l, fun i => hl i (node_ne_leaf hb (fun _ => t₀) i)⟩

/-- Exact determinate shared-substitution boundary across arbitrary signatures: for every
determinate law `R` on `P`, single-hole contextual equivalence `Equiv (Possible R)`
implies `MayUse` agreement on all well-founded open-input diagrams if and only if
`FinitePorts P` holds whenever `Tree P` is nonempty. -/
theorem determinate_mayUse_boundary (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), Determinate R → ∀ t u, Equiv (Possible R) t u →
      ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        (MayUse R (Builds R t) D ↔ MayUse R (Builds R u) D)) ↔
    (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall
    exact finitePorts_of_determinate_diagDiagram P fun V R hd t u heq a =>
      hall V R hd t u heq (Option PUnit.{u+1}) (diagDiagram P a) (diagDiagram_wf P a)
  · intro hfin V R hd t u heq
    exact (equiv_iff_mayUse_of_determinate_finitePorts hd (hfin ⟨t⟩) t u).mp heq

end Intrinsic.Formation
