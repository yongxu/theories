import Unbounded
import FinitePart

/-!
# InfiniteDemand: Exact Universal Boundary Between Finite-Diagram Transfer and General `MayUse`

This module sharpens the unbounded nondeterministic boundary (`Unbounded`) from finite lists of
independent `Need R` requirements to **arbitrary finite well-founded open-input diagrams**
(`FiniteTransfer`), allowing arbitrary sharing, reconvergence, multiple endpoints, and arbitrary
(possibly infinite) port types `P : S → Type u`:

- `Unbounded.mayUse_of_finite`: under `Unbounded.law P`, every formation tree `t : Tree P`
  makes every well-founded open-input diagram `E` covered by a finite node list feasible
  (assigning each inhabited-port node the finite budget equal to its strict-successor count in
  the covering list, zero-input nodes `topVal`, and open slots a value built by `t` with
  threshold `l.length + 1`, without assuming finite in-degree).
- `exists_law_finiteTransfer_not_infinite`: whenever `Tree P` is nonempty and some constructor
  `a` has a port `k : P a`, `Unbounded.law P` makes every tree possible and exhibits two trees
  `t, u` that satisfy `FiniteTransfer` in both directions yet admit a well-founded open-input
  diagram accepting `t` and rejecting `u`.
- `universal_finiteTransfer_imp_mayUse_iff`: across all carriers `V : Type u`, all local
  relational laws `R : Law P V`, and all trees `t, u : Tree P`, `FiniteTransfer R (Builds R t)
  (Builds R u)` implies one-way `MayUse` preservation across all well-founded open-input diagrams
  in `Type u` if and only if `Nonempty (Tree P) → ∀ a : S, P a → False`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-! ### Part 1: Transitive-Closure Irreflexivity and Finite-List Counting Helpers -/

private theorem not_transGen_refl {α : Type u} {r : α → α → Prop}
    (hw : WellFounded r) (x : α) : ¬ Relation.TransGen r x x :=
  hw.transGen.induction (C := fun y => ¬ Relation.TransGen r y y) x
    fun y ih hyy => ih y hyy hyy

private noncomputable def countPred {α : Type u} (p : α → Prop) : List α → Nat
  | [] => 0
  | x :: xs =>
    match Classical.propDecidable (p x) with
    | isTrue _ => countPred p xs + 1
    | isFalse _ => countPred p xs

private theorem countPred_cons {α : Type u} (p : α → Prop) (x : α) (xs : List α) :
    countPred p (x :: xs) =
      match Classical.propDecidable (p x) with
      | isTrue _ => countPred p xs + 1
      | isFalse _ => countPred p xs := rfl

private theorem countPred_le_length {α : Type u} (p : α → Prop) (l : List α) :
    countPred p l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [countPred_cons]
    cases Classical.propDecidable (p x) with
    | isTrue _ => exact Nat.succ_le_succ ih
    | isFalse _ => exact Nat.le_trans ih (Nat.le_succ _)

private theorem countPred_le_of_imp {α : Type u} {p q : α → Prop}
    (himp : ∀ x, p x → q x) (l : List α) :
    countPred p l ≤ countPred q l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [countPred_cons, countPred_cons]
    cases Classical.propDecidable (p x) with
    | isTrue hpx =>
      cases Classical.propDecidable (q x) with
      | isTrue _ => exact Nat.succ_le_succ ih
      | isFalse hnqx => exact False.elim (hnqx (himp x hpx))
    | isFalse _ =>
      cases Classical.propDecidable (q x) with
      | isTrue _ => exact Nat.le_trans ih (Nat.le_succ _)
      | isFalse _ => exact ih

private theorem countPred_lt_of_imp {α : Type u} {p q : α → Prop}
    (himp : ∀ x, p x → q x) {l : List α} {y : α}
    (hmem : y ∈ l) (hqy : q y) (hnpy : ¬ p y) :
    countPred p l < countPred q l := by
  revert hmem
  induction l with
  | nil =>
    intro hmem
    cases hmem
  | cons x xs ih =>
    intro hmem
    cases hmem with
    | head =>
      rw [countPred_cons, countPred_cons]
      cases Classical.propDecidable (p y) with
      | isTrue hpy => exact False.elim (hnpy hpy)
      | isFalse _ =>
        cases Classical.propDecidable (q y) with
        | isTrue _ => exact Nat.succ_le_succ (countPred_le_of_imp himp xs)
        | isFalse hnqy => exact False.elim (hnqy hqy)
    | tail _ hmem' =>
      have hlt : countPred p xs < countPred q xs := ih hmem'
      rw [countPred_cons, countPred_cons]
      cases Classical.propDecidable (p x) with
      | isTrue hpx =>
        cases Classical.propDecidable (q x) with
        | isTrue _ => exact Nat.succ_le_succ hlt
        | isFalse hnqx => exact False.elim (hnqx (himp x hpx))
      | isFalse _ =>
        cases Classical.propDecidable (q x) with
        | isTrue _ => exact Nat.le_trans hlt (Nat.le_succ _)
        | isFalse _ => exact hlt

/-! ### Part 2: Arbitrary Finite Well-Founded Diagrams Under `Unbounded.law` -/

namespace Unbounded

section

variable {S : Type u} {P : S → Type u}

/-- Under `Unbounded.law P`, every formation tree `t : Tree P` makes every well-founded
open-input diagram `E` whose node type is covered by a finite list feasible, with no
finite-in-degree, rootedness, or no-sharing assumption. -/
theorem mayUse_of_finite {N : Type u} (t : Tree P) (E : Diagram (OpenPorts P) N)
    (hw : WellFounded E.Earlier) (hcov : Covered (fun _ : N => True)) :
    MayUse (law P) (Builds (law P) t) E := by
  rcases hcov with ⟨l, hl⟩
  let rank : N → Nat := fun n => countPred (fun m => Relation.TransGen E.Earlier n m) l
  have hrank_le : ∀ n : N, rank n ≤ l.length :=
    fun n => countPred_le_length (fun m => Relation.TransGen E.Earlier n m) l
  have hrank_lt : ∀ {k n : N}, E.Earlier k n → rank n < rank k := by
    intro k n hkn
    exact countPred_lt_of_imp
      (p := fun m => Relation.TransGen E.Earlier n m)
      (q := fun m => Relation.TransGen E.Earlier k m)
      (fun _ hnm => Relation.TransGen.trans (Relation.TransGen.single hkn) hnm)
      (hl n trivial) (Relation.TransGen.single hkn) (not_transGen_refl hw n)
  rcases builds_tall t (l.length + 1) with ⟨v, hvt, hTv⟩
  let valOf : Option S → N → Val.{u} := fun op n =>
    match op with
    | none => v
    | some b =>
      match Classical.propDecidable (Nonempty (P b)) with
      | isTrue _ => finVal.{u} (rank n)
      | isFalse _ => topVal.{u}
  let g : N → Val.{u} := fun n => valOf (E.op n) n
  have hTall_g : ∀ (k : N) (r : Nat), r ≤ l.length + 1 → r ≤ rank k → Tall r (g k) := by
    intro k r hrl hrk
    change Tall r (valOf (E.op k) k)
    cases E.op k with
    | none => exact tall_mono hrl hTv
    | some c =>
      dsimp only [valOf]
      cases Classical.propDecidable (Nonempty (P c)) with
      | isTrue _ => exact (tall_finVal_iff r (rank k)).mpr hrk
      | isFalse _ => exact tall_topVal r
  have hstep : ∀ (n : N) (op : Option S) (src : OpenPorts P op → N),
      (∀ i, E.Earlier (src i) n) →
      pin (law P) v op (fun i => g (src i)) (valOf op n) := by
    intro n op src hsrc
    cases op with
    | none => exact rfl
    | some b =>
      change law P b (fun i => g (src i)) (valOf (some b) n)
      dsimp only [valOf]
      cases Classical.propDecidable (Nonempty (P b)) with
      | isFalse hnb =>
        exact Or.inl ⟨fun i => hnb ⟨i⟩, rfl⟩
      | isTrue hb =>
        refine Or.inr ⟨hb, rank n, rfl, fun i => ?_⟩
        exact hTall_g (src i) (rank n + 1)
          (Nat.succ_le_succ (hrank_le n)) (hrank_lt (hsrc i))
  exact ⟨v, hvt, ⟨g, fun n => hstep n (E.op n) (E.src n) (fun i => ⟨i, rfl⟩)⟩⟩

/-- Under `Unbounded.law P`, any two formation trees `t, u` satisfy `FiniteTransfer`. -/
theorem finiteTransfer (t u : Tree P) :
    FiniteTransfer (law P) (Builds (law P) t) (Builds (law P) u) :=
  fun _ E hw hcov _ => mayUse_of_finite u E hw hcov

/-- Under `Unbounded.law P`, a zero-input leaf `leaf b hb` and an inhabited-port node
`.node a (fun _ => leaf b hb)` are separated by a well-founded open-input diagram accepting
the leaf and rejecting the inhabited-port node. -/
theorem exists_separating_diagram {b a : S} (hb : P b → False) (k : P a) :
    ∃ (N : Type u) (D : Diagram (OpenPorts P) N),
      WellFounded D.Earlier ∧
      MayUse (law P) (Builds (law P) (leaf b hb)) D ∧
      ¬ MayUse (law P) (Builds (law P) (.node a (fun _ => leaf b hb))) D := by
  have hnot : ¬ (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
      MayUse (law P) (Builds (law P) (leaf b hb)) D →
      MayUse (law P) (Builds (law P) (.node a (fun _ => leaf b hb))) D) := by
    intro hmay
    exact not_joint_inhabited_all_need (leaf b hb) k (fun _ => leaf b hb)
      (joint_imp_of_mayUse_imp (law P)
        (Builds (law P) (leaf b hb)) (Builds (law P) (.node a (fun _ => leaf b hb)))
        hmay (Need (law P)) (fun _ h => h) (joint_leaf_all_need hb))
  exact Classical.byContradiction fun hno =>
    hnot fun N D hw htD =>
      Classical.byContradiction fun hnu =>
        hno ⟨N, D, hw, htD, hnu⟩

end

end Unbounded

/-! ### Part 3: Concrete Separation Witness and Exact Universal Signature Boundary -/

section

variable {S : Type u}

/-- Whenever `Tree P` is nonempty and some constructor `a` has an inhabited port `k : P a`,
`Unbounded.law P` makes every tree possible and exhibits two trees `t, u` that are mutually
`FiniteTransfer`-equivalent across all finite well-founded open-input diagrams, yet some
well-founded open-input diagram accepts `t` and rejects `u`. -/
theorem exists_law_finiteTransfer_not_infinite {P : S → Type u}
    (hne : Nonempty (Tree P)) {a : S} (k : P a) :
    ∃ (t u : Tree P),
      (∀ s : Tree P, Possible (Unbounded.law P) s) ∧
      FiniteTransfer (Unbounded.law P)
        (Builds (Unbounded.law P) t) (Builds (Unbounded.law P) u) ∧
      FiniteTransfer (Unbounded.law P)
        (Builds (Unbounded.law P) u) (Builds (Unbounded.law P) t) ∧
      ∃ (N : Type u) (D : Diagram (OpenPorts P) N),
        WellFounded D.Earlier ∧
        MayUse (Unbounded.law P) (Builds (Unbounded.law P) t) D ∧
        ¬ MayUse (Unbounded.law P) (Builds (Unbounded.law P) u) D := by
  rcases exists_leaf hne with ⟨b, hb⟩
  exact ⟨leaf b hb, .node a (fun _ => leaf b hb),
    Unbounded.all_possible,
    Unbounded.finiteTransfer (leaf b hb) (.node a (fun _ => leaf b hb)),
    Unbounded.finiteTransfer (.node a (fun _ => leaf b hb)) (leaf b hb),
    Unbounded.exists_separating_diagram hb k⟩

/-- Under empty ports, `FiniteTransfer R X Y` implies one-way `MayUse` transfer on every
open-input diagram `D`: testing on a single open-input `none` node transfers non-emptiness
from `X` to `Y`, and `feasible_pin_of_no_ports` swaps the pinned source value. -/
theorem mayUse_imp_of_no_ports_of_finiteTransfer {P : S → Type u} {V N : Type u}
    (hno : ∀ a : S, P a → False) (R : Law P V) {X Y : V → Prop}
    (hft : FiniteTransfer R X Y) (D : Diagram (OpenPorts P) N) :
    MayUse R X D → MayUse R Y D := by
  rintro ⟨v, hvX, hfeas⟩
  rcases exists_of_finiteTransfer hft hvX with ⟨w, hwY⟩
  exact ⟨w, hwY, feasible_pin_of_no_ports hno R D hfeas⟩

/-- Exact universal signature boundary across all carriers `V : Type u`, all local relational
laws `R : Law P V`, and all formation trees `t, u : Tree P`: `FiniteTransfer` lifts to
one-way `MayUse` preservation across all well-founded open-input diagrams in `Type u` if
and only if `Nonempty (Tree P) → ∀ a : S, P a → False`. -/
theorem universal_finiteTransfer_imp_mayUse_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V) (t u : Tree P),
        FiniteTransfer R (Builds R t) (Builds R u) →
      ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        MayUse R (Builds R t) D → MayUse R (Builds R u) D) ↔
      (Nonempty (Tree P) → ∀ a : S, P a → False) := by
  constructor
  · intro hall hne a k
    rcases exists_law_finiteTransfer_not_infinite hne k with
      ⟨t, u, _, hft, _, N, D, hw, htD, hnuD⟩
    exact hnuD (hall Unbounded.Val.{u} (Unbounded.law P) t u hft N D hw htD)
  · intro hno V R t u hft N D _
    exact mayUse_imp_of_no_ports_of_finiteTransfer (hno ⟨t⟩) R hft D

end

end Intrinsic.Formation
