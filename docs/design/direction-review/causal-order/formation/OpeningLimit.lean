import OpeningPaths
import InfiniteIndex
import PortBoundary

/-!
# OpeningLimit: Universal Port-Finiteness Boundary for Recovering Dependency from Opening Paths

This module characterizes exactly when an arbitrary constructor port signature `P : S → Type u`
guarantees that, for every local formation law `R : Law P V` and every well-founded diagram
`D : Diagram P N` in the same universe `Type u`, strict prerequisite dependency to every
occurring node is recovered by finite paths of one-step `Opens D R` edges:

  `(∀ (V N : Type u) (R : Law P V) (D : Diagram P N), WellFounded D.Earlier → Recovers D R)`
    `↔ (Nonempty (Tree P) → FinitePorts P)`

- **Sufficiency**: on any well-founded diagram `D`, `D.unfolds_iff` produces a formation tree
  `t D.root : Tree P`, witnessing `Nonempty (Tree P)` and supplying `FinitePorts P`, whence
  `recovers_of_finitePorts` yields `Recovers D R`. (When `Tree P` is empty, no well-founded
  diagram exists at all, so `Recovers D R` holds vacuously: `recovers_of_empty_trees`.)
- **Necessity**: whenever `Tree P` is nonempty (yielding a zero-port leaf constructor `b` via
  `exists_leaf`) and some constructor `a` has no finite port list (`unbounded_index` gives
  `f : P a → Nat` with `∀ n, ∃ i, n < f i`), we construct a well-founded diagram on
  `Option (ULift.{u, 0} Nat)` whose top node `none` applies `a` to `some (ULift.up (f i))`,
  whose stage `0` applies `b`, and whose stage `n + 1` applies `a` uniformly to stage `n`.
  Every stage `n` strictly precedes `some (ULift.up (f i))` for some `i` with `n < f i`,
  which in turn directly feeds `none`; thus `none` has strict prerequisites yet no
  `Immediate` predecessor (`no_last_predecessor`). Even under the trivial permissive law on
  `PUnit.{u + 1}` — where the entire diagram is globally feasible (`D.Feasible`) and every
  node occurs (`occurs_of_feasible`) — both `LastPredecessors` and `Recovers` fail
  (`exists_not_recovers_of_infinite_port`).

Scope note: this characterizes universal recovery across *all* local laws and well-founded
diagrams on `P`; it does not claim that an individual law or diagram on an infinite-port
signature must fail `Recovers`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private def limitOp {S : Type u} (b a : S) : Option (ULift.{u, 0} Nat) → S
  | none => a
  | some (ULift.up 0) => b
  | some (ULift.up (_ + 1)) => a

private def limitSrc {S : Type u} {P : S → Type u}
    (b a : S) (hb : P b → False) (f : P a → Nat) :
    ∀ x : Option (ULift.{u, 0} Nat), P (limitOp b a x) → Option (ULift.{u, 0} Nat)
  | none, i => some (ULift.up (f i))
  | some (ULift.up 0), i => False.elim (hb i)
  | some (ULift.up (n + 1)), _ => some (ULift.up n)

private def limitDiagram {S : Type u} {P : S → Type u}
    (b a : S) (hb : P b → False) (f : P a → Nat) :
    Diagram P (Option (ULift.{u, 0} Nat)) where
  root := none
  op := limitOp b a
  src := limitSrc b a hb f

private theorem limitDiagram_acc_stage {S : Type u} {P : S → Type u}
    (b a : S) (hb : P b → False) (f : P a → Nat) :
    ∀ n : Nat, Acc (limitDiagram b a hb f).Earlier (some (ULift.up n))
  | 0 =>
    Acc.intro _ fun _ hy => by
      rcases hy with ⟨i, _⟩
      exact False.elim (hb i)
  | n + 1 =>
    Acc.intro _ fun _ hy => by
      rcases hy with ⟨_, rfl⟩
      exact limitDiagram_acc_stage b a hb f n

private theorem limitDiagram_wf {S : Type u} {P : S → Type u}
    (b a : S) (hb : P b → False) (f : P a → Nat) :
    WellFounded (limitDiagram b a hb f).Earlier := by
  refine WellFounded.intro fun x => ?_
  cases x with
  | none =>
    refine Acc.intro _ fun _ hy => ?_
    rcases hy with ⟨i, rfl⟩
    exact limitDiagram_acc_stage b a hb f (f i)
  | some u =>
    cases u with
    | up n => exact limitDiagram_acc_stage b a hb f n

private theorem limitDiagram_earlier_succ {S : Type u} {P : S → Type u}
    (b a : S) (hb : P b → False) (f : P a → Nat) (i₀ : P a) (n : Nat) :
    (limitDiagram b a hb f).Earlier (some (ULift.up n)) (some (ULift.up (n + 1))) :=
  ⟨i₀, rfl⟩

private theorem limitDiagram_transGen_lt {S : Type u} {P : S → Type u}
    (b a : S) (hb : P b → False) (f : P a → Nat) (i₀ : P a)
    {n m : Nat} (h : n < m) :
    Relation.TransGen (limitDiagram b a hb f).Earlier
      (some (ULift.up n)) (some (ULift.up m)) := by
  have hle : Nat.le (n + 1) m := h
  clear h
  induction hle with
  | refl =>
    exact Relation.TransGen.single (limitDiagram_earlier_succ b a hb f i₀ n)
  | step _ ih =>
    exact Relation.TransGen.tail ih (limitDiagram_earlier_succ b a hb f i₀ _)

private theorem limitDiagram_earlier_top {S : Type u} {P : S → Type u}
    (b a : S) (hb : P b → False) (f : P a → Nat) (i : P a) :
    (limitDiagram b a hb f).Earlier (some (ULift.up (f i))) none :=
  ⟨i, rfl⟩

/-- If a formation diagram `D` is globally feasible under `R`, then every node of `D`
occurs in the full realizable cut. -/
theorem occurs_of_feasible {S V N : Type u} {P : S → Type u}
    {D : Diagram P N} {R : Law P V} (hfeas : D.Feasible R) (k : N) :
    Occurs D R k :=
  ⟨{ holds := fun _ => True
     closed := fun _ _ _ => True.intro
     realized := (D.full_atCut R).mpr hfeas }, True.intro⟩

/-- Whenever `Tree P` is nonempty and some constructor `a` has no finite port list,
there exists a well-founded diagram `D` in `Type u` that is globally feasible under
the trivial `PUnit.{u + 1}` law and has a node `k` with strict prerequisites yet no
`Immediate` predecessor. -/
theorem no_last_predecessor {S : Type u} {P : S → Type u}
    (hne : Nonempty (Tree P)) {a : S} (hinf : ¬ ∃ l : List (P a), ∀ i, i ∈ l) :
    ∃ (N : Type u) (D : Diagram P N) (k : N),
      WellFounded D.Earlier ∧
      D.Feasible (fun _ _ (_ : PUnit.{u + 1}) => True) ∧
      (∃ n, Relation.TransGen D.Earlier n k) ∧
      (∀ n, ¬ Immediate D n k) := by
  rcases exists_leaf hne with ⟨b, hb⟩
  rcases unbounded_index hinf with ⟨f, hf⟩
  rcases hf 0 with ⟨i₀, h0⟩
  let D : Diagram P (Option (ULift.{u, 0} Nat)) := limitDiagram b a hb f
  refine ⟨Option (ULift.{u, 0} Nat), D, none,
    limitDiagram_wf b a hb f,
    ⟨fun _ => PUnit.unit, fun _ => True.intro⟩,
    ⟨some (ULift.up 0), Relation.TransGen.trans
      (limitDiagram_transGen_lt b a hb f i₀ h0)
      (Relation.TransGen.single (limitDiagram_earlier_top b a hb f i₀))⟩,
    ?_⟩
  intro x himm
  cases x with
  | none =>
    exact himm.2 ⟨none, himm.1, himm.1⟩
  | some u =>
    cases u with
    | up n =>
      rcases hf n with ⟨i, hni⟩
      exact himm.2 ⟨some (ULift.up (f i)),
        limitDiagram_transGen_lt b a hb f i₀ hni,
        Relation.TransGen.single (limitDiagram_earlier_top b a hb f i)⟩

/-- On any signature with a nonempty tree domain and an infinite-port constructor `a`,
there is a well-founded diagram `D` in `Type u` that is globally feasible under the
trivial permissive law on `PUnit.{u + 1}` (so every node occurs), yet fails both
`LastPredecessors` and `Recovers`. -/
theorem exists_not_recovers_of_infinite_port {S : Type u} {P : S → Type u}
    (hne : Nonempty (Tree P)) {a : S} (hinf : ¬ ∃ l : List (P a), ∀ i, i ∈ l) :
    ∃ (N : Type u) (D : Diagram P N) (k : N),
      let R : Law P PUnit.{u + 1} := fun _ _ _ => True
      WellFounded D.Earlier ∧
      D.Feasible R ∧
      Occurs D R k ∧
      ¬ LastPredecessors D R ∧
      ¬ Recovers D R := by
  rcases no_last_predecessor hne hinf with ⟨N, D, k, hw, hfeas, ⟨n, hnk⟩, hno⟩
  let R : Law P PUnit.{u + 1} := fun _ _ _ => True
  have hocc : Occurs D R k := occurs_of_feasible hfeas k
  have hnotLast : ¬ LastPredecessors D R := fun hlast => by
    rcases hlast n k hocc hnk with ⟨m, _, himm⟩
    exact hno m himm
  have hnotRec : ¬ Recovers D R := fun hrec =>
    hnotLast ((recovers_iff D R hw).mp hrec)
  exact ⟨N, D, k, hw, hfeas, hocc, hnotLast, hnotRec⟩

/-- On an empty tree domain, no well-founded diagram exists, so `Recovers D R` holds
vacuously for every diagram and local law. -/
theorem recovers_of_empty_trees {S V N : Type u} {P : S → Type u}
    (hempty : ¬ Nonempty (Tree P)) (D : Diagram P N) (R : Law P V)
    (hw : WellFounded D.Earlier) : Recovers D R := by
  rcases D.unfolds_iff.mpr hw with ⟨t, _⟩
  exact False.elim (hempty ⟨t D.root⟩)

/-- Exact universal boundary for recovering strict prerequisite dependency from finite
paths of `Opens` edges: recovery holds across all local laws and all well-founded
diagrams in `Type u` if and only if `FinitePorts P` holds whenever `Tree P` is nonempty.
Does not claim that a given individual law or diagram on an infinite-port signature must
fail recovery. -/
theorem universal_recovers_iff {S : Type u} (P : S → Type u) :
    (∀ (V N : Type u) (R : Law P V) (D : Diagram P N),
      WellFounded D.Earlier → Recovers D R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall hne a
    apply Classical.byContradiction
    intro hinf
    rcases exists_not_recovers_of_infinite_port hne hinf with
      ⟨N, D, _, hw, _, _, _, hnotRec⟩
    exact hnotRec (hall PUnit.{u + 1} N (fun _ _ _ => True) D hw)
  · intro hfin _ _ R D hw
    rcases D.unfolds_iff.mpr hw with ⟨t, _⟩
    exact recovers_of_finitePorts D R hw (hfin ⟨t D.root⟩)

/-- Specialization of `universal_recovers_iff` to nonempty tree signatures. -/
theorem universal_recovers_iff_of_nonempty {S : Type u} {P : S → Type u}
    (hne : Nonempty (Tree P)) :
    (∀ (V N : Type u) (R : Law P V) (D : Diagram P N),
      WellFounded D.Earlier → Recovers D R) ↔ FinitePorts P :=
  ⟨fun h => (universal_recovers_iff P).mp h hne,
   fun h => (universal_recovers_iff P).mpr (fun _ => h)⟩

/-- Even restricted to globally feasible well-founded diagrams (where every node occurs),
universal recovery still characterizes `Nonempty (Tree P) → FinitePorts P`. -/
theorem universal_feasible_recovers_iff {S : Type u} (P : S → Type u) :
    (∀ (V N : Type u) (R : Law P V) (D : Diagram P N),
      WellFounded D.Earlier → D.Feasible R → Recovers D R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall hne a
    apply Classical.byContradiction
    intro hinf
    rcases exists_not_recovers_of_infinite_port hne hinf with
      ⟨N, D, _, hw, hfeas, _, _, hnotRec⟩
    exact hnotRec (hall PUnit.{u + 1} N (fun _ _ _ => True) D hw hfeas)
  · intro hfin V N R D hw _
    exact (universal_recovers_iff P).mpr hfin V N R D hw

/-- Equivalent universal boundary phrased directly in terms of `LastPredecessors`. -/
theorem universal_lastPredecessors_iff {S : Type u} (P : S → Type u) :
    (∀ (V N : Type u) (R : Law P V) (D : Diagram P N),
      WellFounded D.Earlier → LastPredecessors D R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall
    exact (universal_recovers_iff P).mp fun V N R D hw =>
      (recovers_iff D R hw).mpr (hall V N R D hw)
  · intro hfin V N R D hw
    exact (recovers_iff D R hw).mp ((universal_recovers_iff P).mpr hfin V N R D hw)

end Intrinsic.Formation
