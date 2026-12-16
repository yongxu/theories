import TreeDiagram

/-!
# TreeCopies: Disjoint Realization of Independent Formation Trees

This module packages `tree_diagram` as a chosen rooted, well-founded,
sharing-free diagram `treeCopy t` for each formation tree `t : Tree P`, and
constructs the disjoint union `A.withCopies s` attaching one independent
`treeCopy (s n)` component for each index `n : N` alongside a base diagram `A`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u}

private theorem treeCopy_exists (t : Tree P) :
    ∃ p : Σ M : Type u, Diagram P M,
      p.2.Rooted ∧ WellFounded p.2.Earlier ∧ p.2.NoSharing ∧
      ∀ (V : Type u) (R : Law P V) (v : V), p.2.outputs R v ↔ Builds R t v := by
  rcases tree_diagram t with ⟨M, D, hroot, hw, hns, hout⟩
  exact ⟨⟨M, D⟩, hroot, hw, hns, hout⟩

/-- Chosen rooted, well-founded, sharing-free diagram realizing the formation tree `t`. -/
noncomputable def treeCopy (t : Tree P) : Σ M : Type u, Diagram P M :=
  Classical.choose (treeCopy_exists t)

/-- Structural properties and root-output faithfulness of `treeCopy t`. -/
theorem treeCopy_spec (t : Tree P) :
    (treeCopy t).2.Rooted ∧ WellFounded (treeCopy t).2.Earlier ∧ (treeCopy t).2.NoSharing ∧
      ∀ (V : Type u) (R : Law P V) (v : V), (treeCopy t).2.outputs R v ↔ Builds R t v :=
  Classical.choose_spec (treeCopy_exists t)

/-- Feasibility of `treeCopy t` under `R` coincides with `Possible R t`. -/
theorem feasible_treeCopy {V : Type u} (t : Tree P) (R : Law P V) :
    (treeCopy t).2.Feasible R ↔ Possible R t := by
  rw [(treeCopy t).2.feasible_iff_exists_output R]
  have hout := (treeCopy_spec t).2.2.2 V R
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (hout v).mp hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, (hout v).mpr hv⟩

/-- Under `FinitePorts P`, the node type of `treeCopy t` is finitely covered. -/
theorem covered_treeCopy (hp : FinitePorts P) (t : Tree P) :
    Covered (fun _ : (treeCopy t).1 => True) :=
  (treeCopy t).2.covered_of_rooted hp (treeCopy_spec t).1 (treeCopy_spec t).2.1

namespace Diagram

/-- Disjoint node type combining `M` with one independent `treeCopy (s n)` for each `n : N`. -/
abbrev WithCopies {N : Type u} (M : Type u) (s : N → Tree P) : Type u :=
  Sum M (Σ n : N, (treeCopy (s n)).1)

variable {M N V : Type u}

/-- Disjoint union of `A` with one sharing-free `treeCopy (s n)` component per `n : N`,
keeping `.inl A.root` as root and wiring strictly within each component. -/
noncomputable def withCopies (A : Diagram P M) (s : N → Tree P) :
    Diagram P (WithCopies M s) where
  root := .inl A.root
  op := fun
    | .inl m => A.op m
    | .inr x => (treeCopy (s x.1)).2.op x.2
  src := fun
    | .inl m => fun i => .inl (A.src m i)
    | .inr x => fun i => .inr ⟨x.1, (treeCopy (s x.1)).2.src x.2 i⟩

/-- `A.withCopies s` is feasible under `R` iff `A` is feasible and every `s n` is possible. -/
theorem feasible_withCopies (A : Diagram P M) (s : N → Tree P) (R : Law P V) :
    (A.withCopies s).Feasible R ↔ A.Feasible R ∧ ∀ n, Possible R (s n) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun m => f (.inl m), fun m => hf (.inl m)⟩, fun n => ?_⟩
    exact (feasible_treeCopy (s n) R).mp
      ⟨fun x => f (.inr ⟨n, x⟩), fun x => hf (.inr ⟨n, x⟩)⟩
  · rintro ⟨⟨fA, hfA⟩, hpos⟩
    have hchoose : ∀ n : N, ∃ g : (treeCopy (s n)).1 → V, (treeCopy (s n)).2.Runs R g :=
      fun n => (feasible_treeCopy (s n) R).mpr (hpos n)
    rcases Classical.axiomOfChoice hchoose with ⟨g, hg⟩
    let f : WithCopies M s → V := fun
      | .inl m => fA m
      | .inr x => g x.1 x.2
    refine ⟨f, fun w => ?_⟩
    cases w with
    | inl m => exact hfA m
    | inr x => exact hg x.1 x.2

/-- Attaching `treeCopy (s n)` components preserves well-foundedness of `Earlier`. -/
theorem wf_withCopies (A : Diagram P M) (s : N → Tree P) (ha : WellFounded A.Earlier) :
    WellFounded (A.withCopies s).Earlier := by
  rcases A.unfolds_iff.mpr ha with ⟨tA, htA⟩
  have hchoose : ∀ n : N, ∃ t : (treeCopy (s n)).1 → Tree P, (treeCopy (s n)).2.Unfolds t :=
    fun n => (treeCopy (s n)).2.unfolds_iff.mpr (treeCopy_spec (s n)).2.1
  rcases Classical.axiomOfChoice hchoose with ⟨tC, htC⟩
  let t : WithCopies M s → Tree P := fun
    | .inl m => tA m
    | .inr x => tC x.1 x.2
  refine (A.withCopies s).unfolds_iff.mp ⟨t, fun w => ?_⟩
  cases w with
  | inl m => exact htA m
  | inr x => exact htC x.1 x.2

/-- Under `FinitePorts P`, finite covers of `M` and `N` lift to a finite cover of `WithCopies M s`. -/
theorem covered_withCopies (_A : Diagram P M) (s : N → Tree P) (hp : FinitePorts P)
    (ha : Covered (fun _ : M => True)) (hn : Covered (fun _ : N => True)) :
    Covered (fun _ : WithCopies M s => True) := by
  rcases ha with ⟨lM, hlM⟩
  rcases hn with ⟨lN, hlN⟩
  let lC : ∀ n : N, List (treeCopy (s n)).1 :=
    fun n => Classical.choose (covered_treeCopy hp (s n))
  have hlC : ∀ n (x : (treeCopy (s n)).1), x ∈ lC n :=
    fun n x => Classical.choose_spec (covered_treeCopy hp (s n)) x trivial
  let left : List (WithCopies M s) := lM.map Sum.inl
  let right : List (WithCopies M s) :=
    lN.flatMap (fun n => (lC n).map (fun x => (Sum.inr ⟨n, x⟩ : WithCopies M s)))
  refine ⟨left ++ right, fun w _ => ?_⟩
  cases w with
  | inl m =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m, hlM m trivial, rfl⟩))
  | inr x =>
    rcases x with ⟨n, x⟩
    exact List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨n, hlN n trivial,
        List.mem_map.mpr ⟨x, hlC n x, rfl⟩⟩))

end Diagram

end

end Intrinsic.Formation
