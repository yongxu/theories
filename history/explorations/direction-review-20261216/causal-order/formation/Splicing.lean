import Transfer

/-!
# Splicing: Connecting Upstream Diagrams into Open Downstream Inputs

`OpenInputs` and `Transfer` parameterize a downstream open diagram
`E : Diagram (OpenPorts P) N` by an arbitrary set of source values `X : V → Prop`
via `pin R v`. This module closes that gap: it takes an arbitrary upstream
diagram `D : Diagram P M` (with arbitrary sharing, reconvergence, and multiple
endpoints) and splices `D.root` into **every** open-input (`none`) position of
`E`, yielding a genuine closed diagram `D.splice E : Diagram P (Sum M (Body E))`.

- `D.outputs R x` records that some run of `D` under `R` produces `x` at
  `D.root`.
- `Body E` collects the genuine internal nodes of `E` (`E.op n = some a`);
  `attach D E` maps every `none` node of `E` to `.inl D.root` and every internal
  node to its canonical representative in `Body E`, with no dummy nodes and no
  identification of distinct nodes merely sharing a value.
- `runs_splice_iff` and `outputs_splice` decompose runs and root outputs of
  `D.splice E` into an upstream run of `D` and a downstream run of `E` pinned at
  the same root value `v`; `feasible_splice` deduces
  `(D.splice E).Feasible R ↔ MayUse R (D.outputs R) E`.
- `feasible_splice_of_no_open` notes the boundary case where `E` has no open
  inputs: even though `D` and `E` are then disconnected in `D.splice E`, joint
  feasibility over `Sum M (Body E)` still requires upstream `D` to form.
- `earlier_wf_splice` preserves well-foundedness of `Earlier` without assuming
  `Rooted` on either `D` or `E`.
- `splice_feasible_imp_iff` and `splice_feasible_iff_iff` lift `mayUse_imp_iff`
  from abstract value sets to genuine upstream diagrams: `D` can be replaced by
  `D'` across all well-founded downstream diagrams `E` iff every `v` actually
  produced by `D` admits some `w` actually produced by `D'` with `Relabels R v w`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {M M' N V : Type u}

namespace Diagram

/-- A value `x : V` is an output of `D` under `R` when some valid run of `D`
takes value `x` at `D.root`. -/
def outputs (D : Diagram P M) (R : Law P V) (x : V) : Prop :=
  ∃ f, D.Runs R f ∧ f D.root = x

/-- `D` is feasible under `R` iff it produces at least one root output. -/
theorem feasible_iff_exists_output (D : Diagram P M) (R : Law P V) :
    D.Feasible R ↔ ∃ x, D.outputs R x :=
  ⟨fun ⟨f, hf⟩ => ⟨f D.root, ⟨f, hf, rfl⟩⟩, fun ⟨_, ⟨f, hf, _⟩⟩ => ⟨f, hf⟩⟩

/-- Genuine internal nodes of an open diagram `E`: pairs of a constructor
`a : S` and a node `n : N` realizing `some a`. Open-input (`none`) nodes are
excluded because splicing maps them directly to `.inl D.root`. -/
abbrev Body (E : Diagram (OpenPorts P) N) : Type u :=
  Σ a : S, {n : N // E.op n = some a}

private def attachAux (D : Diagram P M) (E : Diagram (OpenPorts P) N) (n : N) :
    (o : Option S) → E.op n = o → Sum M (Body E)
  | none, _ => .inl D.root
  | some a, h => .inr ⟨a, ⟨n, h⟩⟩

/-- Map every node of `E` into `Sum M (Body E)`: every open-input (`none`) node
lands on the single shared interface `.inl D.root`, while every genuine internal
node (`some a`) lands on its canonical representative in `Body E`. -/
def attach (D : Diagram P M) (E : Diagram (OpenPorts P) N) (n : N) : Sum M (Body E) :=
  attachAux D E n (E.op n) rfl

private theorem attach_eq_aux (D : Diagram P M) (E : Diagram (OpenPorts P) N) {n : N}
    {o : Option S} (h : E.op n = o) :
    attach D E n = attachAux D E n o h := by
  cases h
  rfl

/-- On an open-input node of `E`, `attach` lands on `.inl D.root`. -/
theorem attach_none (D : Diagram P M) (E : Diagram (OpenPorts P) N) {n : N}
    (h : E.op n = none) : attach D E n = .inl D.root :=
  attach_eq_aux D E h

/-- On an internal node of `E` with constructor `some a`, `attach` lands on its
canonical representative in `Body E`. -/
theorem attach_some (D : Diagram P M) (E : Diagram (OpenPorts P) N) {n : N} {a : S}
    (h : E.op n = some a) : attach D E n = .inr ⟨a, ⟨n, h⟩⟩ :=
  attach_eq_aux D E h

/-- Transport a port `i : P a` across `h : E.op n = some a` to obtain the
corresponding prerequisite node of `n` in `E`. -/
def internalSrc (E : Diagram (OpenPorts P) N) {n : N} {a : S}
    (h : E.op n = some a) (i : P a) : N :=
  E.src n (cast (congrArg (OpenPorts P) h.symm) i)

/-- Splice upstream `D` into every open-input (`none`) position of downstream `E`,
with `.inl D.root` as the sole interface between them. All nodes of `D` and all
internal nodes `Body E` remain distinct real nodes of the closed diagram. -/
def splice (D : Diagram P M) (E : Diagram (OpenPorts P) N) :
    Diagram P (Sum M (Body E)) where
  root := attach D E E.root
  op := fun
    | .inl m => D.op m
    | .inr b => b.1
  src := fun
    | .inl m => fun i => .inl (D.src m i)
    | .inr b => fun i => attach D E (internalSrc E b.2.2 i)

private theorem pin_step_iff {R : Law P V} {v : V} {g : N → V} {x : V}
    (o : Option S) (s : OpenPorts P o → N) :
    pin R v o (fun i => g (s i)) x ↔
      (o = none → x = v) ∧
      ∀ (a : S) (h : o = some a),
        R a (fun i => g (s (cast (congrArg (OpenPorts P) h.symm) i))) x := by
  cases o with
  | none =>
    constructor
    · intro h
      exact ⟨fun _ => h, fun _ hne => by cases hne⟩
    · intro ⟨hnone, _⟩
      exact hnone rfl
  | some a =>
    constructor
    · intro h
      refine ⟨(fun hne => by cases hne), fun b hb => ?_⟩
      injection hb with hab
      cases hab
      exact h
    · intro ⟨_, hsome⟩
      exact hsome a rfl

/-- Local `Runs` condition for an open diagram `E` under `pin R v` at node `n`,
split into open-input (`none`) and internal-constructor (`some a`) cases. -/
theorem runs_pin_node_iff (E : Diagram (OpenPorts P) N) (R : Law P V) (v : V)
    (g : N → V) (n : N) :
    pin R v (E.op n) (fun i => g (E.src n i)) (g n) ↔
      (E.op n = none → g n = v) ∧
      ∀ (a : S) (h : E.op n = some a),
        R a (fun i => g (internalSrc E h i)) (g n) :=
  pin_step_iff (E.op n) (E.src n)

/-- Global `Runs` condition for an open diagram `E` under `pin R v`: every
open-input node takes value `v`, and every internal node satisfies `R` on its
transported prerequisites. -/
theorem runs_pin_iff (E : Diagram (OpenPorts P) N) (R : Law P V) (v : V) (g : N → V) :
    E.Runs (pin R v) g ↔
      (∀ n, E.op n = none → g n = v) ∧
      ∀ (n : N) (a : S) (h : E.op n = some a),
        R a (fun i => g (internalSrc E h i)) (g n) := by
  constructor
  · intro hrun
    exact ⟨fun n hn => ((runs_pin_node_iff E R v g n).mp (hrun n)).1 hn,
           fun n a ha => ((runs_pin_node_iff E R v g n).mp (hrun n)).2 a ha⟩
  · intro ⟨hnone, hsome⟩ n
    exact (runs_pin_node_iff E R v g n).mpr ⟨hnone n, hsome n⟩

/-- Run decomposition: an assignment `f` on `Sum M (Body E)` is a run of
`D.splice E` under `R` iff its left restriction is a run of `D` under `R` and
its pullback along `attach D E` is a run of `E` under `pin R (f (.inl D.root))`. -/
theorem runs_splice_iff (D : Diagram P M) (E : Diagram (OpenPorts P) N)
    (R : Law P V) (f : Sum M (Body E) → V) :
    (D.splice E).Runs R f ↔
      D.Runs R (fun m => f (.inl m)) ∧
      E.Runs (pin R (f (.inl D.root))) (fun n => f (attach D E n)) := by
  constructor
  · intro hf
    refine ⟨fun m => hf (.inl m),
      (runs_pin_iff E R (f (.inl D.root)) (fun n => f (attach D E n))).mpr ⟨?_, ?_⟩⟩
    · intro n hn
      exact congrArg f (attach_none D E hn)
    · intro n a ha
      rw [attach_some D E ha]
      exact hf (.inr ⟨a, ⟨n, ha⟩⟩)
  · intro ⟨hfD, hfE⟩ x
    cases x with
    | inl m => exact hfD m
    | inr b =>
      rcases b with ⟨a, ⟨n, ha⟩⟩
      have h :=
        ((runs_pin_iff E R (f (.inl D.root)) (fun n => f (attach D E n))).mp hfE).2 n a ha
      rw [attach_some D E ha] at h
      exact h

/-- Output decomposition: `D.splice E` outputs `w` under `R` iff `D` outputs
some value `v` under `R` from which `E`, with all open inputs pinned to `v`,
outputs `w`. -/
theorem outputs_splice (D : Diagram P M) (E : Diagram (OpenPorts P) N)
    (R : Law P V) (w : V) :
    (D.splice E).outputs R w ↔ ∃ v, D.outputs R v ∧ E.outputs (pin R v) w := by
  constructor
  · rintro ⟨f, hf, hroot⟩
    obtain ⟨hfD, hfE⟩ := (runs_splice_iff D E R f).mp hf
    exact ⟨f (.inl D.root), ⟨fun m => f (.inl m), hfD, rfl⟩,
      ⟨fun n => f (attach D E n), hfE, hroot⟩⟩
  · rintro ⟨v, ⟨fD, hfD, hDroot⟩, ⟨fE, hfE, hEroot⟩⟩
    let f : Sum M (Body E) → V := fun
      | .inl m => fD m
      | .inr b => fE b.2.1
    have hnone : ∀ n, E.op n = none → fE n = v :=
      ((runs_pin_iff E R v fE).mp hfE).1
    have hagree : ∀ n, f (attach D E n) = fE n := by
      intro n
      cases h : E.op n with
      | none =>
        rw [attach_none D E h]
        exact hDroot.trans (hnone n h).symm
      | some a =>
        rw [attach_some D E h]
    have hfE' : E.Runs (pin R (f (.inl D.root))) (fun n => f (attach D E n)) := by
      have hfun : (fun n => f (attach D E n)) = fE := funext hagree
      rw [hfun]
      change E.Runs (pin R (fD D.root)) fE
      rw [hDroot]
      exact hfE
    refine ⟨f, (runs_splice_iff D E R f).mpr ⟨hfD, hfE'⟩, ?_⟩
    exact (hagree E.root).trans hEroot

/-- Main splicing equivalence: the closed diagram `D.splice E` is feasible under
`R` iff `MayUse R (D.outputs R) E` holds. -/
theorem feasible_splice (D : Diagram P M) (E : Diagram (OpenPorts P) N) (R : Law P V) :
    (D.splice E).Feasible R ↔ MayUse R (D.outputs R) E := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (feasible_iff_exists_output (D.splice E) R).mp h
    obtain ⟨v, hvD, hvE⟩ := (outputs_splice D E R w).mp hw
    exact ⟨v, hvD, (feasible_iff_exists_output E (pin R v)).mpr ⟨w, hvE⟩⟩
  · rintro ⟨v, hvD, hE⟩
    obtain ⟨w, hwE⟩ := (feasible_iff_exists_output E (pin R v)).mp hE
    exact (feasible_iff_exists_output (D.splice E) R).mpr
      ⟨w, (outputs_splice D E R w).mpr ⟨v, hvD, hwE⟩⟩

/-- Boundary case with no open inputs: even when `E` has no `none` nodes (so `D`
and `E` are disconnected in `D.splice E`), feasibility of `D.splice E` still
requires upstream `D` itself to form alongside `E`. -/
theorem feasible_splice_of_no_open (D : Diagram P M) (E : Diagram (OpenPorts P) N)
    (R : Law P V) (hno : ∀ n, E.op n ≠ none) :
    (D.splice E).Feasible R ↔ D.Feasible R ∧ ∀ v, E.Feasible (pin R v) := by
  constructor
  · intro h
    obtain ⟨v, ⟨fD, hfD, _⟩, ⟨g, hg⟩⟩ := (feasible_splice D E R).mp h
    refine ⟨⟨fD, hfD⟩, fun w => ⟨g, (runs_pin_iff E R w g).mpr ⟨?_, ?_⟩⟩⟩
    · intro n hn
      exact False.elim (hno n hn)
    · exact ((runs_pin_iff E R v g).mp hg).2
  · rintro ⟨⟨fD, hfD⟩, hE⟩
    exact (feasible_splice D E R).mpr ⟨fD D.root, ⟨fD, hfD, rfl⟩, hE (fD D.root)⟩

/-- Splicing preserves well-foundedness of the prerequisite relation `Earlier`
without requiring `Rooted` on either `D` or `E`. -/
theorem earlier_wf_splice (D : Diagram P M) (E : Diagram (OpenPorts P) N)
    (hwD : WellFounded D.Earlier) (hwE : WellFounded E.Earlier) :
    WellFounded (D.splice E).Earlier := by
  have hleft : ∀ m : M, Acc (D.splice E).Earlier (.inl m) := by
    intro m
    refine hwD.induction (C := fun m => Acc (D.splice E).Earlier (.inl m)) m ?_
    intro m ih
    refine Acc.intro (r := (D.splice E).Earlier) (.inl m) ?_
    rintro y ⟨i, rfl⟩
    exact ih (D.src m i) ⟨i, rfl⟩
  have hattach : ∀ n : N, Acc (D.splice E).Earlier (attach D E n) := by
    intro n
    refine hwE.induction (C := fun n => Acc (D.splice E).Earlier (attach D E n)) n ?_
    intro n ih
    cases h : E.op n with
    | none =>
      rw [attach_none D E h]
      exact hleft D.root
    | some a =>
      rw [attach_some D E h]
      refine Acc.intro (r := (D.splice E).Earlier) (.inr ⟨a, ⟨n, h⟩⟩) ?_
      rintro y ⟨i, rfl⟩
      exact ih (internalSrc E h i) ⟨cast (congrArg (OpenPorts P) h.symm) i, rfl⟩
  refine WellFounded.intro fun x => ?_
  cases x with
  | inl m => exact hleft m
  | inr b =>
    rcases b with ⟨a, ⟨n, h⟩⟩
    have hb := hattach n
    rw [attach_some D E h] at hb
    exact hb

end Diagram

/-- Comparing two upstream diagrams `D` and `D'` across all well-founded
downstream open diagrams `E` in the same universe `u`: every `E` feasible when
spliced with `D` remains feasible when spliced with `D'` iff every root output
`v` actually produced by `D` admits a root output `w` actually produced by `D'`
satisfying `Relabels R v w`. -/
theorem splice_feasible_imp_iff (R : Law P V) (D : Diagram P M) (D' : Diagram P M') :
    (∀ (N : Type u) (E : Diagram (OpenPorts P) N), WellFounded E.Earlier →
        (D.splice E).Feasible R → (D'.splice E).Feasible R) ↔
      ∀ v, D.outputs R v → ∃ w, D'.outputs R w ∧ Relabels R v w := by
  have h := mayUse_imp_iff R (D.outputs R) (D'.outputs R)
  constructor
  · intro hspl
    exact h.mp fun N E hw hmay =>
      (D'.feasible_splice E R).mp (hspl N E hw ((D.feasible_splice E R).mpr hmay))
  · intro hrel N E hw hfeas
    exact (D'.feasible_splice E R).mpr
      (h.mpr hrel N E hw ((D.feasible_splice E R).mp hfeas))

/-- Mutual spliced feasibility of two upstream diagrams `D` and `D'` across all
well-founded downstream open diagrams `E` holds iff their root-output sets
mutually `Relabels`-cover each other. -/
theorem splice_feasible_iff_iff (R : Law P V) (D : Diagram P M) (D' : Diagram P M') :
    (∀ (N : Type u) (E : Diagram (OpenPorts P) N), WellFounded E.Earlier →
        ((D.splice E).Feasible R ↔ (D'.splice E).Feasible R)) ↔
      (∀ v, D.outputs R v → ∃ w, D'.outputs R w ∧ Relabels R v w) ∧
      (∀ w, D'.outputs R w → ∃ v, D.outputs R v ∧ Relabels R w v) := by
  constructor
  · intro h
    exact ⟨(splice_feasible_imp_iff R D D').mp fun N E hw => (h N E hw).mp,
           (splice_feasible_imp_iff R D' D).mp fun N E hw => (h N E hw).mpr⟩
  · rintro ⟨h₁, h₂⟩ N E hw
    exact ⟨(splice_feasible_imp_iff R D D').mpr h₁ N E hw,
           (splice_feasible_imp_iff R D' D).mpr h₂ N E hw⟩

end Intrinsic.Formation
