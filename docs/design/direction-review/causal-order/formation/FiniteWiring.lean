import EnabledWiring
import NextEvent

/-!
# FiniteWiring: Finite Well-Founded Feasibility from Finite One-Step Diagram Extensions

Without assuming finite ports (`FinitePorts P`), finite outputs (`FiniteOutputs R`),
determinacy, totality, or rootedness, this module proves that closure under one-step
extensions of finitely covered feasible well-founded diagrams by enabled activities
(`AllFiniteExtensions R`) suffices for every finitely covered well-founded diagram built
solely from enabled activities to be feasible under `R` (`AllFiniteWirings R`):

- `AllFiniteWirings R`: every well-founded diagram `D : Diagram P M` with finitely covered
  node type `M` (`Covered (fun _ : M => True)`) whose nodes all use enabled activities
  (`∀ m, Enabled (Possible R) (D.op m)`) is feasible under `R`.
- `AllFiniteExtensions R`: every feasible well-founded diagram on a finitely covered node
  type remains feasible after adjoining any enabled activity wired arbitrarily to its
  existing nodes.
- `AllFiniteExtensions.finiteWirings`: using the everywhere-permitting unit law
  `trivialLaw P : Law P PUnit.{u+1}` purely to enumerate downward-closed cuts of `D`,
  `cut_reach_iff` produces a finite chain of single-node covering steps in
  `cutOrder D (trivialLaw P)` from the empty cut to the full cut. Along each covering
  step `A → B` adding a ready node `n`, `AllFiniteExtensions R` (applied to the finitely
  covered restriction `D.restrict A.closed r` when `A` is nonempty, or `Enabled` directly
  when `A` is empty and hence `P (D.op n)` is empty) produces a realized frontier tuple in
  `D.atCut A.closed R` admitting `n`. Lifting `A` to an `R`-feasible `LiveCut D R` and
  passing through `canStart_iff`, `atom_added`, and `realized_of_subset` transfers
  realizability to `B`, concluding via `D.full_atCut`.
- `AllExtensions.finiteWirings`: immediate corollary for unrestricted `AllExtensions R`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private def trivialLaw {S : Type u} (P : S → Type u) : Law P PUnit.{u+1} :=
  fun _ _ _ => True

variable {S V : Type u} {P : S → Type u}

/-- Every well-founded diagram on a finitely covered node type whose constructors are all
enabled under `Possible R` is feasible under `R`. -/
def AllFiniteWirings (R : Law P V) : Prop :=
  ∀ (M : Type u) (D : Diagram P M), WellFounded D.Earlier →
    Covered (fun _ : M => True) → (∀ m, Enabled (Possible R) (D.op m)) → D.Feasible R

/-- Every feasible well-founded diagram on a finitely covered node type remains feasible when
extended by any enabled constructor wired arbitrarily to existing nodes. -/
def AllFiniteExtensions (R : Law P V) : Prop :=
  ∀ (M : Type u) (D : Diagram P M), WellFounded D.Earlier → Covered (fun _ : M => True) → D.Feasible R →
    ∀ a, Enabled (Possible R) a → ∀ s : P a → M, (D.extend a s).Feasible R

/-- Propagate `R`-realizability across a single covering step in the auxiliary cut order
`cutOrder D (trivialLaw P)` by re-selecting an `R`-run on `A` via `AllFiniteExtensions R`
applied to the finitely covered restriction `D.restrict A.closed r` (when `A` is nonempty)
or invoking `Enabled` directly on the portless ready node (when `A` is empty), then
transferring the resulting `CanStart` successor cut back to `B`. -/
private theorem step_realized {M : Type u} {D : Diagram P M} {R : Law P V}
    (hw : WellFounded D.Earlier) (h : AllFiniteExtensions R) (hcov : Covered (fun _ : M => True))
    (hen : ∀ m, Enabled (Possible R) (D.op m))
    {A B : LiveCut D (trivialLaw P)}
    (hstep : (cutOrder D (trivialLaw P)).Atom A B)
    (hA : ∃ x, D.atCut A.closed R x) :
    ∃ y, D.atCut B.closed R y := by
  rcases (cut_atom_iff hw A B).mp hstep with ⟨n, hAn, hsrc, hB⟩
  have hready : D.Ready A.holds n := ⟨hAn, hsrc⟩
  let AR : LiveCut D R := {
    holds := A.holds
    closed := A.closed
    realized := hA
  }
  have hadmit : ∃ x, D.atCut AR.closed R x ∧ D.Admits R x n := by
    by_cases hne : ∃ r, A.holds r
    · rcases hne with ⟨r₀, hr₀⟩
      let r : {m // A.holds m} := ⟨r₀, hr₀⟩
      let DA : Diagram P {m // A.holds m} := D.restrict A.closed r
      have hwA : WellFounded DA.Earlier := D.restrict_wf A.closed r hw
      have hcovA : Covered (fun _ : {m // A.holds m} => True) :=
        covered_subtype (FinitePred.subset (p := A.holds) hcov fun _ _ => True.intro) r
      have hfeasA : DA.Feasible R := by
        rcases hA with ⟨_, f, hf, _⟩
        exact ⟨f, hf⟩
      let s : P (D.op n) → {m // A.holds m} := fun i => ⟨D.src n i, hsrc i⟩
      have hext : (DA.extend (D.op n) s).Feasible R :=
        h {m // A.holds m} DA hwA hcovA hfeasA (D.op n) (hen n) s
      rcases (DA.extend_feasible_iff (D.op n) s R).mp hext with ⟨f', hf', v, hv⟩
      exact ⟨fun j => f' ⟨j.val, j.property.1⟩, ⟨f', hf', fun _ => rfl⟩, ⟨hready, v, hv⟩⟩
    · rcases hA with ⟨x, hx⟩
      have hno : P (D.op n) → False := fun i => hne ⟨D.src n i, hsrc i⟩
      rcases hen n with ⟨f, hpos⟩
      rcases hpos with ⟨v, hv⟩
      rcases (builds_node R (D.op n) f v).mp hv with ⟨g, hg, _⟩
      have harg : g = fun i => x (D.sources hready i) :=
        funext fun i => False.elim (hno i)
      rw [harg] at hg
      exact ⟨x, hx, ⟨hready, v, hg⟩⟩
  rcases hadmit with ⟨x, hx, hadm⟩
  have hjoint : jointLower R (D.atCut AR.closed R) x :=
    ⟨x, hx, fun _ _ _ hfeas => hfeas⟩
  have hcan : CanStart AR n := (canStart_iff hw AR n).mpr ⟨x, hjoint, hadm⟩
  rcases hcan with ⟨_, B', hAB', hB'n⟩
  rcases atom_added hw hAB' hB'n hAn with ⟨_, hB'⟩
  exact realized_of_subset B' B.closed fun m hBm => (hB' m).mpr ((hB m).mp hBm)

/-- Closure under one-step extensions of finitely covered feasible well-founded diagrams by
enabled activities (`AllFiniteExtensions R`) implies feasibility of every finitely covered
well-founded diagram built solely from enabled activities (`AllFiniteWirings R`), without
assuming finite ports or finite outputs. -/
theorem AllFiniteExtensions.finiteWirings {R : Law P V} (h : AllFiniteExtensions R) :
    AllFiniteWirings R := by
  intro M D hw hcov hen
  let T : Law P PUnit.{u+1} := trivialLaw P
  let full : LiveCut D T := {
    holds := fun _ => True
    closed := fun _ _ _ => True.intro
    realized := (D.full_atCut T).mpr ⟨fun _ => PUnit.unit, fun _ => True.intro⟩
  }
  have hreach : (cutOrder D T).steps.Reach (cutOrder D T).root full :=
    (cut_reach_iff hw (cutOrder D T).root full).mpr
      ⟨(cutOrder D T).least full, FinitePred.subset hcov fun _ _ => True.intro⟩
  have hwalk : ∀ B : LiveCut D T,
      (cutOrder D T).steps.Reach (cutOrder D T).root B → ∃ x, D.atCut B.closed R x := by
    intro B hB
    induction hB with
    | refl =>
      exact ⟨fun j => False.elim j.property.1, D.empty_atCut R _⟩
    | tail _ hstep ih =>
      exact step_realized hw h hcov hen hstep ih
  exact (D.full_atCut R).mp (hwalk full hreach)

/-- Closure under arbitrary one-step extensions by enabled activities (`AllExtensions R`)
implies `AllFiniteWirings R` via `AllFiniteExtensions.finiteWirings`. -/
theorem AllExtensions.finiteWirings {R : Law P V} (h : AllExtensions R) :
    AllFiniteWirings R :=
  AllFiniteExtensions.finiteWirings fun M D hw _ => h M D hw

end Intrinsic.Formation
