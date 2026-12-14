import AvailableInputs

/-!
# IndependentSupply: Disjoint Side Diagrams as Optional Independent Supplies

This module models adjoining a completely node-disjoint well-founded diagram
`E : Diagram P N` alongside an existing well-founded diagram `D : Diagram P M`
via `D.beside E : Diagram P (Sum M N)`, and examines how a target constructor `a`
can use realized values across this combined diagram.

- `D.beside E` keeps `D` intact on the left (`OnLeft`) and places `E` on the right
  with no shared nodes or cross-edges. Well-foundedness (`Diagram.beside_wf`),
  downward closure of the left side (`Diagram.beside_closed`), and independent
  combination of runs (`Diagram.beside_runs`) all lift directly.
- `beside_left_iff` shows that restricting a target `a` to the left cut `OnLeft`
  of `D.beside E` is equivalent to using `D` alone.
- `beside_supply` shows that if every `R`-run of `D` can be replaced by another
  `R`-run of `D` covering both an extra set `X` and the original left-side values,
  then any run of `D.beside E` on a subset `C` containing `OnLeft` can be updated
  on the left to cover `X` while leaving the disjoint right side untouched.
- `catalogue_canUse` notes that any `Possible R`-enabled constructor `a` can draw
  its inputs from the values carried by `Certificate R`.

Scope: this models settings where a separate node-disjoint well-founded diagram is
permitted as an optional independent source alongside `D`; it does not claim that
every real setting allows adjoining such an independent alternative.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M N V : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M} {E : Diagram P N} {a : S}

/-- Disjoint juxtaposition of two diagrams `D` and `E` with no shared nodes or
cross-edges, keeping `D.root` on the left as the designated root. -/
def Diagram.beside (D : Diagram P M) (E : Diagram P N) : Diagram P (Sum M N) where
  root := .inl D.root
  op := fun
    | .inl m => D.op m
    | .inr n => E.op n
  src := fun
    | .inl m => fun i => .inl (D.src m i)
    | .inr n => fun i => .inr (E.src n i)

/-- Predicate selecting the left-hand component (`D`) inside `Sum M N`. -/
def OnLeft {M N : Type u} : Sum M N → Prop
  | .inl _ => True
  | .inr _ => False

/-- Disjoint juxtaposition of two well-founded diagrams remains well-founded. -/
theorem Diagram.beside_wf (hD : WellFounded D.Earlier) (hE : WellFounded E.Earlier) :
    WellFounded (D.beside E).Earlier := by
  have hleft : ∀ m₀ : M, Acc (D.beside E).Earlier (.inl m₀) := fun m₀ =>
    hD.induction (C := fun m => Acc (D.beside E).Earlier (.inl m)) m₀ fun m ih =>
      Acc.intro (r := (D.beside E).Earlier) (Sum.inl m) fun u hu => by
        rcases hu with ⟨i, rfl⟩
        exact ih (D.src m i) ⟨i, rfl⟩
  have hright : ∀ n₀ : N, Acc (D.beside E).Earlier (.inr n₀) := fun n₀ =>
    hE.induction (C := fun n => Acc (D.beside E).Earlier (.inr n)) n₀ fun n ih =>
      Acc.intro (r := (D.beside E).Earlier) (Sum.inr n) fun u hu => by
        rcases hu with ⟨i, rfl⟩
        exact ih (E.src n i) ⟨i, rfl⟩
  refine WellFounded.intro fun u => ?_
  cases u with
  | inl m => exact hleft m
  | inr n => exact hright n

/-- The left component `OnLeft` is downward-closed in `D.beside E`. -/
theorem Diagram.beside_closed (D : Diagram P M) (E : Diagram P N) :
    (D.beside E).Closed OnLeft := by
  intro u hu
  cases u with
  | inl _ =>
    intro _
    exact True.intro
  | inr _ =>
    exact False.elim hu

/-- Any `R`-run on `D` and `R`-run on `E` combine into an `R`-run on `D.beside E`. -/
theorem Diagram.beside_runs {x : M → V} {y : N → V} (hx : D.Runs R x) (hy : E.Runs R y) :
    (D.beside E).Runs R (Sum.elim x y) := by
  intro u
  cases u with
  | inl m => exact hx m
  | inr n => exact hy n

/-- Using `a` on the left component `OnLeft` of `D.beside E` is equivalent to using
`a` on all of `D`. -/
theorem beside_left_iff (D : Diagram P M) (E : Diagram P N) (R : Law P V) (a : S) :
    CanUseOn (D.beside E) R a OnLeft ↔ CanUseOn D R a (fun _ => True) := by
  constructor
  · rintro ⟨z, hz, huse⟩
    refine ⟨fun m => z (.inl m), fun m _ => hz (.inl m) True.intro, ?_⟩
    refine CanUseValues.mono huse fun v hv => ?_
    rcases hv with ⟨u, hu, rfl⟩
    cases u with
    | inl m => exact ⟨m, True.intro, rfl⟩
    | inr _ => exact False.elim hu
  · rintro ⟨x, hx, huse⟩
    refine ⟨Sum.elim x (fun _ => x D.root), ?_, ?_⟩
    · intro u hu
      cases u with
      | inl m => exact hx m True.intro
      | inr _ => exact False.elim hu
    · refine CanUseValues.mono huse fun v hv => ?_
      rcases hv with ⟨m, _, rfl⟩
      exact ⟨.inl m, True.intro, rfl⟩

/-- If every `R`-run on `D` can be replaced by an `R`-run on `D` covering `X` together
with the previous left-side values, then any `R`-run of `D.beside E` on a set `C`
containing `OnLeft` can be updated on the left to cover `X` while keeping the
disjoint right side unchanged. -/
theorem beside_supply {X : V → Prop}
    (hs : ∀ x, D.Runs R x → ∃ y, D.Runs R y ∧
      ∀ v, X v ∨ Present x (fun _ => True) v → Present y (fun _ => True) v)
    {C : Sum M N → Prop} (hleft : ∀ m, OnLeft m → C m)
    {z : Sum M N → V} (hz : (D.beside E).RunsOn R C z) :
    ∃ w, (D.beside E).RunsOn R C w ∧ ∀ v, X v ∨ Present z C v → Present w C v := by
  have hleftRun : D.Runs R (fun m => z (.inl m)) :=
    fun m => hz (.inl m) (hleft (.inl m) True.intro)
  rcases hs (fun m => z (.inl m)) hleftRun with ⟨y, hy, hcov⟩
  refine ⟨Sum.elim y (fun n => z (.inr n)), ?_, ?_⟩
  · intro u hu
    cases u with
    | inl m => exact hy m
    | inr n => exact hz (.inr n) hu
  · intro v hv
    cases hv with
    | inl hvX =>
      rcases hcov v (Or.inl hvX) with ⟨m, _, hmy⟩
      exact ⟨.inl m, hleft (.inl m) True.intro, hmy⟩
    | inr hvz =>
      rcases hvz with ⟨u, hu, huz⟩
      cases u with
      | inl m =>
        rcases hcov v (Or.inr ⟨m, True.intro, huz⟩) with ⟨m', _, hm'y⟩
        exact ⟨.inl m', hleft (.inl m') True.intro, hm'y⟩
      | inr n =>
        exact ⟨.inr n, hu, huz⟩

/-- Any constructor `a` enabled in `Possible R` can draw its inputs from the values
carried by `Certificate R`. -/
theorem catalogue_canUse (ha : Enabled (Possible R) a) :
    CanUseValues R a (Present (fun c : Certificate R => c.1) (fun _ : Certificate R => True)) := by
  refine CanUseValues.mono ((canUseValues_iff_enabled R a).mpr ha) fun v hv => ?_
  rcases (reachableValue_iff R v).mp hv with ⟨_, hb⟩
  rcases certificate_of_builds hb with ⟨c, hc⟩
  exact ⟨c, True.intro, hc⟩

end Intrinsic.Formation
