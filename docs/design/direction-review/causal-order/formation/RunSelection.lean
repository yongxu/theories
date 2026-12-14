import Catalogue
import OpenInputs

/-!
# RunSelection: Local Criterion for Dropping Cross-Node Correlations of Actual Runs

This module characterizes when cross-node correlations created by actual closed upstream
runs on well-founded diagrams can be discarded without presupposing an arbitrary external
supply tuple `X`, a fixed readout function, or exact equality `g = z`.

Three core properties organize the reduction:

1. **`Mixable R`**: on every well-founded diagram `D`, whenever each node's value `z n` is
   realized by some closed `R`-run of `D` (possibly a different run at each node), a single
   closed `R`-run `g` tracks `z` at every node through some local simulation `B` with
   `Simulates R R B`.
2. **`picked R K` and `Resolves R B K`**: `picked R K` runs `K`-indexed copies of `R` in
   parallel via `parallelLaw` while leaving each node's chosen coordinate in `K`
   unconstrained; `Resolves R B K` says some local simulation `C` from `picked R K` to `R`
   sends every selected value `p.2 p.1` to a `B`-related value.
3. **Eliminating diagram quantification and uniformizing `B`**: `mixable_iff_each` uses
   `simulation_under_iff` to replace the quantification over all well-founded diagrams by
   `∀ K : Type u, ∃ B, Simulates R R B ∧ Resolves R B K`. Without any finiteness
   assumption, `mixable_iff` upgrades this to a single uniform `B`
   (`∃ B, Simulates R R B ∧ ∀ K : Type u, Resolves R B K`) via retraction monotonicity
   (`resolves_of_leftInverse`) and a dependent-sum index set. Every `Determinate` law is
   immediately `Mixable` via `Eq` (`mixable_of_determinate`).

Scope: each distinct node `n` chooses only a single value `z n`, matching actual frontiers
in `CutSelection` one-to-one without covering independent repeated sampling at the same
node. Eliminating diagram quantification still requires all `K : Type u` and unbounded
well-founded diagrams in the same universe `u`, and does not promise a finite test.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S V : Type u} {P : S → Type u}

/-- Pointwise mixing of actual closed upstream runs: on every well-founded diagram `D`,
any node assignment `z` whose value at each node `n` comes from some `R`-run of `D`
is tracked at every node by a single `R`-run `g` under a single local simulation `B`. -/
def Mixable (R : Law P V) : Prop :=
  ∀ (N : Type u) (D : Diagram P N), WellFounded D.Earlier →
    ∀ z : N → V, (∀ n, ∃ f, D.Runs R f ∧ f n = z n) →
      ∃ B, Simulates R R B ∧ ∃ g, D.Runs R g ∧ ∀ n, B (z n) (g n)

/-- Parallel `K`-indexed copies of `R` paired with an unconstrained per-node coordinate
choice in `K` (dropping all restrictions on the first component relative to `parallelLaw`). -/
def picked (R : Law P V) (K : Type u) : Law P (K × (K → V)) :=
  fun a f v => parallelLaw (fun _ : K => R) a (fun i => (f i).2) v.2

/-- A simulation `B` of `R` resolves `K`-indexed run selection when some local simulation `C`
from `picked R K` to `R` sends every node's selected entry `p.2 p.1` to a `B`-related value. -/
def Resolves (R : Law P V) (B : V → V → Prop) (K : Type u) : Prop :=
  ∃ C, Simulates (picked R K) R C ∧ ∀ p w, C p w → B (p.2 p.1) w

/-- Equality is always a local simulation of `R` by itself. -/
theorem simulates_eq (R : Law P V) : Simulates R R Eq := by
  intro a f g v hR hfg
  have hEq : f = g := funext hfg
  rw [hEq] at hR
  exact ⟨v, hR, rfl⟩

/-- First reduction: `Mixable R` holds if and only if for every index type `K : Type u`
there exists a local simulation `B` of `R` that resolves `K`. -/
theorem mixable_iff_each (R : Law P V) :
    Mixable R ↔ ∀ K : Type u, ∃ B, Simulates R R B ∧ Resolves R B K := by
  constructor
  · intro hmix K
    refine (simulation_under_iff (picked R K) R (Simulates R R)
      (fun B (p : K × (K → V)) w => B (p.2 p.1) w) ⟨Eq, simulates_eq R⟩).mpr ?_
    intro M D hw f hf
    exact hmix M D hw (fun n => (f n).2 (f n).1)
      (fun n => ⟨fun m => (f m).2 (f n).1, fun m => hf m (f n).1, rfl⟩)
  · intro h N D hw z hz
    rcases h N with ⟨B, hB, C, hC, hCB⟩
    have hz' : ∀ n, ∃ f : N → V, D.Runs R f ∧ f n = z n := hz
    rcases Classical.axiomOfChoice hz' with ⟨f, hf⟩
    have hF : D.Runs (picked R N) (fun n => (n, fun j => f j n)) :=
      fun n j => (hf j).1 n
    rcases hC.lift_run D hw hF with ⟨g, hg, hCg⟩
    refine ⟨B, hB, g, hg, fun n => ?_⟩
    have hBn : B (f n n) (g n) := hCB (n, fun j => f j n) (g n) (hCg n)
    rw [(hf n).2] at hBn
    exact hBn

/-- `Resolves R B` is contravariant along retractions: if `i : K → J` has a left inverse
`p : J → K`, then resolving `J` implies resolving `K`. -/
theorem resolves_of_leftInverse {R : Law P V} {B : V → V → Prop} {K J : Type u}
    (i : K → J) (p : J → K) (hp : ∀ k, p (i k) = k) (h : Resolves R B J) :
    Resolves R B K := by
  rcases h with ⟨C, hC, hCB⟩
  refine ⟨fun x w => C (i x.1, fun j => x.2 (p j)) w, ?_, ?_⟩
  · intro a f g x hRf hfg
    exact hC a (fun q => (i (f q).1, fun j => (f q).2 (p j))) g
      (i x.1, fun j => x.2 (p j)) (fun j => hRf (p j)) hfg
  · intro x w hCxw
    have hB : B (x.2 (p (i x.1))) w := hCB (i x.1, fun j => x.2 (p j)) w hCxw
    rw [hp x.1] at hB
    exact hB

/-- Any relation `B` vacuously resolves an empty index type `K`. -/
theorem resolves_of_empty {R : Law P V} {B : V → V → Prop} {K : Type u}
    (hK : K → False) : Resolves R B K := by
  refine ⟨fun _ _ => False, ?_, fun _ _ h => False.elim h⟩
  intro a f g x _ _
  exact False.elim (hK x.1)

/-- Uniform local criterion (with no finiteness assumption): `Mixable R` holds if and only
if a single local simulation `B` of `R` resolves every index type `K : Type u`. -/
theorem mixable_iff (R : Law P V) :
    Mixable R ↔ ∃ B, Simulates R R B ∧ ∀ K : Type u, Resolves R B K := by
  constructor
  · intro hmix
    have heach := (mixable_iff_each R).mp hmix
    apply Classical.byContradiction
    intro hno
    let Sim : Type u := { B : V → V → Prop // Simulates R R B }
    have hfail : ∀ b : Sim, ∃ K : Type u, ¬ Resolves R b.val K := by
      intro b
      apply Classical.byContradiction
      intro hball
      apply hno
      refine ⟨b.val, b.property, fun K => ?_⟩
      apply Classical.byContradiction
      intro hnot
      exact hball ⟨K, hnot⟩
    let K : Sim → Type u := fun b => Classical.choose (hfail b)
    have hK : ∀ b : Sim, ¬ Resolves R b.val (K b) :=
      fun b => Classical.choose_spec (hfail b)
    let J : Type u := Sigma K
    rcases heach J with ⟨B, hB, hResJ⟩
    let b : Sim := ⟨B, hB⟩
    cases Classical.em (Nonempty (K b)) with
    | inl hne =>
      rcases hne with ⟨d⟩
      have hex : ∀ j : J, ∃ k : K b, ∀ k' : K b, (⟨b, k'⟩ : J) = j → k = k' := by
        intro j
        cases Classical.em (∃ k : K b, (⟨b, k⟩ : J) = j) with
        | inl h =>
          rcases h with ⟨k, hk⟩
          refine ⟨k, fun k' hk' => ?_⟩
          have heq : (⟨b, k⟩ : Sigma K) = ⟨b, k'⟩ := hk.trans hk'.symm
          exact eq_of_heq (Sigma.mk.inj heq).2
        | inr hnoJ =>
          exact ⟨d, fun k' hk' => False.elim (hnoJ ⟨k', hk'⟩)⟩
      let p : J → K b := fun j => Classical.choose (hex j)
      have hp : ∀ k : K b, p ⟨b, k⟩ = k :=
        fun k => Classical.choose_spec (hex ⟨b, k⟩) k rfl
      exact hK b (resolves_of_leftInverse (fun k : K b => (⟨b, k⟩ : J)) p hp hResJ)
    | inr hne =>
      exact hK b (resolves_of_empty fun k => hne ⟨k⟩)
  · rintro ⟨B, hB, hall⟩
    exact (mixable_iff_each R).mpr fun K => ⟨B, hB, hall K⟩

/-- Every determinate formation law is `Mixable` via equality: on any well-founded diagram,
all runs agree at every node because each node's unfolding builds at most one value. -/
theorem mixable_of_determinate {R : Law P V} (hr : Determinate R) : Mixable R := by
  intro N D hw z hz
  rcases D.unfolds_iff.mpr hw with ⟨t, ht⟩
  rcases hz D.root with ⟨g, hg, _⟩
  refine ⟨Eq, simulates_eq R, g, hg, fun n => ?_⟩
  rcases hz n with ⟨f, hf, hfn⟩
  have hbuild_f : Builds R (t n) (f n) := D.runs_builds ht hf n
  have hbuild_g : Builds R (t n) (g n) := D.runs_builds ht hg n
  exact hfn.symm.trans (builds_unique hr hbuild_f hbuild_g)

end

end Intrinsic.Formation
