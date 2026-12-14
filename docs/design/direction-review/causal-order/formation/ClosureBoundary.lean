import ValueClosure
import ChangeBoundary

/-!
# ClosureBoundary: Exact Universal Boundaries for Closed Value Subsets

This module establishes the exact relationship between `ClosedValues R`, value-level
`LocalGap R`, and run-robust redirection `RobustChange R` across arbitrary (possibly
infinite) port signatures `P : S → Type u`:

- `closedValues_of_no_localGap` and `closedValues_iff_no_localGap`: absence of `LocalGap R`
  always yields `ClosedValues R` (witnessed by `ReachableValue R`), and under `Determinate R`
  the two are equivalent.
- `universal_closure_finiteOutputs_iff`: `FiniteOutputs R → ¬ RobustChange R → ClosedValues R`
  holds for every law `R` on `P` iff `Nonempty (Tree P) → FinitePorts P`. On infinite-port
  signatures, the determinate (hence `FiniteOutputs`) law `Height.law P` has no `RobustChange`
  yet admits a `LocalGap` and therefore fails `ClosedValues`.
- `strictBelow`, `strictBelow_allExtensions`, `strictBelow_not_closedValues`,
  `exists_allExtensions_not_closedValues`, and `universal_closure_iff`: dropping `FiniteOutputs R`,
  `¬ RobustChange R → ClosedValues R` holds universally across all laws on `P` iff
  `Nonempty (Tree P) → ∀ a, P a → False`. Whenever `Tree P` is nonempty and some constructor has
  an input port, `strictBelow P` (requiring every output to lie strictly below every port input in
  `ULift.{u} Nat`) satisfies `AllExtensions` (hence `¬ RobustChange`) yet fails `ClosedValues` by
  well-foundedness of `Nat`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V : Type u} {P : S → Type u}

/-- If a local law `R` has no value-level `LocalGap`, then `ReachableValue R` itself is a
closed value subset witnessing `ClosedValues R`. -/
theorem closedValues_of_no_localGap {R : Law P V} (h : ¬ LocalGap R) : ClosedValues R := by
  refine ⟨ReachableValue R, fun _ hv => hv, ?_⟩
  intro a ha g hg
  rcases ha with ⟨tf, v, hv⟩
  rcases (builds_node R a tf v).mp hv with ⟨f, hRf, htf⟩
  have hf : ∀ i, ReachableValue R (f i) := fun i =>
    (reachableValue_iff R (f i)).mpr ⟨tf i, htf i⟩
  have hgw : ∃ w, R a g w := Classical.byContradiction fun hng =>
    h ⟨a, f, g, hf, hg, ⟨v, hRf⟩, hng⟩
  rcases hgw with ⟨w, hRg⟩
  have htg_ex : ∀ i, ∃ t, Builds R t (g i) := fun i =>
    (reachableValue_iff R (g i)).mp (hg i)
  rcases Classical.axiomOfChoice htg_ex with ⟨tg, htg⟩
  exact ⟨w, hRg, (reachableValue_iff R w).mpr ⟨.node a tg, (builds_node R a tg w).mpr ⟨g, hRg, htg⟩⟩⟩

/-- Under a determinate law `R`, admitting a closed value subset coincides with having no
value-level `LocalGap`. -/
theorem closedValues_iff_no_localGap {R : Law P V} (hd : Determinate R) :
    ClosedValues R ↔ ¬ LocalGap R := by
  refine ⟨?_, closedValues_of_no_localGap⟩
  rintro ⟨X, _, hXcl⟩
  have hbuilds : ∀ (t : Tree P) (v : V), Builds R t v → X v := by
    intro t
    induction t with
    | node a f ih =>
      intro v hv
      rcases (builds_node R a f v).mp hv with ⟨g, hRg, hkids⟩
      have ha : Enabled (Possible R) a := ⟨f, v, hv⟩
      rcases hXcl a ha g (fun i => ih i (g i) (hkids i)) with ⟨w, hRw, hwX⟩
      rw [hd hRg hRw]
      exact hwX
  rintro ⟨a, f, g, hf, hg, ⟨v, hRf⟩, hng⟩
  have htf_ex : ∀ i, ∃ t, Builds R t (f i) := fun i =>
    (reachableValue_iff R (f i)).mp (hf i)
  rcases Classical.axiomOfChoice htf_ex with ⟨tf, htf⟩
  have ha : Enabled (Possible R) a :=
    ⟨tf, v, (builds_node R a tf v).mpr ⟨f, hRf, htf⟩⟩
  have hgX : ∀ i, X (g i) := fun i => by
    rcases (reachableValue_iff R (g i)).mp (hg i) with ⟨t, ht⟩
    exact hbuilds t (g i) ht
  rcases hXcl a ha g hgX with ⟨w, hRg, _⟩
  exact hng ⟨w, hRg⟩

/-- Every determinate law has pointwise finite outputs (at most one output per input tuple). -/
theorem finiteOutputs_of_determinate {R : Law P V} (hd : Determinate R) : FiniteOutputs R := by
  intro a g
  by_cases hex : ∃ v, R a g v
  · rcases hex with ⟨v, hv⟩
    refine ⟨[v], fun w hw => ?_⟩
    rw [hd hw hv]
    exact List.Mem.head []
  · exact ⟨[], fun w hw => False.elim (hex ⟨w, hw⟩)⟩

private theorem localGap_witness_tree_port {R : Law P V} (h : LocalGap R) :
    Nonempty (Tree P) ∧ ∃ a : S, Nonempty (P a) := by
  rcases h with ⟨a, f, g, hf, _, hok, hfail⟩
  have hpa : Nonempty (P a) := Classical.byContradiction fun hne => by
    have hfg : f = g := funext fun i => False.elim (hne ⟨i⟩)
    rw [hfg] at hok
    exact hfail hok
  rcases hpa with ⟨i⟩
  rcases (reachableValue_iff R (f i)).mp (hf i) with ⟨t, _⟩
  exact ⟨⟨t⟩, a, ⟨i⟩⟩

/-- Exact universal boundary for `ClosedValues` among finitely-branching laws:
`FiniteOutputs R → ¬ RobustChange R → ClosedValues R` holds for every law `R` on `P`
if and only if `FinitePorts P` holds whenever `Tree P` is nonempty. -/
theorem universal_closure_finiteOutputs_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), FiniteOutputs R → (¬ RobustChange R) → ClosedValues R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall ht a
    apply Classical.byContradiction
    intro hi
    have hfin_out : FiniteOutputs (Height.law P) :=
      finiteOutputs_of_determinate (Height.determinate P)
    have hno_rc : ¬ RobustChange (Height.law P) := fun hrc =>
      Height.no_sourceGap P hrc.fixed.sourceGap
    have hcv : ClosedValues (Height.law P) :=
      hall (ULift.{u} Nat) (Height.law P) hfin_out hno_rc
    have hno_gap : ¬ LocalGap (Height.law P) :=
      (closedValues_iff_no_localGap (Height.determinate P)).mp hcv
    exact hno_gap (Height.has_localGap (a := a) ht hi)
  · intro hfin _ R hr hnr
    by_cases ht : Nonempty (Tree P)
    · exact (closedValues_iff_no_robustChange R (hfin ht) hr).mpr hnr
    · exact closedValues_of_no_localGap fun hgap =>
        ht (localGap_witness_tree_port hgap).1

/-- Purely local numerical law over `ULift.{u} Nat`: an output is permitted at any constructor
iff it is strictly below every port input value (`w.down < (g i).down`). -/
def strictBelow (P : S → Type u) : Law P (ULift.{u} Nat) :=
  fun _ g w => ∀ i, w.down < (g i).down

/-- Shifting any valid run of `strictBelow P` upward by `+ 1` preserves all strict inequalities
and leaves room for any newly added activity to output `0`, so `strictBelow P` satisfies
`AllExtensions`. -/
theorem strictBelow_allExtensions (P : S → Type u) : AllExtensions (strictBelow P) := by
  intro _ D _ hfeas a _ s
  rcases hfeas with ⟨x, hx⟩
  refine (D.extend_feasible_iff a s (strictBelow P)).mpr ?_
  refine ⟨fun m => ULift.up ((x m).down + 1), ?_, ULift.up 0, ?_⟩
  · intro m i
    exact Nat.succ_lt_succ (hx m i)
  · intro i
    exact Nat.zero_lt_succ (x (s i)).down

/-- Whenever `Tree P` is nonempty and some constructor `a` has an input port `i₀ : P a`,
`strictBelow P` enables every constructor (via leaves outputting `1` and nodes outputting `0`),
forcing any closed value subset to be nonempty and strictly descending in `Nat`, which
contradicts well-foundedness of `Nat`. -/
theorem strictBelow_not_closedValues {a : S} (ht : Nonempty (Tree P)) (i₀ : P a) :
    ¬ ClosedValues (strictBelow P) := by
  rintro ⟨X, _, hXcl⟩
  rcases exists_leaf ht with ⟨b, hb⟩
  have hleaf : ∀ k : Nat, Builds (strictBelow P) (leaf b hb) (ULift.up k) := fun k =>
    (builds_empty_ports (strictBelow P) hb (fun i => False.elim (hb i)) (ULift.up k)).mpr
      (fun i => False.elim (hb i))
  have hen : ∀ c : S, Enabled (Possible (strictBelow P)) c := fun c =>
    ⟨fun _ => leaf b hb, ULift.up 0,
      (builds_node (strictBelow P) c (fun _ => leaf b hb) (ULift.up 0)).mpr
        ⟨fun _ => ULift.up 1, fun _ => Nat.zero_lt_succ 0, fun _ => hleaf 1⟩⟩
  rcases hXcl b (hen b) (fun i => False.elim (hb i)) (fun i => False.elim (hb i)) with ⟨v₀, _, hv₀⟩
  have hstep : ∀ n : Nat, ¬ X (ULift.up n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      rcases hXcl a (hen a) (fun _ => ULift.up n) (fun _ => hn) with ⟨w, hwlt, hwX⟩
      have hlt : w.down < n := hwlt i₀
      cases w with
      | up k => exact ih k hlt hwX
  cases v₀ with
  | up n => exact hstep n hv₀

/-- On any nonempty tree signature with at least one inhabited port, there is a local law
over `ULift.{u} Nat` that admits all one-step extensions (hence has no `RobustChange`) yet
has no closed value subset. -/
theorem exists_allExtensions_not_closedValues {a : S} (ht : Nonempty (Tree P)) (i₀ : P a) :
    ∃ R : Law P (ULift.{u} Nat), AllExtensions R ∧ ¬ ClosedValues R :=
  ⟨strictBelow P, strictBelow_allExtensions P, strictBelow_not_closedValues ht i₀⟩

/-- Exact universal boundary for `ClosedValues` without assuming `FiniteOutputs`:
`¬ RobustChange R → ClosedValues R` holds for every law `R` on `P` if and only if no
constructor has any ports whenever `Tree P` is nonempty. -/
theorem universal_closure_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), (¬ RobustChange R) → ClosedValues R) ↔
      (Nonempty (Tree P) → ∀ a, P a → False) := by
  constructor
  · intro hall ht a i₀
    rcases exists_allExtensions_not_closedValues ht i₀ with ⟨R, hext, hncv⟩
    exact hncv (hall (ULift.{u} Nat) R (AllExtensions.no_robustChange hext))
  · intro hno _ _ _
    refine closedValues_of_no_localGap fun hgap => ?_
    rcases localGap_witness_tree_port hgap with ⟨ht, a, ⟨i⟩⟩
    exact hno ht a i

end Intrinsic.Formation
