import SharedValues
import ActivityOnset

/-!
# WidthPool: Full-History Input-Width Bounds and Realized Value Pools

Distinguishes **full-history** input-width bounds (`widthLaw R k`, where every step along a
formation history receives at most `k` distinct input values) from **final-step** width bounds
(`FewInputValue R k`, where only the final constructor receives at most `k` distinct reachable
input values while its prerequisites may have arbitrarily wide histories):

- `widthLaw R k`: restricts a local law `R : Law P V` to steps with `AtMostInputs k g`.
- `width_reachable_iff`: a value `v` is reachable under `widthLaw R k` if and only if it is
  realized at the root of some well-founded `R`-diagram `U` in which every node reads at most
  `k` distinct source nodes (`AtMostInputs k (U.src m)`).
- `width_reachable_of_seed`, `width_reachable_few`, `width_zero_iff`: every zero-input seed
  is reachable under `widthLaw R k`, every `widthLaw R k`-reachable value lies in
  `FewInputValue R k`, and at `k = 0` the two notions coincide.
- `width_pool`: whenever `ReachableValue (widthLaw R k)` is nonempty, it satisfies
  `RealizesPool R` — derived from the width-bounded law itself rather than presupposed as a
  global supply capacity.

Scope and caveats:
- No `FinitePorts`, determinacy, or finite-input assumptions are required; port types may be
  arbitrarily infinite.
- Merging same-value inputs in the certificate catalogue via `Diagram.byValue` preserves the
  canonical run `Sigma.fst` and ensures every legal `R`-run of the merged diagram stays within
  `widthLaw R k`; preserving that canonical run does **not** mean every original `R`-run of
  the unmerged diagram remains legal after merging.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u} {R : Law P V} {k : Nat} {a : S}

/-- Restrict formation law `R` so that every step receives at most `k` distinct input values
across all of its ports (a full-history width constraint, stricter in general than the
final-step predicate `FewInputValue R k`). -/
def widthLaw (R : Law P V) (k : Nat) : Law P V :=
  fun d g v => R d g v ∧ AtMostInputs k g

private theorem width_run {U : Diagram P M} {y : M → V}
    (hy : U.Runs R y) (hwid : ∀ m, AtMostInputs k (U.src m)) :
    U.Runs (widthLaw R k) y :=
  fun m => ⟨hy m, (hwid m).map y⟩

private theorem width_reachable_of_run {U : Diagram P M} {y : M → V}
    (hw : WellFounded U.Earlier) (hy : U.Runs R y) (hwid : ∀ m, AtMostInputs k (U.src m))
    (m : M) : ReachableValue (widthLaw R k) (y m) := by
  rcases U.unfolds_iff.mpr hw with ⟨t, ht⟩
  exact (reachableValue_iff (widthLaw R k) (y m)).mpr
    ⟨t m, U.runs_builds ht (width_run hy hwid) m⟩

private theorem certificate_of_reachable {T : Law P V} {v : V} (hv : ReachableValue T v) :
    ∃ c : Certificate T, c.1 = v := by
  rcases (reachableValue_iff T v).mp hv with ⟨_, hb⟩
  exact certificate_of_builds hb

private noncomputable def widthCatalogue (o : Certificate (widthLaw R k)) :
    Diagram P (Certificate (widthLaw R k)) :=
  (catalogue o).byValue Sigma.fst

private theorem width_catalogue (o : Certificate (widthLaw R k)) :
    WellFounded (widthCatalogue o).Earlier ∧ (widthCatalogue o).Runs R Sigma.fst ∧
      (widthCatalogue o).root = o ∧ ∀ c, AtMostInputs k ((widthCatalogue o).src c) := by
  let D : Diagram P (Certificate (widthLaw R k)) := catalogue o
  let x : Certificate (widthLaw R k) → V := Sigma.fst
  exact ⟨Diagram.byValue_wf D x (catalogue_wf o),
    (Diagram.byValue_runs_iff D x R).mpr (fun c => (catalogue_runs o c).1),
    rfl,
    fun c => (Diagram.byValue_width_iff D x c k).mpr (catalogue_runs o c).2⟩

/-- A value `v` is reachable under the full-history width-bounded law `widthLaw R k` if and
only if it is realized at the root of a well-founded `R`-run on a diagram whose every node
reads at most `k` distinct source nodes (without requiring `FinitePorts` or determinacy). -/
theorem width_reachable_iff (R : Law P V) (k : Nat) (v : V) :
    ReachableValue (widthLaw R k) v ↔
      ∃ (N : Type u) (U : Diagram P N) (x : N → V), WellFounded U.Earlier ∧
        U.Runs R x ∧ x U.root = v ∧ ∀ m, AtMostInputs k (U.src m) := by
  constructor
  · intro hv
    rcases certificate_of_reachable hv with ⟨o, ho⟩
    rcases width_catalogue o with ⟨hw, hx, hroot, hwid⟩
    refine ⟨Certificate (widthLaw R k), widthCatalogue o, Sigma.fst, hw, hx, ?_, hwid⟩
    rw [hroot]
    exact ho
  · rintro ⟨_, U, x, hw, hx, hroot, hwid⟩
    rw [← hroot]
    exact width_reachable_of_run hw hx hwid U.root

/-- Every zero-input seed (`FewInputValue R 0 v`) is reachable under `widthLaw R k` for any
width bound `k`. -/
theorem width_reachable_of_seed {v : V} (h : FewInputValue R 0 v) (k : Nat) :
    ReachableValue (widthLaw R k) v := by
  rcases (fewInputValue_zero_iff R v).mp h with ⟨d, g, hno, hR⟩
  refine (reachableValue_iff (widthLaw R k) v).mpr ⟨.node d (fun i => False.elim (hno i)), ?_⟩
  exact (builds_node (widthLaw R k) d (fun i => False.elim (hno i)) v).mpr
    ⟨g, ⟨hR, ⟨[], by rw [List.length_nil]; exact Nat.zero_le k, fun i => False.elim (hno i)⟩⟩,
      fun i => False.elim (hno i)⟩

/-- Every value reachable under full-history width `widthLaw R k` in particular satisfies the
final-step bound `FewInputValue R k` (the converse fails in general for `k ≥ 1`). -/
theorem width_reachable_few {v : V} (h : ReachableValue (widthLaw R k) v) :
    FewInputValue R k v := by
  rcases (width_reachable_iff R k v).mp h with ⟨_, U, x, hw, hx, hroot, hwid⟩
  rcases U.unfolds_iff.mpr hw with ⟨t, ht⟩
  refine ⟨U.op U.root, fun i => x (U.src U.root i), ?_, ?_, (hwid U.root).map x⟩
  · rw [← hroot]
    exact hx U.root
  · intro i
    exact (reachableValue_iff R (x (U.src U.root i))).mpr
      ⟨t (U.src U.root i), U.runs_builds ht hx (U.src U.root i)⟩

/-- At width `0`, full-history reachability `ReachableValue (widthLaw R 0)` coincides with the
final-step zero-input seed predicate `FewInputValue R 0`. -/
theorem width_zero_iff (R : Law P V) (v : V) :
    ReachableValue (widthLaw R 0) v ↔ FewInputValue R 0 v :=
  ⟨width_reachable_few, fun h => width_reachable_of_seed h 0⟩

/-- Whenever at least one value is reachable under `widthLaw R k`, the full-history
width-bounded reachable set satisfies `RealizesPool R`, witnessed by merging same-value
inputs in `catalogue o` via `Diagram.byValue` (preserving the canonical run `Sigma.fst`
without asserting that all original runs of `catalogue o` remain legal after merging). -/
theorem width_pool (R : Law P V) (k : Nat) (h : ∃ v, ReachableValue (widthLaw R k) v) :
    RealizesPool R (ReachableValue (widthLaw R k)) := by
  rcases h with ⟨v₀, hv₀⟩
  rcases certificate_of_reachable hv₀ with ⟨o, _⟩
  rcases width_catalogue o with ⟨hw, hx, _, hwid⟩
  refine ⟨Certificate (widthLaw R k), widthCatalogue o, Sigma.fst, hw, hx, ?_, ?_⟩
  · intro w hwReach
    rcases certificate_of_reachable hwReach with ⟨c, hc⟩
    exact ⟨c, True.intro, hc⟩
  · intro y hy m
    exact width_reachable_of_run hw hy hwid m

end Intrinsic.Formation
