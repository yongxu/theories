import CommonTest

/-!
# FiniteMenu: Single Finite-Carrier Common Test Law for a Finite Menu

For a fixed well-founded open diagram `E : Diagram (OpenPorts P) N` with finitely
covered node set `N`, finitely ported constructors `FinitePorts P` (with no
finiteness assumption on the constructor type `S`), an original history
`x : Tree P`, and a finitely covered candidate menu `Y : Tree P → Prop`:

- `finite_common_test` constructs a single tree-complete test law `R` on a
  finitely covered carrier `V` (`Covered (fun _ : V => True)`) quantified before
  all candidates `y` in `Y`, such that `MayUse R (Builds R x) E` holds and
  `MayUse R (Builds R y) E ↔ E.Fits hw x y` holds simultaneously for every `y`
  satisfying `Y y`. Here finiteness concerns the carrier `V` (finitely covered),
  not decidability of the relation `R`.
- `finite_menu_iff` deduces the corresponding quantifier exchange restricted to
  laws on finitely covered carriers `V`, without claiming that finiteness of `V`
  is necessary in general (compare `fixed_menu_iff`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S N : Type u} {P : S → Type u}

private theorem covered_menu_nodes (E : Diagram (OpenPorts P) N) (Y : Tree P → Prop)
    (hp : FinitePorts P) (hc : Covered (fun _ : N => True)) (hY : Covered Y) :
    Covered (fun _ : Σ y : {y : Tree P // Y y}, E.FedNodes y.val => True) := by
  have hsub : Covered (fun _ : {y : Tree P // Y y} => True) := by
    by_cases hne : ∃ y, Y y
    · rcases hne with ⟨y₀, hy₀⟩
      exact covered_subtype hY ⟨y₀, hy₀⟩
    · exact ⟨[], fun y _ => False.elim (hne ⟨y.val, y.property⟩)⟩
  rcases hsub with ⟨ly, hly⟩
  have hfed : ∀ y : Tree P, Covered (fun _ : E.FedNodes y => True) :=
    fun y => (treeCopy y).2.covered_splice E (covered_treeCopy hp y) hc
  let lf : ∀ y : {y : Tree P // Y y}, List (E.FedNodes y.val) :=
    fun y => Classical.choose (hfed y.val)
  have hlf : ∀ (y : {y : Tree P // Y y}) (n : E.FedNodes y.val), n ∈ lf y :=
    fun y n => Classical.choose_spec (hfed y.val) n trivial
  refine ⟨ly.flatMap (fun y =>
    (lf y).map (fun n => (⟨y, n⟩ : Σ y : {y : Tree P // Y y}, E.FedNodes y.val))), ?_⟩
  rintro ⟨y, n⟩ _
  exact List.mem_flatMap.mpr ⟨y, hly y trivial, List.mem_map.mpr ⟨n, hlf y n, rfl⟩⟩

/-- Existence of a single tree-complete test law `R` on a finitely covered carrier
`V` (not assuming decidability of `R` or finiteness of `S`) that simultaneously
decides `E.Fits hw x y` for every candidate `y` in the finitely covered menu `Y`. -/
theorem finite_common_test (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x : Tree P) (Y : Tree P → Prop) (hp : FinitePorts P)
    (hc : Covered (fun _ : N => True)) (hY : Covered Y) :
    ∃ (V : Type u) (R : Law P V),
      Covered (fun _ : V => True) ∧ (∀ t, Possible R t) ∧
      MayUse R (Builds R x) E ∧ ∀ y, Y y → (MayUse R (Builds R y) E ↔ E.Fits hw x y) := by
  let A := E.fed x
  let I : Type u := Σ y : {y : Tree P // Y y}, E.FedNodes y.val
  let s : I → Tree P := fun i => E.fedTrees hw i.1.val i.2
  let W := A.withCopies s
  rcases W.unfolds_iff.mpr (A.wf_withCopies s (E.wf_fed hw x)) with ⟨w, hwW⟩
  let R := W.treeCompletion w
  rcases (A.feasible_withCopies s W.incidence).mp W.feasible_incidence with ⟨hA_inc, hs_inc⟩
  have ha_inc : ∀ m, Possible W.incidence (E.fedTrees hw x m) := by
    rcases hA_inc with ⟨v, hv⟩
    exact fun m => ⟨v m, A.runs_builds (E.unfolds_fed hw x) hv m⟩
  have hRall : ∀ t, Possible R t := fun t => W.possible_treeCompletion hwW t
  have hRx : MayUse R (Builds R x) E :=
    (E.feasible_fed x R).mp
      ((W.feasible_treeCompletion_iff hwW A (E.unfolds_fed hw x) ha_inc).mpr hA_inc)
  have hx : Covered (fun _ : E.FedNodes x => True) :=
    (treeCopy x).2.covered_splice E (covered_treeCopy hp x) hc
  have hI : Covered (fun _ : I => True) :=
    covered_menu_nodes E Y hp hc hY
  have hcov : Covered (fun _ : Option (WithCopies (E.FedNodes x) s) => True) := by
    rcases A.covered_withCopies s hp hx hI with ⟨l, hl⟩
    refine ⟨none :: l.map some, fun o _ => ?_⟩
    cases o with
    | none => exact List.Mem.head (l.map some)
    | some m => exact List.Mem.tail none (List.mem_map.mpr ⟨m, hl m trivial, rfl⟩)
  refine ⟨Option (WithCopies (E.FedNodes x) s), R, hcov, hRall, hRx, fun y hYy => ?_⟩
  constructor
  · intro hRy
    have hb_inc : ∀ n, Possible W.incidence (E.fedTrees hw y n) :=
      fun n => hs_inc ⟨⟨y, hYy⟩, n⟩
    have hmap : (E.fed y).MapsTo W :=
      (W.feasible_treeCompletion_iff hwW (E.fed y) (E.unfolds_fed hw y) hb_inc).mp
        ((E.feasible_fed y R).mpr hRy)
    refine (E.fits_iff_all_trees hw x y).mpr fun C Q hQall hQx => ?_
    have hQW : W.Feasible Q :=
      (A.feasible_withCopies s Q).mpr ⟨(E.feasible_fed x Q).mpr hQx, fun i => hQall (s i)⟩
    exact (E.feasible_fed y Q).mp ((E.fed y).feasible_of_mapsTo hmap hQW)
  · intro hfit
    exact (E.fits_iff_all_trees hw x y).mp hfit
      (Option (WithCopies (E.FedNodes x) s)) R hRall hRx

/-- Quantifier exchange for a finitely covered menu `Y` on a fixed finitely covered
well-founded open diagram `E` with finite ports (without assuming `S` finite):
quantifying only over laws on finitely covered carriers `V` already suffices to
recover a single uniform replacement `y` in `Y` with `E.Fits hw x y`. -/
theorem finite_menu_iff (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x : Tree P) (Y : Tree P → Prop) (hp : FinitePorts P)
    (hc : Covered (fun _ : N => True)) (hY : Covered Y) :
    (∀ (V : Type u) (R : Law P V),
      Covered (fun _ : V => True) →
      (∀ y, Y y → Equiv (Possible R) x y) →
      MayUse R (Builds R x) E →
      ∃ y, Y y ∧ MayUse R (Builds R y) E) ↔
      ∃ y, Y y ∧ E.Fits hw x y := by
  constructor
  · intro h
    rcases E.finite_common_test hw x Y hp hc hY with ⟨V, R, hV, hall, hx, hiff⟩
    have heqv : ∀ y, Y y → Equiv (Possible R) x y :=
      fun y _ c => ⟨fun _ => hall (plug c y), fun _ => hall (plug c x)⟩
    rcases h V R hV heqv hx with ⟨y, hYy, hy⟩
    exact ⟨y, hYy, (hiff y hYy).mp hy⟩
  · intro h V R _ heqv hx
    exact (E.fixed_menu_iff hw x Y).mpr h V R heqv hx

end Intrinsic.Formation.Diagram
