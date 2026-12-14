import Catalogue
import OpenInputs

/-!
# Transfer: Source-Value Substitutability Across Arbitrary Well-Founded Diagrams

This module characterizes when one source value (or set of source values) can be
replaced by another across **all** well-founded open-input diagrams over a fixed
local formation law `R : Law P V` — allowing arbitrary sharing, reconvergence,
infinite branching, and multiple unrooted endpoints, with feasibility demanding
a joint assignment on every node `n : N`.

- `Allows R v` packages the open-input port `none` pinned to `v`, and
  `Relabels R v w` tests `(catalogue (Allows R v)).Feasible (pin R w)` on this
  single universal diagram. By `catalogue_iff`, this holds iff every well-founded
  diagram feasible from `v` is also feasible from `w` (`relabels_iff`). Crucially,
  substituting `v` by `w` allows all other nodes to re-choose valid values under
  `R`; it characterizes preservation of feasibility, not preservation of the same
  run.
- `mayUse_imp_iff` shows that diagram-by-diagram `MayUse R X D → MayUse R Y D`
  across all well-founded diagrams forces a single diagram-independent `w ∈ Y`
  for each `v ∈ X` with `Relabels R v w`, witnessed by testing on
  `catalogue (Allows R v)`.
- `EachUse R X D` states that every `v ∈ X` admits its own feasible continuation
  on `D` (not a single worst-case run fixed across all `v ∈ X`). Packing all
  `v ∈ X` in parallel as `together R X` turns `EachUse R X D` into single-law
  feasibility (`eachUse_iff_feasible_together`), yielding single-diagram criteria
  via `catalogue (allInputs R X)` for `EachUse → EachUse` (`eachUse_imp_iff`) and
  `EachUse → MayUse` (`eachUse_imp_mayUse_iff`), contrasted with
  `MayUse → EachUse` (`mayUse_imp_eachUse_iff`).
- For nonempty `X`, `MayUse R X` and `EachUse R X` coincide on all well-founded
  diagrams iff `X` is mutually `Relabels`-equivalent (`mayUse_iff_eachUse_iff`);
  when `X` is empty, `EachUse R X` remains vacuously true while `MayUse R X` is
  false. Whenever any pair `v, w ∈ X` fails `Relabels R v w`, the diagram
  `catalogue (Allows R v)` directly separates `MayUse R X` from `EachUse R X`
  (`catalogue_separates_mayUse_eachUse`, `exists_mayUse_not_eachUse_iff`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {V N : Type u}

/-- Canonical certificate witnessing that the open-input constructor `none` can
produce `v` under `pin R v`. -/
def Allows (R : Law P V) (v : V) : Certificate (pin R v) :=
  originCert (R := pin R v) (a := none) (fun i => nomatch i) (x := v) rfl

/-- Single-diagram substitutability test: `Relabels R v w` holds when the
universal catalogue for `pin R v` admits a feasible run under `pin R w`.
Other nodes may adopt different `R`-permitted values after replacing `v` by `w`. -/
def Relabels (R : Law P V) (v w : V) : Prop :=
  (catalogue (Allows R v)).Feasible (pin R w)

/-- Universal characterization of `Relabels`: `v` can be replaced by `w` across
every well-founded diagram over `OpenPorts P` (with arbitrary sharing,
reconvergence, and multiple endpoints) iff the single diagram
`catalogue (Allows R v)` is feasible under `pin R w`. -/
theorem relabels_iff (R : Law P V) (v w : V) :
    Relabels R v w ↔ ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
      D.Feasible (pin R v) → D.Feasible (pin R w) :=
  catalogue_iff (Allows R v) (pin R w)

/-- `Relabels R` is reflexive. -/
theorem relabels_refl (R : Law P V) (v : V) : Relabels R v v :=
  catalogue_feasible (Allows R v)

/-- `Relabels R` is transitive. -/
theorem relabels_trans {R : Law P V} {x y z : V}
    (hxy : Relabels R x y) (hyz : Relabels R y z) : Relabels R x z :=
  (relabels_iff R y z).mp hyz _ (catalogue (Allows R x)) (catalogue_wf (Allows R x)) hxy

/-- Universal transfer of `MayUse`: even though the left-hand side permits the
witness `w ∈ Y` to depend on `D`, testing on `catalogue (Allows R v)` forces a
single diagram-independent `w ∈ Y` satisfying `Relabels R v w` for each `v ∈ X`.
Non-input nodes are free to take different `R`-valid values under `pin R w`. -/
theorem mayUse_imp_iff (R : Law P V) (X Y : V → Prop) :
    (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        MayUse R X D → MayUse R Y D) ↔
      ∀ v, X v → ∃ w, Y w ∧ Relabels R v w := by
  constructor
  · intro h v hv
    exact h _ (catalogue (Allows R v)) (catalogue_wf (Allows R v))
      ⟨v, hv, catalogue_feasible (Allows R v)⟩
  · intro h N D hw ⟨v, hv, hfv⟩
    obtain ⟨w, hwY, hrel⟩ := h v hv
    exact ⟨w, hwY, (relabels_iff R v w).mp hrel N D hw hfv⟩

/-- Parallel product of `pin R v` over all `v ∈ X`: a run of `together R X` on `D`
assigns each `v ∈ X` its own independent `pin R v`-run on `D`. -/
def together (R : Law P V) (X : V → Prop) : Law (OpenPorts P) ({v // X v} → V) :=
  parallelLaw (fun i : {v // X v} => pin R i.val)

/-- Canonical certificate witnessing that `none` produces the coordinatewise
identity `fun i => i.val` under `together R X` (valid even when `X` is empty). -/
def allInputs (R : Law P V) (X : V → Prop) : Certificate (together R X) :=
  originCert (R := together R X) (a := none) (fun i => nomatch i) (x := fun i => i.val)
    (fun _ => rfl)

/-- `EachUse R X D` — that every drawn `v ∈ X` has its own feasible continuation
on `D` — is equivalent to feasibility of `D` under the single parallel law
`together R X` (including vacuous truth when `X` is empty). -/
theorem eachUse_iff_feasible_together (R : Law P V) (X : V → Prop)
    (D : Diagram (OpenPorts P) N) :
    EachUse R X D ↔ D.Feasible (together R X) := by
  have hpar := D.feasible_parallelLaw (fun i : {v // X v} => pin R i.val)
  exact ⟨fun h => hpar.mpr fun i => h i.val i.property,
         fun h v hv => hpar.mp h ⟨v, hv⟩⟩

/-- Universal transfer of `EachUse`: preserving per-input feasibility from `X` to
`Y` across all well-founded diagrams reduces to the single universal diagram
`catalogue (allInputs R X)`. -/
theorem eachUse_imp_iff (R : Law P V) (X Y : V → Prop) :
    (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        EachUse R X D → EachUse R Y D) ↔
      EachUse R Y (catalogue (allInputs R X)) := by
  constructor
  · intro h
    exact h _ (catalogue (allInputs R X)) (catalogue_wf (allInputs R X))
      ((eachUse_iff_feasible_together R X (catalogue (allInputs R X))).mpr
        (catalogue_feasible (allInputs R X)))
  · intro h N D hw hx
    have hY : (catalogue (allInputs R X)).Feasible (together R Y) :=
      (eachUse_iff_feasible_together R Y (catalogue (allInputs R X))).mp h
    exact (eachUse_iff_feasible_together R Y D).mpr
      ((catalogue_iff (allInputs R X) (together R Y)).mp hY N D hw
        ((eachUse_iff_feasible_together R X D).mp hx))

/-- Upgrading `MayUse R X` to `EachUse R Y` across all well-founded diagrams holds
iff every `v ∈ X` relabels to every `w ∈ Y`. -/
theorem mayUse_imp_eachUse_iff (R : Law P V) (X Y : V → Prop) :
    (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        MayUse R X D → EachUse R Y D) ↔
      ∀ v, X v → ∀ w, Y w → Relabels R v w := by
  constructor
  · intro h v hv w hw
    exact h _ (catalogue (Allows R v)) (catalogue_wf (Allows R v))
      ⟨v, hv, catalogue_feasible (Allows R v)⟩ w hw
  · intro h N D hw ⟨v, hv, hfv⟩ w hwY
    exact (relabels_iff R v w).mp (h v hv w hwY) N D hw hfv

/-- Downgrading `EachUse R X` to `MayUse R Y` across all well-founded diagrams
reduces to `MayUse R Y` on `catalogue (allInputs R X)` — forcing a single
diagram-independent `w ∈ Y` feasible whenever all `v ∈ X` are feasible. -/
theorem eachUse_imp_mayUse_iff (R : Law P V) (X Y : V → Prop) :
    (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        EachUse R X D → MayUse R Y D) ↔
      MayUse R Y (catalogue (allInputs R X)) := by
  constructor
  · intro h
    exact h _ (catalogue (allInputs R X)) (catalogue_wf (allInputs R X))
      ((eachUse_iff_feasible_together R X (catalogue (allInputs R X))).mpr
        (catalogue_feasible (allInputs R X)))
  · intro ⟨w, hwY, hfw⟩ N D hw hx
    exact ⟨w, hwY,
      (catalogue_iff (allInputs R X) (pin R w)).mp hfw N D hw
        ((eachUse_iff_feasible_together R X D).mp hx)⟩

/-- When `X` is nonempty, `MayUse R X` and `EachUse R X` agree on every
well-founded diagram iff all values in `X` pairwise `Relabels` each other in both
directions. Nonemptiness is essential: for empty `X`, `EachUse R X` is vacuously
true while `MayUse R X` is always false. -/
theorem mayUse_iff_eachUse_iff (R : Law P V) (X : V → Prop) (hX : ∃ v, X v) :
    (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        (MayUse R X D ↔ EachUse R X D)) ↔
      ∀ v, X v → ∀ w, X w → Relabels R v w := by
  constructor
  · intro h
    exact (mayUse_imp_eachUse_iff R X X).mp fun N D hw => (h N D hw).mp
  · intro h N D hw
    constructor
    · exact (mayUse_imp_eachUse_iff R X X).mpr h N D hw
    · intro heach
      obtain ⟨v, hv⟩ := hX
      exact ⟨v, hv, heach v hv⟩

/-- Constructive separating witness: whenever `v, w ∈ X` fail `Relabels R v w`,
the single well-founded diagram `catalogue (Allows R v)` satisfies `MayUse R X`
while refuting `EachUse R X`. -/
theorem catalogue_separates_mayUse_eachUse {R : Law P V} {X : V → Prop} {v w : V}
    (hv : X v) (hw : X w) (h : ¬ Relabels R v w) :
    MayUse R X (catalogue (Allows R v)) ∧ ¬ EachUse R X (catalogue (Allows R v)) :=
  ⟨⟨v, hv, catalogue_feasible (Allows R v)⟩, fun heach => h (heach w hw)⟩

/-- Exact separation criterion between `MayUse R X` and `EachUse R X`: some
well-founded diagram realizes `MayUse R X` without `EachUse R X` iff `X` contains
an ordered pair `(v, w)` failing `Relabels R v w`; in the backward direction,
`catalogue (Allows R v)` serves directly as the witness diagram. -/
theorem exists_mayUse_not_eachUse_iff (R : Law P V) (X : V → Prop) :
    (∃ (N : Type u) (D : Diagram (OpenPorts P) N),
        WellFounded D.Earlier ∧ MayUse R X D ∧ ¬ EachUse R X D) ↔
      ∃ v, X v ∧ ∃ w, X w ∧ ¬ Relabels R v w := by
  constructor
  · rintro ⟨N, D, hw, ⟨v, hv, hfv⟩, hnot⟩
    refine Classical.byContradiction fun hno => hnot fun w hwX => ?_
    have hrel : Relabels R v w := Classical.byContradiction fun hnr =>
      hno ⟨v, hv, w, hwX, hnr⟩
    exact (relabels_iff R v w).mp hrel N D hw hfv
  · rintro ⟨v, hv, w, hwX, hnr⟩
    exact ⟨Certificate (pin R v), catalogue (Allows R v), catalogue_wf (Allows R v),
      catalogue_separates_mayUse_eachUse hv hwX hnr⟩

end Intrinsic.Formation
