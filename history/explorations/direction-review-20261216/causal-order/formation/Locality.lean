import FiniteChoice
import FiniteRange
import FirstLoss

/-!
# Locality: Finite Witnesses and Finite-Diagram Sufficiency for Source Replacement

This module answers when a source-replacement failure on an arbitrary (possibly
infinite) well-founded open-input diagram is already witnessed on a finite closed
part, and when testing against finite well-founded downstream diagrams suffices
for all well-founded downstream diagrams.

- `mayUse_iff_finite_parts_of_ranges` isolates the compactness core without
  assuming global finite branching or well-foundedness: given a finite target
  source set `Covered Y`, finite per-node value ranges over finite closed parts,
  and finite closed covers for finite node lists, `MayUse R Y E` holds iff
  `MayOn R Y E A` holds on every finite closed part `A` (including empty `A`,
  so `Y` need not be assumed nonempty).
- `mayUse_iff_finite_parts` specializes this via `partial_ranges` and
  `finite_closed_cover` under `FinitePorts P`, `FiniteOutputs R`, `Covered Y`,
  and `WellFounded E.Earlier`.
- `exists_firstLoss_of_not_mayUse` and `not_mayUse_iff_exists_firstLoss` refine
  any failure `MayUse R X E ∧ ¬ MayUse R Y E` to a minimal finite closed witness
  `FirstLoss R X Y E A`.
- `finiteTransfer_iff_all` lifts `FiniteTransfer R X Y` from finite well-founded
  diagrams to all well-founded diagrams via `finiteTransfer_iff`,
  `mayUse_imp_iff`, and `catalogue_wf`.
- For genuine upstream diagrams `D` and `D'`, `splice_finiteTransfer_iff`
  characterizes finite-downstream spliced preservation unconditionally (without
  `FinitePorts` or `FiniteOutputs`). Under `FinitePorts P`, `FiniteOutputs R`,
  and `Acc D'.Earlier D'.root` (only the predecessor cone of `D'.root` need be
  well-founded, not unrelated nodes of `D'`, though runs of `D'` still require
  whole-diagram feasibility; no well-foundedness is needed on `D` and no
  finiteness on `V`), `outputs_covered` gives `Covered (D'.outputs R)`,
  yielding `splice_finite_iff`, `splice_iff_no_firstLoss`, and the minimal
  witness characterizations `splice_firstLoss_of_not_feasible` and
  `splice_fails_iff_exists_firstLoss` (downstream `E` still assumes
  `WellFounded E.Earlier`).

Scope notes:
- **Existence vs. guarantee:** `MayUse` and `(D.splice E).Feasible R` assert
  that *some* source output and *some* downstream run exist; replacing `D` by
  `D'` allows downstream nodes to re-choose `R`-valid values and does not assert
  that every output of `D'` or the original run stays valid.
- **Unbounded endpoints:** well-founded diagrams need not be `Rooted` and may
  have infinitely many endpoints, arbitrary sharing, and reconvergence; compactness
  still localizes every failure to a finite closed part.
- **No uniform size bound:** compactness guarantees that each failure admits
  *some* finite minimal `FirstLoss` witness (and some finite separating test
  diagram), not a uniform bound on the size of that witness across diagrams or
  sources.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {V M M' N : Type u}

private theorem mem_someNodes {α : Type u} {a : α} {l : List (Option α)}
    (h : some a ∈ l) : a ∈ l.filterMap id :=
  List.mem_filterMap.mpr ⟨some a, h, rfl⟩

private theorem mem_liftNodes {α : Type u} {a : α} {l : List α}
    (h : a ∈ l) : some a ∈ l.map some :=
  List.mem_map.mpr ⟨a, h, rfl⟩

private theorem mayOn_of_mayUse {R : Law P V} {X : V → Prop}
    {E : Diagram (OpenPorts P) N} {A : N → Prop} (h : MayUse R X E) :
    MayOn R X E A :=
  let ⟨v, hv, ⟨g, hg⟩⟩ := h
  ⟨v, hv, ⟨g, fun n _ => hg n⟩⟩

/-- Compactness criterion for `MayUse` requiring only finite target candidates
`Covered Y`, finite per-node value ranges on finite closed parts, and finite
closed covers for finite node lists (no global finite-branching or
well-foundedness hypothesis). Does not assume `Y` is nonempty: when `Y` is
empty, the empty closed part already refutes the right-hand side. -/
theorem mayUse_iff_finite_parts_of_ranges {R : Law P V} {Y : V → Prop}
    (E : Diagram (OpenPorts P) N)
    (hy : Covered Y)
    (hrange : ∀ n, ∃ l : List V, ∀ (A : N → Prop), E.Closed A → Covered A → A n → ∀ y, Y y →
      ∀ f, E.RunsOn (pin R y) A f → f n ∈ l)
    (hcover : ∀ l : List N, ∃ A, E.Closed A ∧ Covered A ∧ ∀ n, n ∈ l → A n) :
    MayUse R Y E ↔ ∀ A, E.Closed A → Covered A → MayOn R Y E A := by
  constructor
  · intro h A _ _
    exact mayOn_of_mayUse h
  · intro hall
    obtain ⟨lY, hlY⟩ := hy
    let dom : Option N → List V := fun
      | none => lY
      | some n => Classical.choose (hrange n)
    let rule : Option N → (Option N → V) → Prop := fun k f =>
      match k with
      | none => Y (f none)
      | some n => pin R (f none) (E.op n) (fun i => f (some (E.src n i))) (f (some n))
    have hloc : ∀ k : Option N, ∃ iset : List (Option N),
        ∀ f g : Option N → V, (∀ i, i ∈ iset → f i = g i) → rule k f → rule k g := by
      intro k
      cases k with
      | none =>
        refine ⟨[none], fun f g heq hf => ?_⟩
        have h0 : f none = g none := heq none (List.mem_cons.mpr (Or.inl rfl))
        change Y (f none) at hf
        change Y (g none)
        rw [h0] at hf
        exact hf
      | some n =>
        obtain ⟨A, hAcl, ⟨ln, hln⟩, hAn⟩ := hcover [n]
        refine ⟨none :: ln.map some, fun f g heq hf => ?_⟩
        have h0 : f none = g none := heq none (List.mem_cons.mpr (Or.inl rfl))
        have hnA : A n := hAn n (List.mem_cons.mpr (Or.inl rfl))
        have hn : f (some n) = g (some n) :=
          heq (some n) (List.mem_cons.mpr (Or.inr (mem_liftNodes (hln n hnA))))
        have hsrc : (fun i => f (some (E.src n i))) = (fun i => g (some (E.src n i))) := by
          funext i
          exact heq (some (E.src n i))
            (List.mem_cons.mpr (Or.inr (mem_liftNodes (hln (E.src n i) (hAcl n hnA i)))))
        change pin R (f none) (E.op n) (fun i => f (some (E.src n i))) (f (some n)) at hf
        change pin R (g none) (E.op n) (fun i => g (some (E.src n i))) (g (some n))
        rw [h0, hsrc, hn] at hf
        exact hf
    have hfin : ∀ (xs : List (Option N)) (ks : List (Option N)),
        ∃ f : Option N → V, (∀ i, i ∈ xs → f i ∈ dom i) ∧ ∀ k, k ∈ ks → rule k f := by
      intro xs ks
      obtain ⟨A, hAcl, hAfin, hAl⟩ := hcover (xs.filterMap id ++ ks.filterMap id)
      obtain ⟨v, hvY, ⟨g, hg⟩⟩ := hall A hAcl hAfin
      let f : Option N → V := fun
        | none => v
        | some n => g n
      refine ⟨f, ?_, ?_⟩
      · intro i hi
        cases i with
        | none => exact hlY v hvY
        | some n =>
          have hnA : A n := hAl n (List.mem_append.mpr (Or.inl (mem_someNodes hi)))
          exact Classical.choose_spec (hrange n) A hAcl hAfin hnA v hvY g hg
      · intro k hk
        cases k with
        | none => exact hvY
        | some n =>
          have hnA : A n := hAl n (List.mem_append.mpr (Or.inr (mem_someNodes hk)))
          exact hg n hnA
    obtain ⟨f, _, hrule⟩ := compact_assignments dom rule hloc hfin
    exact ⟨f none, hrule none, ⟨fun n => f (some n), fun n => hrule (some n)⟩⟩

/-- Finite-part locality for well-founded open diagrams: under finite ports,
finite local outputs, and a finite target source set `Y`, existential
feasibility `MayUse R Y E` on an arbitrary well-founded diagram `E` (possibly
infinite with infinitely many endpoints) holds iff every finite closed part `A`
admits a valid run from some `y ∈ Y`. -/
theorem mayUse_iff_finite_parts {R : Law P V} {Y : V → Prop}
    (hp : FinitePorts P) (hr : FiniteOutputs R) (hy : Covered Y)
    (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) :
    MayUse R Y E ↔ ∀ A, E.Closed A → Covered A → MayOn R Y E A :=
  mayUse_iff_finite_parts_of_ranges E hy
    (fun n =>
      let ⟨l, hl⟩ := partial_ranges hp hr hy E hw n
      ⟨l, fun A hcl _ hAn y hyy f hrun => hl A hcl hAn y hyy f hrun⟩)
    (finite_closed_cover hp E hw)

/-- Any `FirstLoss` witness on a part of `E` refutes whole-diagram `MayUse R Y E`
(unconditionally, without finiteness or well-foundedness assumptions). -/
theorem not_mayUse_of_firstLoss {R : Law P V} {X Y : V → Prop}
    {E : Diagram (OpenPorts P) N} {A : N → Prop} (hfl : FirstLoss R X Y E A) :
    ¬ MayUse R Y E :=
  fun hY => hfl.lost (mayOn_of_mayUse hY)

/-- Under finite ports, finite outputs, and a finite target set `Y`, whenever a
well-founded diagram `E` is feasible from `X` but not from `Y`, there exists a
minimal finite closed part `A` witnessing `FirstLoss R X Y E A`. -/
theorem exists_firstLoss_of_not_mayUse {R : Law P V} {X Y : V → Prop}
    (hp : FinitePorts P) (hr : FiniteOutputs R) (hy : Covered Y)
    {E : Diagram (OpenPorts P) N} (hw : WellFounded E.Earlier)
    (hx : MayUse R X E) (hny : ¬ MayUse R Y E) :
    ∃ A, FirstLoss R X Y E A := by
  have hfail : ∃ A, E.Closed A ∧ Covered A ∧ ¬ MayOn R Y E A :=
    Classical.byContradiction fun hno =>
      hny ((mayUse_iff_finite_parts hp hr hy E hw).mpr fun A hc hf =>
        Classical.byContradiction fun hna => hno ⟨A, hc, hf, hna⟩)
  obtain ⟨A, hAcl, hAfin, hnotA⟩ := hfail
  obtain ⟨B, _, hfl⟩ := exists_firstLoss hAcl hAfin (mayOn_of_mayUse hx) hnotA
  exact ⟨B, hfl⟩

/-- When `MayUse R X E` holds on a well-founded diagram `E` under local
finiteness and `Covered Y`, failure of `MayUse R Y E` is equivalent to the
existence of a minimal finite closed `FirstLoss` witness inside `E`. -/
theorem not_mayUse_iff_exists_firstLoss {R : Law P V} {X Y : V → Prop}
    (hp : FinitePorts P) (hr : FiniteOutputs R) (hy : Covered Y)
    {E : Diagram (OpenPorts P) N} (hw : WellFounded E.Earlier)
    (hx : MayUse R X E) :
    ¬ MayUse R Y E ↔ ∃ A, FirstLoss R X Y E A :=
  ⟨exists_firstLoss_of_not_mayUse hp hr hy hw hx,
   fun ⟨_, hfl⟩ => not_mayUse_of_firstLoss hfl⟩

/-- Finite-diagram sufficiency for source-set transfer: under finite ports,
finite outputs, and a finite target set `Y`, preserving `MayUse` across all
finite well-founded open diagrams (`FiniteTransfer R X Y`) is equivalent to
preserving `MayUse` across all well-founded open diagrams (with no uniform size
bound on separating finite diagrams). -/
theorem finiteTransfer_iff_all (R : Law P V) (X Y : V → Prop)
    (hp : FinitePorts P) (hr : FiniteOutputs R) (hy : Covered Y) :
    FiniteTransfer R X Y ↔
      ∀ (M : Type u) (E : Diagram (OpenPorts P) M),
        WellFounded E.Earlier → MayUse R X E → MayUse R Y E := by
  constructor
  · intro hfin
    have hcat := (finiteTransfer_iff R X Y).mp hfin
    refine (mayUse_imp_iff R X Y).mpr fun v hv => ?_
    exact (mayUse_iff_finite_parts hp hr hy (catalogue (Allows R v))
      (catalogue_wf (Allows R v))).mpr (hcat v hv)
  · intro hall M E hw _ hx
    exact hall M E hw hx

/-- Under local finiteness and `Covered Y`, `FiniteTransfer R X Y` forces a
single diagram-independent relabeling target `w ∈ Y` for each `v ∈ X`. -/
theorem finiteTransfer_iff_relabels (R : Law P V) (X Y : V → Prop)
    (hp : FinitePorts P) (hr : FiniteOutputs R) (hy : Covered Y) :
    FiniteTransfer R X Y ↔ ∀ v, X v → ∃ w, Y w ∧ Relabels R v w :=
  (finiteTransfer_iff_all R X Y hp hr hy).trans (mayUse_imp_iff R X Y)

/-- Global well-founded `MayUse` transfer from `X` to a finite target `Y` holds
iff no `v ∈ X` exhibits a finite closed `FirstLoss` on its universal test
diagram `catalogue (Allows R v)`. -/
theorem mayUse_imp_iff_no_firstLoss (R : Law P V) (X Y : V → Prop)
    (hp : FinitePorts P) (hr : FiniteOutputs R) (hy : Covered Y) :
    (∀ (M : Type u) (E : Diagram (OpenPorts P) M),
        WellFounded E.Earlier → MayUse R X E → MayUse R Y E) ↔
      ∀ v, X v → ∀ A, ¬ FirstLoss R X Y (catalogue (Allows R v)) A :=
  (finiteTransfer_iff_all R X Y hp hr hy).symm.trans
    (finiteTransfer_iff_no_firstLoss R X Y)

/-- Unconditional finite-downstream splicing criterion (requiring neither
`FinitePorts` nor `FiniteOutputs`): replacing upstream `D` by `D'` preserves
spliced feasibility across all finite well-founded downstream diagrams iff
`FiniteTransfer R (D.outputs R) (D'.outputs R)` holds. -/
theorem splice_finiteTransfer_iff (R : Law P V) (D : Diagram P M) (D' : Diagram P M') :
    (∀ (N : Type u) (E : Diagram (OpenPorts P) N),
        WellFounded E.Earlier → Covered (fun _ : N => True) →
        (D.splice E).Feasible R → (D'.splice E).Feasible R) ↔
      FiniteTransfer R (D.outputs R) (D'.outputs R) := by
  constructor
  · intro h N E hw hfin hmay
    exact (D'.feasible_splice E R).mp
      (h N E hw hfin ((D.feasible_splice E R).mpr hmay))
  · intro h N E hw hfin hfeas
    exact (D'.feasible_splice E R).mpr
      (h N E hw hfin ((D.feasible_splice E R).mp hfeas))

/-- Theorem (finite-test sufficiency for genuine splicing): under finite
ports, finite outputs, and a well-founded predecessor cone at `D'.root`
(`Acc D'.Earlier D'.root`; nodes of `D'` unrelated to `D'.root` need not be
well-founded, though runs of `D'` still require whole-diagram feasibility; no
well-foundedness is assumed on `D` and no finiteness on `V`), replacing `D` by
`D'` preserves feasibility across all well-founded downstream diagrams iff it
preserves feasibility across all finite well-founded downstream diagrams. -/
theorem splice_finite_iff (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R)
    (D : Diagram P M) (D' : Diagram P M') (hw' : Acc D'.Earlier D'.root) :
    (∀ (N : Type u) (E : Diagram (OpenPorts P) N), WellFounded E.Earlier →
        (D.splice E).Feasible R → (D'.splice E).Feasible R) ↔
      (∀ (N : Type u) (E : Diagram (OpenPorts P) N),
        WellFounded E.Earlier → Covered (fun _ : N => True) →
        (D.splice E).Feasible R → (D'.splice E).Feasible R) :=
  (splice_feasible_imp_iff R D D').trans
    ((mayUse_imp_iff R (D.outputs R) (D'.outputs R)).symm.trans
      ((finiteTransfer_iff_all R (D.outputs R) (D'.outputs R) hp hr
          (outputs_covered hp hr D' hw')).symm.trans
        (splice_finiteTransfer_iff R D D').symm))

/-- Theorem (minimal-witness characterization for genuine splicing): under
`FinitePorts P`, `FiniteOutputs R`, and `Acc D'.Earlier D'.root` (only the
predecessor cone of `D'.root` need be well-founded, though runs of `D'` still
require whole-diagram feasibility; without requiring `WellFounded D.Earlier` or
finite `V`), replacing `D` by `D'` preserves spliced feasibility across all
well-founded downstream diagrams iff for every root output `v` of `D`, its
universal test diagram `catalogue (Allows R v)` has no finite closed
`FirstLoss` witness. -/
theorem splice_iff_no_firstLoss (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R)
    (D : Diagram P M) (D' : Diagram P M') (hw' : Acc D'.Earlier D'.root) :
    (∀ (N : Type u) (E : Diagram (OpenPorts P) N), WellFounded E.Earlier →
        (D.splice E).Feasible R → (D'.splice E).Feasible R) ↔
      ∀ v, D.outputs R v →
        ∀ A, ¬ FirstLoss R (D.outputs R) (D'.outputs R) (catalogue (Allows R v)) A :=
  (splice_finite_iff R hp hr D D' hw').trans
    ((splice_finiteTransfer_iff R D D').trans
      (finiteTransfer_iff_no_firstLoss R (D.outputs R) (D'.outputs R)))

/-- Pointwise minimal witness inside a failing well-founded downstream diagram:
under `Acc D'.Earlier D'.root` (with whole-diagram feasibility still required
for runs of `D'` and `WellFounded E.Earlier` on downstream `E`), if
`D.splice E` is feasible while `D'.splice E` is not, then `E` itself contains
a minimal finite closed `FirstLoss` witness. -/
theorem splice_firstLoss_of_not_feasible {R : Law P V}
    (hp : FinitePorts P) (hr : FiniteOutputs R)
    {D : Diagram P M} {D' : Diagram P M'} (hw' : Acc D'.Earlier D'.root)
    {E : Diagram (OpenPorts P) N} (hwE : WellFounded E.Earlier)
    (hD : (D.splice E).Feasible R) (hD' : ¬ (D'.splice E).Feasible R) :
    ∃ A, FirstLoss R (D.outputs R) (D'.outputs R) E A :=
  exists_firstLoss_of_not_mayUse hp hr (outputs_covered hp hr D' hw') hwE
    ((D.feasible_splice E R).mp hD)
    (fun h => hD' ((D'.feasible_splice E R).mpr h))

/-- Explicit failure-witness form of `splice_iff_no_firstLoss` (requiring only
`Acc D'.Earlier D'.root` on `D'`, with whole-diagram feasibility still required
for runs of `D'`): some well-founded downstream diagram loses spliced
feasibility upon replacing `D` by `D'` iff some root output `v` of `D` has a
minimal finite closed `FirstLoss` witness `A` inside `catalogue (Allows R v)`
(which itself serves as a failing well-founded downstream diagram). -/
theorem splice_fails_iff_exists_firstLoss (R : Law P V) (hp : FinitePorts P)
    (hr : FiniteOutputs R) (D : Diagram P M) (D' : Diagram P M')
    (hw' : Acc D'.Earlier D'.root) :
    (∃ (N : Type u) (E : Diagram (OpenPorts P) N),
        WellFounded E.Earlier ∧ (D.splice E).Feasible R ∧ ¬ (D'.splice E).Feasible R) ↔
      ∃ v, D.outputs R v ∧
        ∃ A, FirstLoss R (D.outputs R) (D'.outputs R) (catalogue (Allows R v)) A := by
  constructor
  · rintro ⟨N, E, hwE, hD, hD'⟩
    exact Classical.byContradiction fun hno =>
      hD' ((splice_iff_no_firstLoss R hp hr D D' hw').mpr
        (fun v hv A hfl => hno ⟨v, hv, A, hfl⟩) N E hwE hD)
  · rintro ⟨v, hv, A, hfl⟩
    refine ⟨Certificate (pin R v), catalogue (Allows R v), catalogue_wf (Allows R v), ?_, ?_⟩
    · exact (D.feasible_splice (catalogue (Allows R v)) R).mpr
        ⟨v, hv, catalogue_feasible (Allows R v)⟩
    · intro hD'
      exact not_mayUse_of_firstLoss hfl ((D'.feasible_splice (catalogue (Allows R v)) R).mp hD')

end Intrinsic.Formation
