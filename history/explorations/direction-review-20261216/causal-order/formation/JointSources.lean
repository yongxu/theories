import Components
import OpenInputs

/-!
# JointSources: Union of Usable Source Histories Across Disjoint Components

Given an arbitrary open-input diagram `E : Diagram (OpenPorts P) N` — without
assuming `E` is rooted, connected, finite, acyclic, or well-founded — and a
family of independent formation laws `R : ∀ i, Law P (V i)` combined via
`components R`, this module characterizes when a formation history `t` is usable
as an open source on `E`:

- `mayUse_components_iff` shows that `MayUse (components R) (Builds (components R) t) E`
  holds if and only if `∃ i, MayUse (R i) (Builds (R i) t) E`, under the
  **baseline feasibility assumption** `hbase : ∀ i, ∃ v : V i, E.Feasible (pin (R i) v)`.

## Why the baseline assumption `hbase` is needed

Because `E` is not assumed rooted or connected, a global run of
`pin (components R) ⟨i, v⟩` on `E` may assign nodes disconnected from the open
inputs `none` to other components `j ≠ i`. Without `hbase`, component `R i`
might build `t` and run the part of `E` connected to `none` while being unable
to run some disconnected part of `E` that `components R` satisfied using a
different component `j ≠ i`.

The hypothesis `hbase` requires only that each component `R i` admits at least
one baseline run on `E` (for some source value `v0 : V i`, which may differ from
the value `v` built by `t`). In the forward direction, any node whose global
assignment lies in component `i` keeps its value in `V i`, while any node in
another component `j ≠ i` falls back to the baseline run of `R i`. In the
backward direction, `hbase` is not needed: a run in component `R i` lifts
directly into `components R`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S I N : Type u} {P : S → Type u} {V : I → Type u}

private noncomputable def project (i : I) (fallback : V i) (w : Sigma V) : V i :=
  open Classical in
  if h : w.1 = i then cast (congrArg V h) w.2 else fallback

@[simp]
private theorem project_eq (i : I) (fallback : V i) (x : V i) :
    project i fallback ⟨i, x⟩ = x :=
  open Classical in
  by
    dsimp only [project]
    exact Eq.trans (dif_pos (rfl : i = i)) (cast_eq _ x)

@[simp]
private theorem project_ne {i j : I} (hne : j ≠ i) (fallback : V i) (x : V j) :
    project i fallback ⟨j, x⟩ = fallback :=
  open Classical in
  by
    dsimp only [project]
    exact dif_neg hne

private theorem pin_project (R : ∀ i, Law P (V i)) (i : I) (v v0 : V i)
    (o : Option S) (g : OpenPorts P o → Sigma V) (w : Sigma V)
    (g0 : OpenPorts P o → V i) (w0 : V i)
    (h : pin (components R) ⟨i, v⟩ o g w)
    (h0 : pin (R i) v0 o g0 w0) :
    pin (R i) v o (fun k => project i (g0 k) (g k)) (project i w0 w) := by
  cases o with
  | none =>
    change w = ⟨i, v⟩ at h
    change project i w0 w = v
    rw [h, project_eq]
  | some a =>
    rcases h with ⟨j, f, x, hw, hg, hR⟩
    change R i a (fun k : P a => project i (g0 k) (g k)) (project i w0 w)
    change R i a g0 w0 at h0
    have hgk : ∀ k : P a, g k = ⟨j, f k⟩ := congrFun hg
    by_cases hij : i = j
    · cases hij
      have hfun : (fun k : P a => project i (g0 k) (g k)) = f := by
        funext k
        rw [hgk k, project_eq]
      rw [hfun, hw, project_eq]
      exact hR
    · have hji : j ≠ i := fun h => hij h.symm
      have hfun : (fun k : P a => project i (g0 k) (g k)) = g0 := by
        funext k
        rw [hgk k, project_ne hji]
      rw [hfun, hw, project_ne hji]
      exact h0

private theorem pin_lift (R : ∀ i, Law P (V i)) (i : I) (v : V i)
    (o : Option S) (g : OpenPorts P o → V i) (w : V i)
    (h : pin (R i) v o g w) :
    pin (components R) ⟨i, v⟩ o (fun k => ⟨i, g k⟩) ⟨i, w⟩ := by
  cases o with
  | none =>
    change w = v at h
    change (⟨i, w⟩ : Sigma V) = ⟨i, v⟩
    rw [h]
  | some a =>
    exact ⟨i, g, w, rfl, rfl, h⟩

/-- On any open-input diagram `E` (not assumed rooted, connected, finite, or
well-founded), if every component `R i` admits at least one baseline run on `E`
(`hbase : ∀ i, ∃ v : V i, E.Feasible (pin (R i) v)`), then a formation history
`t` is usable as an open source under `components R` if and only if it is usable
under some single component `R i`.

Note: `hbase` is essential for the forward (`→`) direction whenever `E` may have
nodes disconnected from `none`, since a run of `components R` can assign such
nodes to components `j ≠ i` outside the pinned source's component; `hbase i`
supplies a fallback run in `R i` (at some possibly different source value `v0`)
to replace those nodes without disturbing component-`i` transitions. -/
theorem mayUse_components_iff (E : Diagram (OpenPorts P) N) (R : ∀ i, Law P (V i))
    (hbase : ∀ i, ∃ v : V i, E.Feasible (pin (R i) v)) (t : Tree P) :
    MayUse (components R) (Builds (components R) t) E ↔ ∃ i, MayUse (R i) (Builds (R i) t) E := by
  constructor
  · rintro ⟨⟨i, v⟩, hbuild, g, hrun⟩
    rcases hbase i with ⟨v0, g0, hrun0⟩
    exact ⟨i, v, (builds_components R t i v).mp hbuild, fun n => project i (g0 n) (g n),
      fun n => pin_project R i v v0 (E.op n) (fun k => g (E.src n k)) (g n)
        (fun k => g0 (E.src n k)) (g0 n) (hrun n) (hrun0 n)⟩
  · rintro ⟨i, v, hbuild, g, hrun⟩
    exact ⟨⟨i, v⟩, (builds_components R t i v).mpr hbuild, fun n => ⟨i, g n⟩,
      fun n => pin_lift R i v (E.op n) (fun k => g (E.src n k)) (g n) (hrun n)⟩

end Intrinsic.Formation
