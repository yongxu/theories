import RedirectEffect
import Catalogue

/-!
# GeneratedChange: Constructing Shared-Source Diagram Witnesses from Local Laws

Given a local formation law `R : Law P V`, this module supplies the sufficiency
direction from `SourceGap R` to `FixedChange R`, showing that a value-level gap
along a single replacement pair `(v, w)` realizes an actual well-founded diagram
with a fresh terminal node `n` whose redirection across all ports sharing `n`
breaks the target step `a` under the fixed old node assignment `x` (this is the
fixed-run failure `FixedChange R`, not infeasibility when the past diagram is
allowed to re-select a different `R`-run):

- `route_pair`: reusable port-routing lemma witnessing a wiring `s` through `none`
  for any single-pair replacement `(f, g)` so that `extendVal x v ∘ s = f` and
  redirecting `none` to `some p` lands on existing nodes evaluating to `g`.
- `extend_not_earlier_none`: maximality of the fresh root `none` in `D.extend a s`.
- `SourceGap.fixedChange`: builds the witness diagram by extending the universal
  diagram `catalogue p` with an independent fresh copy `none` of the generating
  step of `c j` (value `v`), routing ports via `route_pair`, and redirecting `none`
  to `some p` (value `w`).
- `fixedChange_iff_sourceGap`: characterizes `FixedChange R` purely by `SourceGap R`
  for arbitrary relational laws `R` (without determinacy, finiteness, or rootedness).
- `fixedChange_iff_localGap_of_finitePorts`: under `FinitePorts P`, equates
  `FixedChange R` with `LocalGap R`.
- `robustChange_iff_incompatible`: under `Determinate R` and `FinitePorts P`,
  equates `RobustChange R` with offer-level `Incompatible R`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private noncomputable def routePorts {I V N : Type u} (f g : I → V) (c : I → N) :
    I → Option N :=
  open Classical in
  fun i => if f i = g i then some (c i) else none

private theorem routePorts_eq {I V N : Type u} (f g : I → V) (c : I → N) {i : I}
    (h : f i = g i) : routePorts f g c i = some (c i) := by
  unfold routePorts
  exact if_pos h

private theorem routePorts_ne {I V N : Type u} (f g : I → V) (c : I → N) {i : I}
    (h : f i ≠ g i) : routePorts f g c i = none := by
  unfold routePorts
  exact if_neg h

/-- Route a single-pair replacement `(f, g)` through a fresh `none` node carrying `v`
    while keeping unchanged ports on `some (c i)`, so redirecting `none` to `some p`
    evaluates every port on an existing node with value `g i`. -/
theorem route_pair {I X N : Type u} (f g : I → X) (v w : X)
    (hpair : ∀ i, f i = g i ∨ (f i = v ∧ g i = w)) (hne : ∃ i, f i ≠ g i)
    (c : I → N) (p : N) (x : N → X) (hc : ∀ i, x (c i) = f i) (hp : x p = w) :
    ∃ s : I → Option N, (∃ i, s i = none) ∧
      (∀ i, Diagram.extendVal x v (s i) = f i) ∧
      ∀ i, ∃ m, Diagram.redirect s none (some p) i = some m ∧ x m = g i := by
  let s : I → Option N := routePorts f g c
  refine ⟨s, ?_, ?_, ?_⟩
  · rcases hne with ⟨j, hj⟩
    exact ⟨j, routePorts_ne f g c hj⟩
  · intro i
    by_cases hfg : f i = g i
    · have hsi : s i = some (c i) := routePorts_eq f g c hfg
      rw [hsi]
      exact hc i
    · have hsi : s i = none := routePorts_ne f g c hfg
      rw [hsi]
      cases hpair i with
      | inl heq => exact False.elim (hfg heq)
      | inr hvw => exact hvw.1.symm
  · intro i
    by_cases hfg : f i = g i
    · have hsi : s i = some (c i) := routePorts_eq f g c hfg
      have hsi_ne : s i ≠ none := by
        rw [hsi]
        intro hEq
        cases hEq
      exact ⟨c i, (Diagram.redirect_ne s (some p) hsi_ne).trans hsi, (hc i).trans hfg⟩
    · have hsi : s i = none := routePorts_ne f g c hfg
      refine ⟨p, Diagram.redirect_eq s (some p) hsi, ?_⟩
      cases hpair i with
      | inl heq => exact False.elim (hfg heq)
      | inr hvw => exact hp.trans hvw.2.symm

section

variable {S V : Type u} {P : S → Type u}

private theorem certificate_of_reachableValue {R : Law P V} {v : V}
    (hv : ReachableValue R v) : ∃ c : Certificate R, c.1 = v := by
  rcases (reachableValue_iff R v).mp hv with ⟨t, hb⟩
  exact certificate_of_builds hb

/-- The fresh root `none` added by `D.extend a s` is maximal: no node of the
    extended diagram reads `none` as a prerequisite. -/
theorem extend_not_earlier_none {N : Type u} (D : Diagram P N) (a : S) (s : P a → N)
    (m : Option N) : ¬ (D.extend a s).Earlier none m := by
  cases m with
  | none =>
    rintro ⟨i, hi⟩
    have hsome : some (s i) = none := hi
    cases hsome
  | some k =>
    rintro ⟨i, hi⟩
    have hsome : some (D.src k i) = none := hi
    cases hsome

/-- Any value-level `SourceGap R` is realized by an actual well-founded diagram with a
    fresh source node `none` shared across every differing port of `a`, whose redirection
    to `some p` breaks the `a`-step along the canonical fixed `R`-run. -/
theorem SourceGap.fixedChange {R : Law P V} (h : SourceGap R) : FixedChange R := by
  rcases sourceGap_witness h with ⟨a, f, g, v, w, hf, hg, hdiff, hRf, hng, ⟨j, hj⟩⟩
  rcases Classical.axiomOfChoice (fun i => certificate_of_reachableValue (hf i)) with ⟨c, hc⟩
  rcases certificate_of_reachableValue (hg j) with ⟨p, hp⟩
  have hjvw : f j = v ∧ g j = w := by
    cases hdiff j with
    | inl heq => exact False.elim (hj heq)
    | inr hvw => exact hvw
  have hcj : (c j).1 = v := (hc j).trans hjvw.1
  have hpw : p.1 = w := hp.trans hjvw.2
  let T : Diagram P (Certificate R) := catalogue p
  let U : Diagram P (Option (Certificate R)) := T.extend (T.op (c j)) (T.src (c j))
  rcases route_pair f g v w hdiff ⟨j, hj⟩ c p Sigma.fst hc hpw with ⟨s, huse, hxs, hxr⟩
  let x : Option (Certificate R) → V := Diagram.extendVal Sigma.fst v
  have hx_runs : U.Runs R x := by
    have hrun : U.Runs R (Diagram.extendVal Sigma.fst (c j).1) :=
      (Diagram.extend_runs T (T.op (c j)) (T.src (c j)) Sigma.fst (c j).1).mpr
        ⟨catalogue_runs p, catalogue_runs p (c j)⟩
    rw [hcj] at hrun
    exact hrun
  have hxs_eq : (fun i => x (s i)) = f := funext hxs
  have hxr_eq : (fun i => x (Diagram.redirect s none (some p) i)) = g := by
    funext i
    rcases hxr i with ⟨m, hm, hmg⟩
    rw [hm]
    exact hmg
  refine ⟨Option (Certificate R), U, none, some p, a, s,
    Diagram.extend_wf T (T.op (c j)) (T.src (c j)) (catalogue_wf p),
    extend_not_earlier_none T (T.op (c j)) (T.src (c j)),
    (by intro hEq; cases hEq),
    huse,
    x, hx_runs, ?_, ?_⟩
  · rw [hxs_eq]
    exact hRf
  · rw [hxr_eq]
    exact hng

/-- Shared-source redirection failure on a fixed `R`-run is equivalent to `SourceGap R`. -/
theorem fixedChange_iff_sourceGap (R : Law P V) : FixedChange R ↔ SourceGap R :=
  ⟨FixedChange.sourceGap, SourceGap.fixedChange⟩

/-- Under finite ports, shared-source redirection failure on a fixed `R`-run coincides
    with a value-level `LocalGap R`. -/
theorem fixedChange_iff_localGap_of_finitePorts (R : Law P V) (hp : FinitePorts P) :
    FixedChange R ↔ LocalGap R :=
  (fixedChange_iff_sourceGap R).trans (sourceGap_iff_of_finitePorts R hp)

/-- Under a determinate law with finite ports, robust shared-source redirection failure
    coincides with offer-level incompatibility `Incompatible R`. -/
theorem robustChange_iff_incompatible {R : Law P V} (hd : Determinate R)
    (hp : FinitePorts P) : RobustChange R ↔ Incompatible R :=
  (robustChange_iff_fixed hd).trans
    ((fixedChange_iff_localGap_of_finitePorts R hp).trans
      (incompatible_iff_localGap hd).symm)

end

end Intrinsic.Formation
