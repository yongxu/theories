import FinitePrior
import TreeDiagram

/-!
# FiniteCones: Where Infinity Enters Under `FinitePorts`

Under `FinitePorts P` and `WellFounded D.Earlier`, every single node's prerequisite cone
`Cone D n` is finitely covered (`covered_cone_of_finitePorts`), so failure of whole-diagram
finiteness (`¬ Covered (fun _ : N => True)`) cannot come from an infinite single-node past.
Instead:

- `covered_iff_finite_cones`: a well-founded diagram over finitely-ported constructors is
  finitely covered if and only if its nodes are covered by finitely many prerequisite cones.
- `reachableOpening_iff_finite_cones`: given `OpensAfter U R n p a s`, empty-cut reachability
  (`ReachableOpening U R n p a s`) is equivalent, under `FinitePorts P` and
  `WellFounded U.Earlier`, to covering `U` by finitely many prerequisite cones.
- `no_finite_cones_of_no_finite_change`: under `FinitePorts P` and `¬ FiniteRobustChange R`,
  no finite list of prerequisite cones covers the past diagram `U` of any witness with
  `OpensAfter U R n p a s` and infeasible redirected extension
  `¬ (U.extend a (Diagram.redirect s n p)).Feasible R`. Any infinity in such a witness comes
  from infinitely many constraints to satisfy jointly in `U`, while each individual cone
  remains finite.
- `redirected_feasible_on_finite_restriction`: under `¬ FiniteRobustChange R` and
  `WellFounded U.Earlier` (without `FinitePorts P`, `FiniteOutputs R`, or global
  infeasibility), any finitely covered downward-closed restriction `U.restrict hA ⟨p, hp⟩`
  retaining `n`, `p`, and all `s i` restores feasibility of the redirected extension; under
  `FinitePorts P`, `exists_finite_restriction_redirected_feasible` packages any finite list
  of extra nodes into such a finite closed restriction.
- `reachableOpening_of_rooted` and `not_rooted_of_no_finite_change`: corollaries for the
  single-root special case `Rooted` (sufficient for finite coverage under `FinitePorts P`,
  not a necessary condition).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Under `FinitePorts P` and `WellFounded D.Earlier`, every individual node still has a
finitely covered prerequisite cone `Cone D n`. -/
theorem covered_cone_of_finitePorts {S N : Type u} {P : S → Type u} (D : Diagram P N)
    (hw : WellFounded D.Earlier) (hp : FinitePorts P) (n : N) :
    Covered (Cone D n) := by
  rcases finite_closed_cover_gen hp D hw [n] with ⟨A, hcl, hcov, hmem⟩
  exact FinitePred.subset hcov (cone_subset_of_closed hcl (hmem n (List.Mem.head [])))

/-- Under `FinitePorts P` and `WellFounded D.Earlier`, a diagram's node set is finitely
covered if and only if it is covered by finitely many prerequisite cones. -/
theorem covered_iff_finite_cones {S N : Type u} {P : S → Type u} (D : Diagram P N)
    (hw : WellFounded D.Earlier) (hp : FinitePorts P) :
    Covered (fun _ : N => True) ↔ ∃ L : List N, ∀ m, ∃ t, t ∈ L ∧ Cone D t m := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => ⟨m, hL m True.intro, mem_cone_self D m⟩⟩
  · rintro ⟨L, hL⟩
    rcases finite_closed_cover_gen hp D hw L with ⟨A, hcl, ⟨xs, hxs⟩, hmem⟩
    refine ⟨xs, fun m _ => ?_⟩
    rcases hL m with ⟨t, htL, htm⟩
    exact hxs m (cone_subset_of_closed hcl (hmem t htL) m htm)

private theorem covered_of_option {N : Type u} (d : N)
    (h : Covered (fun _ : Option N => True)) : Covered (fun _ : N => True) := by
  rcases h with ⟨l, hl⟩
  refine ⟨l.map (fun o : Option N => o.getD d), fun m _ => ?_⟩
  exact List.mem_map.mpr ⟨some m, hl (some m) True.intro, rfl⟩

section

variable {S V N : Type u} {P : S → Type u} {U : Diagram P N} {R : Law P V}
  {n p : N} {a : S} {s : P a → N}

/-- Under `FinitePorts P` and `WellFounded U.Earlier`, a one-step opening
`OpensAfter U R n p a s` is empty-cut-reachable if and only if `U` is covered by finitely
many prerequisite cones. -/
theorem reachableOpening_iff_finite_cones (hp : FinitePorts P) (hw : WellFounded U.Earlier)
    (ho : OpensAfter U R n p a s) :
    ReachableOpening U R n p a s ↔ ∃ L : List N, ∀ m, ∃ t, t ∈ L ∧ Cone U t m := by
  constructor
  · intro hreach
    exact (covered_iff_finite_cones U hw hp).mp ((reachableOpening_iff hw).mp hreach).1
  · intro hcones
    exact (reachableOpening_iff hw).mpr ⟨(covered_iff_finite_cones U hw hp).mpr hcones, ho⟩

/-- Under `FinitePorts P` and `¬ FiniteRobustChange R`, no finite list of prerequisite cones
can cover the past diagram `U` of any opening witness whose redirected extension fails. -/
theorem no_finite_cones_of_no_finite_change (hp : FinitePorts P) (hn : ¬ FiniteRobustChange R)
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s)
    (hbad : ¬ (U.extend a (Diagram.redirect s n p)).Feasible R) (l : List N) :
    ∃ m, ∀ t, t ∈ l → ¬ Cone U t m := by
  refine Classical.byContradiction fun hno => ?_
  have hcov : Covered (fun _ : N => True) :=
    (covered_iff_finite_cones U hw hp).mpr ⟨l, fun m =>
      Classical.byContradiction fun hm => hno ⟨m, fun t ht htm => hm ⟨t, ht, htm⟩⟩⟩
  exact hn ⟨N, U, n, p, a, s, hw, hcov, ho, hbad⟩

/-- Under `¬ FiniteRobustChange R` and `WellFounded U.Earlier`, any finitely covered
downward-closed restriction of `U` retaining `n`, `p`, and all `s i` restores feasibility
of the redirected extension (without `FinitePorts P`, `FiniteOutputs R`, or global
infeasibility). This is a necessary condition only. Values may be reselected on each
restriction, and a finite closed restriction containing the indicated nodes need not exist
without further hypotheses. -/
theorem redirected_feasible_on_finite_restriction (hnf : ¬ FiniteRobustChange R)
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s)
    {A : N → Prop} (hA : U.Closed A) (hcov : Covered A)
    (hn : A n) (hp : A p) (hs : ∀ i, A (s i)) :
    ((U.restrict hA ⟨p, hp⟩).extend a
      (Diagram.redirect (fun i => (⟨s i, hs i⟩ : {m // A m})) ⟨n, hn⟩ ⟨p, hp⟩)).Feasible R := by
  refine Classical.byContradiction fun hbad => ?_
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, hpn, hsi, hfeas⟩
  rcases finite_opening_restrict hw hmax hpn hsi hfeas hA hcov hn hp hs with
    ⟨hw', hcov', ho'⟩
  exact hnf ⟨{m // A m}, U.restrict hA ⟨p, hp⟩, ⟨n, hn⟩, ⟨p, hp⟩, a,
    fun i => ⟨s i, hs i⟩, hw', hcov', ho', hbad⟩

/-- Under `FinitePorts P` and `¬ FiniteRobustChange R`, any finite list of `extra` nodes
can be included in a finitely covered downward-closed restriction retaining `n`, `p`, and
all `s i` on which the redirected extension is feasible. -/
theorem exists_finite_restriction_redirected_feasible (hp : FinitePorts P)
    (hnf : ¬ FiniteRobustChange R) (hw : WellFounded U.Earlier)
    (ho : OpensAfter U R n p a s) (extra : List N) :
    ∃ (A : N → Prop) (hA : U.Closed A) (hn : A n) (hpA : A p) (hs : ∀ i, A (s i)),
      Covered A ∧ (∀ m, m ∈ extra → A m) ∧
      ((U.restrict hA ⟨p, hpA⟩).extend a
        (Diagram.redirect (fun i => (⟨s i, hs i⟩ : {m // A m})) ⟨n, hn⟩ ⟨p, hpA⟩)).Feasible R := by
  rcases closed_cover_for_step hp U hw n p a s extra with
    ⟨A, hA, hcov, hn, hpA, hs, hextra⟩
  exact ⟨A, hA, hn, hpA, hs, hcov, hextra,
    redirected_feasible_on_finite_restriction hnf hw ho hA hcov hn hpA hs⟩

/-- Under `FinitePorts P` and `WellFounded U.Earlier`, a rooted extended diagram
`U.extend a s` upgrades `OpensAfter U R n p a s` to an empty-cut-reachable opening. -/
theorem reachableOpening_of_rooted (hp : FinitePorts P) (hw : WellFounded U.Earlier)
    (ho : OpensAfter U R n p a s) (hr : (U.extend a s).Rooted) :
    ReachableOpening U R n p a s :=
  (reachableOpening_iff hw).mpr
    ⟨covered_of_option n ((U.extend a s).covered_of_rooted hp hr (U.extend_wf a s hw)), ho⟩

/-- Under `FinitePorts P` and `¬ FiniteRobustChange R`, any well-founded opening witness
with an infeasible redirected extension must fail `Rooted` on the past diagram `U`, on the
original extended diagram `U.extend a s`, and on the redirected diagram
`U.extend a (Diagram.redirect s n p)`. -/
theorem not_rooted_of_no_finite_change (hp : FinitePorts P) (hn : ¬ FiniteRobustChange R)
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s)
    (hbad : ¬ (U.extend a (Diagram.redirect s n p)).Feasible R) :
    ¬ U.Rooted ∧ ¬ (U.extend a s).Rooted ∧
      ¬ (U.extend a (Diagram.redirect s n p)).Rooted := by
  have hnotcov : ¬ Covered (fun _ : N => True) :=
    fun hcov => hn ⟨N, U, n, p, a, s, hw, hcov, ho, hbad⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    exact hnotcov (U.covered_of_rooted hp hr hw)
  · intro hr
    exact hnotcov ((reachableOpening_iff hw).mp (reachableOpening_of_rooted hp hw ho hr)).1
  · intro hr
    exact hnotcov (covered_of_option n
      ((U.extend a (Diagram.redirect s n p)).covered_of_rooted hp hr
        (U.extend_wf a (Diagram.redirect s n p) hw)))

end

end Intrinsic.Formation
