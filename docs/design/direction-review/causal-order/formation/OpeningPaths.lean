import Openings
import FiniteRange

/-!
# OpeningPaths: Recovering Strict Diagram Order from One-Step Opening Edges

This module characterizes when finite paths along the one-step opening relation
`Opens D R` ("occurring `n` makes `k` newly startable for the first time") recover the
entire strict prerequisite order `Relation.TransGen D.Earlier` among occurring nodes of a
well-founded diagram `D` under a fixed formation law `R`:

- `opening_path_earlier`: every finite `Opens D R`-path implies `Relation.TransGen D.Earlier`
  under `WellFounded D.Earlier`.
- `recovers_iff`: for fixed `(D, R)` with `WellFounded D.Earlier`, `Recovers D R` holds
  if and only if `LastPredecessors D R` holds — every strict predecessor `n` of an
  occurring node `k` lies in the cone of some immediate predecessor `m` of `k`.
- `recovers_of_finitePorts`: `FinitePorts P` is a sufficient condition for `Recovers D R`
  on any well-founded diagram `D` (without claiming that infinite-port diagrams cannot
  satisfy `LastPredecessors D R` and recover).
- `required_iff_eq_or_opening_path`: whenever `Recovers D R` holds and `k` occurs
  (`Occurs D R k`), necessity across all `LiveCut D R` containing `k` coincides with
  `n = k ∨ Relation.TransGen (Opens D R) n k`.

No claims are made for non-occurring nodes, ontology, or causal relations outside `D`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u} {D : Diagram P N} {R : Law P V}

/-- Finite paths of one-step opening edges recover the strict diagram order into every
occurring node of `(D, R)`. -/
def Recovers (D : Diagram P N) (R : Law P V) : Prop :=
  ∀ n k, Occurs D R k → (Relation.TransGen (Opens D R) n k ↔ Relation.TransGen D.Earlier n k)

/-- Every strict predecessor of an occurring node `k` lies in the prerequisite cone of
some immediate predecessor of `k`. -/
def LastPredecessors (D : Diagram P N) (R : Law P V) : Prop :=
  ∀ n k, Occurs D R k → Relation.TransGen D.Earlier n k →
    ∃ m, Cone D m n ∧ Immediate D m k

/-- Every finite path of one-step opening edges witnesses strict diagram precedence. -/
theorem opening_path_earlier (hw : WellFounded D.Earlier) {n k : N}
    (h : Relation.TransGen (Opens D R) n k) : Relation.TransGen D.Earlier n k := by
  induction h with
  | single hstep =>
    exact ((opens_iff hw _ _).mp hstep).2.1
  | tail _ hstep ih =>
    exact Relation.TransGen.trans ih ((opens_iff hw _ _).mp hstep).2.1

/-- Exact boundary for recovering strict diagram order among occurring nodes from
finite paths of `Opens D R` edges. -/
theorem recovers_iff (D : Diagram P N) (R : Law P V) (hw : WellFounded D.Earlier) :
    Recovers D R ↔ LastPredecessors D R := by
  constructor
  · intro hrec n k hk hnk
    have hpath : Relation.TransGen (Opens D R) n k := (hrec n k hk).mpr hnk
    cases hpath with
    | single hstep =>
      exact ⟨n, mem_cone_self D n, ((opens_iff hw n k).mp hstep).2⟩
    | tail hnm hmk =>
      exact ⟨_, Or.inr (opening_path_earlier hw hnm), ((opens_iff hw _ k).mp hmk).2⟩
  · intro hlast n k
    refine hw.transGen.induction
      (C := fun k => Occurs D R k →
        (Relation.TransGen (Opens D R) n k ↔ Relation.TransGen D.Earlier n k))
      k ?_
    intro k ih hk
    refine ⟨opening_path_earlier hw, fun hnk => ?_⟩
    rcases hlast n k hk hnk with ⟨m, hmn, hmk⟩
    have hopen : Opens D R m k := (opens_iff hw m k).mpr ⟨hk, hmk⟩
    cases hmn with
    | inl hnm =>
      rw [hnm]
      exact Relation.TransGen.single hopen
    | inr hnm =>
      have hm : Occurs D R m := hk.of_cone (Or.inr hmk.1)
      exact Relation.TransGen.tail ((ih m hmk.1 hm).mpr hnm) hopen

/-- Finite input arity at every constructor (`FinitePorts P`) suffices for `Opens D R`
paths to recover the strict prerequisite order into every occurring node of a well-founded
diagram. -/
theorem recovers_of_finitePorts (D : Diagram P N) (R : Law P V)
    (hw : WellFounded D.Earlier) (hp : FinitePorts P) : Recovers D R := by
  refine (recovers_iff D R hw).mpr ?_
  intro n k _hk hnk
  rcases finite_closed_cover_gen hp D hw [k] with ⟨A, hcl, hcov, hmem⟩
  have hAk : A k := hmem k (List.Mem.head [])
  rcases hcov with ⟨xs, hxs⟩
  let Cand : N → Prop := fun m => Cone D m n ∧ Relation.TransGen D.Earlier m k
  have hfin : Intrinsic.FinitePred Cand :=
    ⟨xs, fun m hm => hxs m (cone_subset_of_closed hcl hAk m (Or.inr hm.2))⟩
  have hne : ∃ m, Cand m := ⟨n, mem_cone_self D n, hnk⟩
  rcases hfin.exists_maximal (Relation.TransGen D.Earlier) hne
      (earlier_irrefl hw) (fun h1 h2 => Relation.TransGen.trans h1 h2) with
    ⟨m, ⟨hmn, hmk⟩, hmax⟩
  refine ⟨m, hmn, ⟨hmk, ?_⟩⟩
  rintro ⟨y, hmy, hyk⟩
  have hny : Cone D y n := by
    cases hmn with
    | inl hEq =>
      rw [hEq]
      exact Or.inr hmy
    | inr hnm =>
      exact Or.inr (Relation.TransGen.trans hnm hmy)
  exact hmax y ⟨hny, hyk⟩ hmy

/-- When `Recovers D R` holds and `k` occurs (`∃ A : LiveCut D R, A.holds k`), a node `n`
is present in every live cut containing `k` if and only if `n = k` or `n` reaches `k`
along a finite path of `Opens D R` edges. -/
theorem required_iff_eq_or_opening_path (hrec : Recovers D R)
    {k : N} (hk : Occurs D R k) (n : N) :
    (∀ A : LiveCut D R, A.holds k → A.holds n) ↔
      (n = k ∨ Relation.TransGen (Opens D R) n k) := by
  rw [required_iff_cone hk n]
  constructor
  · intro h
    cases h with
    | inl hnk => exact Or.inl hnk
    | inr hnk => exact Or.inr ((hrec n k hk).mpr hnk)
  · intro h
    cases h with
    | inl hnk => exact Or.inl hnk
    | inr hnk => exact Or.inr ((hrec n k hk).mp hnk)

/-- Specialization of `required_iff_eq_or_opening_path` under `FinitePorts P` and
`WellFounded D.Earlier`. -/
theorem required_iff_eq_or_opening_path_of_finitePorts
    (hw : WellFounded D.Earlier) (hp : FinitePorts P)
    {k : N} (hk : Occurs D R k) (n : N) :
    (∀ A : LiveCut D R, A.holds k → A.holds n) ↔
      (n = k ∨ Relation.TransGen (Opens D R) n k) :=
  required_iff_eq_or_opening_path (recovers_of_finitePorts D R hw hp) hk n

end Intrinsic.Formation
