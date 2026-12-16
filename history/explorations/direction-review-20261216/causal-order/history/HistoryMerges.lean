import HistoryBoundary
import Splice
import ExactQuotient

set_option autoImplicit false

namespace Intrinsic.System

universe u

variable {S : Type u}

/-!
## Valid merges and coarsest quotients on the full-past history tree

For an arbitrary transition system `D : System S`, `D.history : System D.History` is the
reachable full-past history tree (each history has at most one direct predecessor). Working on
`D.history` with `D.EndQuery` and `D.history.observe D.EndQuery` constrains quotients of the
tree `D.history` itself (without claiming that such quotients preserve commuting squares of `D`).
-/

/-- Without assuming `D.Laws`, for any transition system `D : System S` and any reachable
histories `h, k : D.History`, `D.EndQuery.Same h k` holds iff `h` and `k` share the same
endpoint in `D`. -/
theorem endQuery_same_iff (D : System S) (h k : D.History) :
    D.EndQuery.Same h k ↔ endpoint h = endpoint k := by
  constructor
  · intro hsame
    exact ((D.endQuery_stable_iff D.EndQuery.same_equiv).mp D.EndQuery.stable_same).1 hsame
  · intro hend
    let E : D.History → D.History → Prop := fun p q => endpoint p = endpoint q
    have he : Equivalence E := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    have hmatch : Matches D.history.step E := by
      intro p q hpq z hpz
      rcases history_step_lift_unique q (hpq ▸ history_step_proj hpz) with ⟨w, hqw, hendw, _⟩
      exact ⟨w, hqw, hendw.symm⟩
    exact D.EndQuery.coarsest ((D.endQuery_stable_iff he).mpr ⟨fun {_ _} hEq => hEq, hmatch⟩) hend

/-- Under `law : D.Laws`, for any relation `R` on `D.History`, `R` is valid on `D.history` for
`(D.history.observe D.EndQuery, D.history.Detour)` iff `R` is an equivalence relation,
`D.history.step` matches `R`, and every `R`-related pair satisfies `D.Compatible`.
On `D.history`, `Protects R` holds automatically because direct predecessors are unique. -/
theorem history_valid_iff (D : System S) (law : D.Laws)
    {R : D.History → D.History → Prop} :
    D.history.Valid (D.history.observe D.EndQuery) D.history.Detour R ↔
      Equivalence R ∧ Matches D.history.step R ∧ (∀ ⦃h k⦄, R h k → D.Compatible h k) := by
  constructor
  · intro hv
    have ⟨hstab, hmatch⟩ := (D.history.stable_observe_iff D.EndQuery hv.equiv).mp hv.stable
    have ⟨hend, _⟩ := (D.endQuery_stable_iff hv.equiv).mp hstab
    exact ⟨hv.equiv, hmatch, (D.history_restores_iff law hv.equiv hend).mp hv.restores⟩
  · rintro ⟨he, hmatch, hcomp⟩
    have hend : ∀ ⦃h k⦄, R h k → endpoint h = endpoint k := fun {_ _} hr => (hcomp hr).1
    exact {
      equiv := he
      stable :=
        (D.history.stable_observe_iff D.EndQuery he).mpr
          ⟨(D.endQuery_stable_iff he).mpr ⟨hend, hmatch⟩, hmatch⟩
      avoids := D.history_avoids_detour law hend
      protects := fun {_ _ _ _} _ haz _ hbz hne _ => hne (history_step_pred_unique haz hbz)
      restores := (D.history_restores_iff law he hend).mpr hcomp
    }

/-- Under `law : D.Laws`, for any reachable histories `h, k : D.History`, there exists a relation
`R` valid on `D.history` for `(D.history.observe D.EndQuery, D.history.Detour)` with `R h k`
iff `D.Compatible h k`. -/
theorem history_pair_iff (D : System S) (law : D.Laws) (h k : D.History) :
    (∃ R, D.history.Valid (D.history.observe D.EndQuery) D.history.Detour R ∧ R h k) ↔
      D.Compatible h k := by
  constructor
  · rintro ⟨R, hV, hr⟩
    exact ((D.history_valid_iff law).mp hV).2.2 hr
  · intro hcomp
    rcases hcomp with ⟨hend, hcases⟩
    rcases hcases with rfl | hstem
    · refine ⟨Eq, (D.history_valid_iff law).mpr ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_, ?_⟩, rfl⟩
      · intro p q hpq z hpz
        exact ⟨z, hpq ▸ hpz, rfl⟩
      · intro p q hpq
        exact hpq ▸ ⟨rfl, Or.inl rfl⟩
    · rcases splice_exists h.val.2 k.val.2 (past_length_eq law hend) hstem with
        ⟨ρ, hρeq, hρhk, hρcons, hρtail⟩
      let R : D.History → D.History → Prop := fun p q =>
        endpoint p = endpoint q ∧ ρ p.val.2 q.val.2
      refine ⟨R, (D.history_valid_iff law).mpr ⟨?_, ?_, ?_⟩, hend, hρhk⟩
      · exact ⟨fun p => ⟨rfl, hρeq.refl p.val.2⟩,
          fun hpq => ⟨hpq.1.symm, hρeq.symm hpq.2⟩,
          fun hpq hqr => ⟨hpq.1.trans hqr.1, hρeq.trans hpq.2 hqr.2⟩⟩
      · intro p q hpq z hpz
        rcases history_step_lift_unique q (hpq.1 ▸ history_step_proj hpz) with ⟨w, hqw, hendw, _⟩
        refine ⟨w, hqw, hendw.symm, ?_⟩
        have hpqEnd : p.val.1 = q.val.1 := hpq.1
        rw [hpz.2, hqw.2, hpqEnd]
        exact hρcons hpq.2 q.val.1
      · intro p q hpq
        refine ⟨hpq.1, ?_⟩
        by_cases hst : Stem p = Stem q
        · exact Or.inl (Subtype.ext (Prod.ext hpq.1 (hρtail hpq.2 hst)))
        · exact Or.inr hst

/-- Under `law : D.Laws`, a coarsest valid relation on `D.history` for
`(D.history.observe D.EndQuery, D.history.Detour)` exists iff `D.Compatible` is transitive on
all triples `p, q, r : D.History` (in which case `D.Compatible` itself is coarsest). -/
theorem history_coarsest_iff_transitive (D : System S) (law : D.Laws) :
    (∃ R, D.history.Coarsest (D.history.observe D.EndQuery) D.history.Detour R) ↔
      (∀ ⦃p q r : D.History⦄, D.Compatible p q → D.Compatible q r → D.Compatible p r) := by
  constructor
  · rintro ⟨R, hV, hmax⟩ p q r hpq hqr
    rcases (D.history_pair_iff law p q).mpr hpq with ⟨R₁, hV₁, hR₁⟩
    rcases (D.history_pair_iff law q r).mpr hqr with ⟨R₂, hV₂, hR₂⟩
    exact ((D.history_valid_iff law).mp hV).2.2
      (hV.equiv.trans (hmax R₁ hV₁ hR₁) (hmax R₂ hV₂ hR₂))
  · intro htrans
    have he : Equivalence D.Compatible :=
      ⟨fun _ => ⟨rfl, Or.inl rfl⟩,
       fun h => ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun ne => Or.inr ne.symm)⟩,
       fun h₁ h₂ => htrans h₁ h₂⟩
    have hmatch : Matches D.history.step D.Compatible := by
      intro p q hpq z hpz
      rcases (D.history_pair_iff law p q).mpr hpq with ⟨R, hV, hRpq⟩
      have ⟨_, hRm, hRcomp⟩ := (D.history_valid_iff law).mp hV
      rcases hRm hRpq hpz with ⟨w, hqw, hRzw⟩
      exact ⟨w, hqw, hRcomp hRzw⟩
    have hV : D.history.Valid (D.history.observe D.EndQuery) D.history.Detour D.Compatible :=
      (D.history_valid_iff law).mpr ⟨he, hmatch, fun {_ _} h => h⟩
    exact ⟨D.Compatible, hV, fun _ hS => ((D.history_valid_iff law).mp hS).2.2⟩

/-- Under `law : D.Laws`, for any reachable histories `h, k : D.History`, there exists an exact
quotient readout `q : D.History → X` (`X : Type u`) for `(D.history, D.EndQuery)` identifying
`h` and `k` (`q h = q k`) iff `D.Compatible h k`. -/
theorem history_exact_pair_iff (D : System S) (law : D.Laws) (h k : D.History) :
    (∃ (X : Type u) (q : D.History → X), D.history.Exact D.EndQuery q ∧ q h = q k) ↔
      D.Compatible h k := by
  rw [← D.history_pair_iff law h k]
  constructor
  · rintro ⟨_, q, hq, hqk⟩
    exact ⟨fun a b => q a = q b,
      (D.history.exact_iff_valid D.EndQuery q hq.onto).mp hq, hqk⟩
  · rintro ⟨_, hV, hr⟩
    rcases D.history.exists_exact_of_valid D.EndQuery hV with ⟨X, q, hq, hker⟩
    exact ⟨X, q, hq, (hker h k).mpr hr⟩

end Intrinsic.System
