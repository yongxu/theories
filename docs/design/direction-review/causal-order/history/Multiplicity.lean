import HistoryBoundary
import BackwardSquare

set_option autoImplicit false

namespace Intrinsic.System

universe u

variable {S : Type u}

/-!
## Multiplicity boundaries for compatibility on the full-past history tree

Under `law : D.Laws`, this file characterizes when `D.Compatible` on `D.History` is transitive
and when every equal-endpoint pair in `D.History` is compatible.
-/

/-- Every reachable state of `D` has at most two histories in `D.History` sharing it as
`endpoint`. -/
def AtMostTwo (D : System S) : Prop :=
  ∀ p q r : D.History, endpoint p = endpoint q → endpoint p = endpoint r → p = q ∨ p = r ∨ q = r

private theorem eq_root_of_endpoint_eq_root {D : System S} (law : D.Laws) {x : D.History}
    (hx : endpoint D.history.root = endpoint x) : x = D.history.root := by
  rcases history_root_or_step x with rfl | ⟨u, hux⟩
  · rfl
  · exact Nat.noConfusion ((past_length_eq law hx).trans (congrArg List.length hux.2))

private theorem exists_pred_of_step_endpoint_eq {D : System S} (law : D.Laws)
    {a p q : D.History} (hap : D.history.step a p) (hpq : endpoint p = endpoint q) :
    ∃ b : D.History, D.history.step b q := by
  rcases history_root_or_step q with rfl | ⟨b, hbq⟩
  · exact Nat.noConfusion ((congrArg List.length hap.2).symm.trans (past_length_eq law hpq))
  · exact ⟨b, hbq⟩

private theorem history_eq_of_step_endpoint_eq {D : System S} {u x y : D.History}
    (hx : D.history.step u x) (hy : D.history.step u y) (he : endpoint x = endpoint y) :
    x = y :=
  history_eq_of_past_eq he (hx.2.trans hy.2.symm)

private theorem fiber_pred_unique_or_two_preds {D : System S} (law : D.Laws)
    {a p : D.History} (hap : D.history.step a p) :
    (∃ b c : S, D.step b (endpoint p) ∧ D.step c (endpoint p) ∧ b ≠ c) ∨
      (∀ z : D.History, endpoint z = endpoint p →
        ∃ z' : D.History, D.history.step z' z ∧ endpoint z' = endpoint a) := by
  by_cases h : ∃ b : S, D.step b (endpoint p) ∧ b ≠ endpoint a
  · rcases h with ⟨b, hbp, hne⟩
    exact Or.inl ⟨endpoint a, b, history_step_proj hap, hbp, hne.symm⟩
  · refine Or.inr fun z hz => ?_
    rcases exists_pred_of_step_endpoint_eq law hap hz.symm with ⟨z', hzz⟩
    refine ⟨z', hzz, Classical.byContradiction fun hne => ?_⟩
    exact h ⟨endpoint z', hz ▸ history_step_proj hzz, hne⟩

private theorem history_fiber_ind {D : System S} (law : D.Laws)
    (P : D.History → Prop)
    (hroot : P D.history.root)
    (hsingle : ∀ {a p : D.History}, D.history.step a p → P a →
      (∀ z : D.History, endpoint z = endpoint p →
        ∃ z' : D.History, D.history.step z' z ∧ endpoint z' = endpoint a) → P p)
    (hbranch : ∀ {p : D.History} {b c : S},
      D.step b (endpoint p) → D.step c (endpoint p) → b ≠ c → P p) :
    ∀ p : D.History, P p := by
  intro p
  induction D.history_laws.rooted p with
  | refl => exact hroot
  | tail _ hap ih =>
    rcases fiber_pred_unique_or_two_preds law hap with ⟨b, c, hb, hc, hne⟩ | hall
    · exact hbranch hb hc hne
    · exact hsingle hap ih hall

private theorem exists_shared_stem_pair {D : System S} (law : D.Laws)
    {b c y : S} (hb : D.step b y) (hc : D.step c y) (hne : b ≠ c) :
    ∃ h k : D.History,
      endpoint h = y ∧ endpoint k = y ∧ h ≠ k ∧ Stem h = Stem k ∧
        ∀ z : D.History, endpoint z = y → Stem z = Stem h → z = h ∨ z = k := by
  rcases law.predecessor_square hb hc hne with ⟨a, hab, hac⟩
  rcases (D.history_reach_iff D.history.root a).mp (law.rooted a) with ⟨A, _, rfl⟩
  rcases history_step_lift_unique A hab with ⟨B, hAB, hB, _⟩
  rcases history_step_lift_unique B (hB.symm ▸ hb) with ⟨h, hBh, hh, _⟩
  rcases history_step_lift_unique A hac with ⟨C, hAC, hC, _⟩
  rcases history_step_lift_unique C (hC.symm ▸ hc) with ⟨k, hCk, hk, _⟩
  have hStemH : Stem h = endpoint A :: A.val.2 := by
    change h.val.2.tail = endpoint A :: A.val.2
    rw [hBh.2]
    exact hAB.2
  have hStemK : Stem k = endpoint A :: A.val.2 := by
    change k.val.2.tail = endpoint A :: A.val.2
    rw [hCk.2]
    exact hAC.2
  have hneHK : h ≠ k := by
    rintro rfl
    have hBC : B = C := history_step_pred_unique hBh hCk
    exact hne (hB.symm.trans ((congrArg endpoint hBC).trans hC))
  refine ⟨h, k, hh, hk, hneHK, hStemH.trans hStemK.symm, fun z hzEnd hzStem => ?_⟩
  have hzTail : z.val.2.tail = endpoint A :: A.val.2 := hzStem.trans hStemH
  rcases history_root_or_step z with rfl | ⟨d, hdz⟩
  · have hnil : ([] : List S) = _ := hzTail
    cases hnil
  · have hdPast : d.val.2 = endpoint A :: A.val.2 :=
      (congrArg List.tail hdz.2).symm.trans hzTail
    rcases history_root_or_step d with rfl | ⟨a', ha'd⟩
    · have hnil : ([] : List S) = _ := hdPast
      cases hnil
    · have ha'End : endpoint a' = endpoint A :=
        (List.cons.inj (ha'd.2.symm.trans hdPast)).1
      have had : D.step (endpoint A) (endpoint d) :=
        ha'End ▸ history_step_proj ha'd
      have hdy : D.step (endpoint d) y :=
        hzEnd ▸ history_step_proj hdz
      rcases law.two_middles hab hb hac hc hne had hdy with hdb | hdc
      · refine Or.inl (history_eq_of_past_eq (hzEnd.trans hh.symm) ?_)
        rw [hdz.2, hBh.2]
        exact congr (congrArg List.cons (hdb.trans hB.symm)) (hdPast.trans hAB.2.symm)
      · refine Or.inr (history_eq_of_past_eq (hzEnd.trans hk.symm) ?_)
        rw [hdz.2, hCk.2]
        exact congr (congrArg List.cons (hdc.trans hC.symm)) (hdPast.trans hAC.2.symm)

private theorem all_eq_pair_of_ne_pred {D : System S} (law : D.Laws)
    (htrans : ∀ ⦃p q r : D.History⦄, D.Compatible p q → D.Compatible q r → D.Compatible p r)
    {b c y : S} (hb : D.step b y) (hc : D.step c y) (hne : b ≠ c) :
    ∃ h k : D.History, ∀ z : D.History, endpoint z = y → z = h ∨ z = k := by
  rcases exists_shared_stem_pair law hb hc hne with ⟨h, k, hh, hk, hneHK, hstem, honly⟩
  refine ⟨h, k, fun z hz => ?_⟩
  by_cases hzs : Stem z = Stem h
  · exact honly z hz hzs
  · have hhz : D.Compatible h z := ⟨hh.trans hz.symm, Or.inr (Ne.symm hzs)⟩
    have hzk : D.Compatible z k := ⟨hz.trans hk.symm, Or.inr fun hEq => hzs (hEq.trans hstem.symm)⟩
    exact False.elim ((htrans hhz hzk).2.elim hneHK fun hneS => hneS hstem)

/-- Under `law : D.Laws`, `D.Compatible` is transitive on all histories `p q r : D.History`
if and only if every reachable state has at most two histories (`D.AtMostTwo`). -/
theorem compatible_transitive_iff (D : System S) (law : D.Laws) :
    (∀ ⦃p q r : D.History⦄, D.Compatible p q → D.Compatible q r → D.Compatible p r) ↔ D.AtMostTwo := by
  constructor
  · intro htrans
    refine history_fiber_ind law
      (fun p => ∀ q r : D.History, endpoint p = endpoint q → endpoint p = endpoint r →
        p = q ∨ p = r ∨ q = r)
      (fun q _ hpq _ => Or.inl (eq_root_of_endpoint_eq_root law hpq).symm)
      (fun {_ _} hap ih hall q r hpq hpr => ?_)
      (fun {p _ _} hb hc hne q r hpq hpr => ?_)
    · rcases hall q hpq.symm with ⟨b, hbq, hba⟩
      rcases hall r hpr.symm with ⟨c, hcr, hca⟩
      rcases ih b c hba.symm hca.symm with rfl | rfl | rfl
      · exact Or.inl (history_eq_of_step_endpoint_eq hap hbq hpq)
      · exact Or.inr (Or.inl (history_eq_of_step_endpoint_eq hap hcr hpr))
      · exact Or.inr (Or.inr (history_eq_of_step_endpoint_eq hbq hcr (hpq.symm.trans hpr)))
    · rcases all_eq_pair_of_ne_pred law htrans hb hc hne with ⟨h, k, honly⟩
      rcases honly p rfl with hp | hp
      · rcases honly q hpq.symm with hq | hq
        · exact Or.inl (hp.trans hq.symm)
        · rcases honly r hpr.symm with hr | hr
          · exact Or.inr (Or.inl (hp.trans hr.symm))
          · exact Or.inr (Or.inr (hq.trans hr.symm))
      · rcases honly q hpq.symm with hq | hq
        · rcases honly r hpr.symm with hr | hr
          · exact Or.inr (Or.inr (hq.trans hr.symm))
          · exact Or.inr (Or.inl (hp.trans hr.symm))
        · exact Or.inl (hp.trans hq.symm)
  · intro h2 p q r hpq hqr
    rcases h2 p q r hpq.1 (hpq.1.trans hqr.1) with rfl | rfl | rfl
    · exact hqr
    · exact ⟨rfl, Or.inl rfl⟩
    · exact hpq

/-- Under `law : D.Laws`, all pairs `p q : D.History` with equal `endpoint` satisfy
`D.Compatible p q` if and only if `endpoint` is injective on `D.History`. -/
theorem endpoint_compatible_iff (D : System S) (law : D.Laws) :
  (∀ ⦃p q : D.History⦄, endpoint p = endpoint q → D.Compatible p q) ↔
    (∀ ⦃p q : D.History⦄, endpoint p = endpoint q → p = q) := by
  constructor
  · intro hcomp p q hpq
    exact history_fiber_ind law
      (fun p => ∀ q : D.History, endpoint p = endpoint q → p = q)
      (fun _ h => (eq_root_of_endpoint_eq_root law h).symm)
      (fun {_ _} hap ih hall q h => by
        rcases hall q h.symm with ⟨b, hbq, hba⟩
        rcases ih b hba.symm with rfl
        exact history_eq_of_step_endpoint_eq hap hbq h)
      (fun {_ _ _} hb hc hne _ _ => by
        rcases exists_shared_stem_pair law hb hc hne with ⟨h, k, hh, hk, hneHK, hstem, _⟩
        exact False.elim ((hcomp (hh.trans hk.symm)).2.elim hneHK fun hneS => hneS hstem))
      p q hpq
  · intro huniq _ _ hpq
    exact ⟨hpq, Or.inl (huniq hpq)⟩

end Intrinsic.System
