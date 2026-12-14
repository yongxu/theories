import HistoryTree
import Detour
import Matching

set_option autoImplicit false

namespace Intrinsic.System

universe u

variable {S : Type u}

/-!
## Boundary of equivalence relations on the full-past history tree

While a transition system `D : System S` may merge distinct execution paths at the same state,
its full-past history tree `D.history : System D.History` splits every reachable state by its
complete reversed past (`h.val.2`) so that each non-root history has a unique predecessor.
This file characterizes how equivalence relations on `D.History` interact with that split under
endpoint observation, square restoration, detour avoidance, and step matching.
-/

/-- The reversed past of a history `h : D.History` with its immediate predecessor removed
(`[]` when `h` has length `0` or `1`). -/
def Stem {D : System S} (h : D.History) : List S :=
  h.val.2.tail

/-- Two histories `h, k : D.History` are compatible when they have the same endpoint and,
whenever they are distinct, do not share the same `Stem`. -/
def Compatible (D : System S) (h k : D.History) : Prop :=
  endpoint h = endpoint k ∧ (h = k ∨ Stem h ≠ Stem k)

/-- Existential one-step inquiry on `D.History` observing only `endpoint` atomically and
stepping along `D.history.step`. -/
def EndQuery (D : System S) : Inquiry D.History S Unit :=
  Inquiry.may (fun s h => endpoint h = s) (fun _ => D.history.step)

/-- For any transition system `D : System S` and histories `h, k : D.History`, equal endpoints
and equal reversed past lists imply `h = k`. -/
theorem history_eq_of_past_eq {D : System S} {h k : D.History}
    (he : endpoint h = endpoint k) (hp : h.val.2 = k.val.2) : h = k :=
  Subtype.ext (Prod.ext he hp)

/-- For any transition system `D : System S`, every reachable history `h : D.History` is either
`D.history.root` or reached by a single `D.history.step` from some predecessor `a`. -/
theorem history_root_or_step {D : System S} (h : D.History) :
    h = D.history.root ∨ ∃ a : D.History, D.history.step a h := by
  cases D.history_laws.rooted h with
  | refl => exact Or.inl rfl
  | tail _ hstep => exact Or.inr ⟨_, hstep⟩

private theorem exists_path_length_eq {D : System S} (h : D.History) :
    ∃ p : D.Path D.root (endpoint h), p.length = h.val.2.length := by
  induction D.history_laws.rooted h with
  | refl => exact ⟨Path.nil D.root, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨p, hp⟩
    refine ⟨p.append (.cons hstep.1 (.nil _)), ?_⟩
    rw [Path.length_append, hp]
    exact (congrArg List.length hstep.2).symm

private theorem paths_length_eq_of_end_eq {D : System S} (law : D.Laws)
    {x t₁ t₂ : S} (p : D.Path x t₁) (q : D.Path x t₂) (e : t₁ = t₂) :
    p.length = q.length := by
  cases e
  exact law.paths_length_eq p q

/-- Under `law : D.Laws`, for any reachable histories `h, k : D.History` with equal endpoints
`endpoint h = endpoint k`, their recorded past lists have equal length. -/
theorem past_length_eq {D : System S} (law : D.Laws) {h k : D.History}
    (e : endpoint h = endpoint k) : h.val.2.length = k.val.2.length := by
  rcases exists_path_length_eq h with ⟨p, hp⟩
  rcases exists_path_length_eq k with ⟨q, hq⟩
  exact hp.symm.trans ((paths_length_eq_of_end_eq law p q e).trans hq)

/-- Under `law : D.Laws`, for any equivalence relation `R` on `D.History` that preserves
`endpoint` (`∀ ⦃h k⦄, R h k → endpoint h = endpoint k`), `D.history.Restores R` holds if and
only if every `R`-related pair `h, k` satisfies `D.Compatible h k`. -/
theorem history_restores_iff (D : System S) (law : D.Laws)
    {R : D.History → D.History → Prop} (he : Equivalence R)
    (hend : ∀ ⦃h k⦄, R h k → endpoint h = endpoint k) :
    D.history.Restores R ↔ ∀ ⦃h k⦄, R h k → D.Compatible h k := by
  constructor
  · intro hrest h k hr
    have heEnd : endpoint h = endpoint k := hend hr
    refine ⟨heEnd, ?_⟩
    by_cases hEq : h = k
    · exact Or.inl hEq
    · refine Or.inr fun hstem => ?_
      have hlen : h.val.2.length = k.val.2.length := past_length_eq law heEnd
      rcases history_root_or_step h with rfl | ⟨a, hah⟩
      · rcases history_root_or_step k with rfl | ⟨b, hbk⟩
        · exact hEq rfl
        · exact Nat.noConfusion (hlen.trans (congrArg List.length hbk.2))
      · rcases history_root_or_step k with rfl | ⟨b, hbk⟩
        · exact Nat.noConfusion ((congrArg List.length hah.2).symm.trans hlen)
        · have habPast : a.val.2 = b.val.2 :=
            (congrArg List.tail hah.2).symm.trans (hstem.trans (congrArg List.tail hbk.2))
          have hnabEq : a ≠ b := fun hab => by
            subst hab
            exact hEq (history_eq_of_past_eq heEnd (hah.2.trans hbk.2.symm))
          rcases history_root_or_step a with rfl | ⟨x, hxa⟩
          · rcases history_root_or_step b with rfl | ⟨y, hyb⟩
            · exact hnabEq rfl
            · have hnil : ([] : List S) = _ := habPast.trans hyb.2
              cases hnil
          · rcases history_root_or_step b with rfl | ⟨y, hyb⟩
            · have hnil : _ = ([] : List S) := hxa.2.symm.trans habPast
              cases hnil
            · have ⟨hxyEnd, hxyPast⟩ :=
                List.cons.inj (hxa.2.symm.trans (habPast.trans hyb.2))
              have hxy : x = y := history_eq_of_past_eq hxyEnd hxyPast
              subst hxy
              have hnab : ¬ R a b := fun hrab =>
                hnabEq (history_eq_of_past_eq (hend hrab) habPast)
              rcases hrest hxa hah hyb hbk hr hnab with ⟨c, _, hch, hrcb⟩
              have hca : c = a := history_step_pred_unique hch hah
              exact hnab (hca ▸ hrcb)
  · intro hcomp x a b z w hxa haz hxb hbw hzw _
    have hstem : Stem z = Stem w := by
      change z.val.2.tail = w.val.2.tail
      rw [haz.2, hbw.2]
      exact hxa.2.trans hxb.2.symm
    rcases (hcomp hzw).2 with rfl | hne
    · exact ⟨b, hxb, hbw, he.refl b⟩
    · exact False.elim (hne hstem)

/-- Under `law : D.Laws`, any relation `R` on `D.History` that preserves `endpoint`
(`∀ ⦃h k⦄, R h k → endpoint h = endpoint k`) never relates the endpoints of a detour in
`D.history`: `∀ ⦃h k⦄, D.history.Detour h k → ¬ R h k`. -/
theorem history_avoids_detour (D : System S) (law : D.Laws)
    {R : D.History → D.History → Prop}
    (hend : ∀ ⦃h k⦄, R h k → endpoint h = endpoint k) :
    ∀ ⦃h k⦄, D.history.Detour h k → ¬ R h k := by
  have hred : D.Reduced :=
    ⟨fun {_ _} hxy hyx => law.antisymm hxy hyx, fun {_ _} hxy => law.atomic hxy⟩
  have hsend : D.history.Sends D endpoint := fun {_ _} hs => history_step_proj hs
  intro h k hdet hr
  have hdetD : D.Detour (endpoint h) (endpoint k) := hsend.detour hdet
  rw [hend hr] at hdetD
  exact (D.reduced_iff_no_self_detour).mp hred hdetD

/-- For an arbitrary transition system `D : System S` (without assuming `D.Laws`) and any
equivalence relation `R` on `D.History`, `D.EndQuery.Stable R` holds if and only if `R`
preserves `endpoint` and `D.history.step` matches `R`. -/
theorem endQuery_stable_iff (D : System S)
    {R : D.History → D.History → Prop} (he : Equivalence R) :
    D.EndQuery.Stable R ↔
      (∀ ⦃h k⦄, R h k → endpoint h = endpoint k) ∧ Matches D.history.step R := by
  rw [EndQuery, Inquiry.stable_may_iff he]
  constructor
  · rintro ⟨hinv, hm⟩
    exact ⟨fun {_ _} hr => (hinv _ hr).mpr rfl, hm ()⟩
  · rintro ⟨hend, hm⟩
    refine ⟨fun s {_ _} hr => ?_, fun _ => hm⟩
    dsimp only
    rw [hend hr]

end Intrinsic.System
