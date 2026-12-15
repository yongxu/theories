import ServiceWindow

/-!
# ServiceSufficiency: Coverage Implies Robust Reactive Control

Every reading realization `p` sampling `R` is shown to yield a reactive controller for
`aftercare H act repair good fixed` under the rule `Acceptable H act repair good fixed pick R`,
via `reacts_of_valid` with invariant `Prior ∨ Paid` and the two-level well-founded rank
`Unspent H act x ∧ ¬Unspent H act y`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S}

/-- Post-repair terminal region: an `act` and a `repair` have both occurred, and every physical
continuation remains `Settled`. -/
private def Paid (H : Presentation D E) (act repair : E → Prop) (good fixed : S → E → Prop)
    (x : S) : Prop :=
  (∃ c, act c ∧ H.seen x c) ∧ (∃ d, repair d ∧ H.seen x d) ∧
    ∀ z, D.Reach x z → Settled H act good fixed z

variable {H : Presentation D E} {act repair : E → Prop} {good fixed pick : S → E → Prop}
  {R : S → E → O → Prop}

private theorem Paid.no_need {x : S} (hp : Paid H act repair good fixed x)
    (ex : Exclusive H act) (once : Exclusive H repair) :
    ¬(aftercare H act repair good fixed).need x := by
  rintro (⟨d, hd, _⟩ | hns)
  · exact no_more_choices ex once hp.1 hp.2.1 hd.2 (Or.inl hd.1)
  · exact hns (hp.2.2 x (Reach.refl x))

private theorem Paid.step {x y : S} {d : E}
    (hp : Paid H act repair good fixed x) (hadd : AddsOne H d x y) :
    Paid H act repair good fixed y := by
  rcases hp with ⟨⟨c, hc, hxc⟩, ⟨r, hr, hxr⟩, hset⟩
  exact ⟨⟨c, hc, (hadd.seen c).mpr (Or.inl hxc)⟩,
    ⟨r, hr, (hadd.seen r).mpr (Or.inl hxr)⟩,
    fun z hyz => hset z ((Reach.ofStep hadd.1).trans hyz)⟩

private theorem Prior.step {x y : S} {d : E}
    (hpr : Prior H act repair good pick x) (hadd : AddsOne H d x y)
    (hsafe : SafeHere H act repair good fixed pick x d) (hnrep : ¬repair d) :
    Prior H act repair good pick y := by
  refine ⟨?_, ?_⟩
  · intro r hyr hr
    rcases (hadd.seen r).mp hyr with hxr | rfl
    · exact hpr.1 r hxr hr
    · exact hnrep hr
  · intro c hc hyc
    rcases (hadd.seen c).mp hyc with hxc | rfl
    · rcases hpr.2 c hc hxc with ⟨z, t, hzt, hgz, hpz, htx⟩
      exact ⟨z, t, hzt, hgz, hpz, htx.trans (Reach.ofStep hadd.1)⟩
    · rcases hsafe.1 hc with ⟨hgx, hpx⟩
      exact ⟨x, y, hadd, hgx, hpx, Reach.refl y⟩

/-- Sufficient condition for robust reactive control of `aftercare`: any valid reading rule for
`assignments` induces a reactive controller under every pointwise realization of `R`. -/
theorem assignments_robust {rule : O → Prop}
    (hvalid : (assignments H act repair good fixed pick R).valid rule)
    (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d) :
    Robust H (aftercare H act repair good fixed) R rule := by
  intro p hp
  let K := aftercare H act repair good fixed
  let Z : S → Prop := fun x => Prior H act repair good pick x ∨ Paid H act repair good fixed x
  let lt : S → S → Prop := fun y x => Unspent H act x ∧ ¬Unspent H act y
  refine reacts_of_valid (Z := Z) (lt := lt) ?_ ?_ ?_ ?_
  · exact Or.inl (prior_of_empty (fun d hd _ => H.empty d hd) (fun d hd _ => H.empty d hd))
  · exact WellFounded.intro fun x =>
      Acc.intro x fun y h => Acc.intro y fun _ g => False.elim (h.2 g.1)
  · intro x hx d y hadd hb
    rcases hx with hpr | hpaid
    · have hsafe : SafeHere H act repair good fixed pick x d := by
        by_cases hd : act d ∨ repair d
        · rcases hb with hfree | hacc
          · exact False.elim (hfree hd)
          · exact (hvalid.1 _ hacc) x d hpr hd ⟨y, hadd⟩ (hp x d)
        · exact ⟨fun ha => False.elim (hd (Or.inl ha)), fun hr => False.elim (hd (Or.inr hr))⟩
      have hallow : K.allow x d y :=
        ⟨fun ha => (hsafe.1 ha).1, fun hr => (hsafe.2 hr).1⟩
      by_cases hact : act d
      · exact ⟨hallow, Or.inl (hpr.step hadd hsafe (sep d hact)),
          fun _ _ _ => ⟨Offer.empty ex ⟨hact, y, hadd⟩, fun hun => hun d hadd.2.2 hact⟩⟩
      · by_cases hrep : repair d
        · rcases hsafe.2 hrep with ⟨hns, hfut⟩
          rcases has_commitment hns with ⟨c, hc, hxc⟩
          have hpaid : Paid H act repair good fixed y :=
            ⟨⟨c, hc, (hadd.seen c).mpr (Or.inl hxc)⟩, ⟨d, hrep, hadd.2.2⟩, hfut y hadd⟩
          exact ⟨hallow, Or.inr hpaid, fun _ _ hny => False.elim (hpaid.no_need ex once hny)⟩
        · exact ⟨hallow, Or.inl (hpr.step hadd hsafe hrep),
            fun _ hno _ => False.elim (hno fun hor => hor.elim hact hrep)⟩
    · have hno : ¬(act d ∨ repair d) := no_more_choices ex once hpaid.1 hpaid.2.1 ⟨y, hadd⟩
      exact ⟨⟨fun ha => False.elim (hno (Or.inl ha)), fun hr => False.elim (hno (Or.inr hr))⟩,
        Or.inr (hpaid.step hadd),
        fun hnx _ _ => False.elim (hpaid.no_need ex once hnx)⟩
  · intro x hx hnx
    rcases hx with hpr | hpaid
    · rcases hvalid.2 x ⟨hpr, hnx⟩ with ⟨d, ⟨_, hd, ⟨y, hadd⟩⟩, hacc⟩
      exact ⟨d, y, hadd, fun hno => hno hd, Or.inr (hacc (p x d) (hp x d))⟩
    · exact False.elim (hpaid.no_need ex once hnx)

/-- Sufficient condition for robust reactive control of `aftercare`: `Coverage` guarantees that
`Acceptable` induces a reactive controller under every pointwise realization of `R`. -/
theorem Coverage.robust (service : Coverage H act repair good fixed pick R)
    (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d) :
    Robust H (aftercare H act repair good fixed) R (Acceptable H act repair good fixed pick R) :=
  assignments_robust (rule := Acceptable H act repair good fixed pick R)
    ⟨fun _ h => h, coverage_iff_serves.mp service⟩ ex once sep

end Intrinsic.Repair
