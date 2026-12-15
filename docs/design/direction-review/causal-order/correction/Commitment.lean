import LossOfRight

/-!
# Commitment: Conflict Between Irreversible Old Commitments and Always-Open Revision

Clarifies why keeping the revision right open everywhere (`Revisable`) conflicts with reaching an
old target `g` that is incompatible with the revised target `r`, and characterizes the weaker
pre-commitment revision criterion `Until`:

- `Until H q b committed`: every pending state that has not yet satisfied `committed` retains
  `CanAsk H q b`.
- `BeforeCompatible H q b committed`: every pending state not yet satisfying `committed` remains
  compatible (`D.Bounded`) with `H.origin q`.
- `Responsive.common` and `Revisable.common`: under a `Responsive` rule, any `b`-supported state
  compatible with `H.origin q` admits a common `b`-supported upper bound with both `H.origin q`
  and `r`; in particular, `Revisable` forces `g`, `H.origin q`, and `r` to be jointly compatible.
- `Responsive.until_iff` and `local_until_iff`: reduce `Until` to `BeforeCompatible` and give
  the exact local realizability criterion via `PairPermit`.
- `switch_before_commit`: when `g` and `r` are incompatible, keeping `q` askable strictly until
  `D.Reach g` forces `g` itself to be the exact target of a closing step `Closes H q b z g e`
  after which `q` is permanently excluded.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E : Type u} {D : System S}

/-- Every pending state not yet satisfying `committed` retains the ability to ask `q`. -/
def Until (H : Presentation D E) (q : E) (b : E → Prop) (committed : S → Prop) : Prop :=
  ∀ x, Pending H q b x → ¬committed x → CanAsk H q b x

/-- Every pending state not yet satisfying `committed` remains compatible with `H.origin q`. -/
def BeforeCompatible (H : Presentation D E) (q : E) (b : E → Prop) (committed : S → Prop) : Prop :=
  ∀ x, Pending H q b x → ¬committed x → D.Bounded x (H.origin q)

section

variable {H : Presentation D E} {q : E} {b : E → Prop} {g r x : S} {before after committed : S → Prop}

private theorem supported_join {a c w : S}
    (ha : Supported H D.root b a) (hc : Supported H D.root b c) (hj : D.Join a c w) :
    Supported H D.root b w := by
  refine ⟨H.laws.rooted w, fun e hwe hne => ?_⟩
  rcases ((H.join_iff a c w).mp hj e).mp hwe with hae | hce
  · exact ha.2 e hae hne
  · exact hc.2 e hce hne

private theorem BeforeCompatible.shrink {c : E → Prop}
    (hbc : BeforeCompatible H q b committed) (hle : ∀ e, c e → b e) :
    BeforeCompatible H q c committed :=
  fun y hy hnc => hbc y (Supported.mono (fun e h => ⟨hle e h.1, h.2⟩) hy) hnc

/-- Under a `Responsive` rule, any `b`-supported state `x` compatible with `H.origin q` shares a
`b`-supported common upper bound with `H.origin q` and `r`. -/
theorem Responsive.common (h : Responsive H q g r before after b)
    (hx : Supported H D.root b x) (comp : D.Bounded x (H.origin q)) :
    ∃ u, D.Reach x u ∧ D.Reach (H.origin q) u ∧ D.Reach r u ∧ Supported H D.root b u := by
  rcases (responsive_iff H q g r before after b).mp h with ⟨hsup, _, _, hclearR⟩
  have hsupQ : Supported H D.root b (H.origin q) := hsup (H.origin q) (Or.inr (Or.inl rfl))
  have hsupR : Supported H D.root b r := hsup r (Or.inr (Or.inr rfl))
  rcases H.laws.joins comp with ⟨v, hv⟩
  have hsupV : Supported H D.root b v := supported_join hx hsupQ hv
  have hqv : Supported H (H.origin q) b v :=
    ⟨hv.2.1, fun e hve _ => hsupV.2 e hve (H.empty e)⟩
  rcases H.laws.joins (hclearR.1 v hqv).2 with ⟨u, hu⟩
  exact ⟨u, hv.1.trans hu.1, hv.2.1.trans hu.1, hu.2.1, supported_join hsupV hsupR hu⟩

/-- Under a `Revisable` rule, the default target `g`, `H.origin q`, and the revised target `r`
must admit a common `b`-supported upper bound. -/
theorem Revisable.common (h : Revisable H q g r before after b) :
    ∃ u, D.Reach g u ∧ D.Reach (H.origin q) u ∧ D.Reach r u ∧ Supported H D.root b u := by
  rcases (revisable_iff H q g r before after b).mp h with ⟨hresp, hret⟩
  have hsupG : Supported H D.root b g :=
    ((responsive_iff H q g r before after b).mp hresp).1 g (Or.inl rfl)
  exact hresp.common hsupG (supported_compatible hret hsupG)

/-- Under a `Responsive` rule, keeping `q` askable until `committed` is equivalent to keeping
all uncommitted pending states compatible with `H.origin q`. -/
theorem Responsive.until_iff (h : Responsive H q g r before after b) :
    Until H q b committed ↔ BeforeCompatible H q b committed := by
  have hp : ∀ e, H.net.prec e q → b e :=
    ((canAsk_iff (pending_root H q b)).mp h.possible).1
  constructor
  · intro hu y hy hnc
    exact ((canAsk_iff hy).mp (hu y hy hnc)).2
  · intro hbc y hy hnc
    exact (canAsk_iff hy).mpr ⟨hp, hbc y hy hnc⟩

/-- Exact local realizability of a `Responsive` rule that keeps `q` askable until `committed`. -/
theorem local_until_iff (L : Channel H) (free : E → Prop) (q : E) (g r : S)
    (before after committed : S → Prop) :
    (∃ b, L.can free b ∧ Responsive H q g r before after b ∧ Until H q b committed) ↔
      Checks H q g r before after (PairPermit L free q g r) ∧
      BeforeCompatible H q (PairPermit L free q g r) committed := by
  constructor
  · rintro ⟨b, hloc, hresp, hu⟩
    have hle : ∀ e, PairPermit L free q g r e → b e := pair_le hloc hresp
    exact ⟨((responsive_iff H q g r before after b).mp hresp).2.shrink hle,
      BeforeCompatible.shrink (hresp.until_iff.mp hu) hle⟩
  · rintro ⟨hchk, hbc⟩
    have hresp : Responsive H q g r before after (PairPermit L free q g r) := pair_responsive hchk
    exact ⟨PairPermit L free q g r, pair_local L free q g r, hresp, hresp.until_iff.mpr hbc⟩

/-- If `g` and `r` are incompatible, a `Responsive` rule that keeps `q` askable until `D.Reach g`
must close `q` by a step landing exactly at `g`, after which `q` never appears. -/
theorem switch_before_commit (h : Responsive H q g r before after b)
    (hwin : Until H q b (D.Reach g)) (inc : ¬ D.Bounded g r) :
    ∃ z e, Closes H q b z g e ∧ ∀ y, D.Reach g y → ¬H.seen y q := by
  rcases (responsive_iff H q g r before after b).mp h with ⟨hsup, hngq, _, _⟩
  have hsupG : Supported H D.root b g := hsup g (Or.inl rfl)
  have hpg : Pending H q b g :=
    ⟨hsupG.1, fun e hge hne => ⟨hsupG.2 e hge hne, fun hEq => hngq (hEq ▸ hge)⟩⟩
  have hnbdd : ¬ D.Bounded g (H.origin q) := by
    intro hbdd
    rcases h.common hsupG hbdd with ⟨u, hgu, _, hru, _⟩
    exact inc ⟨u, hgu, hru⟩
  have hgone : ∀ y, D.Reach g y → ¬ H.seen y q := fun y hgy hyq =>
    hnbdd ⟨y, hgy, (H.seen_iff_reach_origin y q).mp hyq⟩
  have hlost : ¬ CanAsk H q b g := fun hcan =>
    hnbdd ((canAsk_iff hpg).mp hcan).2
  rcases first_loss (pending_root H q b) h.possible
      ((reach_iff H D.root (Mute b q) g).mpr hpg) hlost with ⟨z, w, e, _, hc, hwg⟩
  have hDwg : D.Reach w g := ((reach_iff H w (Mute b q) g).mp hwg).1
  have hpw : Pending H q b w :=
    ⟨H.laws.rooted w, fun d hwd hnd => hpg.2 d ((H.reach_iff w g).mp hDwg d hwd) hnd⟩
  have hDgw : D.Reach g w := Classical.byContradiction fun hngw => hc.no (hwin w hpw hngw)
  have hEq : w = g := H.laws.antisymm hDwg hDgw
  subst hEq
  exact ⟨z, e, hc, hgone⟩

end

end

end Intrinsic.Repair
