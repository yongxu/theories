import Aftercare
import WithdrawAndRestore

/-!
# ReopenAccess: Post-Hoc Recovery Measured by Reopening Downstream Access

Rather than defining post-hoc recovery as successful merely because a repair event `r` occurred,
external success `access H k` requires a downstream event `k` to be already seen or immediately
available:
- `access H k x _` holds when `H.seen x k ∨ Available H k x`.
- `Reserve H a b q s r k` specifies the causal and availability structure relating the mutually
  exclusive choice pair `{a, b}`, the dispute pair `(q, s)`, the repair event `r`, and the
  downstream event `k` whose causal past consists of `r` together with predecessors shared by `b`
  and `q`.
- `Reserve.requires` shows that `access H k` implies `r` has occurred.
- `Reserve.paid` derives `Settled` from `H.seen x r` via `readyK` without assuming `r` succeeds
  by fiat.
- `Reserve.reacts` proves `Reacts` for `aftercare` from behavioral choice and service conditions
  alone, without prescribing how `gate` is implemented.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- External success criterion for post-hoc recovery: downstream event `k` has already occurred
or is immediately available at state `x`. -/
def access (H : Presentation D E) (k : E) (x : S) (_ : E) : Prop :=
  H.seen x k ∨ Available H k x

/-- Causal and availability structure under which `r` reopens downstream access to `k` after an
unwanted choice from `{a, b}` relative to `disputed H q s`. -/
structure Reserve (H : Presentation D E) (a b q s r k : E) : Prop where
  exclusive : Exclusive H (EitherAct a b)
  distinct : a ≠ b
  outside : ∀ e, EitherAct a b e → e ≠ q ∧ e ≠ s ∧ e ≠ r
  cost : H.net.prec r k
  other : ∀ p, H.net.prec p k → p = r ∨ H.net.prec p b ∧ H.net.prec p q
  readyR : ∀ x, ¬H.seen x r → Available H r x
  readyK : ∀ x, Ready H.net (H.seen x) k → Available H k x

variable {H : Presentation D E} {a b q s r k : E}

/-- Reopened access to `k` requires the repair event `r` to have already occurred. -/
theorem Reserve.requires (h : Reserve H a b q s r k) {x : S} {e : E}
    (ok : access H k x e) : H.seen x r := by
  rcases ok with hxk | ⟨_, hadd⟩
  · exact H.down x h.cost hxk
  · exact (AddsOne.ready (H := H) (e := k) hadd).2 r h.cost

/-- After `b` has occurred at `w`, taking the repair step `r` from `w` to `j` transitions from
`access H k w b` failing to `k` being immediately available at `j`. -/
theorem Reserve.reopens (h : Reserve H a b q s r k) {w j : S}
    (chosen : H.seen w b) (fix : AddsOne H r w j) :
    ¬ access H k w b ∧ Available H k j := by
  have hclosed : ¬ access H k w b := fun hacc => fix.2.1 (h.requires hacc)
  have hjb : H.seen j b := (fix.seen b).mpr (Or.inl chosen)
  have hnj : ¬ H.seen j k := by
    intro hjk
    rcases (fix.seen k).mp hjk with hwk | hEq
    · exact hclosed (Or.inl hwk)
    · exact H.net.precIrrefl r (hEq ▸ h.cost)
  refine ⟨hclosed, h.readyK j ⟨hnj, fun p hp => ?_⟩⟩
  rcases h.other p hp with rfl | ⟨hpb, _⟩
  · exact fix.2.2
  · exact H.down j hpb hjb

/-- Once `r` has occurred, any previously committed action in `{a, b}` is either currently wanted
or has all causal prerequisites of `k` satisfied, making `access H k` hold via `readyK`. -/
theorem Reserve.paid (h : Reserve H a b q s r k) {x : S} (hr : H.seen x r) :
    Settled H (EitherAct a b) (wanted a b (disputed H q s)) (access H k) x := by
  intro d hd hxd
  rcases hd with rfl | rfl
  · by_cases hdisp : disputed H q s x
    · right
      by_cases hxk : H.seen x k
      · exact Or.inl hxk
      · refine Or.inr (h.readyK x ⟨hxk, fun p hpk => ?_⟩)
        rcases h.other p hpk with rfl | ⟨_, hpq⟩
        · exact hr
        · exact H.down x hpq hdisp.1
    · exact Or.inl (Or.inl ⟨rfl, hdisp⟩)
  · right
    by_cases hxk : H.seen x k
    · exact Or.inl hxk
    · refine Or.inr (h.readyK x ⟨hxk, fun p hpk => ?_⟩)
      rcases h.other p hpk with rfl | ⟨hpb, _⟩
      · exact hr
      · exact H.down x hpb hxd

/-- Any gate satisfying the behavioral choice and service equivalences reacts to `aftercare` with
external recovery criterion `access H k`. -/
theorem Reserve.reacts (h : Reserve H a b q s r k) {gate : S → E → Prop}
    (choice : ∀ x e, Offer H (EitherAct a b) x e →
      (gate x e ↔ wanted a b (disputed H q s) x e))
    (service : ∀ x, Available H r x →
      (gate x r ↔ ¬Settled H (EitherAct a b) (wanted a b (disputed H q s)) (access H k) x)) :
    Reacts H (aftercare H (EitherAct a b) (fun d => d = r)
      (wanted a b (disputed H q s)) (access H k)) gate := by
  refine ⟨?_, ?_⟩
  · intro x _ e y hadd hge
    refine ⟨fun he => (choice x e ⟨he, y, hadd⟩).mp hge, ?_⟩
    rintro rfl
    exact (service x ⟨y, hadd⟩).mp hge
  · intro x _
    by_cases hneed : (aftercare H (EitherAct a b) (fun d => d = r)
        (wanted a b (disputed H q s)) (access H k)).need x
    · have hstep : ∃ t, (active H (aftercare H (EitherAct a b) (fun d => d = r)
          (wanted a b (disputed H q s)) (access H k)) gate).step x t := by
        rcases hneed with ⟨d, hod, hgood⟩ | hunset
        · rcases hod.2 with ⟨y, hadd⟩
          exact ⟨y, d, hadd, (choice x d hod).mpr hgood, fun hno => hno (Or.inl hod.1)⟩
        · have hnr : ¬H.seen x r := fun hr => hunset (h.paid hr)
          rcases h.readyR x hnr with ⟨y, hadd⟩
          exact ⟨y, r, hadd, (service x ⟨y, hadd⟩).mpr hunset, fun hno => hno (Or.inr rfl)⟩
      refine Sure.more hstep fun t ht => ?_
      rcases ht with ⟨e, hadd, hge, hno⟩
      have hor : EitherAct a b e ∨ e = r := Classical.byContradiction hno
      apply Sure.hit
      rcases hor with he | rfl
      · rintro (⟨_, hod, _⟩ | hunsett)
        · exact Offer.empty h.exclusive hod e hadd.2.2 he
        · apply hunsett
          intro d hd htd
          have hde : d = e := h.exclusive t d e hd he htd hadd.2.2
          rw [hde]
          have hgoodx : wanted a b (disputed H q s) x e :=
            (choice x e ⟨he, t, hadd⟩).mp hge
          have hout := h.outside e he
          have hq : H.seen t q ↔ H.seen x q :=
            ⟨fun htq => ((hadd.seen q).mp htq).resolve_right hout.1.symm,
             fun hxq => (hadd.seen q).mpr (Or.inl hxq)⟩
          have hs : H.seen t s ↔ H.seen x s :=
            ⟨fun hts => ((hadd.seen s).mp hts).resolve_right hout.2.1.symm,
             fun hxs => (hadd.seen s).mpr (Or.inl hxs)⟩
          have hdisp : disputed H q s t ↔ disputed H q s x :=
            ⟨fun ⟨htq, hnts⟩ => ⟨hq.mp htq, fun hxs => hnts (hs.mpr hxs)⟩,
             fun ⟨hxq, hnxs⟩ => ⟨hq.mpr hxq, fun hts => hnxs (hs.mp hts)⟩⟩
          rcases hgoodx with ⟨hea, hnx⟩ | ⟨heb, hdx⟩
          · exact Or.inl (Or.inl ⟨hea, fun hdt => hnx (hdisp.mp hdt)⟩)
          · exact Or.inl (Or.inr ⟨heb, hdisp.mpr hdx⟩)
      · rintro (⟨_, hod, _⟩ | hunsett)
        · apply (service x ⟨t, hadd⟩).mp hge
          intro c hc hxc
          exact False.elim (Offer.empty h.exclusive hod c ((hadd.seen c).mpr (Or.inl hxc)) hc)
        · exact hunsett (h.paid hadd.2.2)
    · exact Sure.hit hneed

end Intrinsic.Repair
