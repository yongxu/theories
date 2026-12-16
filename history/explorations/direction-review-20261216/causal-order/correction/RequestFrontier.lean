import RequestSchedule
import RequestRelay

/-!
# RequestFrontier: Frontier and Peak Criteria for Scheduled Arrival

Over all physically reachable gated prefixes of a `Schedule H q k mark lt`, a receiver can
certify `Reached H q k x` from its frontier or peak witnesses alone:
- `Reached H q k x`: `q` has occurred and `k` is already seen or available at `x`.
- `Frontier H q k mark lt d`: maximal witnesses under physical precedence and marked wait edges.
- `Peak H q k d`: maximal witnesses under physical precedence alone.
- `Schedule.frontier_complete`, `Schedule.reached_iff`, and `Schedule.peak_iff`: equivalence
  between `Reached H q k x` and seeing every `Frontier` or `Peak` witness on all physically
  reachable gated prefixes.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Arrival `q` has occurred at `x`, and target `k` is already seen or immediately available. -/
def Reached (H : Presentation D E) (q k : E) (x : S) : Prop :=
  H.seen x q ∧ (H.seen x k ∨ Available H k x)

/-- Maximal witness of `Work H q k` under both physical precedence and marked wait order `lt`,
or `q` itself when no work is required. -/
def Frontier (H : Presentation D E) (q k : E) (mark : E → Prop) (lt : E → E → Prop) (d : E) :
    Prop :=
  (d = q ∧ ¬∃ e, Work H q k e) ∨
  (Work H q k d ∧ ∀ e, Work H q k e → ¬H.net.prec d e ∧ ¬(mark d ∧ lt d e))

/-- Physically maximal witness of `Work H q k`, or `q` itself when no work is required. -/
def Peak (H : Presentation D E) (q k : E) (d : E) : Prop :=
  (d = q ∧ ¬∃ e, Work H q k e) ∨
  (Work H q k d ∧ ∀ e, Work H q k e → ¬H.net.prec d e)

section

variable {H : Presentation D E} {q k : E}

/-- Once `Reached H q k x` holds, `q` and every required work event have been seen at `x`. -/
theorem Reached.contains {x : S} (r : Reached H q k x) {d : E}
    (h : d = q ∨ Work H q k d) : H.seen x d := by
  rcases h with rfl | hdw
  · exact r.1
  · rcases r.2 with hxk | havk
    · exact H.down x hdw.1 hxk
    · exact ((H.next_iff x k).mp havk).1.2 d hdw.1

/-- Every scheduled `Frontier` witness is also a physical `Peak`. -/
theorem Frontier.peak {mark : E → Prop} {lt : E → E → Prop} {d : E}
    (f : Frontier H q k mark lt d) : Peak H q k d := by
  rcases f with hq | ⟨hdw, hmax⟩
  · exact Or.inl hq
  · exact Or.inr ⟨hdw, fun e hew => (hmax e hew).1⟩

/-- An unmarked physical `Peak` stays in the `Frontier` for any wait order `lt`. -/
theorem Peak.frontier_of_unmarked {mark : E → Prop} {d : E}
    (p : Peak H q k d) (n : ¬mark d) (lt : E → E → Prop) :
    Frontier H q k mark lt d := by
  rcases p with hq | ⟨hdw, hmax⟩
  · exact Or.inl hq
  · exact Or.inr ⟨hdw, fun e hew => ⟨hmax e hew, fun h => n h.1⟩⟩

/-- At any `ClosedAt` state, seeing every `Frontier` witness forces every work event to be seen. -/
theorem Schedule.frontier_complete {mark : E → Prop} {lt : E → E → Prop}
    (sch : Schedule H q k mark lt) {x : S} (cl : ClosedAt H q k mark lt x)
    (seen : ∀ d, Frontier H q k mark lt d → H.seen x d) :
    ∀ d, Work H q k d → H.seen x d := by
  intro d₀ hd₀
  refine Classical.byContradiction fun hnxd₀ => ?_
  have hfin : FinitePred (fun p => Work H q k p ∧ ¬H.seen x p) :=
    (H.finite (H.origin k)).subset fun _ hp =>
      H.down (H.origin k) hp.1.1 (H.seen_origin_self k)
  rcases hfin.exists_maximal lt ⟨d₀, hd₀, hnxd₀⟩ sch.irrefl (fun hab hbc => sch.trans hab hbc) with
    ⟨d, ⟨hdw, hnxd⟩, hmax⟩
  have hfd : Frontier H q k mark lt d := by
    refine Or.inr ⟨hdw, fun e hew => ⟨?_, ?_⟩⟩
    · intro hde
      have hnxe : ¬H.seen x e := fun hxe => hnxd (H.down x hde hxe)
      exact hmax e ⟨hew, hnxe⟩ (sch.extendsPast hdw hew hde)
    · rintro ⟨hmd, hlt⟩
      have hnxe : ¬H.seen x e := fun hxe => hnxd (cl e hew hxe d ⟨hmd, Or.inr hlt⟩)
      exact hmax e ⟨hew, hnxe⟩ hlt
  exact hnxd (seen d hfd)

/-- On every physically reachable gated prefix of `sch`, `Reached H q k x` holds iff every
`Frontier` witness has been seen. -/
theorem Schedule.reached_iff {mark : E → Prop} {lt : E → E → Prop}
    (sch : Schedule H q k mark lt) {x : S}
    (hr : (gated H (ScheduleGate H q k mark lt)).Reach D.root x) :
    Reached H q k x ↔ ∀ d, Frontier H q k mark lt d → H.seen x d := by
  constructor
  · intro r d hfd
    rcases hfd with ⟨rfl, _⟩ | ⟨hdw, _⟩
    · exact r.contains (Or.inl rfl)
    · exact r.contains (Or.inr hdw)
  · intro hseen
    rcases sch.invariant hr with ⟨hcl, hq_of_work⟩
    have hall : ∀ d, Work H q k d → H.seen x d := sch.frontier_complete hcl hseen
    have hxq : H.seen x q := by
      by_cases hne : ∃ e, Work H q k e
      · rcases hne with ⟨e, hew⟩
        exact hq_of_work e hew (hall e hew)
      · exact hseen q (Or.inl ⟨rfl, hne⟩)
    refine ⟨hxq, ?_⟩
    by_cases hxk : H.seen x k
    · exact Or.inl hxk
    · rcases sch.safe x hxq hcl with ⟨z, hxz, hzk⟩
      refine Or.inr ((H.next_iff x k).mpr ⟨⟨hxk, fun p hpk => ?_⟩, z, hxz, hzk⟩)
      by_cases hqp : H.seen (H.origin q) p
      · exact (H.reach_iff (H.origin q) x).mp ((H.seen_iff_reach_origin x q).mp hxq) p hqp
      · exact hall p ⟨hpk, hqp⟩

/-- On every physically reachable gated prefix of `sch`, `Reached H q k x` holds iff every
physical `Peak` witness has been seen. -/
theorem Schedule.peak_iff {mark : E → Prop} {lt : E → E → Prop}
    (sch : Schedule H q k mark lt) {x : S}
    (hr : (gated H (ScheduleGate H q k mark lt)).Reach D.root x) :
    Reached H q k x ↔ ∀ d, Peak H q k d → H.seen x d := by
  constructor
  · intro r d hpd
    rcases hpd with ⟨rfl, _⟩ | ⟨hdw, _⟩
    · exact r.contains (Or.inl rfl)
    · exact r.contains (Or.inr hdw)
  · intro hseen
    exact (sch.reached_iff hr).mpr fun d hfd => hseen d hfd.peak

end

end Intrinsic.Repair.Receipt.Request
