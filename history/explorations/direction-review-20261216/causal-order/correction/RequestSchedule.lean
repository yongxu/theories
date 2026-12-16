import RequestWork

/-!
# RequestSchedule: Scheduled Admission for Required Causal Work

Generalizes `permit H q k` to a scheduled gate `ScheduleGate H q k mark lt` that enforces
marked wait dependencies along a strict partial order `lt` extending strict causal precedence
on `Work H q k`, without assuming global `Compatible H q k`:
- `Waits q mark lt d e`: marked event `e` that `d` must wait for (`e = q` or `lt e d`).
- `ClosedAt H q k mark lt x`: every seen work event at `x` already has all its waited signals seen.
- `ScheduleGate H q k mark lt`: admits non-work events freely and work events once all waited
  signals have been seen.
- `Schedule H q k mark lt`: sound, acyclic, past-extending, awake schedule whose closed states
  after `q` can still physically reach `k`.
- `Schedule.invariant` and `Schedule.reacts`: every reachable state preserves `ClosedAt` and
  post-`q` work visibility, and `ScheduleGate` reacts to `due H q k`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Marked signal `e` that work event `d` must wait for: either `q` itself or an `lt`-earlier mark. -/
def Waits (q : E) (mark : E → Prop) (lt : E → E → Prop) (d e : E) : Prop :=
  mark e ∧ (e = q ∨ lt e d)

/-- State `x` is closed under `Waits`: every seen work event already has all its waited marks seen. -/
def ClosedAt (H : Presentation D E) (q k : E) (mark : E → Prop) (lt : E → E → Prop) (x : S) : Prop :=
  ∀ d, Work H q k d → H.seen x d → ∀ e, Waits q mark lt d e → H.seen x e

/-- Scheduled admission rule: non-work events are free, and each work event waits for its marks. -/
def ScheduleGate (H : Presentation D E) (q k : E) (mark : E → Prop) (lt : E → E → Prop)
    (x : S) (d : E) : Prop :=
  ¬Work H q k d ∨ ∀ e, Waits q mark lt d e → H.seen x e

/-- Sufficient structural and safety conditions for `ScheduleGate` to realize `due H q k`. -/
structure Schedule (H : Presentation D E) (q k : E) (mark : E → Prop) (lt : E → E → Prop) : Prop where
  source : ∀ d, mark d → d = q ∨ Work H q k d
  irrefl : ∀ d, ¬lt d d
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  extendsPast : ∀ {d e}, Work H q k d → Work H q k e → H.net.prec d e → lt d e
  awake : ∀ d, Work H q k d → H.net.prec q d ∨ ∃ e, Waits q mark lt d e
  safe : ∀ x, H.seen x q → ClosedAt H q k mark lt x → ∃ z, D.Reach x z ∧ H.seen z k

private def Invariant (H : Presentation D E) (q k : E) (mark : E → Prop)
    (lt : E → E → Prop) (x : S) : Prop :=
  ClosedAt H q k mark lt x ∧ (∀ d, Work H q k d → H.seen x d → H.seen x q)

section

variable {H : Presentation D E} {q k : E} {mark : E → Prop} {lt : E → E → Prop}

private theorem invariant_root : Invariant H q k mark lt D.root :=
  ⟨fun d _ hroot _ _ => False.elim (H.empty d hroot),
   fun d _ hroot => False.elim (H.empty d hroot)⟩

private theorem seen_q_of_gate (sch : Schedule H q k mark lt) {x : S} {d : E}
    (hx : Invariant H q k mark lt x) (hdw : Work H q k d)
    (hready : Ready H.net (H.seen x) d)
    (hgate : ScheduleGate H q k mark lt x d) : H.seen x q := by
  rcases hgate with hnw | hwait
  · exact False.elim (hnw hdw)
  · rcases sch.awake d hdw with hqd | ⟨e, hwe⟩
    · exact hready.2 q hqd
    · have hxe : H.seen x e := hwait e hwe
      rcases sch.source e hwe.1 with rfl | hew
      · exact hxe
      · exact hx.2 e hew hxe

private theorem invariant_step (sch : Schedule H q k mark lt) {x y : S} {a : E}
    (hx : Invariant H q k mark lt x) (hadd : AddsOne H a x y)
    (hgate : ScheduleGate H q k mark lt x a) : Invariant H q k mark lt y := by
  refine ⟨?_, ?_⟩
  · intro d hdw hyd e hwe
    rcases (hadd.seen d).mp hyd with hxd | rfl
    · exact (hadd.seen e).mpr (Or.inl (hx.1 d hdw hxd e hwe))
    · rcases hgate with hnw | hwait
      · exact False.elim (hnw hdw)
      · exact (hadd.seen e).mpr (Or.inl (hwait e hwe))
  · intro d hdw hyd
    rcases (hadd.seen d).mp hyd with hxd | rfl
    · exact (hadd.seen q).mpr (Or.inl (hx.2 d hdw hxd))
    · exact (hadd.seen q).mpr (Or.inl (seen_q_of_gate sch hx hdw hadd.ready hgate))

/-- Every state reachable under `ScheduleGate` is `ClosedAt` and has seen `q` whenever any
required work event has occurred. -/
theorem Schedule.invariant (sch : Schedule H q k mark lt) {x : S}
    (hr : (gated H (ScheduleGate H q k mark lt)).Reach D.root x) :
    ClosedAt H q k mark lt x ∧ (∀ d, Work H q k d → H.seen x d → H.seen x q) := by
  induction hr with
  | refl => exact invariant_root
  | tail _ hstep ih =>
    rcases hstep with ⟨a, hadd, hgate⟩
    exact invariant_step sch ih hadd hgate

private theorem schedule_move (sch : Schedule H q k mark lt) {x : S}
    (hx : Invariant H q k mark lt x) (need : ¬Met H q k x) :
    ∃ d, Work H q k d ∧ Available H d x ∧ ScheduleGate H q k mark lt x d := by
  have hxq : H.seen x q := Classical.byContradiction fun h => need (Or.inl h)
  have hnxk : ¬H.seen x k := fun h => need (Or.inr (Or.inl h))
  have hnavk : ¬Available H k x := fun h => need (Or.inr (Or.inr h))
  rcases sch.safe x hxq hx.1 with ⟨z, hxz, hzk⟩
  have work_of_missing : ∀ p, H.net.prec p k → ¬H.seen x p → Work H q k p :=
    fun p hpk hnxp =>
      ⟨hpk, fun hqp =>
        hnxp ((H.reach_iff (H.origin q) x).mp ((H.seen_iff_reach_origin x q).mp hxq) p hqp)⟩
  have hmiss_prec : ∃ p, H.net.prec p k ∧ ¬H.seen x p := Classical.byContradiction fun hno =>
    hnavk ((H.next_iff x k).mpr
      ⟨⟨hnxk, fun p hpk => Classical.byContradiction fun hnxp => hno ⟨p, hpk, hnxp⟩⟩,
        z, hxz, hzk⟩)
  have hmiss : ∃ p, Work H q k p ∧ ¬H.seen x p := by
    rcases hmiss_prec with ⟨p, hpk, hnxp⟩
    exact ⟨p, work_of_missing p hpk hnxp, hnxp⟩
  have hfin : FinitePred (fun p => Work H q k p ∧ ¬H.seen x p) :=
    (H.finite (H.origin k)).subset fun _ hp =>
      H.down (H.origin k) hp.1.1 (H.seen_origin_self k)
  rcases hfin.exists_minimal lt hmiss sch.irrefl (fun hab hbc => sch.trans hab hbc) with
    ⟨d, ⟨hdw, hnxd⟩, hmin⟩
  have hav : Available H d x := by
    refine (H.next_iff x d).mpr ⟨⟨hnxd, fun p hpd => ?_⟩, z, hxz, H.down z hdw.1 hzk⟩
    refine Classical.byContradiction fun hnxp => ?_
    have hpw : Work H q k p := work_of_missing p (H.net.precTrans hpd hdw.1) hnxp
    exact hmin p ⟨hpw, hnxp⟩ (sch.extendsPast hpw hdw hpd)
  refine ⟨d, hdw, hav, Or.inr fun e hwe => ?_⟩
  rcases hwe.2 with rfl | hled
  · exact hxq
  · rcases sch.source e hwe.1 with rfl | hew
    · exact hxq
    · exact Classical.byContradiction fun hnxe => hmin e ⟨hew, hnxe⟩ hled

/-- Under a valid `Schedule`, `ScheduleGate` reacts to `due H q k`. -/
theorem Schedule.reacts (sch : Schedule H q k mark lt) :
    Reacts H (due H q k) (ScheduleGate H q k mark lt) where
  safe := by
    intro x hx d y hadd hgate hwork hmet
    have hxq : H.seen x q :=
      seen_q_of_gate sch (sch.invariant hx) hwork hadd.ready hgate
    rcases hmet with hnxq | hk
    · exact hnxq hxq
    · exact available_work hwork ⟨y, hadd⟩ hk
  progress := by
    intro x hx
    have hs :
        Sure (active H (due H q k) (ScheduleGate H q k mark lt))
          (fun z => Invariant H q k mark lt z → ¬(due H q k).need z) x :=
      sure_of_finite
        (P := Work H q k)
        ((H.finite (H.origin k)).subset fun _ hd =>
          H.down (H.origin k) hd.1 (H.seen_origin_self k))
        (by
          rintro _ _ ⟨d, hadd, _, hno⟩
          exact ⟨d, Classical.byContradiction hno, hadd⟩)
        (by
          intro z hz
          have hIz : Invariant H q k mark lt z :=
            Classical.byContradiction fun h => hz fun hI => False.elim (h hI)
          have hneed : ¬Met H q k z := fun hmet => hz fun _ hnn => hnn hmet
          rcases schedule_move sch hIz hneed with ⟨d, hwork, ⟨y, hadd⟩, hgate⟩
          exact ⟨y, d, hadd, hgate, fun hno => hno hwork⟩)
        x
    have hlift : ∀ {z : S},
        Sure (active H (due H q k) (ScheduleGate H q k mark lt))
          (fun w => Invariant H q k mark lt w → ¬(due H q k).need w) z →
        Invariant H q k mark lt z →
        Sure (active H (due H q k) (ScheduleGate H q k mark lt))
          (fun w => ¬(due H q k).need w) z := by
      intro z hsz
      induction hsz with
      | hit h =>
        intro hz
        exact Sure.hit (h hz)
      | more hstep _ ih =>
        intro hz
        refine Sure.more hstep fun y hy => ?_
        rcases hy with ⟨d, hadd, hgate, hno⟩
        exact ih y ⟨d, hadd, hgate, hno⟩ (invariant_step sch hz hadd hgate)
    exact hlift hs (sch.invariant hx)

end

end Intrinsic.Repair.Receipt.Request
