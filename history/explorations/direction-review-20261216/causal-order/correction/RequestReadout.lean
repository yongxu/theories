import RequestProgram
import RequestFrontier
import IndependentReceipt

/-!
# RequestReadout: Frontier and Peak Readout for Scheduled Controllers

Connects first-receipt memory (`Firsts`, `learn`) of scheduled controllers (`Schedule`, `Colors`)
to arrival certification (`Reached`) via `Frontier` and `Peak` witnesses:
- `AllReceived need code ls`: every event in `need` has emitted a code recorded in `ls`.
- `Colors.read`: on retained distinct codes, `AllReceived need code ls` matches seeing every event
  in `need`.
- `Schedule.reports`: an independent receiver wired only to distinct `Frontier` codes reports
  `Reached H q k` alongside the scheduled controller.
- `Schedule.reads_own`: when `mark` covers every physical `Peak`, the scheduled controller reads
  `Reached H q k` directly from its own first-receipt memory.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

variable {S E M N : Type} {D : System S}

/-- Every event in `need` has a code under `code` that is already recorded in `ls`. -/
def AllReceived (need : E → Prop) (code : E → Option M) (ls : List M) : Prop :=
  ∀ d, need d → ∃ m, code d = some m ∧ m ∈ ls

section

variable {H : Presentation D E} {q k : E} {mark : E → Prop} {lt : E → E → Prop}
  {code : E → Option M} {wire : E → Option N}

/-- Physical projection of a `Firsts` trace onto gated reachability. -/
private theorem firsts_reach {A : Type} {gate : S → E → Prop} {route : E → Option A}
    {x : S} {ls : List A} (h : Firsts H gate route x ls) :
    (gated H gate).Reach D.root x := by
  induction h with
  | start => exact Reach.refl D.root
  | quiet _ hadd hgate _ ih => exact Reach.tail ih ⟨_, hadd, hgate⟩
  | fresh _ hadd hgate _ _ ih => exact Reach.tail ih ⟨_, hadd, hgate⟩

/-- Under exact gate execution, every `Running` first-receipt memory satisfies `Firsts`. -/
private theorem running_firsts {gate : S → E → Prop} {menu : List M → E → Prop}
    {route : E → Option M}
    (ok : Executes H gate (fixedMenus menu) route learn [] id)
    {x : S} {ls : List M} (hr : Running H menu route learn [] id x ls) :
    Firsts H gate route x ls := by
  rcases learned H gate route with ⟨hobs, hrep⟩
  have hinv : ∀ z, (driven H (fixedMenus menu) route learn [] id).Reach (D.root, []) z →
      Firsts H gate route z.1 z.2 := by
    intro z hz
    induction hz with
    | refl => exact Firsts.start
    | tail hw hstep ih =>
      rcases hstep with ⟨d, hadd, hmenu, hpush⟩ | ⟨d, hseen, hfst, hpush⟩
      · rw [hpush]
        exact hobs.next _ _ ih d _ hadd ((ok _ hw d ⟨_, hadd⟩).mp hmenu)
      · rw [hfst, hpush]
        exact hrep _ _ ih d hseen
  exact hinv (x, ls) hr

/-- Along a `Firsts` trace of retained distinct codes, `AllReceived need code ls` holds iff
every event in `need ⊆ mark` has been seen at `x`. -/
theorem Colors.read {gate : S → E → Prop} (col : Colors mark code) {x : S} {ls : List M}
    (h : Firsts H gate (retain mark code) x ls) {need : E → Prop}
    (sub : ∀ d, need d → mark d) :
    AllReceived need code ls ↔ ∀ d, need d → H.seen x d := by
  constructor
  · intro hall d hnd
    rcases hall d hnd with ⟨m, hcd, hm⟩
    rcases (h.mem m).mp hm with ⟨e, hxe, hret⟩
    by_cases hme : mark e
    · rw [retain, if_pos hme] at hret
      rw [← col.distinct hme (sub d hnd) hret hcd]
      exact hxe
    · rw [retain, if_neg hme] at hret
      cases hret
  · intro hseen d hnd
    have hmd : mark d := sub d hnd
    rcases col.emits d hmd with ⟨m, hcd⟩
    refine ⟨m, hcd, (h.mem m).mpr ⟨d, hseen d hnd, ?_⟩⟩
    rw [retain, if_pos hmd]
    exact hcd

/-- An independent receiver with distinct codes on `Frontier H q k mark lt` reports
`Reached H q k` alongside the scheduled controller. -/
theorem Schedule.reports (sch : Schedule H q k mark lt) (col : Colors mark code)
    (other : Colors (Frontier H q k mark lt) wire) :
    ReportsBy H (Reached H q k) (release H q k mark lt code) (retain mark code) learn [] id
      (retain (Frontier H q k mark lt) wire) :=
  reports_of_firsts (col.executes H q k lt) (AllReceived (Frontier H q k mark lt) wire)
    fun _ _ hls => (other.read hls fun _ hf => hf).trans (sch.reached_iff (firsts_reach hls)).symm

/-- When `mark` covers every physical `Peak`, the scheduled controller reads `Reached H q k`
directly from its own first-receipt memory. -/
theorem Schedule.reads_own (sch : Schedule H q k mark lt) (col : Colors mark code)
    (peaks : ∀ d, Peak H q k d → mark d) :
    ReadsOwn H (Reached H q k) (release H q k mark lt code) (retain mark code) learn [] id := by
  refine ⟨AllReceived (Peak H q k) code, fun x ls hr => ?_⟩
  have hls : Firsts H (ScheduleGate H q k mark lt) (retain mark code) x ls :=
    running_firsts (col.executes H q k lt) hr
  exact (col.read hls peaks).trans (sch.peak_iff (firsts_reach hls)).symm

end

end Intrinsic.Repair.Receipt.Request
