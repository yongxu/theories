import RequestSchedule

/-!
# RequestProgram: Online Fixed-Menu Controllers from Schedules

Compiles a `Schedule H q k mark lt` into a concrete online fixed-menu controller over a shared
message alphabet `M` with sensors restricted to allowed sites `T`:
- `Wired T route`: only events in `T` may emit messages; all other events stay silent (`none`).
- `Colors mark code`: distinct codes on marked events.
- `retain mark code`: silences every unmarked event, keeping only the few messages actually emitted
  on `mark`.
- `release H q k mark lt code`: menu indexed by received messages `List M`.
- `Feasible H q k T M`: existence of a `T`-wired online fixed-menu controller serving `due H q k`.
- `retained`, `retained_of_subset`, `Colors.executes`, `Schedule.program`, and `Schedule.feasible`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

variable {S E M : Type} {D : System S}

/-- Sensor placement constraint: only events in `T` may emit messages; all others stay silent. -/
def Wired (T : E → Prop) (route : E → Option M) : Prop :=
  ∀ d m, route d = some m → T d

/-- Distinct message assignment on the marked subset `mark`. -/
structure Colors (mark : E → Prop) (code : E → Option M) : Prop where
  emits : ∀ d, mark d → ∃ m, code d = some m
  distinct : ∀ {d e m}, mark d → mark e → code d = some m → code e = some m → d = e

open Classical in
/-- Silence every unmarked sender, retaining only the messages actually emitted on `mark`. -/
noncomputable def retain (mark : E → Prop) (code : E → Option M) (d : E) : Option M :=
  if mark d then code d else none

/-- Fixed menu indexed by first-receipt memory `ls : List M`: non-work events are free, and each
work event opens once all codes waited on by `Waits q mark lt` have been received. -/
def release (H : Presentation D E) (q k : E) (mark : E → Prop) (lt : E → E → Prop)
    (code : E → Option M) (ls : List M) (d : E) : Prop :=
  ¬Work H q k d ∨ ∀ e, Waits q mark lt d e → ∃ m, code e = some m ∧ m ∈ ls

/-- Existence of a `T`-wired fixed-menu online controller over alphabet `M` serving `due H q k`. -/
def Feasible (H : Presentation D E) (q k : E) (T : E → Prop) (M : Type) : Prop :=
  ∃ (B V : Type) (menu : B → E → Prop) (route : E → Option M) (step : M → V → V)
    (init : V) (pick : V → B),
    Wired T route ∧ Serves H (due H q k) (fixedMenus menu) route step init pick

section

variable {H : Presentation D E} {q k : E} {mark T : E → Prop} {lt : E → E → Prop}
  {code : E → Option M}

/-- Silencing unmarked senders preserves `Wired T`. -/
theorem retained (wire : Wired T code) : Wired T (retain mark code) := by
  intro d m hm
  by_cases hmd : mark d
  · rw [retain, if_pos hmd] at hm
    exact wire d m hm
  · rw [retain, if_neg hmd] at hm
    cases hm

/-- When `mark ⊆ T`, silencing all unmarked senders makes `retain mark code` wired to `T`
regardless of what `code` assigns outside `mark`. -/
theorem retained_of_subset (sub : ∀ d, mark d → T d) (code : E → Option M) :
    Wired T (retain mark code) := by
  intro d m hm
  by_cases hmd : mark d
  · exact sub d hmd
  · rw [retain, if_neg hmd] at hm
    cases hm

/-- Retaining only distinct codes on `mark` and recording first receipts via `learn` executes
`ScheduleGate H q k mark lt` exactly through the fixed menu `release`. -/
theorem Colors.executes (c : Colors mark code) (H : Presentation D E) (q k : E)
    (lt : E → E → Prop) :
    Executes H (ScheduleGate H q k mark lt) (fixedMenus (release H q k mark lt code))
      (retain mark code) learn [] id := by
  rw [executes_iff]
  rcases learned H (ScheduleGate H q k mark lt) (retain mark code) with ⟨ho, hrep⟩
  refine ⟨Firsts H (ScheduleGate H q k mark lt) (retain mark code), Firsts.start, ho, hrep, ?_⟩
  intro x ls hls d _
  constructor
  · intro h
    rcases h with hnw | hwait
    · exact Or.inl hnw
    · refine Or.inr fun e hwe => ?_
      rcases hwait e hwe with ⟨m, hcm, hm⟩
      rcases (hls.mem m).mp hm with ⟨e', hxe', hret'⟩
      by_cases hme' : mark e'
      · rw [retain, if_pos hme'] at hret'
        rw [← c.distinct hme' hwe.1 hret' hcm]
        exact hxe'
      · rw [retain, if_neg hme'] at hret'
        cases hret'
  · intro h
    rcases h with hnw | hwait
    · exact Or.inl hnw
    · refine Or.inr fun e hwe => ?_
      rcases c.emits e hwe.1 with ⟨m, hcm⟩
      refine ⟨m, hcm, (hls.mem m).mpr ⟨e, hwait e hwe, ?_⟩⟩
      rw [retain, if_pos hwe.1]
      exact hcm

/-- Any valid `Schedule` paired with distinct `Colors` on `mark` compiles to a live fixed-menu
online controller serving `due H q k` while keeping all unmarked senders silent. -/
theorem Schedule.program (sch : Schedule H q k mark lt) (c : Colors mark code) :
    Serves H (due H q k) (fixedMenus (release H q k mark lt code))
      (retain mark code) learn [] id :=
  (c.executes H q k lt).serves sch.reacts fun _ _ hfree => Or.inl hfree

/-- A `Schedule` whose marked events lie inside `T` and carry distinct `Colors` in `M` witnesses
`Feasible H q k T M`. -/
theorem Schedule.feasible (sch : Schedule H q k mark lt) (sub : ∀ d, mark d → T d)
    (c : Colors mark code) : Feasible H q k T M :=
  ⟨List M, List M, release H q k mark lt code, retain mark code, learn, [], id,
    retained_of_subset sub code, sch.program c⟩

end

end Intrinsic.Repair.Receipt.Request
