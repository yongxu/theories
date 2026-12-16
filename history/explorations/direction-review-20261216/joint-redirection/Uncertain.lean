import Extremes
import Transmission

/-!
The delivery pattern may be hidden. An empty record is compatible with
no request, a failed transmission, or both. Whole local records are
compared across different schedules, not just within one schedule.
-/
set_option autoImplicit false
namespace JointDecision.Uncertain
universe u v w
variable {I : Type u} {E : Type v} {T : Type w}

abbrev Case (T : Type w) (E : Type v) := T × (E → Prop)

def delivered (V : T → I → E → Prop) (i : I) (h : Case T E) :=
  read (V h.1) i h.2

def certified (V : T → I → E → Prop) (i : I) (h : Case T E) :=
  (V h.1 i, delivered V i h)

def issue (F : Family E) (h : Case T E) := F.changed h.2

variable (F : Family E) (V : T → I → E → Prop)

/-- No need for a receipt for an absent request when someone can
always exhibit a conflict from positive records alone. -/
theorem alarm :
    implementsOne (delivered V) (issue F) ↔
      ∀ t, implementsOne (read (V t)) F.changed := by
  constructor
  · rintro ⟨vote,ok⟩ t
    exact ⟨vote,fun r => ok (t,r)⟩
  · intro rules
    refine ⟨fun _ m => ¬ F.ok m, ?_⟩
    rintro ⟨t,r⟩ _
    exact ⟨fun ⟨_,no⟩ => (F.changedIff _).mpr (fun good =>
      no (F.down (fun _ h => h.2) good)), fun bad =>
      (F.alarmIff (V t)).mp (rules t) r ((F.changedIff _).mp bad)⟩

/-- With unanimity, an observer ruling out alarm must check every larger
completion compatible with what might have been delivered elsewhere. -/
theorem clearance :
    implementsAll (delivered V) (issue F) ↔
    ∀ t r, F.ok r → ∃ i, ∀ u,
      (∀ e, read (V t) i r e → V u i e) →
        F.ok (fun e => read (V t) i r e ∨ ¬ V u i e) := by
  rw [allIff]
  constructor
  · intro all t r ok
    obtain ⟨i,safe⟩ := all (t,r) fun bad => (F.changedIff _).mp bad ok
    refine ⟨i,fun u possible => ?_⟩
    let q := fun e => read (V t) i r e ∨ ¬ V u i e
    have eq : delivered V i (u,q) = delivered V i (t,r) := by
      funext e
      exact propext ⟨fun h => h.2.resolve_right (fun no => no h.1),
        fun h => ⟨possible e h,.inl h⟩⟩
    exact Classical.byContradiction fun no => safe (u,q) eq ((F.changedIff q).mpr no)
  · rintro rule ⟨t,r⟩ quiet
    obtain ⟨i,safe⟩ := rule t r
      (Classical.byContradiction (fun no => quiet ((F.changedIff _).mpr no)))
    refine ⟨i,?_⟩
    rintro ⟨u,q⟩ eq bad
    change read (V u) i q = read (V t) i r at eq
    apply (F.changedIff q).mp bad
    have clear := safe u (by rw [← eq]; exact fun _ h => h.1)
    rw [← eq] at clear
    apply F.down _ clear
    intro e on
    by_cases visible : V u i e
    · exact .inl ⟨visible,on⟩
    · exact .inr visible

theorem receipt :
    implementsAll (certified V) (issue F) ↔
      ∀ t, implementsAll (read (V t)) F.changed := by
  constructor
  · rintro ⟨vote,ok⟩ t
    exact ⟨fun i m => vote i (V t i,m),fun r => ok (t,r)⟩
  · intro rules
    rw [allIff]
    rintro ⟨t,r⟩ quiet
    obtain ⟨i,clear⟩ := (allIff ..).mp (rules t) r quiet
    refine ⟨i,?_⟩
    rintro ⟨u,q⟩ same
    have vis : V u i = V t i := congrArg Prod.fst same
    have eq : read (V u) i q = read (V t) i r := congrArg Prod.snd same
    apply clear q
    funext e
    simpa only [read, vis] using congrFun eq e

/-- A single urgent request, always seen by exactly one of two
recipients. Neither knows who got a message when nothing arrives. -/
def urgent : Family Unit where
  items := [()]
  listed := by simp
  ok r := ¬r ()
  idle := id
  down := fun sub h m => h (sub _ m)

def oneOfTwo (t i : Bool) (_ : Unit) := i = t

theorem split :
    implementsOne (delivered oneOfTwo) (issue urgent) ∧
    ¬ implementsAll (delivered oneOfTwo) (issue urgent) ∧
    implementsAll (certified oneOfTwo) (issue urgent) := by
  rw [alarm,clearance,receipt]
  refine ⟨fun t => (urgent.alarmIff _).mpr ?_,?_,fun t => (urgent.safeIff _).mpr ?_⟩
  · intro r no
    exact ⟨t,fun ok => no (fun on => ok ⟨rfl,on⟩)⟩
  · intro clear
    obtain ⟨i,ok⟩ := clear false (fun _ => False) id
    exact ok (!i) (fun _ h => h.2.elim) (Or.inr (by cases i <;> simp [oneOfTwo]))
  · intro r ok
    exact ⟨t,fun h => h.elim ok (fun n => n rfl)⟩

end JointDecision.Uncertain
