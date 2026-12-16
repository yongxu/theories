import OldUse
import Faces

set_option autoImplicit false

/-!
Probes start at two interchangeable sites. A probe reaching the collector
supplies one extra unit to its side. The activity that survives competition
leaves a temporary mark at its origin. A returned unit takes a recorded
return route, spending a tick per hop. Contact deposits one local trace.
-/
namespace Concern.Reaction.OldUse
universe u
variable {S : Type u}

/-- A realized outward traversal. Every step must exist in the given medium.
    The index is elapsed time, not a supplied success bit. -/
inductive Walk (edge : S → S → Prop) : S → S → Nat → Prop where
  | stay (s) : Walk edge s s 0
  | step {x y z n} : Walk edge x y n → edge y z → Walk edge x z (n+1)

theorem retrace {edge : S → S → Prop} {x y : S} {n : Nat}
    (path : Walk edge x y n) : Walk (fun i j => edge j i) y x n := by
  have first : ∀ {f : S → S → Prop} {a b c k},
      f a b → Walk f b c k → Walk f a c (k+1) := by
    intro f a b c k ab path'
    induction path' with
    | stay => exact .step (.stay _) ab
    | step _ e ih => exact .step ih e
  induction path with
  | stay => exact .stay _
  | step _ e ih => exact first e ih

/-- Local state of a return on its own directed network. Remaining
    life is decremented at each hop, even on a detour. -/
inductive Back (edge : S → S → Prop) (outlet : S) (life : Nat) :
    S → Nat → Nat → Prop where
  | launch : Back edge outlet life outlet 0 life
  | step {x y n t} : Back edge outlet life x n t → edge x y →
      Back edge outlet life y (n+1) (t-1)

variable {edge : S → S → Prop} {outlet x y : S} {life n t : Nat}

theorem back_iff :
    Back edge outlet life x n t ↔ Walk edge outlet x n ∧ t = life - n := by
  constructor
  · intro run
    induction run with
    | launch => exact ⟨.stay _,rfl⟩
    | step _ e ih => exact ⟨.step ih.1 e,by omega⟩
  · rintro ⟨walk,rfl⟩
    induction walk with
    | stay => exact .launch
    | @step i j k _ e ih =>
      have eq : life - (k + 1) = life - k - 1 := by omega
      rw [eq]
      exact .step ih e

/-- A recorded return route may be shorter or longer than the outward trip. -/
theorem contact_iff (flight : Walk edge outlet x n) :
    (∃ t, Back edge outlet life x n t ∧ 0 < t) ↔ n < life := by
  constructor
  · rintro ⟨t,h,live⟩
    have eq := (back_iff ..).1 h
    omega
  · intro time
    exact ⟨_,back_iff.mpr ⟨flight,rfl⟩,by omega⟩

structure Trip (edge : S → S → Prop) (x : S) where
  stop : S
  outward : Nat
  path : Walk edge x stop outward
  back : S → S → Prop
  ticks : Nat
  home : Walk back stop x ticks

structure Round (edge : S → S → Prop) (x y : S) where
  first : Trip edge x
  second : Trip edge y

variable [DecidableEq S]

/-- The left and right base supplies are the same. An unsuccessful probe
    leaves the corresponding action physically possible. -/
def delivered (o : S) (r : Round edge x y) : Pulses :=
  ⟨if r.first.stop = o then 2 else 1, if r.second.stop = o then 2 else 1⟩

def quiet (_ : Gate) : Pulses := ⟨1,1⟩

abbrev Memory (S : Type u) := Trace Unit S

def read (x y : S) (history : Memory S) := evoke () x y history

/-- Only completed journeys. At a successful stop a return over the
    recorded network and duration must be exhibited. A carrier missing
    the collector has nothing to deposit. No fairness is inferred. -/
inductive Write (o : S) (life : Nat) (trip : Trip edge x) (h : Memory S) :
    Memory S → Prop where
  | miss : trip.stop ≠ o → Write o life trip h h
  | spent : trip.stop = o → Back trip.back o life x trip.ticks 0 → Write o life trip h h
  | touch {k} : trip.stop = o → Back trip.back o life x trip.ticks (k+1) →
      Write o life trip h (((),x)::h)

/-- The time test is a consequence of the local transitions in Back.
    It does not define the writing rule. -/
theorem writes_iff (trip : Trip edge x) (h h' : Memory S) :
    Write outlet life trip h h' ↔ h' =
      if trip.stop = outlet ∧ trip.ticks < life then ((),x)::h else h := by
  constructor
  · intro wrote
    cases wrote with
    | miss ne => simp [ne]
    | spent stop steps =>
      have eq := (back_iff ..).1 steps
      rw [if_neg (by omega)]
    | touch stop steps =>
      have eq := (back_iff ..).1 steps
      rw [if_pos ⟨stop,by omega⟩]
  · intro eq
    subst h'
    by_cases ok : trip.stop = outlet
    · have route' := trip.home
      rw [ok] at route'
      split
      · rename_i condition
        exact .touch (k := life - trip.ticks - 1) ok (back_iff.mpr ⟨route',by omega⟩)
      · rename_i condition
        have late : ¬ trip.ticks < life := fun lt => condition ⟨ok,lt⟩
        exact .spent ok (back_iff.mpr ⟨route',by omega⟩)
    · rw [if_neg (fun h => ok h.1)]
      exact .miss ok

def training (o : S) (r : Round edge x y) (h : Memory S) :=
  assay quiet (read x y h) zero (delivered o r) .live

/-- Only the surviving activity leaves a mark. A silent result has no
    winner. Both probe flights have already been made in this round. -/
inductive ActWith (run : Round edge x y → Memory S → Bool → Pulses) (o : S) (life : Nat) (r : Round edge x y) (h : Memory S) :
    Option Bool → Memory S → Prop where
  | first {h'} : Left (run r h true) → Write o life r.first h h' →
      ActWith run o life r h (some true) h'
  | second {h'} : Right (run r h true) → Write o life r.second h h' →
      ActWith run o life r h (some false) h'
  | silent : Settles (run r h true) zero → ActWith run o life r h none h

/-- Same local rules, including on later rounds where old use changes. -/
inductive HistoryWith (run : Round edge x y → Memory S → Bool → Pulses) (o : S) (life : Nat) :
    List (Round edge x y) → Memory S → Memory S → Prop where
  | nil (h) : HistoryWith run o life [] h h
  | cons {r rs h mid last side} : ActWith run o life r h side mid →
      HistoryWith run o life rs mid last → HistoryWith run o life (r::rs) h last

abbrev Act (o : S) (life : Nat) (r : Round edge x y) :=
  ActWith (training o) o life r

abbrev History (o : S) (life : Nat) (rs : List (Round edge x y)) :=
  HistoryWith (training o) o life rs

end Concern.Reaction.OldUse
