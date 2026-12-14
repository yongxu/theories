import Joined

/-!
Two divisions of one initial stock. The middle participant may be
consumed by a preparatory event. After that, one party receives a pulse
and another has a different piece of evidence. Neither is fully informed.
-/
set_option autoImplicit false
namespace JointDecision.AfterDeparture
open RosterRevoke OneWindow JointPoll
open Division.Demo
open Division (Stock Meets Active gain retain pay Correct exact_two)
open Actuation
open Concern.Reaction (Pulses diff)

def schedule : Bool → List Notice
  | false => [.arrived 1,.arrived 1,.arrived 3,.tick]
  | true => [.arrived 3,.arrived 1,.tick]

def expired (_ : Bool) : List Notice := [.arrived 1,.tick,.restart,.arrived 1,.arrived 3]

theorem totals (w : List Notice) (j : Nat) :
    poll late 2 w j all ↔
    Window.catchFirst late 2 [] (Window.untilClose (w.take j)) = true := by
  have full (u : List Notice) : Hearing.send u all = u := by
    apply List.filter_eq_self.mpr
    intro n _
    cases n with
    | arrived i => exact (Hearing.signsIff all i).mpr trivial
    | _ => rfl
  rw [poll,Window.lifted,Window.ever,full]

theorem deadline (k due : Nat) : enoughTime schedule k due ↔ k + 3 ≤ due := by
  constructor
  · intro yes
    obtain ⟨j,le,hit⟩ := yes false
    rw [totals] at hit
    have need : 3 ≤ j := by
      by_contra short
      have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl | rfl | rfl <;> revert hit <;> decide
    omega
  · intro le t
    refine ⟨3,by omega,?_⟩
    rw [totals]
    cases t <;> decide

theorem noNewTerm (k due : Nat) : ¬ enoughTime expired k due := by
  intro yes
  obtain ⟨j,_,hit⟩ := yes false
  rw [totals] at hit
  cases j with
  | zero => revert hit; decide
  | succ j =>
    cases j with
    | zero => revert hit; decide
    | succ j =>
      change Window.catchFirst late 2 [] [.arrived 1] = true at hit
      revert hit; decide

def achievable (n : Nat) (z : Pulses) (p : Bool) (due : Nat)
    (s : Stock I K) (w : Bool → List Notice) :=
  ∃ L x vote alt, Joined.run n z p alt s a b w due L x vote

theorem criterion (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (p : Bool) (due : Nat) (s : Stock I K) (w : Bool → List Notice) :
    achievable n z p due s w ↔
      gain (s a) (s b) ≠ 0 ∧ enoughTime w (duration n z p + 1) due := by
  obtain ⟨backup,answer⟩ := Joined.synthesize n z band p
  obtain ⟨yes,no⟩ := answer I K Bool s a b (by decide) w due
  exact ⟨no,fun ready => ⟨_,_,_,backup,yes ready⟩⟩

/-- No contact is assumed in advance. Obtain the two participating
endpoints and the middle one by actual division, then compare four
directions of development with the *same* remaining rights and schedule. -/
theorem casesAfter (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (p : Bool) (due : Nat) :
    let solve := achievable n z p due
    let enough := duration n z p + 4 ≤ due
    Division.Grown line ∧ Meets line m b ∧
    Active line (fun _ => True) [(m,b),(m,b)] ∧
    pay line m b m = (fun _ => 0) ∧
    (solve (retain line m b) schedule ↔ enough) ∧
    (solve (pay line m b) schedule ↔ enough) ∧
    ¬ solve line schedule ∧ ¬ solve (retain line b m) schedule ∧
    ¬ solve (retain (retain line m b) m b) schedule ∧
    ¬ solve (pay line m b) expired := by
  intro solve enough
  have ne : a ≠ b := by decide
  have yes {s : Stock I K} (h : Correct s (Division.both a b) a b 1) :
      solve s schedule ↔ enough := by
    have gain' : gain (s a) (s b) ≠ 0 := fun eq => by
      have dvd := (exact_two ne _).mp h
      rw [eq,zero_dvd_iff] at dvd
      exact one_ne_zero dvd
    rw [show solve s schedule = _ from propext (criterion n z band p due s schedule),
      and_iff_right gain',deadline]
  have no {s : Stock I K} (h : ∀ d, Correct s (Division.both a b) a b d → d = 0) :
      ¬ solve s schedule :=
    fun ok => ((criterion n z band p due s schedule).mp ok).1
      (h _ ((exact_two ne _).mpr (dvd_refl _)))
  obtain ⟨keep,withdraw,off,_⟩ := once 1
  exact ⟨origin,right,(twice_loses 0).1,off,yes keep,yes withdraw,
    fun ok => apart ⟨ne,((criterion n z band p due line schedule).mp ok).1⟩,
    no (fun d => (once d).2.2.2.mp),no (fun d => (twice_loses d).2.mp),
    fun ok => noNewTerm _ _ ((criterion n z band p due _ _).mp ok).2⟩

end JointDecision.AfterDeparture
