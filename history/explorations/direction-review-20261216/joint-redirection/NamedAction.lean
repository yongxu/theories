import NamedPoll

/-! A conditional bridge. The reports must actually be available at
the named voters. They vote on a common reason, then the remaining
time must suffice for the repair operation in OneWindow. -/
set_option autoImplicit false
namespace JointDecision.Reports
open OneWindow JointPoll Actuation Concern.Reaction RosterRevoke

variable {V M T : Type} [Nonempty V]

def works (n : Nat) (z : Pulses) (p : Bool) (backup : Memory)
    (w : T → List Notice) (f : Maps V M) (ticks due : Nat) (K : Type) :=
  ticks ≤ due ∧ ∃ vote : Ballots M K, ∀ v,
    delivers (JointLoss.sys 1) (others 1) (JointLoss.sys 1).root
      (JointLoss.first 1) (prior n) z (install n p) backup (due - ticks) (call w f vote v)

theorem installed (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) (p : Bool) :
    ∃ backup, ∀ (V M T : Type) [Nonempty V] [Nonempty T] (w : T → List Notice)
      (f : Maps V M) (ticks due : Nat) (K : Type),
      let ready := enoughTime w (duration n z p + ticks) due ∧ coordinated (read f) yes K
      let solve := fun alt => works n z p alt w f ticks due K
      (ready → solve backup) ∧ ((∃ alt, solve alt) → ready) := by
  obtain ⟨backup,_,_,fixed⟩ := OneWindow.uniform (job := install n p)
    (anySize 1) liveStep (priorClosed band) (moreTime n p) (installation n z band p)
  refine ⟨backup,?_⟩
  intro V M T nv nt w f ticks due K ready solve
  letI : Nonempty V := nv
  letI : Nonempty T := nt
  have ok := access (K := K) f w (duration n z p) (due-ticks)
  constructor
  · rintro ⟨time,code⟩
    have enough : enoughTime w (duration n z p) (due-ticks) := by
      intro t
      obtain ⟨j,le,hit⟩ := time t
      exact ⟨j,by omega,hit⟩
    obtain ⟨vote,good⟩ := ok.mpr ⟨enough,code⟩
    obtain ⟨_,le,_⟩ := time (Classical.choice nt)
    exact ⟨by omega,vote,fun v => (fixed T _ _).1 (good v)⟩
  · rintro ⟨alt,fit,vote,good⟩
    obtain ⟨time,code⟩ := ok.mp ⟨vote,fun v => (fixed T _ _).2 ⟨alt,good v⟩⟩
    refine ⟨fun t => ?_,code⟩
    obtain ⟨j,le,hit⟩ := time t
    exact ⟨j,by omega,hit⟩

theorem serial (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) (p : Bool)
    (f : Maps V M) (ticks due : Nat) (K : Type) :
    (∃ backup, works n z p backup AfterDeparture.schedule f ticks due K) ↔
      duration n z p + ticks + 3 ≤ due ∧ coordinated (read f) yes K := by
  obtain ⟨backup,h⟩ := installed n z band p
  obtain ⟨build,need⟩ := h V M Bool AfterDeparture.schedule f ticks due K
  rw [← AfterDeparture.deadline]
  exact ⟨need,fun ready => ⟨_,build ready⟩⟩

end JointDecision.Reports
