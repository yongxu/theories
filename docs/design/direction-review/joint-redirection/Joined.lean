import PulseEvidence

/-!
From actual changes in the contact law to a joint decision, installation
and surviving actions. The backup uses the reaction bias z and the initial
trace parameters, but is fixed before contacts, input values v or messages.
Voting begins *after* the contact plan, with all notice slots still available.
The local rule reaching the bound is the same for all these cases.
-/
set_option autoImplicit false
namespace JointDecision.Joined
open Concern.Reaction Actuation RosterRevoke
open OneWindow JointPoll PulseEvidence
open Division (Stock Values Active Plan gain)

variable {I K T : Type} [Fintype K] [DecidableEq I]

def run (n : Nat) (z : Pulses) (permission : Bool) (backup : Memory)
    (s : Stock I K) (a b : I) (w : T → List Notice) (due : Nat)
    (L : Plan I) (x : ℤ) (vote : Nat → Prop → Prop) :=
  Active s (Division.both a b) L ∧ L.length ≤ due ∧
  ∀ v : Values I, delivers (JointLoss.sys 1) (others 1) (JointLoss.sys 1).root
    (JointLoss.first 1) (prior n) z (install n permission) backup (due - L.length)
    (responds w (evidence s a b L x v) vote)

def accepts : Nat → Prop → Prop := fun _ bit => bit

/-- The branches below use arbitrary previously fixed input codes and
contact plans in the lower bound. The upper bound uses one unit, one live
contact and one local bit from each voter. Their bits need not agree. -/
theorem synthesize (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (permission : Bool) :
    ∃ backup, ∀ (I K T : Type) [Fintype K] [DecidableEq I] [Nonempty T]
      (s : Stock I K) (a b : I), a ≠ b → ∀ (w : T → List Notice) (due : Nat),
        let ready := gain (s a) (s b) ≠ 0 ∧ enoughTime w (duration n z permission + 1) due
        let pass := run n z permission backup s a b w due
        (ready → pass [(a,b)] 1 accepts) ∧
        ((∃ L x vote alt, run n z permission alt s a b w due L x vote) → ready) := by
  obtain ⟨backup,_,_,fixed⟩ := OneWindow.uniform (job := install n permission)
    (anySize 1) liveStep (priorClosed band) (moreTime n permission) (installation n z band permission)
  refine ⟨backup,?_⟩
  intro I K T _ _ nonempty s a b ne w due ready pass
  letI : Nonempty T := nonempty
  let t := Classical.choice nonempty
  constructor
  · rintro ⟨nonzero,time⟩
    obtain ⟨active,dist⟩ := direct ne nonzero
    obtain ⟨j,le,_⟩ := time t
    refine ⟨active,by simp; omega,fun v => (fixed T _ _).1 ?_⟩
    have nz := distinguishes.mp (dist v)
    constructor
    · intro r t' j' _ hit
      obtain ⟨_,one,three⟩ := (both ..).mp hit
      have h₀ : r 0 := (atOne ..).mp one
      have h₁ : r 1 := ((atThree ..).mp three).1
      intro e
      have choose : e = 0 ∨ e = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) e
      exact choose.elim (fun eq => eq.symm ▸ h₀) (fun eq => eq.symm ▸ h₁)
    · intro r all' t'
      obtain ⟨i,now,hit⟩ := time t'
      exact ⟨i,by simp;omega,(both ..).mpr
        ⟨hit,(atOne ..).mpr (all' _),(atThree ..).mpr ⟨all' _,nz⟩⟩⟩
  · rintro ⟨L,x,vote,alt,path,fits,every⟩
    let v : Values I := fun _ => 0
    have good := (fixed T _ _).2 ⟨alt,every v⟩
    obtain ⟨time,clear⟩ := (bounds w (evidence s a b L x v) _ _).mp ⟨vote,good⟩
    have nonemptyL : 0 < L.length := by
      cases L with
      | cons => simp
      | nil =>
        have nz := distinguishes.mp clear
        simp [Division.influence,Division.play,Division.spike,ne.symm] at nz
    refine ⟨(shortest ne (v := v)).mp ⟨L,x,path,clear⟩,?_⟩
    intro t'
    obtain ⟨i,h,hit⟩ := time t'
    exact ⟨i,by omega,hit⟩

end JointDecision.Joined
