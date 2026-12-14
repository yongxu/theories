import NamedAction
import Mixing

/-!
An executable choice of *one* name on a ballot. A missing first request
silences the first voter. The two clocks either start before all contacts
or at the pulse, with voting in both cases following the last contact.
-/
set_option autoImplicit false
namespace JointDecision.Reports
open Division RosterRevoke JointPoll OneWindow Actuation Concern.Reaction

variable {V M K : Type} {f : Maps V M}

def selects (f : Maps V M) (mark : Bool → M → K) :=
  ∀ h, (∃ k, ∀ i, mark i (read f i h) = k) ↔ yes h

def sign (mark : Bool → M → K) := lift (fun i m k => mark i m = k)

theorem atMostOne (mark : Bool → M → K) (v : V) (r : Profile) (i : Nat) (k l : K)
    (a : submitted f (sign mark) v r k i) (b : submitted f (sign mark) v r l i) : k = l := by
  by_cases e : i = 1 <;> simp [submitted,sign,lift,e] at a b <;>
    exact a.2.symm.trans b.2

theorem promptBy [Nonempty V] {T : Type} (w : T → List Notice) (mark : Bool → M → K)
    (ok : selects f mark) (cost due : Nat) :
    (∀ v, prompt cost due (call w f (sign mark) v)) ↔ enoughTime w cost due := by
  have slot (v : V) (r : Profile) (t : T) (j : Nat) :
      call w f (sign mark) v r t j ↔ poll late 2 (w t) j all ∧ full r :=
    ballot (fun i m k => mark i m = k) ok v r t j
  constructor
  · intro yes t
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨j,le,hit⟩ := (yes v).2 _ (fun _ => trivial) t
    exact ⟨j,le,((slot ..).mp hit).1⟩
  · intro time v
    refine ⟨fun _ _ _ _ hit => ((slot ..).mp hit).2,?_⟩
    intro r all' t
    obtain ⟨j,le,hit⟩ := time t
    exact ⟨j,le,(slot ..).mpr ⟨hit,all'⟩⟩

def fixedName (n : Nat) (z : Pulses) (p : Bool)
    (f : Maps V M) (mark : Bool → M → K) (ticks due : Nat) :=
  ticks ≤ due ∧ ∃ backup, ∀ v,
    delivers (JointLoss.sys 1) (others 1) (JointLoss.sys 1).root
      (JointLoss.first 1) (prior n) z (install n p) backup (due - ticks)
      (call AfterDeparture.schedule f (sign mark) v)

theorem perform [Nonempty V] (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (p : Bool) (mark : Bool → M → K) (ok : selects f mark) (ticks due : Nat) :
    fixedName n z p f mark ticks due ↔ duration n z p + ticks + 3 ≤ due := by
  obtain ⟨backup,_,_,fixed⟩ := OneWindow.uniform (job := install n p)
    (anySize 1) liveStep (priorClosed band) (moreTime n p) (installation n z band p)
  have exact' := promptBy AfterDeparture.schedule mark ok (duration n z p) (due-ticks)
  rw [AfterDeparture.deadline] at exact'
  constructor
  · rintro ⟨fit,alt,good⟩
    have := exact'.mp fun v => (fixed Bool _ _).2 ⟨alt,good v⟩
    omega
  · intro bound
    exact ⟨by omega,backup,fun v => (fixed Bool _ _).1 (exact'.mpr (by omega) v)⟩

variable {I H : Type} [Fintype H] [DecidableEq I]

def ticks (sinceInput : Bool) (P L : Plan I) :=
  if sinceInput then L.length else (P ++ L).length

def follows (n : Nat) (z : Pulses) (p : Bool)
    (s : Stock I H) (a b c : I) (P L : Plan I) (mark : Bool → Raw.Trace → K)
    (sinceInput : Bool) (due : Nat) :=
  Active s (fun _ => True) (P ++ L) ∧
  fixedName n z p (watch s a b c P L) mark (ticks sinceInput P L) due

theorem followsIff (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (p : Bool) {s : Stock I H} {a b c : I} {P L : Plan I}
    (on : Active s (fun _ => True) (P ++ L)) (mark : Bool → Raw.Trace → K)
    (ok : selects (watch s a b c P L) mark) (sinceInput : Bool) (due : Nat) :
    follows n z p s a b c P L mark sinceInput due ↔
      duration n z p + ticks sinceInput P L + 3 ≤ due := by
  rw [follows,and_iff_right on,perform n z band p mark ok]

end JointDecision.Reports
