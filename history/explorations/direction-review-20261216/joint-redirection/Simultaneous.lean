import TimelyProof
import Joined

/-!
One clock for acquisition, voting and installation. Contact i finishes
just after the opportunity to vote at slot i (numbered from zero).
Remember past differences from the same-background reference. Later
contacts cannot change an already submitted signature.
-/
set_option autoImplicit false
namespace JointDecision.Calendar
open Division RosterRevoke OneWindow Actuation Concern.Reaction
variable {I K T : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {a b : I} {L : Division.Plan I} {v : Values I} {x : ℤ}

def localBit : View Prop := fun _ request => request

open Classical in
noncomputable def record (s : Stock I K) (a b : I) (L : Division.Plan I)
    (x : ℤ) (v : Values I) : View Prop :=
  fun k request => ∃ j, j ≤ k ∧
    play s (if request then adjust v a x else v) (L.take j) b ≠ play s v (L.take j) b

theorem reads (i : Nat) :
    reveals (record s a b L x v) i ↔
      ∃ j, j ≤ i ∧ x * influence s (L.take j) a b ≠ 0 := by
  classical
  simp [reveals,record,actual]

theorem bit (i : Nat) : reveals localBit i := by simp [reveals,localBit]

theorem realPrefix {live : I → Prop} (h : Active s live L) (i : Nat) :
    Active s live (L.take i) := by
  induction L generalizing i s with
  | nil => simp [Active]
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    cases i with
    | zero => trivial
    | succ i => exact ⟨h.1,ih h.2 i⟩

theorem required (ne : a ≠ b) (live : Active s (Division.both a b) L) (i : Nat)
    (h : reveals (record s a b L x v) i) : 0 < i ∧ gain (s a) (s b) ≠ 0 := by
  obtain ⟨j,le,nz⟩ := (reads _).mp h
  have pos : 0 < j := by
    by_contra fail
    have eq : j = 0 := by omega
    simp [eq,influence,play,spike,ne.symm] at nz
  exact ⟨by omega,(PulseEvidence.shortest ne (v := v)).mp
    ⟨_,x,realPrefix live j,PulseEvidence.distinguishes.mpr nz⟩⟩

theorem after (ne : a ≠ b) (yes : gain (s a) (s b) ≠ 0) (i : Nat) (pos : 0 < i) :
    reveals (record s a b [(a,b)] 1 v) i := by
  refine (reads _).mpr ⟨1,pos,?_⟩
  simpa [influence,play,effect,spike,ne.symm] using yes

def atSlots (w : T → List Notice) (cost due : Nat) :=
  inTime w cost due (fun _ => True) (fun k => 0 < k)

def deploy (n : Nat) (z : Pulses) (permission : Bool) (backup : Memory)
    (s : Stock I K) (a b : I) (w : T → List Notice) (due : Nat)
    (L : Division.Plan I) (x : ℤ) (f : Rule Prop) :=
  Active s (Division.both a b) L ∧
  ∀ v : Values I, delivers (JointLoss.sys 1) (others 1) (JointLoss.sys 1).root
    (JointLoss.first 1) (prior n) z (install n permission) backup due
    (signals w localBit (record s a b L x v) f)

def vote : Rule Prop := fun _ _ b => b

theorem fixed : affirmative localBit (record s a b L x v) = vote := by
  classical
  funext i k m
  by_cases eq : i = 1 <;> simp [affirmative,localBit,record,vote,eq]

/-- No preassigned clock can use a vote before the evidence reaches
the voter. Overlap with the other vote can save time, however. Only
the prefix up to the actual voting time is ever used from the plan. -/
theorem absolute (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) (p : Bool) :
    ∃ backup, ∀ (I K T : Type) [Fintype K] [DecidableEq I] [Nonempty T]
      (s : Stock I K) (a b : I), a ≠ b → ∀ (w : T → List Notice) (due : Nat),
        let ready := gain (s a) (s b) ≠ 0 ∧ atSlots w (duration n z p) due
        (ready → deploy n z p backup s a b w due [(a,b)] 1 vote) ∧
        ((∃ L x f alt, deploy n z p alt s a b w due L x f) → ready) := by
  obtain ⟨backup,_,_,ok⟩ := uniform (job := install n p)
    (anySize 1) JointPoll.liveStep (priorClosed band) (moreTime n p) (installation n z band p)
  refine ⟨backup,?_⟩
  intro I K T _ _ inhabited s a b ne w due ready
  letI : Nonempty T := inhabited
  constructor
  · rintro ⟨nz,h⟩
    refine ⟨(PulseEvidence.direct ne nz).1,fun v => (ok T due _).1 ?_⟩
    have need := earlier (x := reveals localBit)
      (y := reveals (record s a b [(a,b)] 1 v)) h (fun i _ => bit i) (after ne nz)
    have works := timely _ _ _ _ _ need
    rw [fixed] at works
    exact works
  · rintro ⟨L,x,f,alt,active,all⟩
    have h := necessary _ _ _ _ _ _ ((ok T due _).2 ⟨alt,all (fun _ => 0)⟩)
    obtain ⟨_,_,_,j,_,hit⟩ := h (Classical.choice inhabited)
    exact ⟨(required ne active j hit).2,earlier h (fun _ _ => trivial)
      (fun i v => (required ne active i v).1)⟩

end JointDecision.Calendar
