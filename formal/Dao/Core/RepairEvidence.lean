import Dao.Core.Continuation
import Dao.Core.LocalRegeneration

/-!
# What needs to travel between two readers?

Both tests use the very same local update on the integer line.

* Even every future passive central reading fails to distinguish two reachable states.
  One deletion followed by one tick distinguishes them, with no change of sensor.
* In the gap-six world, two independent cuts can occur at time one. Two readers see
  individual sites **after** the cuts. If each may report only failures it can certify,
  every report is silent. Sharing the readings instead permits exact diagnosis and
  timely physical restoration. The control goal includes avoiding unnecessary writes.
  Without that extra demand a constant intervention works.

The readers, disturbance family, timing and control goal are experimental choices.
-/

namespace Dao.Core.RepairEvidence

open Dao.Core.LocalRegeneration
open Dao.Core.Observation

/-! ## Enlarging the allowed operations -/

def tick (s : State) (_ : Unit) : State := step s
def cut (s : State) (_ : Unit) : State := remove [2] s
def see (z : Bool × Bool × Bool × Bool) (s : State) : Prop := central s = z

theorem passive (n : Nat) :
    Continuation.Same tick see (run .six n) (run .seven n) := by
  apply Continuation.sameOfClosed
    (fun s t => ∃ k, s = run .six k ∧ t = run .seven k) _ _ _ _ ⟨n, rfl, rfl⟩
  · intro s t h z
    obtain ⟨k, rfl, rfl⟩ := h
    exact ⟨fun e => (sameCentral k).symm.trans e, fun e => (sameCentral k).trans e⟩
  · intro s t h _
    obtain ⟨k, rfl, rfl⟩ := h
    exact ⟨k + 1, rfl, rfl⟩

/-- A witness word consisting of one deletion and one tick. -/
theorem cutSeparates :
    ¬ Continuation.Same (Continuation.extendStep tick cut) see (run .six 1) (run .seven 1) := by
  intro h
  have wrong : central (after .seven [2] 2) = central (after .six [2] 2) :=
    (h ([.inr (), .inl ()], central (after .six [2] 2))).mp rfl
  exact Bool.noConfusion (show false = true from congrArg (fun c => c.2.1) wrong)

/-! ## Which messages would suffice in time to act? -/

set_option genInjectivity false in
/-- A disturbance may remove site 2 and, independently, the pair of supporting sites. -/
structure Damage where
  center : Bool
  supports : Bool

def cuts : Damage → List Int
  | ⟨false, false⟩ => []
  | ⟨true, false⟩ => [2]
  | ⟨false, true⟩ => [-2, 3]
  | ⟨true, true⟩ => [-2, 2, 3]

def current (d : Damage) := after .six (cuts d) 1
def first (d : Damage) := current d 2
def second (d : Damage) := current d 3
def recovers (d : Damage) : Prop := Same (step (current d)) (run .six 2)

theorem recoveryIff (d : Damage) :
    recovers d ↔ (first d || second d) = true := by
  match d with
  | ⟨false, false⟩ => exact ⟨fun _ => rfl, fun _ => sameAfterNoCut .six⟩
  | ⟨true, false⟩ => exact ⟨fun _ => rfl, fun _ => repairSix⟩
  | ⟨false, true⟩ => exact ⟨fun _ => rfl, fun _ => supportsAloneRecover⟩
  | ⟨true, true⟩ =>
    exact ⟨fun h => Bool.noConfusion (show false = true from h 0),
      fun h => Bool.noConfusion (show false = true from h)⟩

/-- A local alarm can certify only actual failures. Neither alarm can ever fire,
including on the joint failure. Any further processing sees exactly the same two bits. -/
theorem localSilence (a b : Bool → Bool)
    (ha : ∀ d, a (first d) = true → ¬ recovers d)
    (hb : ∀ d, b (second d) = true → ¬ recovers d) (d : Damage) :
    a (first d) = false ∧ b (second d) = false := by
  have silent {x : Bool} (h : x = true → False) : x = false := by
    cases x with
    | false => rfl
    | true => exact False.elim (h rfl)
  have left : ∀ x, a x = false
    | false => silent fun h => ha ⟨true, false⟩ h repairSix
    | true => silent fun h => ha ⟨false, false⟩ h (sameAfterNoCut .six)
  have right : ∀ x, b x = false
    | false => silent fun h => hb ⟨false, true⟩ h supportsAloneRecover
    | true => silent fun h => hb ⟨false, false⟩ h (sameAfterNoCut .six)
  exact ⟨left _, right _⟩

/-- Change what each of the two bits certifies. A reader can certify spontaneous
recovery exactly when its own site is present. The OR of those certificates is
complete by `recoveryIff`. No extra channel is needed. -/
theorem successReports (d : Damage) :
    ((∀ e, first e = first d → recovers e) ↔ first d = true) ∧
    ((∀ e, second e = second d → recovers e) ↔ second d = true) := by
  have bad : ¬ recovers ⟨true, true⟩ := fun h =>
    Bool.noConfusion (show false = true from h 0)
  constructor
  · constructor
    · intro h
      cases e : first d with
      | false => exact False.elim (bad (h ⟨true, true⟩ e.symm))
      | true => rfl
    · intro h e same
      apply (recoveryIff e).mpr
      rw [same, h]
      rfl
  · constructor
    · intro h
      cases e : second d with
      | false => exact False.elim (bad (h ⟨true, true⟩ e.symm))
      | true => rfl
    · intro h e same
      apply (recoveryIff e).mpr
      rw [same, h]
      cases first e <;> rfl

/-- The first reader already sees site 2. Exactly which messages from the second
reader allow a correct decision? Any alphabet works provided it separates both values. -/
theorem messageIff {Q : Type u} (m : Bool → Q) :
    (∃ decode : Bool × Q → Prop, ∀ d, recovers d ↔ decode (first d, m (second d))) ↔
    m false ≠ m true := by
  refine (readsOffIffFibers (fun d => (first d, m (second d))) recovers).trans ?_
  constructor
  · intro h e
    have wrong := (h ⟨true, true⟩ ⟨true, false⟩ (congrArg (Prod.mk false) e)).mpr repairSix
    exact Bool.noConfusion (show false = true from wrong 0)
  · intro sep d e same
    have inj : ∀ x y, m x = m y → x = y
      | false, false, _ => rfl
      | false, true, h => False.elim (sep h)
      | true, false, h => False.elim (sep h.symm)
      | true, true, _ => rfl
    have fst : first d = first e := congrArg Prod.fst same
    have snd : second d = second e := inj _ _ (congrArg Prod.snd same)
    refine (recoveryIff d).trans ?_
    rw [fst, snd]
    exact (recoveryIff e).symm

/-! ## The actual intervention -/

/-- A single write at tick 1. The old field away from site 2 is left alone. -/
def restore (s : State) : State := fun i => (i == 2) || s i

theorem restored (d : Damage) :
    Same (restore (current d)) (current ⟨false, d.supports⟩) := by
  intro i
  -- Reduce just the comparisons used here, without the general extensionality lemmas.
  have cons {a : Int} {l : List Int} : (a :: l).contains i = (i == a || l.contains i) := rfl
  cases e : (i == (2 : Int)) with
  | true =>
    have hi : i = 2 := by
      match i with
      | Int.ofNat 2 => rfl
      | Int.ofNat 0 | Int.ofNat 1 | Int.ofNat (_+3) | Int.negSucc _ =>
        exact Bool.noConfusion (show false = true from e)
    subst i
    cases d with
    | mk a b => cases b <;> rfl
  | false =>
    unfold restore
    rw [e, Bool.false_or]
    match d with
    | ⟨false, _⟩ => rfl
    | ⟨true, false⟩ =>
      change (run .six 1 i && ![2].contains i) = (run .six 1 i && ![].contains i)
      rw [cons, e, Bool.false_or]
    | ⟨true, true⟩ =>
      change (run .six 1 i && ![-2, 2, 3].contains i) = (run .six 1 i && ![-2, 3].contains i)
      rw [cons, cons (a := 2), e, Bool.false_or, cons (a := -2)]

/-- If the sole goal is recovery, an unconditional write needs no message. -/
theorem alwaysWrite (d : Damage) : Same (step (restore (current d))) (run .six 2) := by
  refine (restored d).step.trans ?_
  cases d.supports with
  | true => exact supportsAloneRecover
  | false => exact sameAfterNoCut .six

def intervene (d : Damage) (write : Bool) := if write then restore (current d) else current d
def decideWrite (x y : Bool) := !(x || y)

/-- The two readings suffice to restore the whole line while leaving every
spontaneously recovering configuration untouched. -/
theorem selectiveRepair (d : Damage) :
    let write := decideWrite (first d) (second d)
    Same (step (intervene d write)) (run .six 2) ∧ (write = false ↔ recovers d) := by
  change Same (step (intervene d (!(first d || second d)))) (run .six 2) ∧
    ((!(first d || second d)) = false ↔ recovers d)
  have iff := (recoveryIff d).symm
  cases h : first d || second d with
  | true =>
    have ok := iff.mp h
    exact ⟨ok, fun _ => ok, fun _ => rfl⟩
  | false =>
    exact ⟨alwaysWrite d, fun he => Bool.noConfusion (show true = false from he),
      fun ok => Bool.noConfusion (h.symm.trans (iff.mpr ok))⟩

/-- The first clause records the physical result on the entire field. The second
requires abstaining exactly when the field would recover unaided. -/
def Correct (d : Damage) (write : Bool) : Prop :=
  Same (step (intervene d write)) (run .six 2) ∧ (write = false ↔ recovers d)

def Selective (policy : Damage → Bool) : Prop := ∀ d, Correct d (policy d)

/-- Arbitrary joint records, even ones that hide both individual readings.
The required bit comes from the physical recovery test. -/
theorem selectiveIffDecode {Q : Type u} (record : Damage → Q) :
    (∃ f : Q → Bool, Selective fun d => f (record d)) ↔
      ∃ f : Q → Bool, ∀ d, f (record d) = decideWrite (first d) (second d) := by
  let need (d : Damage) := decideWrite (first d) (second d)
  have forced (d : Damage) (_ : True) (a : Bool) (ok : Correct d a) : a = need d := by
    have iff : a = false ↔ need d = false := ok.2.trans (selectiveRepair d).2.symm
    revert iff
    cases a <;> cases need d <;> intro iff
    · rfl
    · exact (iff.mp rfl).symm
    · exact iff.mpr rfl
    · rfl
  have bridge := Response.sharedIffDecode (fun _ => True) record Correct need id id
    forced (fun d _ => selectiveRepair d)
  constructor
  · rintro ⟨f, h⟩
    obtain ⟨g, hg⟩ := bridge.mp ⟨f, fun d _ => h d⟩
    exact ⟨g, fun d => hg d trivial⟩
  · rintro ⟨g, hg⟩
    obtain ⟨f, h⟩ := bridge.mpr ⟨g, fun d _ => hg d⟩
    exact ⟨f, fun d => h d trivial⟩

/-- With decidable message equality, the boundary for an executable intervention
coincides with the boundary for propositional decoding in `messageIff`. -/
theorem protocolIff {Q : Type u} [DecidableEq Q] (m : Bool → Q) :
    (∃ f : Bool → Q → Bool, Selective fun d => f (first d) (m (second d))) ↔
    m false ≠ m true := by
  constructor
  · rintro ⟨f, h⟩
    exact (messageIff m).mp ⟨fun p => f p.1 p.2 = false, fun d => (h d).2.symm⟩
  · intro sep
    let read (q : Q) := decide (q = m true)
    have correct : ∀ x, read (m x) = x
      | true => decide_eq_true rfl
      | false => decide_eq_false sep
    obtain ⟨f, h⟩ := (selectiveIffDecode (fun d => (first d, m (second d)))).mpr
      ⟨fun z => decideWrite z.1 (read z.2), fun d => congrArg (decideWrite (first d)) (correct _)⟩
    exact ⟨fun x y => f (x, y), h⟩

/-- No downstream decision rule on the two local certificates can do this. -/
theorem alarmsInsufficient (a b : Bool → Bool) (f : Bool → Bool → Bool)
    (ha : ∀ d, a (first d) = true → ¬ recovers d)
    (hb : ∀ d, b (second d) = true → ¬ recovers d) :
    ¬ Selective (fun d => f (a (first d)) (b (second d))) := by
  intro h
  have fixed (d : Damage) : f false false = false ↔ recovers d := by
    obtain ⟨l, r⟩ := localSilence a b ha hb d
    have k := (h d).2
    dsimp only at k
    rw [l, r] at k
    exact k
  have wrong := (fixed ⟨true, true⟩).mp ((fixed ⟨true, false⟩).mpr repairSix)
  exact Bool.noConfusion (show false = true from wrong 0)

end Dao.Core.RepairEvidence
