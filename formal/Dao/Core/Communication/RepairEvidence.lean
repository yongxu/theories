import Dao.Core.Communication.LocalDependence
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.FiniteReading
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Communication.LocalRegeneration

/-!
# What needs to travel between two readers?

**Main theorem.** `protocol`: a decoder from one reader's record and the other's message achieves selective repair iff the message separates every pair sharing a record with opposite recovery outcomes.

One local update on the integer line produces the following contrasts.

* Even every future passive central reading fails to distinguish two reachable states.
  One deletion followed by one tick distinguishes them, with no change of sensor.
* In the gap-six world, two independent cuts can occur at time one. Two readers see
  individual sites **after** the cuts. If each may report only failures it can certify,
  every report is silent. Sharing the readings instead permits exact diagnosis and
  timely physical restoration. The control goal includes avoiding unnecessary writes.
  Without that extra demand a constant intervention works.

* Let every site fail independently instead. At any finite horizon, the exact set
  of inputs that need reporting is determined by single-site changes in context.
  Even the entire central history misses when the value at −2 becomes necessary.

The readers, disturbance family, timing and control goal are experimental choices.
-/

namespace Dao.Core.Communication.RepairEvidence

open Dao.Core.Communication.LocalRegeneration
open Dao.Core.Kernel
open Dao.Core.Kernel.Observation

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

/-- All combinations of the two disturbances in this model. -/
def damages : List Damage := [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

theorem memDamages (d : Damage) : d ∈ damages := by
  rcases d with ⟨a, b⟩
  cases a <;> cases b
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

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

/-! ## When does an input become necessary?

First derive the old message bound with two groups. Then lift the restriction
on erasures and ask how the required distinctions change along the orbit. -/

open Dao.Core.Communication.LocalDependence

theorem stepLocal : Local step := by
  intro i
  refine ⟨[i-2, i-1, i+1, i+2], ?_⟩
  intro x y e
  unfold step
  rw [e _ (.head _), e _ (.tail _ (.head _)), e _ (.tail _ (.tail _ (.head _))),
    e _ (.tail _ (.tail _ (.tail _ (.head _))))]

/-- Locality survives any finite evolution from a locally perturbed field. -/
theorem evolveLocal {I : Type u} {perturb : (I → Bool) → State}
    (h : Local perturb) (n : Nat) : Local (fun x => evolve (perturb x) n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact stepLocal.comp ih

/-- At tick one, a true bit leaves its group alone. -/
private def damage (x : Bool → Bool) : Damage := ⟨!(x false), !(x true)⟩

private def nextField (x : Bool → Bool) := step (current (damage x))

private theorem reportsOne {Q : Bool → Type u} (msg : ∀ i, Bool → Q i) :
    Sufficient msg nextField (run .six 2) ↔ ∀ i, msg i false ≠ msg i true := by
  have loc : Local nextField := by
    intro i
    refine ⟨[false,true], ?_⟩
    intro x y e
    unfold nextField damage
    rw [e _ (.head _), e _ (.tail _ (.head _))]
  have both (i : Bool) : Needed nextField (run .six 2) i := by
    refine ⟨fun k => k == i, fun _ => false, ?_, ?_, 0, ?_⟩
    · intro k n
      cases k <;> cases i <;> first | rfl | exact absurd rfl n
    · cases i
      · exact supportsAloneRecover
      · exact repairSix
    · exact fun h => Bool.noConfusion (show false = true from h)
  exact (sufficientIff msg loc).trans ⟨fun h i => h i (both i), fun h i _ => h i⟩

private def alphabet (Q : Type u) : Bool → Type u
  | false => ULift Bool
  | true => Q

private def reports {Q : Type u} (m : Bool → Q) : ∀ i, Bool → alphabet Q i
  | false, b => ULift.up b
  | true, b => m b

/-- At tick one the actual sites 2 and 3 read the two switches exactly. -/
private theorem readings (x : Bool → Bool) :
    first (damage x) = x false ∧ second (damage x) = x true := by
  unfold damage
  cases x false <;> cases x true <;> exact ⟨rfl, rfl⟩

/-- The first reader already sees site 2. Exactly which messages from the second
reader allow a correct decision? Any alphabet works provided it separates both values. -/
theorem messageIff {Q : Type u} (m : Bool → Q) :
    (∃ decode : Bool × Q → Prop, ∀ d, recovers d ↔ decode (first d, m (second d))) ↔
    m false ≠ m true := by
  refine (readsOffIffFibers (fun d => (first d, m (second d))) recovers).trans ?_
  have bridge : ∀ d, damage (fun i => if i then second d else first d) = d := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  constructor
  · intro h
    apply (reportsOne (reports m)).mp _ true
    intro x y eq
    apply h (damage x) (damage y)
    change (first _, m (second _)) = (first _, m (second _))
    rw [(readings x).1, (readings x).2, (readings y).1, (readings y).2,
      show x false = y false from congrArg ULift.down (eq false), show m _ = m _ from eq true]
  · intro sep d e same
    have enough := (reportsOne (reports m)).mpr (fun i => by
      cases i
      · exact fun h => Bool.noConfusion (congrArg ULift.down h)
      · exact sep)
    let bits (a : Damage) := fun i : Bool => if i then second a else first a
    have h : recovers (damage (bits d)) ↔ recovers (damage (bits e)) := by
      apply enough (bits d) (bits e)
      intro i
      cases i
      · exact congrArg ULift.up (congrArg Prod.fst same)
      · exact congrArg Prod.snd same
    exact (bridge d ▸ bridge e ▸ h : recovers d ↔ recovers e)

/-! ## Remove the grouping entirely

Every site may now be erased independently. The observations report the
surviving values, with no access to the erasure switches themselves. -/

def masked (s x : State) : State := fun i => s i && x i

def result (s : State) (n : Nat) (x : State) := evolve (masked s x) n

theorem resultLocal (s : State) (n : Nat) : Local (result s n) := by
  apply evolveLocal (perturb := masked s)
  intro i
  refine ⟨[i], fun x y e => ?_⟩
  exact congrArg (fun b => s i && b) (e i (.head _))

theorem neededLit {s : State} {n : Nat} {i : Int}
    (w : Needed (result s n) (evolve s n) i) : s i = true := by
  obtain ⟨x, y, off, ok, j, bad⟩ := w
  cases e : s i with
  | true => rfl
  | false =>
    have eq : Same (masked s y) (masked s x) := by
      intro k
      unfold masked
      by_cases h : k = i
      · subst k; rw [e]; rfl
      · rw [off k h]
    have go (m : Nat) : Same (result s m y) (result s m x) := by
      induction m with
      | zero => exact eq
      | succ _ ih => exact ih.step
    exact absurd ((go n j).trans (ok j)) bad

/-- Arbitrary starting field, erasure set and finite horizon. -/
theorem siteReportsIff {Q : Int → Type u} (msg : ∀ i, Bool → Q i) (s : State) (n : Nat) :
    Sufficient (fun i b => msg i (s i && b)) (result s n) (evolve s n) ↔
      ∀ i, Needed (result s n) (evolve s n) i → msg i false ≠ msg i true := by
  refine (sufficientIff _ (resultLocal s n)).trans ?_
  constructor <;> intro h i w <;> have eq := h i w
  · rw [neededLit w] at eq
    exact eq
  · rw [neededLit w]
    exact eq

/-- Compare the two orbits of `LocalRegeneration.sameCentral`.
At gap six site −2 becomes necessary on alternate ticks. At seven it never does.
The two witnesses agree *everywhere else*, including at sites 2 and 3. -/
theorem leftNeededIff (g : Gap) (t : Nat) :
    Needed (result (run g t) 1) (run g (t+1)) (-2) ↔ g = .six ∧ phase t = true := by
  constructor
  · intro h
    have lit := neededLit (s := run g t) (n := 1) h
    cases t with
    | zero => cases g <;> cases lit
    | succ n =>
      rw [runOrbit g n] at lit
      change g = .six ∧ (!(phase n)) = true
      cases g <;> cases e : phase n <;> rw [e] at lit <;> first | exact ⟨rfl, rfl⟩ | cases lit
  · rintro ⟨rfl,on⟩
    cases t with
    | zero => cases on
    | succ n =>
      have eq := runOrbit .six n
      change (!(phase n)) = true at on
      cases e : phase n with
      | true => rw [e] at on; cases on
      | false =>
        rw [e] at eq
        have same := eq.trans (runOne .six).symm
        refine ⟨fun i => ![2].contains i, fun i => ![-2, 2].contains i, ?_, ?_, 0, ?_⟩
        · intro k ne
          match k with
          | .negSucc 1 => exact absurd rfl ne
          | .negSucc 0 | .negSucc (_+2) | .ofNat _ => rfl
        · exact (same.remove [2]).step.trans (Same.trans repairSix same.step.symm)
        · intro h
          have wrong := (((same.remove [-2, 2]).step 0).symm.trans h).trans (same.step 0)
          exact Bool.noConfusion (show false = true from wrong)

/-- Even if all other surviving sites are reported perfectly, suppressing −2
preserves the answer exactly outside the phases in which it became necessary. -/
theorem omitLeftIff (g : Gap) (t : Nat) :
    Sufficient (fun i b => if i = -2 then false else run g t i && b)
      (result (run g t) 1) (run g (t+1)) ↔ ¬ (g = .six ∧ phase t = true) := by
  refine (siteReportsIff (Q := fun _ => Bool)
    (fun i b => if i = -2 then false else b) (run g t) 1).trans ?_
  constructor
  · exact fun h on => h (-2) ((leftNeededIff g t).mpr on) rfl
  · intro off i w
    have ne : i ≠ -2 := by
      rintro rfl
      exact off ((leftNeededIff g t).mp w)
    dsimp only
    rw [if_neg ne, if_neg ne]
    exact Bool.false_ne_true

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

/-- The decidable test for an action is derived from recovery of the whole
field and the requirement not to intervene on spontaneous recovery. -/
theorem correctIff (d : Damage) (a : Bool) :
    Correct d a ↔ a = decideWrite (first d) (second d) := by
  constructor
  · intro ok
    have iff := ok.2.trans (selectiveRepair d).2.symm
    revert iff
    cases a <;> cases decideWrite (first d) (second d) <;> intro iff
    · rfl
    · exact (iff.mp rfl).symm
    · exact iff.mpr rfl
    · rfl
  · rintro rfl
    exact selectiveRepair d

instance (d : Damage) (a : Bool) : Decidable (Correct d a) :=
  if h : a = decideWrite (first d) (second d) then .isTrue ((correctIff d a).mpr h)
  else .isFalse (fun ok => h ((correctIff d a).mp ok))

/-- Arbitrary joint records, even ones that hide both individual readings.
The required bit comes from the physical recovery test. -/
theorem selectiveIffDecode {Q : Type u} (record : Damage → Q) :
    (∃ f : Q → Bool, Selective fun d => f (record d)) ↔
      ∃ f : Q → Bool, ∀ d, f (record d) = decideWrite (first d) (second d) := by
  let need (d : Damage) := decideWrite (first d) (second d)
  have bridge := Response.sharedIffDecode (fun _ => True) record Correct need id id
    (fun d _ a => (correctIff d a).mp) (fun d _ => selectiveRepair d)
  constructor
  · rintro ⟨f, h⟩
    obtain ⟨g, hg⟩ := bridge.mp ⟨f, fun d _ => h d⟩
    exact ⟨g, fun d => hg d trivial⟩
  · rintro ⟨g, hg⟩
    obtain ⟨f, h⟩ := bridge.mpr ⟨g, fun d _ => hg d⟩
    exact ⟨f, fun d => h d trivial⟩

/-- A proposed message must distinguish spontaneous recovery from failure
whenever the existing record does not. This tests sufficiency. A restriction
on what the sender can see must be imposed on `msg` separately. -/
theorem protocol {O : Type u} [DecidableEq O] {M : Type v} [DecidableEq M]
    (record : Damage → O) (msg : Damage → M) :
    (∃ f : O × M → Bool, Selective fun d => f (record d, msg d)) ↔
    ∀ a b : Damage, record a = record b → recovers a → ¬ recovers b → msg a ≠ msg b := by
  -- The question is recovery without intervention. The required write is its negation.
  let q (d : Damage) := first d || second d
  refine (selectiveIffDecode (fun d => (record d, msg d))).trans
    (Iff.trans ?_ ((FiniteReading.extraIff damages record q msg).trans ?_))
  · constructor
    · rintro ⟨f, h⟩
      refine ⟨fun z => !(f z), fun d => ?_⟩
      exact (congrArg Bool.not (h d)).trans (Bool.not_not _)
    · rintro ⟨f, h⟩
      exact ⟨fun z => !(f z), fun d => congrArg Bool.not (h ⟨d, memDamages d⟩)⟩
  · constructor
    · intro h a b same yes no
      exact h ⟨a, memDamages a⟩ ⟨b, memDamages b⟩ same ((recoveryIff a).mp yes)
        (fun good => no ((recoveryIff b).mpr good))
    · intro h a b same yes no
      exact h a b same ((recoveryIff a).mpr yes) (fun good => no ((recoveryIff b).mp good))

/-- With decidable message equality, the boundary for an executable intervention
coincides with the boundary for propositional decoding in `messageIff`. -/
theorem protocolIff {Q : Type u} [DecidableEq Q] (m : Bool → Q) :
    (∃ f : Bool → Q → Bool, Selective fun d => f (first d) (m (second d))) ↔
    m false ≠ m true := by
  constructor
  · rintro ⟨f, h⟩
    exact (messageIff m).mp ⟨fun p => f p.1 p.2 = false, fun d => (h d).2.symm⟩
  · intro sep
    have agree := (readsOffIffFibers (fun d => (first d, m (second d))) recovers).mp
      ((messageIff m).mpr sep)
    obtain ⟨f, h⟩ := (protocol first (fun d => m (second d))).mpr
      (fun a b same yes no e => no ((agree a b (Prod.ext same e)).mp yes))
    exact ⟨fun x y => f (x, y), h⟩

/-! ## When must the first reader consult the second? -/

/-- The two actions are leave alone and write. Both the action menu and the
table are exhaustive here. An obstruction left unsplit by this reading
rules out a policy. -/
theorem selectiveIffSplits {Q : Type u} [DecidableEq Q] (read : Damage → Q) :
    (∃ f : Q → Bool, Selective fun d => f (read d)) ↔
      FiniteResponse.SplitsAll damages [false, true] Correct read := by
  have keep : FiniteResponse.KeepsAChoice damages [false, true] Correct read := by
    apply FiniteResponse.fromFullMenu
    intro _ a _ _
    cases a with
    | false => exact .head _
    | true => exact .tail _ (.head _)
  have shared := FiniteResponse.sharedIff
    (B := fun _ => True) (fun d => ⟨fun _ => memDamages d, fun _ => trivial⟩) keep
  constructor
  · rintro ⟨f, works⟩
    exact (shared.mp ⟨f, fun d _ => works d⟩).2
  · intro split
    obtain ⟨f, works⟩ := shared.mpr ⟨⟨fun _ => false⟩, split⟩
    exact ⟨f, fun d => works d trivial⟩

/-- A lit first site already settles the choice. A dark one does not. -/
theorem firstBlocked (z : Bool) :
    (FiniteResponse.ask damages [false, true] Correct first z).obstruction?.isSome = !z := by
  cases z <;> rfl

/-- If consultation leaves time to act and changes neither damage nor the
task, only the dark first reading forces a request. For recovery alone
`alwaysWrite` needs no request even there. -/
theorem askSecondIff {Q : Type u} [DecidableEq Q] (request : Bool → Bool) (m : Bool → Q) :
    (∃ f : Bool × Option Q → Bool, Selective fun d =>
      f (FiniteResponse.onDemand first (fun t => m (second t)) request d)) ↔
    m false ≠ m true ∧ request false = true := by
  refine (selectiveIffSplits _).trans
    ((FiniteResponse.onDemandIff _ _ _ _ _ _).trans (and_congr ?_ ?_))
  · refine (selectiveIffSplits _).symm.trans (Iff.trans ?_ (protocolIff m))
    exact ⟨fun ⟨f, h⟩ => ⟨fun x y => f (x, y), h⟩, fun ⟨g, h⟩ => ⟨fun p => g p.1 p.2, h⟩⟩
  · constructor
    · intro needed
      exact needed false (firstBlocked false)
    · intro dark z blocked
      rw [firstBlocked] at blocked
      cases z with
      | false => exact dark
      | true => cases blocked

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

/-- A test which erases just one live site would discard a necessary input.
Hold the phase and the reading task fixed. Site −2 is active and losing
it alone is harmless, yet knowing every other surviving value falls short. -/
theorem harmlessAlone : run .six 1 (-2) = true ∧
    Same (after .six [-2] 2) (run .six 2) ∧
    ¬ Sufficient (fun i b => if i = -2 then false else run .six 1 i && b)
        (result (run .six 1) 1) (run .six 2) := by
  refine ⟨rfl, ?_, fun ok => (omitLeftIff .six 1).mp ok ⟨rfl, rfl⟩⟩
  have intact : Same (step (remove [-2] (orbit .six false))) (orbit .six true) :=
    checked rfl (fun _ => rfl)
  exact ((runOne .six).remove [-2]).step.trans (intact.trans (runOrbit .six 1).symm)

end Dao.Core.Communication.RepairEvidence
