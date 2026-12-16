import UseSignal
import SavedStarts

/-!
The archived scheduler issued a command before testing, even with the
desired relay already selected. The intervention below permits either
relay, reuse of the current position, and branching on a raw contact.

Start with three archives using the identity reference. Then vary the
physical history without varying the visible prefix (fromAssay, common),
account for the overwritten contact (keepAddress), characterize everything
recoverable (answerableIff), and finally vary the reference itself (withCell).
The stock report in fullRecord was already decoded at the cut. A later
reader must interpret raw fields in that same convention.
-/
namespace ContactChoice

open RecipeNative RecipeSaved
open Dao.Core.Observation
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

abbrev failed := mismatch_identity_learned_s18
abbrev oldError := old_report_error_identity_learned_s18
abbrev flipped := mode_dependent_transducer_s18

def preparation : List Event :=
  [.assemble, .force false, .contact false, .recordReference false, .bindRow false,
   .force true, .contact true, .recordReference true, .bindRow true, .readiness,
   .activate, .fullContact, .decode, .fullWrite, .filterFull, .reviseApplication,
   .choose, .commit]

/-- Reconstruct the three saved states at the cut, including their actual
parents, not just their responses. -/
theorem reached :
    parent_false_dependence = CalibrationRevision.oldReportErrorParent ∧
    run (entrance CalibrationRevision.mismatchParent mismatch_identity_learned_config)
        preparation = failed ∧
    run (entrance CalibrationRevision.oldReportErrorParent old_report_error_identity_learned_config)
        preparation = oldError ∧
    run (entrance CalibrationRevision.positiveParent mode_dependent_transducer_config)
        preparation = flipped := by decide

def sample : List State := [failed, oldError, flipped]

/-- Did the shipment arrive? What would the physical weak test at 1 give? -/
def answer (s : State) : Bool × Bool :=
  (s.body.stocks.load == 10, s.parent.config.weak.one)

/-- The unencoded truth is never passed to the policy. -/
def reply (s : State) (r : Bool) : Bool :=
  s.useMap.read (s.parent.config.weak.get r)

/-- Only used from a cut (or first probe) with the relay at 1. -/
def turn (r : Bool) : List Event := if r then [] else [.command false]
def probe (s : State) (r : Bool) : State :=
  run s (turn r ++ [.challenge, .weakContact])

/-- Each probe is a real paid sequence from a saved state. The carrier of
the result is an existing contact containing the address and the raw reply. -/
theorem probes :
    (∀ s ∈ sample, s.body.relay = true ∧ s.body.held = false ∧ s.body.pending = none ∧
      s.body.account.fuel = 95715 ∧ s.body.fullRecord = some ⟨1, true, false⟩ ∧
      s.parent.config.weak.zero = false ∧
      ∀ r, (probe s r).body.contact = some ⟨1, r, reply s r⟩ ∧
        (probe s r).body.account.fuel = if r then 61737 else 44205) ∧
    (reply failed true, reply failed false) = (true, false) ∧
    (reply oldError true, reply oldError false) = (false, false) ∧
    (reply flipped true, reply flipped false) = (false, true) := by decide

/- Finite adaptive rules with free memory. A read costs the challenge and
contact, plus one command if the chosen relay differs. Prices are obtained
from the original tariff at the common live size. -/
def command := RemainingDependency.tariff oldError.body.account 1 60 2 16384 0
def reading := command + RemainingDependency.tariff oldError.body.account 0 60 2 16384 0

inductive Plan (A : Type) where
  | stop (out : A)
  | ask (r : Bool) (next : Bool → Plan A)

def Plan.output {A : Type} : Plan A → (Bool → Bool) → A
  | .stop a, _ => a
  | .ask r next, w => (next (w r)).output w

def Plan.bill {A : Type} : Plan A → (Bool → Bool) → Bool → Nat
  | .stop _, _, _ => 0
  | .ask r next, w, current =>
    reading + (if r = current then 0 else command) + (next (w r)).bill w r

/-- A differing answer requires visiting the setting on which replies
differ. Charge the first such visit, including at least one necessary move. -/
private theorem visit (q : Bool) {u v : Bool → Bool}
    (same : ∀ r, r ≠ q → u r = v r)
    {A : Type} (p : Plan A) (current : Bool) (split : p.output u ≠ p.output v) :
    reading + (if q = current then 0 else command) ≤ p.bill u current := by
  induction p generalizing current with
  | stop => exact False.elim (split rfl)
  | ask r next ih =>
    simp only [Plan.bill]
    by_cases h : r = q
    · subst r; exact Nat.le_add_right _ _
    simp only [Plan.output, ← same r h] at split
    have bound := ih (u r) r split
    rw [if_neg (Ne.symm h)] at bound
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.le_trans _ bound
    split <;> omega

def Correct (p : Plan (Bool × Bool)) := ∀ s ∈ sample, p.output (reply s) = answer s

/-- On the old-error history both settings must be visited. Starting at 0
requires a second move back to 1. -/
theorem price (p : Plan (Bool × Bool)) (right : Correct p) :
    (match p with
      | .ask false _ => 103020
      | _ => 85488) ≤ p.bill (reply oldError) true := by
  have m : p.output (reply oldError) ≠ p.output (reply failed) := by
    rw [right oldError (by simp [sample]), right failed (by simp [sample])]
    decide
  have f : p.output (reply oldError) ≠ p.output (reply flipped) := by
    rw [right oldError (by simp [sample]), right flipped (by simp [sample])]
    decide
  cases p with
  | stop => exact False.elim (f rfl)
  | ask r next =>
    cases r
    · have v := visit true (u := reply oldError) (v := reply failed)
        (by intro i h; cases i <;> first | rfl | contradiction)
        (next (reply oldError false)) false m
      change 103020 ≤ (reading + command) + (next _).bill _ false
      exact Nat.add_le_add_left v _
    · have v := visit false (u := reply oldError) (v := reply flipped)
        (by intro i h; cases i <;> first | rfl | contradiction)
        (next (reply oldError true)) true f
      change 85488 ≤ (reading + 0) + (next _).bill _ true
      exact Nat.add_le_add_left v _

def choose : Plan (Bool × Bool) :=
  .ask true fun b =>
    if b then .stop (false, true) else .ask false fun c => .stop (c, c)

/-- Run on the actual device. Only the current contact is used. -/
def finish (s : State) : State :=
  let a := probe s true
  match a.body.contact with
  | some x => if x.response then a else probe a false
  | none => a

def report (d : RemainingDependency.Datum) : Bool × Bool :=
  if d.relay then (false, true) else (d.response, d.response)

theorem attained :
    Correct choose ∧ choose.bill (reply oldError) true = 85488 ∧
    ∀ s ∈ sample,
      let t := finish s
      choose.bill (reply s) true ≤ 85488 ∧
      t.body.account.fuel + choose.bill (reply s) true = s.body.account.fuel ∧
      t.body.contact.map report = some (answer s) ∧
      t.body.stocks = s.body.stocks ∧
      step t .retain = t ∧ t.body.retained = false := by
  unfold Correct
  decide

/-- Selecting an inverse under the actual channel is possible after this
intervention and was impossible from the original weak contact alone.
All three use the identity table to interpret the full-contact bit,
even on the path where the physical signal is reversed. -/
def reader (q : State → Option RemainingDependency.Datum) :=
  Response.Shared (fun s => s ∈ sample) q (fun s t => RecipeGrounding.Recovers s.useMap.read t)

theorem opens :
    ¬ reader (fun s => (probe s true).body.contact) ∧
    reader (fun s => (finish s).body.contact) := by
  let delivered := fun s : State => (answer s).1
  have raw : ∀ s ∈ sample, (false : Bool) = s.useMap.read (delivered s) := by decide
  have sep : ∀ s ∈ sample, s.useMap.read false ≠ s.useMap.read true := by decide
  have bridge (q : State → Option RemainingDependency.Datum) :=
    UseSignal.actualIff (fun s => s ∈ sample) q (fun s => s.useMap.read)
      delivered (fun _ => false) raw sep
  constructor
  · intro possible
    obtain ⟨d, reads⟩ := (bridge _).mpr possible
    have left := reads oldError (by decide)
    have right := reads flipped (by decide)
    have e : (probe oldError true).body.contact = (probe flipped true).body.contact := by decide
    change d (probe oldError true).body.contact = false at left
    change d (probe flipped true).body.contact = true at right
    rw [e, right] at left
    contradiction
  · apply (bridge _).mp
    refine ⟨fun z => ((z.map report).getD (false, false)).1, ?_⟩
    intro s hs
    exact congrArg (fun z => (z.getD (false, false)).1) (attained.2.2 s hs).2.2.1

/- Vary the three physical facts independently. The weak tests at 0 and
1 give z and w. The shipment arrives iff d. Set the old faults so the
first reports are 0 and 1. At use time the channel maps d to 0. -/
def original (z d w : Bool) : RemainingDependency.Config :=
  {weak := ⟨z,w⟩, full := ⟨false,d⟩, channels :=
    ⟨if z then .flip else .faithful, if w then .faithful else .flip⟩}

def parent (z d w : Bool) : RemainingDependency.State :=
  { (if d then parent_law_01_learned else parent_false_dependence) with config := original z d w }

def start (z d w : Bool) : State :=
  entrance (parent z d w)
    (if d then mode_dependent_transducer_config else mismatch_identity_learned_config)

def world (z d w : Bool) : State :=
  { (if d then flipped else oldError) with parent := parent z d w }

theorem fromAssay (z d w : Bool) :
    RemainingDependency.continuation (RemainingDependency.entrance (original z d w)) = parent z d w ∧
    run (start z d w) preparation = world z d w := by
  cases z <;> cases d <;> cases w <;> decide

/-- No access to the physical stocks, transmission laws or pending bit.
Include controls and accounts even if the old policy did not consult them. -/
def visible (s : State) :=
  (s.parent.ancestor, {s.parent.body with stocks := {}},
    {s.body with stocks := {}, pending := none}, s.recipe, s.referenceFormation)

theorem originals :
    world false false true = failed ∧ world false false false = oldError ∧
    world false true true = flipped := by decide

/-- All eight triples reach this decision with the same records, from the
entrance to calibration through commitment inclusive. This does not
assert equality of the hidden stocks or of the earlier assays. -/
theorem common (z d w : Bool) :
    let s := world z d w
    (preparation.scanl step (start z d w)).map visible =
      (preparation.scanl step (start false false false)).map visible ∧
    s.parent.body.retained = true ∧ s.body.relay = true ∧ s.body.activation = some true ∧
    s.body.account.fuel = 95715 ∧ s.body.fullRecord = some ⟨1, true, false⟩ ∧
    answer s = (d,w) ∧ s.parent.config.weak.zero = z ∧
    s.useMap.read false ≠ s.useMap.read true ∧ s.useMap.read d = false ∧
    reply s false = (d != z) ∧ reply s true = (d != w) := by
  cases z <;> cases d <;> cases w <;> exact ⟨rfl, by decide⟩

/-- Pay to run the old decoder after the first contact. The last address
it looked up retains that raw response when the next probe overwrites
contact. No new register is supplied. -/
def recheck (s : State) : State :=
  probe (step (probe s true) .decode) false

/-- The two single-question lower bounds already follow on the three
original histories. A plan returns one bit and may use free memory. -/
theorem singlePrice (p : Plan Bool) :
    ((∀ s ∈ sample, p.output (reply s) = (answer s).1) →
      51510 ≤ p.bill (reply oldError) true) ∧
    ((∀ s ∈ sample, p.output (reply s) = ((answer s).1 != (answer s).2)) →
      33978 ≤ p.bill (reply oldError) true) := by
  constructor
  · intro ok
    apply visit false (u := reply oldError) (v := reply flipped)
      (by intro i h; cases i <;> first | rfl | contradiction) p true
    rw [ok oldError (by decide), ok flipped (by decide)]
    decide
  · intro ok
    apply visit true (u := reply oldError) (v := reply failed)
      (by intro i h; cases i <;> first | rfl | contradiction) p true
    rw [ok oldError (by decide), ok failed (by decide)]
    decide

/-- Actual single tests and the combined test, including the read that
saves an address. Stock and reading the stock are separate. -/
theorem paid (z d w : Bool) :
    let s := world z d w
    let t := recheck s
    (probe s true).body.contact = some ⟨1, true, d != w⟩ ∧
    (probe s true).body.account.fuel = 61737 ∧
    (probe s false).body.contact = some ⟨1, false, d != z⟩ ∧
    (probe s false).body.account.fuel = 44205 ∧
    t.body.fullRecord = some ⟨1, true, false⟩ ∧
    t.recipe.address = some (d != w) ∧ t.body.contact = some ⟨1, false, d != z⟩ ∧
    t.body.account.fuel = 9081 ∧ t.body.stocks = s.body.stocks ∧
    step t .retain = t ∧ t.body.retained = false := by
  cases z <;> cases d <;> cases w <;> decide

/-- Read a decoded stock report and two raw fields. These are in the same
coordinates only under the identity decoder. See aligned below. -/
def bit (s : State) : Option Bool → Bool
  | none => (s.body.fullRecord.map RemainingDependency.Datum.response).getD false
  | some false => (s.body.contact.map RemainingDependency.Datum.response).getD false
  | some true => s.recipe.address.getD false

/-- If setting 0 is known to give false, reading it settles receipt and
comparing both readings recovers the weak test. The fourth anchored
combination defeats the three-case shortcut. Omitting the address lookup
in the two-probe sequence can erase the distinction even for a reader
allowed to inspect the entire remaining public state. -/
theorem keepAddress :
    (∀ d w, let t := recheck (world false d w)
      (bit t (some false), bit t (some false) != bit t (some true)) = (d, w)) ∧
    (finish (world false true false)).body.contact = (finish failed).body.contact ∧
    answer (world false true false) ≠ answer failed ∧
    visible (probe (probe failed true) false) = visible (probe (probe oldError true) false) ∧
    (recheck failed).recipe.address ≠ (recheck oldError).recipe.address := by
  refine ⟨?_, rfl, by decide, rfl, by decide⟩
  intro d w
  obtain ⟨_,_,_,_,_,a,c,_⟩ := paid false d w
  simp only [bit, a, c]
  cases d <;> cases w <;> decide

/-- No reliable setting. The simultaneous reversal produces the same
responses even to an arbitrarily adaptive sequence of tests. -/
abbrev Facts := Option Bool → Bool
def atCut (x : Facts) : State := world (x (some false)) (x none) (x (some true))

private theorem signal (x : Facts) :
    (∀ r, reply (atCut x) r = (x none != x (some r))) ∧
    bit (recheck (atCut x)) = (atCut x).useMap.read ∘ x ∧
    (atCut x).useMap.read false ≠ (atCut x).useMap.read true := by
  obtain ⟨_,_,_,_,_,_,_,_,h,h₀,r₀,r₁⟩ := common (x (some false)) (x none) (x (some true))
  obtain ⟨_,_,_,_,f,a,c,_⟩ := paid (x (some false)) (x none) (x (some true))
  refine ⟨fun r => ?_, ?_, h⟩
  · cases r
    · exact r₀
    · exact r₁
  · funext i
    unfold atCut
    cases i with
    | none =>
      rw [bit, f]
      exact h₀.symm
    | some r =>
      cases r
      · rw [bit, c]
        exact r₀.symm
      · rw [bit, a]
        exact r₁.symm

/-- Even with free memory no finite adaptive plan can settle more than
the paid decoder and a read of the three existing fields. -/
theorem answerableIff {A : Type} (ask : Facts → A) :
    (∃ p : Plan A, ∀ x, p.output (reply (atCut x)) = ask x) ↔
    ∀ x, ask (fun i => !(x i)) = ask x := by
  constructor
  · rintro ⟨p, ok⟩ x
    rw [← ok, ← ok x]
    have same : reply (atCut (fun i => !(x i))) = reply (atCut x) := by
      funext r
      rw [(signal _).1 r, (signal x).1 r]
      cases x none <;> cases x (some r) <;> rfl
    rw [same]
  · intro stable
    refine ⟨.ask true (fun b => .ask false (fun c =>
      .stop (ask (fun i => match i with
        | none => false | some false => c | some true => b)))), ?_⟩
    intro x
    simp only [Plan.output, (signal x).1]
    cases e : x none
    · apply congrArg ask
      funext i
      cases i with
      | none => exact e.symm
      | some i => cases i <;> simp
    · refine Eq.trans (congrArg ask ?_) (stable x)
      funext i
      cases i with
      | none => simp [e]
      | some i => cases i <;> simp

theorem viaAddress {A : Type} (ask : Facts → A)
    (ok : ∃ p : Plan A, ∀ x, p.output (reply (atCut x)) = ask x) :
    ∃ read : Facts → A, ∀ x, read (bit (recheck (atCut x))) = ask x := by
  obtain ⟨read, h⟩ := (UseSignal.relativeIff ask).mpr ((answerableIff ask).mp ok)
  refine ⟨read, fun x => ?_⟩
  rw [(signal x).2.1]
  exact h x _ (signal x).2.2

/-- With a guaranteed silent 0 setting consider *all* four combinations
of delivery and the weak response at 1. Only the probe tree is charged.
Additional physical storage and postprocessing are treated separately. -/
def Within {A : Type} (cap : Nat) (ask : Bool × Bool → A) :=
  ∃ p : Plan A, ∀ d w, let s := world false d w
    p.output (reply s) = ask (answer s) ∧ p.bill (reply s) true ≤ cap

private theorem restrict {P : State → Prop} (h : ∀ d w, P (world false d w)) :
    ∀ s ∈ sample, P s := by
  intro s hs
  simp [sample] at hs
  rcases hs with rfl | rfl | rfl
  · exact originals.1 ▸ h false true
  · exact originals.2.1 ▸ h false false
  · exact originals.2.2 ▸ h true true

theorem exactBudget (cap : Nat) :
    (Within cap (fun a => a.1 != a.2) ↔ 33978 ≤ cap) ∧
    (Within cap Prod.fst ↔ 51510 ≤ cap) ∧
    (Within cap id ↔ 85488 ≤ cap) := by
  have raiseCap {A : Type} (ask : Bool × Bool → A) (n : Nat)
      (le : n ≤ cap) (p : Plan A)
      (ok : ∀ d w, let s := world false d w
        p.output (reply s) = ask (answer s) ∧ p.bill (reply s) true ≤ n) :
      Within cap ask := by
    exact ⟨p, fun d w => ⟨(ok d w).1, Nat.le_trans (ok d w).2 le⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨p, h⟩
    have onThree := restrict (P := fun s =>
      p.output (reply s) = ((answer s).1 != (answer s).2) ∧ p.bill (reply s) true ≤ cap) h
    exact Nat.le_trans ((singlePrice p).2 fun s hs => (onThree s hs).1)
      (onThree oldError (by decide)).2
  · intro enough
    apply raiseCap _ _ enough (.ask true fun b => .stop b)
    decide
  · rintro ⟨p, h⟩
    have onThree := restrict (P := fun s =>
      p.output (reply s) = (answer s).1 ∧ p.bill (reply s) true ≤ cap) h
    exact Nat.le_trans ((singlePrice p).1 fun s hs => (onThree s hs).1)
      (onThree oldError (by decide)).2
  · intro enough
    apply raiseCap _ _ enough (.ask false fun b => .stop b)
    decide
  · rintro ⟨p, h⟩
    have onThree := restrict (P := fun s =>
      p.output (reply s) = answer s ∧ p.bill (reply s) true ≤ cap) h
    have lower := price p (fun s hs => (onThree s hs).1)
    have le := Nat.le_trans lower (onThree oldError (by decide)).2
    split at le <;> omega
  · intro enough
    apply raiseCap _ _ enough (.ask true fun b => .ask false fun c => .stop (c, c != b))
    decide

def upkeep := RemainingDependency.tariff oldError.body.account 1 60 0 (1024 * 60) 0

/-- Any nonconstant plan must probe at its root. Even the cheapest such
probe precludes the old retention charge on this budget and menu. -/
theorem retention {A : Type} (p : Plan A) (u v : Bool → Bool)
    (split : p.output u ≠ p.output v) :
    upkeep = 62584 ∧
    (∀ r, 95715 + 847 ≤ p.bill r true + upkeep) ∧
    ∀ z d w, let s := world z d w
      (step s .retain).body.retained = true ∧
      (step s .retain).body.account.fuel = 33131 ∧
      step (probe s true) .retain = probe s true ∧
      (probe s true).body.retained = false := by
  refine ⟨by decide, ?_, ?_⟩
  · intro r
    cases p with
    | stop => exact False.elim (split rfl)
    | ask q next =>
      have h : 95715 + 847 = reading + upkeep := by decide
      rw [h, Plan.bill]
      omega
  · intro z d w
    cases z <;> cases d <;> cases w <;> decide

/- The stock report was already translated at the cut. The new address
and last contact are raw. Cover the other possible reference table too. -/
def invertedSetup (d : Bool) : Config :=
  {mismatch_identity_learned_config with
   referenceMap := ⟨true, false⟩, initialUseMap := ⟨!d, d⟩}

def inverted (z d w : Bool) : State :=
  let s := world z d w
  {s with
    config := invertedSetup d, useMap := ⟨!d, d⟩,
    recipe := {s.recipe with wires := ⟨some true, some false⟩, address := some true}}

theorem invertedReached (z d w : Bool) :
    let init := fun a b c => entrance (parent a b c) (invertedSetup b)
    run (init z d w) preparation = inverted z d w ∧
    (preparation.scanl step (init z d w)).map visible =
      (preparation.scanl step (init false false false)).map visible := by
  cases z <;> cases d <;> cases w <;> exact ⟨by decide, rfl⟩

/-- The inverted convention includes actual archived cuts as well. -/
theorem invertedOriginals :
    inverted false false true = mismatch_inversion_learned_s18 ∧
    inverted false false false = old_report_error_inversion_learned_s18 := by decide

/-- The recipient is allowed to read one existing cell of the calibration
table. Logical comparison is external. No second machine lookup is billed. -/
def aligned (t : State) : Facts
  | none => bit t none
  | some i => bit t (some i) != t.recipe.wires.zero.getD false

def setup (b z d w : Bool) := if b then inverted z d w else world z d w

private theorem threeBits (x y : Facts) :
    (∀ i, x i = y i) ↔ x none = y none ∧
      x (some false) = y (some false) ∧ x (some true) = y (some true) := by
  refine ⟨fun h => ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨a,b,c⟩ (_|(_|_))
  · exact a
  · exact b
  · exact c

theorem sameScale (b z d w : Bool) :
    let s := setup b z d w
    let t := recheck s
    answer s = (d,w) ∧ s.parent.config.weak.zero = z ∧
    s.body.account.fuel = 95715 ∧ t.body.account.fuel = 9081 ∧
    t.body.fullRecord = some ⟨1, true, false⟩ ∧ t.recipe.wires.zero = some b ∧
    t.recipe.address = some ((d != w) != b) ∧
    t.body.contact = some ⟨1, false, (d != z) != b⟩ ∧
    t.body.retained = false ∧ step t .retain = t ∧
    ∀ i, aligned t i = bit (recheck (world z d w)) i := by
  simp only [threeBits]
  cases b <;> cases z <;> cases d <;> cases w <;> decide

/-- Every fact an adaptive plan can determine on these two families is
recoverable from these fields at that moment. No survival through
shutdown, cost optimality for the internal scheduler, or durable storage
of this reading is assumed. -/
theorem withCell {A : Type} (ask : Facts → A)
    (ok : ∃ plan : Bool → Plan A, ∀ b x,
      (plan b).output (reply (setup b (x (some false)) (x none) (x (some true)))) = ask x) :
    ∃ read : Facts → A, ∀ b x,
      read (aligned (recheck (setup b (x (some false)) (x none) (x (some true))))) = ask x := by
  obtain ⟨p, ok⟩ := ok
  obtain ⟨read, h⟩ := viaAddress ask ⟨p false, ok false⟩
  refine ⟨read, fun b x => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := sameScale b (x (some false)) (x none) (x (some true))
  exact (congrArg read (funext e)).trans (h x)

def hideWires (s : State) :=
  visible {s with recipe := {s.recipe with wires := ⟨none,none⟩}}

/-- The comparison is for a later recipient of the final state, not
someone who remembers the earlier calibration. Here even z is fixed. -/
theorem lostScale :
    let a := inverted false false false
    let b := world false true false
    hideWires (recheck a) = hideWires (recheck b) ∧
    (∀ i, bit (recheck a) i = bit (recheck b) i) ∧
    answer a = (false,false) ∧ answer b = (true,false) ∧
    aligned (recheck a) (some true) ≠ aligned (recheck b) (some true) := by
  simp only [threeBits]
  exact ⟨rfl, by decide⟩

#print axioms reached
#print axioms probes
#print axioms price
#print axioms attained
#print axioms opens
#print axioms fromAssay
#print axioms originals
#print axioms common
#print axioms singlePrice
#print axioms exactBudget
#print axioms retention
#print axioms paid
#print axioms keepAddress
#print axioms answerableIff
#print axioms viaAddress

#print axioms invertedReached
#print axioms invertedOriginals
#print axioms sameScale
#print axioms withCell
#print axioms lostScale

end ContactChoice
