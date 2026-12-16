import VoiceSplit

/-!
# Can one standing order cover both changes?

One job is done alone, one with the visiting reader. Both were agreed
at opening. There are three atomic visits and no additional lighting.
The participating owner must repair precisely the severe jobs, and the
reader must have the next opening. As in VoiceSplit, the solo job and the
reader's task are separate. Here the reader may share a single writing
place with the solo job: its closing lamp report then supersedes the
reader's sample. No other channel carries the sample.
-/

namespace HandoffChoice
open Dao.Core.LocalRegeneration Dao.Core.RepairEvidence
open EncounterStart EncounterSuccession VoiceReturn VoicePause
open VoiceOverlap VoiceOrder VoiceSplit

/-- The reader's sample can still be taken in the dark if the contract
does not require a separate lamp check at entry. -/
private theorem darkEntry {x : Three} {d : Bool} (h : Valid d x) (m : Bool) :
    Valid false (enter x m).lines ∧ (enter x m).paid = 1 := by
  obtain ⟨t,bill⟩ := bVisit h.1
  exact ⟨⟨t,(paused h).2.1,h.2.2⟩,congrArg List.length bill⟩

-- The sample available for decoding. The solo owner actually observes the
-- shared lamp at its closing, before any further idle time. A true keep
-- preserves the pending sample across this other use of the writing place.
def deliver (keep : Bool) (z : Pending) (j : Nat) :=
  if keep then z.sample else lit (alone (VoiceSplit.wait j z.lines)).pair

theorem carried {x : Three} (h : Valid false x) (m keep : Bool) (j : Nat) :
    deliver keep (enter x m) j = (keep && m) := by
  have y := VoiceSplit.waiting (entry h m).1 j
  have dark := signal (solo y).1.1
  cases keep
  · exact dark
  · exact (VoiceReturn.readings m).2

/-- The message as a function of the raw reading. Before and after the
joint job there is no other writer between the two cooperating visits. -/
def channel (keep : Bool) : Slot → Bool → Option Bool
  | .before | .after => some
  | .between => fun b => some (keep && b)

-- No decoder sees the grading bit m. Produce the actual note left
-- by the visits and check which functions of the second reading it realizes.
def toOwner (x : Three) (keep : Bool) (m : Bool) (i j k : Nat) : Slot → Pending
  | .before =>
    let z := enter (VoiceSplit.wait j (alone (VoiceSplit.wait i x))) m
    { z with lines := VoiceSplit.wait k z.lines }
  | .between =>
    let z := enter (VoiceSplit.wait i x) m
    { VoiceSplit.insert z j k with sample := deliver keep z j }
  | .after =>
    let z := enter (VoiceSplit.wait i x) m
    { z with lines := VoiceSplit.wait j z.lines }

def note (x : Three) (keep : Bool) (m : Bool) (i j : Nat) (s : Slot) :=
  some (toOwner x keep m i j 0 s).sample

theorem wire {x : Three} (h : Valid false x) (keep m : Bool) (i j : Nat) (s : Slot) :
    note x keep m i j s = channel keep s (second (fault m)) := by
  cases s with
  | before | after => rfl
  | between =>
    change some (deliver keep (enter (VoiceSplit.wait i x) m) j) = _
    rw [carried (VoiceSplit.waiting h i),channel,(VoiceReturn.readings m).2]

def Decodable (x : Three) (keep : Bool) (s : Slot) :=
  ∃ msg, (∀ m i j, note x keep m i j s = msg (second (fault m))) ∧ Selects msg

private theorem viaNote {x : Three} (h : Valid false x) (keep : Bool) (s : Slot) :
    Decodable x keep s ↔ Selects (channel keep s) := by
  constructor
  · rintro ⟨msg,e,k⟩
    have same (m : Bool) : channel keep s m = msg m := by
      have u := (wire h keep m 0 0 s).symm.trans (e m 0 0)
      rw [(VoiceReturn.readings m).2] at u
      exact u
    apply (distinguish _).mpr
    rw [same false,same true]
    exact (distinguish msg).mp k
  · exact fun k => ⟨channel keep s,fun m i j => wire h keep m i j s,k⟩

/-- Entry, closing and selective repair are separate obligations. The
scheduler fixes the position of the solo job before the damage is known.
The owner may use any deterministic decoding of the local bit and message. -/
def Works (x : Three) (gate keep : Bool) (s : Slot) :=
  (∀ (m : Bool) (i j k l : Nat),
    let p := lamps x m i j k l s
    (gate = true → p.1 = true) ∧ p.2 = true) ∧ Decodable x keep s

private theorem beforeLamp {x : Three} (h : Valid false x) (m : Bool) (i j k l : Nat) :
    lamps x m i j k l .before = (false,true) := by
  have a := VoiceSplit.waiting (solo (VoiceSplit.waiting h i)).1 j
  have b := VoiceSplit.waiting (darkEntry a m).1 k
  have t := VoiceSplit.waiting (lastSolo b true).1 l
  exact congrArg (fun z => (z,_)) (signal a.1) |>.trans
    (congrArg (Prod.mk false) (signal t.1))

private theorem afterDark {x : Three} (h : Valid false x) (m : Bool) (i j k l : Nat) :
    (lamps x m i j k l .after).2 = false := by
  have b := VoiceSplit.waiting (entry (VoiceSplit.waiting h i) m).1 j
  have u := VoiceSplit.waiting (lastSolo b true).1 k
  exact signal (VoiceSplit.waiting (solo u).1 l).1

/-- Exhausts all three visit orders and both contract changes. Delays
cannot change either lamp answer. There is no expiry of a retained bit. -/
theorem boundary {x : Three} (h : Valid false x) (gate keep : Bool) (s : Slot) :
    Works x gate keep s ↔
    (s = .before ∧ gate = false) ∨ (s = .between ∧ keep = true) := by
  unfold Works
  refine Iff.trans (and_congr_right (fun _ => (viaNote h keep s).trans (distinguish _))) ?_
  cases s with
  | before =>
    constructor
    · intro k
      have t := k.1 false 0 0 0 0
      rw [beforeLamp h] at t
      left
      refine ⟨rfl,?_⟩
      cases e : gate with
      | false => rfl
      | true => exact Bool.noConfusion (t.1 e)
    · rintro (⟨_,rfl⟩ | ⟨bad,_⟩)
      · refine ⟨?_,fun e => Bool.noConfusion (Option.some.inj e)⟩
        intro m i j k l
        rw [beforeLamp h]
        exact ⟨fun bad => Bool.noConfusion bad,rfl⟩
      · cases bad
  | between =>
    constructor
    · intro k
      right
      refine ⟨rfl,?_⟩
      cases keep
      · exact False.elim (k.2 rfl)
      · rfl
    · rintro (⟨bad,_⟩ | ⟨_,rfl⟩)
      · cases bad
      · refine ⟨?_,fun e => Bool.noConfusion (Option.some.inj e)⟩
        intro m i j k l
        rw [(unique h m i j k l .between).mpr rfl]
        exact ⟨fun _ => rfl,rfl⟩
  | after =>
    constructor
    · intro k
      exact Bool.noConfusion ((afterDark h false 0 0 0 0).symm.trans (k.1 false 0 0 0 0).2)
    · rintro (⟨bad,_⟩ | ⟨bad,_⟩) <;> cases bad

/-- Settle using the very same pending visit that supplies the readout.
Both options remain open, including no booking. No simultaneous double
booking is needed or claimed. -/
def Executed (z : Pending) (m : Bool) (l : Nat) :=
  let y := VoiceSplit.wait l (endJob z)
  z.paid = 1 ∧ (visit z.lines.pair (true,true)).bill.length = 2 ∧
  Valid false y ∧ Book y true false ∧ Book y false true ∧ Book y false false ∧
  Same (step (intervene (fault m) (command z m))) (Dao.Core.LocalRegeneration.run .six 2) ∧
  (command z m = false ↔ recovers (fault m))

private theorem settle {z : Pending} {d : Bool} (hz : Valid d z.lines) (pay : z.paid = 1)
    {m : Bool} (sample : z.sample = second (fault m)) (l : Nat) : Executed z m l := by
  obtain ⟨a,bill⟩ := lastSolo hz true
  have v : Valid false (endJob z) := by
    refine ⟨a.1,a.2.1,?_⟩
    change z.lines.cash - z.paid + wage .early = 1
    rw [hz.2.2,pay]
    rfl
  have u := VoiceSplit.waiting v l
  obtain ⟨ba,bc,b0,_⟩ := options u
  refine ⟨pay,bill,u,ba,bc,b0,?_⟩
  rw [command,sample]
  exact selectiveRepair _

-- At the start of the solo visit. In the last case the owner's visit
-- is already finished, although that order cannot satisfy both lamps.
def forSolo (y : Three) (m : Bool) (j k : Nat) : Slot → Three
  | .before => y
  | .between => VoiceSplit.wait j (enter y m).lines
  | .after => VoiceSplit.wait k (closeSolo (VoiceSplit.wait j (enter y m).lines) true)

/-- On each admitted order, the recorded bit actually drives the repair.
The solo job spends one light, the reader one, and the partner two.
The settlement restores the reader's advance before the next opening. -/
theorem execute {x : Three} (h : Valid false x) {gate keep : Bool} {s : Slot}
    (ok : Works x gate keep s) (m : Bool) (i j k l : Nat) :
    let y := VoiceSplit.wait i x
    let u := forSolo y m j k s
    let z := toOwner x keep m i j k s
    (visit (swap u).pair (true,false)).bill.length = 1 ∧
    some z.sample = note x keep m i j s ∧ Executed z m l := by
  have y := VoiceSplit.waiting h i
  rcases (boundary h gate keep s).mp ok with ⟨rfl,_⟩ | ⟨rfl,rfl⟩
  · obtain ⟨a,bill⟩ := solo y
    obtain ⟨b,paid⟩ := darkEntry (VoiceSplit.waiting a j) m
    exact ⟨bill,rfl,settle (z := toOwner x keep m i j k .before) (d := false) (m := m)
      (VoiceSplit.waiting b k) paid rfl l⟩
  · obtain ⟨b,paid⟩ := entry y m
    obtain ⟨a,bill⟩ := solo (VoiceSplit.waiting b j)
    exact ⟨bill,rfl,settle (z := toOwner x true m i j k .between) (d := true) (m := m)
      (VoiceSplit.waiting a k) paid rfl l⟩

/-- An available order is not an obligation to carry it out. -/
theorem possible {x : Three} (h : Valid false x) (gate keep : Bool) :
    (∃ s, Works x gate keep s) ↔ gate = false ∨ keep = true := by
  constructor
  · rintro ⟨s,k⟩
    exact ((boundary h gate keep s).mp k).imp And.right And.right
  · rintro (g|k)
    · exact ⟨.before,(boundary h _ _ _).mpr (.inl ⟨rfl,g⟩)⟩
    · exact ⟨.between,(boundary h _ _ _).mpr (.inr ⟨rfl,k⟩)⟩

/-- With a retained reading one fixed schedule covers both entry rules.
Without a second entry check another fixed schedule covers both notebooks. -/
theorem fixedCases {x : Three} (h : Valid false x) (flag : Bool) :
    Works x flag true .between ∧ Works x false flag .before :=
  ⟨(boundary h _ _ _).mpr (.inr ⟨rfl,rfl⟩),(boundary h _ _ _).mpr (.inl ⟨rfl,rfl⟩)⟩

/-- None reports that the requirements cannot be met. It does not encode
a participant's refusal or a failure to look for a suitable order. -/
def Accurate (x : Three) (gate keep : Bool) : Option Slot → Prop
  | none => ¬ ∃ s, Works x gate keep s
  | some s => Works x gate keep s

def advise (gate keep : Bool) : Option Slot :=
  if gate then (if keep then some .between else none) else some .before

theorem sufficient {x : Three} (h : Valid false x) (gate keep : Bool) :
    Accurate x gate keep (advise gate keep) := by
  cases gate
  · exact (fixedCases h keep).2
  · cases keep
    · intro e
      rcases (possible h true false).mp e with bad|bad <;> cases bad
    · exact (fixedCases h true).1

private theorem forced {x : Three} (h : Valid false x) {gate keep : Bool} {o : Option Slot}
    (change : gate = true ∨ keep = false) (ok : Accurate x gate keep o) :
    o = advise gate keep := by
  cases o with
  | none =>
    change ¬ ∃ s, Works x gate keep s at ok
    cases gate
    · exact False.elim (ok ⟨_,(fixedCases h keep).2⟩)
    · cases keep
      · rfl
      · exact False.elim (ok ⟨_,(fixedCases h true).1⟩)
  | some s =>
    rcases (boundary h gate keep s).mp ok with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · rcases change with eq|bad
      · rw [eq]; rfl
      · cases bad

/-- The person choosing sees only the report. Across all contracts,
a choice that offers a workable arrangement whenever one exists and
reports impossibility otherwise must distinguish these three situations. -/
theorem three {x : Three} (h : Valid false x) {M : Type} (send : Bool → Bool → M)
    (use : M → Option Slot)
    (ok : ∀ g k, Accurate x g k (use (send g k))) :
    send false false ≠ send true true ∧ send true true ≠ send true false ∧
    send false false ≠ send true false := by
  have a : use (send false false) = some .before := forced h (.inr rfl) (ok _ _)
  have b : use (send true true) = some .between := forced h (.inl rfl) (ok _ _)
  have c : use (send true false) = none := forced h (.inl rfl) (ok _ _)
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have u := a.symm.trans ((congrArg use e).trans b)
    cases u
  · have u := b.symm.trans ((congrArg use e).trans c)
    cases u
  · have u := a.symm.trans ((congrArg use e).trans c)
    cases u

#print axioms carried
#print axioms wire
#print axioms boundary
#print axioms execute
#print axioms possible
#print axioms fixedCases
#print axioms sufficient
#print axioms three

end HandoffChoice
