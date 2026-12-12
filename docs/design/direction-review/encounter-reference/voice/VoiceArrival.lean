import VoiceHandoff
import VoicePause

/-! Who has the closing lamp reading by their own decision?
Use the two actual opening trials. Ordinary F would already imply eligibility.
The archive has no power to authorize a visit or compel an offer. -/

namespace VoiceArrival

open VoiceReturn VoiceHandoff VoicePause

def site (p q keep : Bool) : Place :=
  let x := opening p q
  ⟨close x keep, (trial x keep false).reader⟩

theorem qualified (p q k : Bool) :
    let s := site p q k
    Live s ∧ s.cash = 1 ∧ lit s.lines = k ∧ ready true s = k := by
  have h := opened p q
  have proof := isolate h k false
  have lamp : lit (close (opening p q) k) = k := (aVisit (bVisit h).1 k).2.1
  have cash : (site p q k).cash = 1 := congrArg Row.reader proof.2.2
  refine ⟨⟨_,proof.1⟩,cash,lamp,?_⟩
  change ready true (site p q k) = k
  unfold ready
  rw [cash]
  exact lamp

inductive Person where
  | proposer | signer
  deriving BEq

/-- One receiver, one cutoff. Both channels carry the same closing sample.
An observation made after the decision cannot be used retroactively. -/
structure Access where
  observer : Person
  recipient : Person
  directAt : Option Nat
  deliveredAt : Nat
  cutoff : Nat

def seen (a : Access) :=
  a.directAt.any (fun t => decide (t ≤ a.cutoff)) ||
    ((a.observer == a.recipient) && decide (a.deliveredAt ≤ a.cutoff))

-- Read by 1, decide immediately afterwards. A late copy cannot invalidate
-- an earlier direct sample. The signer does not receive B's copy.
#guard seen ⟨.proposer, .proposer, none, 1, 1⟩
#guard !seen ⟨.signer, .proposer, none, 1, 1⟩
#guard !seen ⟨.proposer, .signer, none, 1, 1⟩
#guard seen ⟨.signer, .signer, none, 1, 1⟩
#guard !seen ⟨.proposer, .proposer, none, 2, 1⟩
#guard seen ⟨.proposer, .proposer, some 0, 2, 1⟩
#guard !seen ⟨.proposer, .proposer, some 2, 2, 1⟩

def view (a : Access) (s : Place) : Option Bool :=
  if seen a then some (lit s.lines) else none

/-- Same old record in both histories, and routing independent of the
lamp. Knowing whether one qualifies includes knowing the negative case. -/
def Knows (p q k : Bool) (a : Access) :=
  ∀ other, view a (site p q other) = view a (site p q k) →
    ready true (site p q other) = ready true (site p q k)

theorem knowsIff (p q k : Bool) (a : Access) : Knows p q k a ↔ seen a = true := by
  constructor
  · intro know
    cases h : seen a
    · have eq := know (!k) (by unfold view; rw [h]; rfl)
      rw [(qualified p q (!k)).2.2.2,(qualified p q k).2.2.2] at eq
      cases k <;> exact False.elim (Bool.noConfusion eq)
    · rfl
  · intro h other eq
    unfold view at eq
    rw [h,if_pos rfl,if_pos rfl,(qualified p q other).2.2.1,(qualified p q k).2.2.1] at eq
    rw [(qualified p q other).2.2.2,(qualified p q k).2.2.2]
    exact Option.some.inj eq

/-- Exact boundary for losing selective repair when B loses the sample.
The response to silence is a policy, not an eligibility condition. -/
theorem lostIff (s : Place) (choose : Option Bool → Bool) (accept : Bool)
    (send : Bool → Bool) :
    (Can true s (choose (some (lit s.lines))) accept send ∧
      ¬ Can true s (choose none) accept send) ↔
    ready true s = true ∧ choose (some (lit s.lines)) = true ∧ choose none = false ∧
      accept = true ∧ send false ≠ send true := by
  constructor
  · rintro ⟨yes,miss⟩
    obtain ⟨r,o,y,d⟩ := (conditions ..).mp yes
    refine ⟨r,o,?_,y,d⟩
    cases e : choose none
    · rfl
    · exact False.elim (miss ((conditions ..).mpr ⟨r,e,y,d⟩))
  · rintro ⟨r,o,n,y,d⟩
    exact ⟨(conditions ..).mpr ⟨r,o,y,d⟩,
      fun good => Bool.noConfusion (n.symm.trans ((conditions ..).mp good).2.1)⟩

/-- B can decline. A trial request without a reading is optional and
still subject to the actual eligibility check in VoicePause.meet. -/
def request (willing tryBlind : Bool) (sample : Option Bool) :=
  willing && sample.getD tryBlind

/-- On the very same eligible history, B would transmit the unmodified
job reading. B may decline to offer, A may refuse. -/
theorem follow (p q willing tryBlind accept maintain mild : Bool) (a : Access)
    (_observer : a.observer = .proposer) :
    let s := site p q true
    let offer := request willing tryBlind (view a s)
    let go := willing && (seen a || tryBlind)
    offer = go ∧ (Can true s offer accept id ↔ go = true ∧ accept = true) ∧
      ready true (advance true maintain s ⟨offer,accept,mild⟩) = (maintain || (go && accept)) := by
  obtain ⟨live,cash,lamp,r⟩ := qualified p q true
  have act : request willing tryBlind (view a (site p q true)) =
      (willing && (seen a || tryBlind)) := by
    unfold request view
    rw [lamp]
    cases seen a <;> rfl
  dsimp only
  refine ⟨act,?_,?_⟩
  · refine (conditions ..).trans ?_
    rw [r,act]
    exact ⟨fun h => ⟨h.2.1,h.2.2.1⟩,
      fun h => ⟨rfl,h.1,h.2,fun bad => Bool.noConfusion bad⟩⟩
  · rw [(transition live cash true maintain _).2.2,meet,r,act]
    cases willing && (seen a || tryBlind) <;> rfl

#print axioms qualified
#print axioms knowsIff
#print axioms lostIff
#print axioms follow

end VoiceArrival
