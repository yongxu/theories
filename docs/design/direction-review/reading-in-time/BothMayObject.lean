import PrivateStop

/-! Change when an objection can enter the encounter. Both parties
can object independently. A private signal after the last exchange
cannot reach the other party. Just before it, local increments can.
No row measurements, role labels or external arbiter in this example. -/
set_option autoImplicit false
namespace InTime.WhoActs
open JointDecision.Attempts Composite

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h : Past}

/-- Even full knowledge of the past cannot reveal a new private decision
at the opposite site. The last two arguments may be arbitrary responses. -/
theorem tooLateForBoth (d : Two G) (h : Past) (a b : Option (Plan G)) :
    ¬ ∃ x y, honors d h a b y ∧ honors d h b a x := by
  rintro ⟨_, _, right, left⟩
  obtain ⟨_, t, sent, _⟩ := senderMustWait right
  cases (senderMustWait left).1.symm.trans sent

def request (stop : Bool) : ℤ := if stop then 3 else 0

def hear {X : Type*} (a b : X) (z : ℤ) :=
  if z % 35 = 34 then some a else if z % 35 = 1 then some b else none

private theorem sameHearing {X : Type*} (a b : X) (t n : ℤ) :
    hear a b (t + n * 35) = hear a b t := by
  have h : (t + n * 35) % 35 = t % 35 := by omega
  simp only [hear, h]

/-- Neither reader sees the two requests. The incoming value is changed
by each local writer separately. On refusal no attempt is made at all. -/
theorem heardTogether {I K : Type} [Fintype K] [DecidableEq I]
    {s : Division.Stock I K} {i j : I} (ne : i ≠ j)
    (strength : Division.gain (s i) (s j) = 36) (v : Division.Values I)
    {a b : Plan G} (targets : (v i + v j = -1 ∧ restore d h a) ∨
      (v i + v j = 1 ∧ restore d h b)) (x y : Bool) :
    let before := Division.adjust (Division.adjust v i (request x)) j (request y)
    let after := Division.pass s before i j
    Division.Meets s i j ∧ hear a b (after i) = none ∧
      (if x || y then hear a b (after j) = none
       else ∃ t, hear a b (after j) = some t ∧ restore d h t) := by
  intro before after
  have left : after i = 0 + (-before i) * 35 := by
    dsimp only [after, Division.pass]
    rw [if_pos rfl, strength]
    ring
  have right : after j = (v i + v j + request x + request y) + before i * 35 := by
    have sum : before i + before j = v i + v j + request x + request y := by
      simp [before, Division.adjust, Division.spike, ne, ne.symm]
      ring
    dsimp only [after, Division.pass]
    rw [if_neg ne.symm, Division.effect, if_pos rfl, strength, ← sum]
    ring
  refine ⟨⟨ne, by rw [strength]; decide⟩, ?_, ?_⟩
  · rw [left, sameHearing]; rfl
  · rw [right, sameHearing]
    rcases targets with ⟨t, ok⟩ | ⟨t, ok⟩ <;> rw [t] <;>
      cases x <;> cases y <;> first | exact ⟨_, rfl, ok⟩ | rfl

open JointDecision.Raw.Four JointDecision.Field AtTheReceiver

/-- Same real totals and division as before. Either direction at both
steps. The observers use a fixed 35 after the publicly agreed second
contact. No numerical size needs to be supplied to the reader. -/
theorem beforeSecond (fr : d.Free) {p q : Past} (ne : p ≠ q)
    (past : h = p ∨ h = q) (w : H → ℤ) (v : Division.Values (Option J))
    (share : inherits (lastValues d p q h true w) middle v)
    {i j : Option J} (last : (i = none ∧ j = some middle) ∨ (i = some middle ∧ j = none))
    (first : Division.Plan (Option J)) (len : first.length = 1)
    (inside : internalTo i j first) (x y : Bool) :
    let s := splitAt (lastStock true) middle 2
    let u := Division.exchange s v first
    let before := Division.adjust (Division.adjust u i (request x)) j (request y)
    let after := Division.pass (rows s first) before i j
    let act := hear (restoreOne d p) (restoreOne d q)
    Division.Allowed s first ∧ Division.Meets (rows s first) i j ∧ act (after i) = none ∧
      (if x || y then act (after j) = none
       else ∃ t, act (after j) = some t ∧ restore d h t) := by
  intro s u before after act
  obtain ⟨g, opp⟩ := fromZero (goneAtD true) (lawful (lastStock true) middle 2)
  have fields : i ≠ j ∧ Division.gain (s i) (s j) = 4 ∧
      (∀ k, s i k + s j k = 0) ∧ v i + v j = lastValues d p q h true w middle := by
    rcases last with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp, g, opp, share.1⟩
    · exact ⟨by simp, (Division.swap ..).trans g, fun k => (add_comm ..).trans (opp k),
        (add_comm ..).trans share.1⟩
  obtain ⟨dif, four, opposite, amount⟩ := fields
  obtain ⟨ok, _, strength, sum⟩ := along dif opposite four.ge v first inside
  rw [four, len] at strength
  rw [amount] at sum
  refine ⟨ok, heardTogether dif strength u ?_ x y⟩
  rcases past with rfl | rfl
  · rw [firstTotal fr ne] at sum
    exact .inl ⟨sum, restores fr _⟩
  · rw [secondTotal fr ne] at sum
    exact .inr ⟨sum, restores fr _⟩

end InTime.WhoActs
