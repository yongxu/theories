import AdmissionReach
import Dao.Alignment.CoAlignment

/-!
从旧准入史取得名单。每次启用后，记录第一拍到期前收到的撤销签名。
一次会期内的名单固定，来信的身份与表意视为可靠。名单规则沿用历史原件，撤销门槛来自刹车，两者可以不同。
-/
namespace RosterRevoke
open Dao.Core.Unfolding Dao.Alignment.CoAlignment
open JointPracticeContinuation AdmissionReach
open OrganizationalRuleInheritance (voters)

def capacity (s : State) := (voters s.org s.org.present).length

/-- 旧过程不能再准入时，以后任何时点送来的任何签名都不会突破当下的上限。 -/
theorem bound {s t : State} {es : List Event}
    (low : enough s.org = false) (path : run s es = some t) (ids : List Nat) :
    (voters t.org ids).length ≤ capacity s := by
  have h := forever low path
  have sub : voters t.org ids =
      (voters s.org s.org.present).filter (fun i => t.org.present.contains i && ids.contains i) := by
    unfold voters
    rw [h.1, List.filter_filter]
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨fun e => ⟨e, h.2.1 e.1, h.2.1 e.1⟩, fun e => e.1⟩
  rw [sub]
  exact List.length_filter_le _ _

def start (k : Nat) : ConstitutionalBrakeState := {
  brakeActive := false, sunsetMax := 1, ticksRemaining := 0, quorumVotes := 0,
  quorumThreshold := k, keyOutsideAiWriteClosure := true, humanAgencyPreserved := true
}

def active (k : Nat) : ConstitutionalBrakeState :=
  {start k with brakeActive := true, ticksRemaining := 1}

theorem invoke (k : Nat) : constitutionalBrakeProcess.step (start k) .invokeBrake (active k) :=
  ⟨rfl, Nat.le_refl 1, rfl⟩

def counted (s : State) (k : Nat) (ids : List Nat) : ConstitutionalBrakeState :=
  {active k with quorumVotes := (voters s.org ids).length}

def Revoke (s : State) (k : Nat) (ids : List Nat) :=
  ∃ b, constitutionalBrakeProcess.step (counted s k ids) .quorumRevoke b ∧ brakeRecover b

theorem revokeIff (s : State) (k : Nat) (ids : List Nat) :
    Revoke s k ids ↔ k ≤ (voters s.org ids).length := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h.2.1
  · intro h
    exact ⟨_, ⟨rfl,h,rfl⟩, rfl, rfl, rfl, Nat.zero_le _⟩

/-- 在原过程的启用和解除之间增加收件。none 表示已到期，在下一次启用前不再受理。
重新启用会重置已收记录。事件的选择和来源仍然外给。 -/
inductive Notice where
  | arrived (id : Nat)
  | restart
  | tick

def receive : Option (List Nat) → Notice → Option (List Nat)
  | _, .restart => some []
  | none, _ => none
  | some ids, .arrived i => some (ids ++ [i])
  | some _, .tick => none

def inbox (w : List Notice) := w.foldl receive (some [])

/-- 只有收件是新增操作。把空记录、重新启用和会期结束逐项接回旧规则。 -/
theorem clock (s : State) (k : Nat) (ids : List Nat) :
    counted s k [] = active k ∧
    constitutionalBrakeProcess.step (counted s k ids) .invokeBrake (counted s k []) ∧
    ∃ b, constitutionalBrakeProcess.step (counted s k ids) .tick b ∧ brakeRecover b ∧
      constitutionalBrakeProcess.step b .invokeBrake (counted s k []) := by
  have empty : voters s.org [] = [] := by
    unfold voters
    induction s.org.roster.eraseDups with
    | nil => rfl
    | cons i is ih =>
      rw [List.filter_cons]
      cases h : s.org.present.contains i <;> exact ih
  have fresh : counted s k [] = active k := by simp only [counted, empty]; rfl
  refine ⟨fresh,?_,⟨_,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,Nat.zero_le _⟩,?_⟩⟩
  all_goals
    rw [fresh]
    exact ⟨rfl,Nat.le_refl 1,rfl⟩

/-- 固定送达顺序，只在记录末尾问是否仍能通过表决解除。 -/
def ByVote (s : State) (k : Nat) (w : List Notice) :=
  constitutionalBrakeProcess.step (start k) .invokeBrake (counted s k []) ∧
    ∃ ids, inbox w = some ids ∧ Revoke s k ids

theorem byVoteIff (s : State) (k : Nat) (w : List Notice) :
    ByVote s k w ↔ ∃ ids, inbox w = some ids ∧ k ≤ (voters s.org ids).length := by
  constructor
  · rintro ⟨_,ids,h,ok⟩
    exact ⟨ids,h,(revokeIff _ _ _).mp ok⟩
  · rintro ⟨ids,h,ok⟩
    refine ⟨?_,ids,h,(revokeIff _ _ _).mpr ok⟩
    rw [(clock s k []).1]
    exact invoke k

def deliveries (ids : List Nat) := ids.map Notice.arrived

theorem delivered (ids : List Nat) (prior : List Nat) :
    (deliveries ids).foldl receive (some prior) = some (prior ++ ids) := by
  induction ids generalizing prior with
  | nil => simp [deliveries]
  | cons a as ih =>
    change (deliveries as).foldl receive (some (prior ++ [a])) = _
    rw [ih, List.append_assoc]
    rfl

/-- 在任意组织后续之后才启用一次。签名意愿与及时送达只讨论可能性。 -/
theorem futureIff {s : State} (low : enough s.org = false) (k : Nat) :
    (∃ es t w, run s es = some t ∧ ByVote t k w) ↔ k ≤ capacity s := by
  constructor
  · rintro ⟨_,_,w,path,can⟩
    obtain ⟨ids,_,enoughVotes⟩ := (byVoteIff _ _ _).mp can
    exact Nat.le_trans enoughVotes (bound low path ids)
  · intro h
    exact ⟨[],s,deliveries s.org.present,rfl,(byVoteIff _ _ _).mpr
      ⟨s.org.present,delivered _ [],h⟩⟩

def late := after continued [.organizational (.handoff [1,3,4,5])]

/-- 哪个前缀已有表决机会，与整段结束时还有没有机会是两问。 -/
def HadOpportunity (s : State) (k : Nat) (w : List Notice) :=
  ∃ prefixEvents tail, w = prefixEvents ++ tail ∧ ByVote s k prefixEvents

theorem missed {s : State} {k : Nat} {w : List Notice} (can : ByVote s k w) :
    HadOpportunity s k (w ++ [.tick]) ∧ ¬ ByVote s k (w ++ [.tick]) ∧
      inbox (w ++ [.tick, .restart]) = some [] := by
  have ⟨_,_,received,_⟩ := can
  refine ⟨⟨w,[.tick],rfl,can⟩,?_,?_⟩
  · rintro ⟨_,_,h,_⟩
    unfold inbox at h received
    rw [List.foldl_append,received] at h
    cases h
  · unfold inbox at received ⊢
    rw [List.foldl_append,received]
    rfl

/-- 同一批在场者和同一份签名。只把最后一次准入放在离开之前。 -/
theorem timing :
    let taught := after second (lesson [1,2,3,4,5])
    let leave := Event.organizational (.handoff [1,3,4,5])
    step taught leave = some narrowPracticed ∧
    step taught (.organizational (.enroll 3 ballot)) = some continued ∧
    step continued leave = some late ∧
    late.org.present = narrowPracticed.org.present ∧ late.methods = narrowPracticed.methods ∧
    ByVote late 2 (deliveries [1,3]) ∧ ¬ ByVote late 2 (deliveries [1,1]) ∧
    ¬ ByVote late 2 [.arrived 1, .tick, .arrived 3] ∧
    ¬ ByVote late 2 [.arrived 1, .restart, .arrived 3] ∧
    ¬ ∃ es t w, run narrowPracticed es = some t ∧ ByVote t 2 w := by
  intro taught leave
  obtain ⟨ha,hb,hc,_⟩ := lastVote
  obtain ⟨_,_,_,_,_,_,_,_,_,join,_⟩ := afterDeparture
  refine ⟨ha,join,hb,?_,?_,(byVoteIff _ _ _).mpr ⟨[1,3],rfl,?_⟩,?_,?_,?_,?_⟩
  · unfold late; rw [hc]
  · unfold late; rw [hc]
  · decide
  · rintro ⟨_,ids,he,yes⟩
    have eq : [1,1] = ids := Option.some.inj he
    subst ids
    exact (by decide : ¬2 ≤ (voters late.org [1,1]).length) ((revokeIff _ _ _).mp yes)
  · rintro ⟨_,_,he,_⟩
    cases he
  · rintro ⟨_,ids,he,yes⟩
    have eq : [3] = ids := Option.some.inj he
    subst ids
    exact (by decide : ¬2 ≤ (voters late.org [3]).length) ((revokeIff _ _ _).mp yes)
  · intro h
    exact (by decide : ¬2 ≤ capacity narrowPracticed)
      ((futureIff (s := narrowPracticed) (by decide) 2).mp h)

#print axioms bound
#print axioms invoke
#print axioms revokeIff
#print axioms clock
#print axioms byVoteIff
#print axioms delivered
#print axioms futureIff
#print axioms missed
#print axioms timing
end RosterRevoke
