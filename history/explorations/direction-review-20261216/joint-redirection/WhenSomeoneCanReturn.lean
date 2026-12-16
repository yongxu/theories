import BeforeTheRemainingCall
import PayingAttentionToAbsence
import CostOfWaiting

/-! If the end of the old schedule is announced, whom can we take out for one attempt and then restore? The original contact fields travel along too. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

/-- Apply exactly the two earlier calls, including the missed probe. -/
def complete := insert u (insert v (insert (key 4) stock))
def readyMark := tick (now false) (marks false) b g

theorem afterRequest (j : Bool) :
    let t := now j
    let x := key 4
    finish t 2 (talk false x) = complete ∧
    written t (marks j) (path t 2 (talk false x)) = readyMark := by
  have evidence := ((used j).2 _ (available j))
  dsimp only
  rw [evidence.2.1,evidence.2.2.2]
  have missing : ¬enabled (now j) (key 4) u := fun h => (stillMissing j).1 h.2.1
  rw [written,written,written,show tick (now j) (marks j) (key 4) u = marks j from if_neg missing,show step (now j) (key 4) u = now j from if_neg missing]
  cases j
  · exact ⟨by decide,rfl⟩
  rw [identical.1,identical.2.1]
  exact ⟨by decide,rfl⟩

/-- Products which can be suppressed by making one of their
operands temporarily absent. False stands for b, true for g. -/
def away (i : Bool) := if i then g else b
def via (i : Bool) : Finset (Call M) :=
  if i then {(u,e),(b,u),(c,key 4)} else {(u,d),(g,u),(f,key 4)}

def hit (t : State M) (p : Call M) := enabled t p.1 p.2
def next (t : State M) (p : Call M) := step t p.1 p.2

theorem listed (i : Bool) (p : Call M) :
    (hit complete p ∧ p.1*p.2 = away i) ↔ p ∈ via i := by
  obtain ⟨x,y⟩ := p
  constructor
  · rintro ⟨⟨hx,hy,ne⟩,eq⟩
    exact (by decide : ∀ i : Bool, ∀ x ∈ complete, ∀ y ∈ complete,
      x*y ≠ y*x → x*y = away i → (x,y) ∈ via i) i x hx y hy ne eq
  exact (by unfold hit; decide : ∀ i : Bool, ∀ p ∈ via i,
    hit complete p ∧ p.1*p.2 = away i) i _

theorem allWays (i : Bool) :
    ∀ p ∈ via i, next complete p = complete.erase (away i) ∧
      ¬enabled (next complete p) b g ∧
      u ∈ next complete p ∧
      ∀ q ∈ via i, next (next complete p) q = complete := by
  cases i <;> decide

/-- Exactly one call on either side of the old turn. -/
theorem allPairs (p q : Call M) :
    (both (next complete p) ∧ next (next complete p) q = complete) ↔
    ∃ i, p ∈ via i ∧ q ∈ via i := by
  constructor
  · rintro ⟨same,back⟩
    obtain ⟨i,absent⟩ : ∃ i, away i ∉ next complete p := by
      rcases ((mustPrevent _).mp same).2 with hb | hg
      · exact ⟨false,hb⟩
      exact ⟨true,hg⟩
    have present : away i ∈ complete := by cases i <;> decide
    have on : hit complete p := by
      by_contra off
      exact absent (by rw [show next complete p = complete from if_neg off];exact present)
    have prod : p.1*p.2 = away i := by
      by_contra ne
      apply absent
      unfold hit at on
      rw [next,step,if_pos on,Composite.other _ (Ne.symm ne)]
      exact present
    have came : away i ∈ next (next complete p) q := by rw [back];exact present
    have nowOn : hit (next complete p) q := by
      by_contra off
      unfold hit at off
      rw [next,step,if_neg off] at came
      exact absent came
    have qprod : q.1*q.2 = away i := by
      by_contra ne
      unfold hit at nowOn
      rw [next,step,if_pos nowOn,Composite.other _ (Ne.symm ne)] at came
      exact absent came
    have pm := (listed i p).mp ⟨on,prod⟩
    refine ⟨i,pm,(listed i q).mp ⟨enabledMore ?_ nowOn,qprod⟩⟩
    rw [(allWays i p pm).1]
    exact erase_subset _ _
  rintro ⟨i,hp,hq⟩
  obtain ⟨_,no,yes,returned⟩ := allWays i p hp
  refine ⟨(mustPrevent _).mpr ⟨yes,?_⟩,returned q hq⟩
  by_cases left : b ∈ next complete p
  · exact .inr (fun right => no ⟨left,right,by decide⟩)
  exact .inl left

def restored (p q : Call M) := written complete readyMark [p,q]

theorem returned (p q : Call M) (j : Bool) (ok : ∃ i, p ∈ via i ∧ q ∈ via i) :
    let L := p :: (remaining j ++ [q])
    run complete L = complete ∧ written complete readyMark L = restored p q := by
  have back := ((allPairs p q).mpr ok).2
  obtain ⟨i,hp,_⟩ := ok
  have no := (allWays i p hp).2.1
  obtain ⟨x,y⟩ := p
  obtain ⟨w,z⟩ := q
  change ¬enabled (step complete x y) b g at no
  cases j
  · simp only [order.2.2.1,List.cons_append,List.nil_append,run,written,
      show step (step complete x y) b g = step complete x y from if_neg no,
      show tick (step complete x y) (tick complete readyMark x y) b g = tick complete readyMark x y from if_neg no]
    exact ⟨back,rfl⟩
  exact ⟨back,rfl⟩

/-- No assumption about the intermediate material. The second
contact being shared forces the old attempt to be disabled. -/
def exactReturn (p q : Call M) :=
  ∀ j, run complete (p :: (remaining j ++ [q])) = complete

theorem exhaust (p q : Call M) :
    exactReturn p q ↔ ∃ i, p ∈ via i ∧ q ∈ via i := by
  constructor
  · intro works
    have first : run (next complete p) [q] = complete := by
      have h := works true
      rw [order.2.2.2.1] at h
      obtain ⟨x,y⟩ := p
      exact h
    have second : run (step (next complete p) b g) [q] = complete := by
      have h := works false
      rw [order.2.2.1] at h
      obtain ⟨x,y⟩ := p
      exact h
    have off := ((Concern.Pending.common_suffix_iff _ _ b g [q]).mp ⟨first,second⟩).1
    have still : u ∈ next complete p := by
      obtain ⟨x,y⟩ := p
      change ¬enabled (step complete x y) b g at off
      by_cases on : enabled complete x y
      · exact (by decide : ∀ x ∈ complete, ∀ y ∈ complete,
          ¬enabled (step complete x y) b g → u ∈ step complete x y) x on.1 y on.2.1 off
      change u ∈ step complete x y
      rw [step,if_neg on]
      decide
    apply (allPairs p q).mp
    refine ⟨?_,?_⟩
    · intro j
      cases j
      · rw [order.2.2.1,run,run,step,if_neg off]
        exact still
      rw [order.2.2.2.1]
      exact still
    obtain ⟨x,y⟩ := q
    exact first
  exact fun ok j => (returned p q j ok).1

/-- The original single shield construction is one of the covered
cases, starting at the very same cut. -/
theorem original :
    exactReturn Concern.Pending.shield Concern.Pending.shield ∧
    Concern.Pending.added = complete ∧ Concern.Pending.memory = marks false := by
  refine ⟨(exhaust ..).mpr ⟨false,by decide,by decide⟩,by decide,rfl⟩

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
