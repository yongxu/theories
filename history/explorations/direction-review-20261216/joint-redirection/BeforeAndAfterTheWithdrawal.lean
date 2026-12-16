import BringBackTheFormerPartner

/-! The actual requests may arrive after one more successful encounter. On the route without a withdrawal the two uninformed sites are already forced into opposite directions. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

open TwoWorlds

def occur (other drop : Bool) : Script M :=
  prior ++ (if other then aFirst else cFirst) ++
    if drop then [if other then (c,f) else (a,h)] else []

theorem laterMaterial (other drop : Bool) :
    Live source (occur other drop) ∧
    run source (occur other drop) =
      (if drop then id else insert v) (if other then whenA else whenC) := by
  have all : Live source prior := by
    have desc : prior = making ++ [(a,h),(e,d),(h,g),(key 3,g),(key 3,g),(h,key 3),(h,key 3)] := by decide
    rw [desc,live_append]
    exact ⟨encountered.1,by simp only [Live];decide⟩
  unfold occur
  rw [live_append,live_append,Composite.append,Composite.append]
  refine ⟨⟨⟨all,?_⟩,?_⟩,?_⟩
  · cases other
    · exact otherOrders.2.1
    exact lostA.1
  · cases other <;> cases drop <;> simp only [Bool.false_eq_true,if_false,if_true,Live] <;> decide
  cases other <;> cases drop <;> decide

/-- At handoff all *other* sites can report, including all sites
that have evidence of the latest event. Only an actual participant
may initiate. We require a safe test if v is present. On the
withdrawn branch no restriction is used in this lower bound. -/
def atScene (L : Script M) (send : Proposal → Prop) (higher : Proposal → Proposal → Prop) :=
  let t := run source L
  v ∈ t → chosen (t.erase v) send higher

theorem inRealTime {Q : Type*} (read : M → Script M → Q)
    (issue : Proposal → Q → Prop) (atF : locally f (read f)) (atH : locally h (read h))
    {higher : Proposal → Proposal → Prop} (priority : ∀ p q, higher p q → ¬higher q p) :
    ¬∀ other drop, let L := occur other drop
      atScene L (fun p => issue p (read p.1 L)) higher := by
  intro all
  have force (other : Bool) :
      chosen (if other then whenA else whenC)
        (fun p => issue p (read p.1 (occur other false))) higher := by
    have win := all other false
    dsimp only [atScene] at win
    rw [(laterMaterial other false).2] at win
    simp only [Bool.false_eq_true,if_false,mem_insert_self,true_implies] at win
    cases other
    · simpa only [Bool.false_eq_true,if_false,whenC,insert_erase (show v ∈ afterBoth by decide)] using win
    simpa only [if_true,whenA,insert_erase (show v ∈ withoutA by decide)] using win
  apply noRank read issue atF atH priority
  constructor
  · simpa only [occur,Bool.false_eq_true,if_false,List.append_nil] using force false
  simpa only [occur,Bool.false_eq_true,if_false,if_true,List.append_nil] using force true

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
