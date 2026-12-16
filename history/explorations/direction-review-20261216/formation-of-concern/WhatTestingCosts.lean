import WhenTheProbeMisleads

/-! A distinguishing experiment need not be safe to perform in place.
Test both conventions for the record of a product that remains present. -/
set_option autoImplicit false
namespace Concern.Arrangements
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096
variable {G : Type*} [Group G] [DecidableEq G]

/-- Use exactly the old register exchange, except that a duplicate which
is retained may keep its old tag instead of receiving a fresh one. -/
def exchangeAt (law : Rule G) (reset : Bool) (s : State G)
    (v : Shared.Field G) (p : Call G) (i : G) : Tag :=
  if reset = false ∧ i = p.1*p.2 ∧ enabled s p.1 p.2 ∧ i ∈ s ∧ law s p
    then v i else tick s v p.1 p.2 i

def tags (law : Rule G) (reset : Bool) (s : State G) (v : Shared.Field G) :
    Script G → Shared.Field G
  | [] => v
  | p::l => tags law reset (applyRule law s p) (exchangeAt law reset s v p) l

theorem sameTags (law : Rule G) (reset : Bool) (s : State G) (v : Shared.Field G)
    (l : Script G) (same : film law s l = film old s l) :
    tags law reset s v l = Shared.written s v l := by
  induction l generalizing s v with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    have base : applyRule old s (x,y) = step s x y := by simp [applyRule,old]
    rw [film,film,base,List.cons.injEq] at same
    have equal : exchangeAt law reset s v (x,y) = tick s v x y := by
      funext i
      rw [exchangeAt,if_neg]
      rintro ⟨_,rfl,h,r,k⟩
      exact Bool.noConfusion (k.symm.trans ((sameStep _ _ _).mp same.1 ⟨h,r⟩))
    rw [tags,Shared.written,equal,same.1]
    exact ih _ _ (same.1 ▸ same.2)

def touched : Script G → List G
  | [] => []
  | (x,y)::l => x::y::x*y::touched l

theorem outside (law : Rule G) (reset : Bool) (s : State G) (v : Shared.Field G)
    (l : Script G) (i : G) (untouched : i ∉ touched l) :
    tags law reset s v l i = v i := by
  induction l generalizing s v with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    simp only [touched,List.mem_cons,not_or] at untouched
    obtain ⟨a,b,c,h⟩ := untouched
    rw [tags,ih _ _ h]
    by_cases on : enabled s x y <;> simp [exchangeAt,tick,Shared.exchange,a,b,c,on]

/-- Restoration means *all* old registers and the stock. The experiment
may still change raw histories, timing or the wider environment. -/
def restores (law : Rule M) (l : Script M) :=
  follow (applyRule law) (now false) l = now false ∧
    ∀ reset : Bool, tags law reset (now false) (marks false) l = marks false

theorem checkReturn (law : Rule M) (l : Script M)
    (material : follow (applyRule law) (now false) l = now false)
    (localCheck : ∀ reset : Bool, ∀ i ∈ touched l,
      tags law reset (now false) (marks false) l i = marks false i) :
    restores law l := by
  refine ⟨material, fun reset => ?_⟩
  funext i
  by_cases h : i ∈ touched l
  · exact localCheck reset i h
  · exact outside _ _ _ _ _ _ h

def shortTest : Script M := [(a,e),(a,key 4),(a,e)]
def seven : Script M := [(b,d),(b,d),(w,d),(b,d),(g,b),(f,key 4),(f,key 4)]
def eight : Script M :=
  [(b,d),(b,d),(key 4,w),(key 4,w),(b,d),(g,b),(f,key 4),(f,key 4)]

theorem shortDamage :
    hits old (now false) shortTest = [true,false,true] ∧
    hits involutiveLeft (now false) shortTest = [true,true,true] ∧
    follow (applyRule old) (now false) shortTest = now false ∧
    follow (applyRule involutiveLeft) (now false) shortTest = now false ∧
    (marks false a).sent = false ∧
    (tags old true (now false) (marks false) shortTest a).sent = true := by decide

set_option maxHeartbeats 420000 in
theorem laterReturn :
    hits old (now false) seven = [true,true,false,true,true,true,true] ∧
    hits involutiveLeft (now false) seven = List.replicate 7 true ∧
    restores old seven ∧ restores involutiveLeft seven := by
  refine ⟨by decide,by decide,checkReturn _ _ (by decide) ?_,checkReturn _ _ (by decide) ?_⟩ <;>
    decide +kernel

set_option maxHeartbeats 420000 in
theorem atTheCaller :
    b*d = w ∧
    hits old (now false) eight = [true,true,false,false,true,true,true,true] ∧
    hits involutiveLeft (now false) eight = List.replicate 8 true ∧
    restores old eight ∧ restores involutiveLeft eight := by
  refine ⟨by decide,by decide,by decide,
    checkReturn _ _ (by decide) ?_,checkReturn _ _ (by decide) ?_⟩ <;> decide +kernel

/-- After either past, the caller sees the difference during the third
attempt. No additional lasting record was supplied by the experiment. -/
theorem bothCuts (law : Rule M) (h : law = old ∨ law = involutiveLeft)
    (j reset : Bool) :
    follow (applyRule law) (now j) eight = now j ∧
    tags law reset (now j) (marks j) eight = marks j ∧
    (hits law (now j) eight)[2]? = some (law (insert u (now j)) (b,g)) := by
  have ok : restores law eight := by
    rcases h with rfl | rfl
    · exact atTheCaller.2.2.2.1
    · exact atTheCaller.2.2.2.2
  have reading : (hits law (now false) eight)[2]? =
      some (law (insert u (now false)) (b,g)) := by
    rcases h with rfl | rfl <;> decide
  cases j
  · exact ⟨ok.1,ok.2 _,reading⟩
  · rw [identical.1,identical.2.1]
    exact ⟨ok.1,ok.2 _,reading⟩

end Concern.Arrangements
