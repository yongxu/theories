import AfterTheSameHistory

/-! A new test. The original rule could be supplied to us even though
it was never exercised in this direction. Can a participant tell? -/
set_option autoImplicit false
namespace Concern.Arrangements
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096
variable {G : Type*} [Group G] [DecidableEq G]

def hits (law : Rule G) (s : State G) : Script G → List Bool
  | [] => []
  | (x,y)::l => decide (enabled s x y) :: hits law (applyRule law s (x,y)) l

theorem fromFilm (law : Rule G) (s : State G) (l : Script G)
    (same : film law s l = film old s l) : hits law s l = hits old s l := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    rw [film,film,List.cons.injEq] at same
    rw [hits,hits,same.1,ih _ (same.1 ▸ same.2)]

def trial (x y k : G) : Script G := [(x,y),(x,y),(k,x*y)]

/-- A participant sees the bit as a hit or miss, without a direct
inspection of the stock. The two first calls have to be permitted. -/
theorem trialReads (law : Rule G) (s : State G) (x y k : G)
    (on : enabled s x y) (fresh : x*y ∉ s) (here : k ∈ s)
    (interacts : k*(x*y) ≠ (x*y)*k) :
    hits law s (trial x y k) = [true,true,law (insert (x*y) s) (x,y)] := by
  have first : applyRule law s (x,y) = insert (x*y) s :=
    (production law).fresh _ _ on fresh
  have still : enabled (insert (x*y) s) x y :=
    ⟨mem_insert_of_mem on.1, mem_insert_of_mem on.2.1, on.2.2⟩
  have yes : enabled (insert (x*y) s) k (x*y) :=
    ⟨mem_insert_of_mem here, mem_insert_self .., interacts⟩
  have no : ¬ enabled s k (x*y) := fun h => fresh h.2.1
  rw [trial,hits,first,hits,hits,hits,decide_eq_true on,decide_eq_true still]
  have undo : step (insert (x*y) s) x y = s := by
    simp [step,still,Composite.flip, fresh]
  cases eq : law (insert (x*y) s) (x,y) <;> simp [applyRule,still,undo,eq,no,yes]

/-- With two initial items the first enabled call always produces
something new; a second call can change the law's *effect*, not its hit. -/
theorem twoAgree (f g : Rule G) (x y : G) (l : Script G) (small : l.length ≤ 2) :
    hits f {x,y} l = hits g {x,y} l := by
  match l with
  | [] | [_] => rfl
  | (i,j)::p::t =>
    have nil : t = [] := by simpa using small
    subst t
    have dup : ¬ repeats {x,y} (i,j) := by
      rintro ⟨act, mem⟩
      obtain ⟨a,c,n⟩ := act
      change i ∈ ({x,y} : State G) at a
      change j ∈ ({x,y} : State G) at c
      change i*j ∈ ({x,y} : State G) at mem
      have ih : i ≠ i*j := (different n).1
      have jh : j ≠ i*j := (different n).2
      have neq : i ≠ j := fun e => n (by rw [e])
      simp only [mem_insert, mem_singleton] at a c mem
      rcases a with ha | ha <;> rcases c with hc | hc <;> rcases mem with hm | hm <;> grind
    rcases p with ⟨a,c⟩
    rw [hits,hits,hits,hits,(sameStep f _ _).mpr (fun h => (dup h).elim),
      (sameStep g _ _).mpr (fun h => (dup h).elim)]
    rfl

theorem fromSource :
    hits old source (trial b h b) = [true,true,false] ∧
    hits involutiveLeft source (trial b h b) = [true,true,true] := by decide

def suggests (law : Rule M) (x y : M) :=
  hits law (now false) (trial x y (key 4)) = [true,true,true]

/-- Running the test on the actual pair exposes the relevant bit even
if the duplicate law reads the entire stock. No restoration is promised. -/
theorem direct (law : Rule M)
    (same : ∀ j, film law source (before j) = film old source (before j)) :
    suggests law b g ↔ ∃ ask, ∀ j, success law j ask := by
  rw [commonChoice law same, suggests, trialReads law _ _ _ _ (by decide)
    (by decide) (by decide) (by decide), show b*g=u by decide]
  simp

/-- A stronger design constraint: the response depends on the ordered
pair up to a simultaneous change of names, never on surrounding stock. -/
def invariant (law : Rule G) :=
  ∀ (s t : State G) (r x y : G), law s (x,y) = law t (r*x*r⁻¹,r*y*r⁻¹)

theorem indirect (law : Rule M) (rename : invariant law)
    (same : ∀ j, film law source (before j) = film old source (before j)) :
    suggests law b d ↔ ∃ ask, ∀ j, success law j ask := by
  rw [commonChoice law same, suggests, trialReads law _ _ _ _ (by decide)
    (by decide) (by decide) (by decide)]
  rw [rename _ (insert u (now false)) b, show b*b*b⁻¹=b by decide,
    show b*d*b⁻¹=g by decide]
  simp

end Concern.Arrangements
