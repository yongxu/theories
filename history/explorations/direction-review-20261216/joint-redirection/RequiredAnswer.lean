import AtFirstCall

/-! Which fact must reach the next participant when the question
to be asked also varies? The origin is never an input to a reporter.
The first delivery call and each request can be seen separately. -/
set_option autoImplicit false
namespace InTime.Arrivals.Review
open Composite JointDecision.Attempts JointDecision.Hidden.Delivery Later Missing
noncomputable section
open Classical
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {E : Type v} {I V : Type}

/-- 'none' asks about the second input of the first delivery attempt.
'some e' asks about request e. Each is available only where observed. -/
def observedAt (d : Two G) (p q : Past) (w : Route) (request : E → Prop) :
    Option E → Prop
  | none => history (input d p q w) = q
  | some e => request e

def question (issue : (E → Prop) → Prop) (r : Option E → Prop) :=
  r none ↔ issue (fun e => r (some e))

def retainEarlier (issue : (E → Prop) → Prop) (w : Route) (request : E → Prop) :=
  result (decide (issue request)) w

/-- The request-dependent rule for preferring the earlier or
later partner is a supplied choice, independent of the order in
which the preceding pair of partners was brought together. -/
def accomplish (d : Two G) (p q : Past) (n : ℕ) (safe : Bool)
    (issue : (E → Prop) → Prop) (view : (Option E → Prop) → I → V)
    (allowed : (I → Prop) → Prop) :=
  possible (fun h : Route × (E → Prop) => view (observedAt d p q h.1 h.2)) allowed
    (fun h tree =>
      let z := want d powers p q (retainEarlier issue h.1 h.2)
      let s := delivered d p q h.1
      finish s n tree = z ∧ (safe = true → JointDecision.Attempts.retains z d.a s
        (JointDecision.Attempts.path s n tree)))

def diagonal (r : Option E → Prop) : Route := ⟨decide (r none),decide (r none)⟩

theorem sameMaterial (r : Option E → Prop) : carries (diagonal r) = true := by
  simp [carries,diagonal]

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem firstRead (w : Route) (s : E → Prop) :
    observedAt d p q w s none ↔ w.first = true := testInput fr ne w

theorem realizes (r : Option E → Prop) :
    observedAt d p q (diagonal r) (fun e => r (some e)) = r := by
  funext z
  cases z with
  | none => exact propext ((firstRead fr ne _ _).trans (by simp [diagonal]))
  | some => rfl

theorem desired (issue : (E → Prop) → Prop) (w : Route) (s : E → Prop) :
    retainEarlier issue w s =
    (if carries w then decide (question issue (observedAt d p q w s))
      else !decide (question issue (observedAt d p q w s))) := by
  have eq := firstRead fr ne w s
  have t : question issue (observedAt d p q w s) ↔ (w.first = true ↔ issue s) :=
    iff_congr eq Iff.rfl
  rw [propext t]
  obtain ⟨a,b⟩ := w
  by_cases h : issue s <;> cases a <;> cases b <;> simp [retainEarlier,result,carries,h]

end
end InTime.Arrivals.Review

/-! On the histories with K a working policy has to distinguish
one specified binary question. Conversely that question and a
single actual probe suffice, without any observation of K at time 0. -/
namespace InTime.Arrivals.Review
open Composite JointDecision.Attempts JointDecision.Hidden.Delivery Later Missing
noncomputable section
open Classical
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {E : Type v} {I V : Type} {n : ℕ} {safe : Bool}
    {issue : (E → Prop) → Prop} {view : (Option E → Prop) → I → V}
    {allowed : (I → Prop) → Prop}

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

/-- Test the policy on two possible origins sharing exactly the
same physical delivery. This is a proof of necessity, not a new
observation supplied to the actual participant. -/
theorem onMarked (possibleLoss : ∃ l, allowed l)
    (ok : accomplish d p q n safe issue view allowed) :
    2 ≤ n ∧ possible view allowed (fun r z => z ↔ question issue r) := by
  obtain ⟨decideOn,works⟩ := ok
  let u := givenStock d powers p q true
  have fact (r : Option E → Prop) (l : I → Prop) (valid : allowed l) :
      finish u n (decideOn (erase l (view r))) = want d powers p q (decide (question issue r)) := by
    have h := (works (diagonal r,fun e => r (some e)) l valid).1
    dsimp only at h
    rw [(outcome fr ne _).1,sameMaterial,desired fr ne,realizes fr ne,sameMaterial] at h
    exact h
  have diff : p.val ≠ q.val := fun e => ne (Subtype.ext e)
  obtain ⟨l,valid⟩ := possibleLoss
  refine ⟨necessary fr diff true _ (fact (fun _ => True) l valid),?_⟩
  refine ⟨fun z => finish u n (decideOn z) = want d powers p q true,?_⟩
  intro r k permit
  dsimp only
  rw [fact r k permit,(distinctResults fr diff).eq_iff]
  simp

theorem useAnswer (time : 2 ≤ n)
    (heardEnough : possible view allowed (fun r z => z ↔ question issue r))
    (safe : Bool) : accomplish d p q n safe issue view allowed := by
  obtain ⟨read,correct⟩ := heardEnough
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have diff : p.val ≠ q.val := fun e => ne (Subtype.ext e)
  have plan (b : Bool) := anyPair fr diff (spacedPair ne) p.property q.property b (!b) m
  choose tree good using plan
  refine ⟨fun z => tree (decide (read z)),?_⟩
  rintro ⟨w,s⟩ l valid
  dsimp only
  rw [propext (correct _ l valid),desired fr ne,(outcome fr ne w).1]
  have ok := good (decide (question issue (observedAt d p q w s))) (carries w)
  exact ⟨ok.1,fun _ => ok.2⟩

theorem actionIff (time : ℕ) (strict : Bool) (issue : (E → Prop) → Prop)
    (view : (Option E → Prop) → I → V) (loss : ∃ l, allowed l) :
    accomplish d p q time strict issue view allowed ↔
    2 ≤ time ∧ possible view allowed (fun r z => z ↔ question issue r) :=
  ⟨onMarked fr ne loss,fun h => useAnswer fr ne h.1 h.2 strict⟩

end
end InTime.Arrivals.Review
