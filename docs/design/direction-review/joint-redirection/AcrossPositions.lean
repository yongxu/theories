import RequiredAnswer
import Reconsider

/-! A pair of independent bits per site. Each contact is one
local update of this pair; it is not counted as two meetings.
The first coordinate carries the orientation, the other carries
the conjunction of the requested events known so far. -/
set_option autoImplicit false
namespace InTime.Arrivals.Review
open Missing Spread
noncomputable section
universe u
variable {E : Type u} {I : Type} [DecidableEq I]

def part (b : Bool) (r : Option E → Prop) (x : Option E) :=
  if x.isSome = b then r x else True

def encode (v : I → Option E → Prop) (r : Option E → Prop) (i : I) (b : Bool) :=
  allHere v (part b r) i

omit [DecidableEq I] in
theorem localStart (v : I → Option E → Prop) : respects v (encode v) := by
  intro r s i h
  funext b
  apply localBit v _ _ i
  intro e visible
  unfold part
  split
  · exact h e visible
  exact Iff.rfl

def bothAt (p : I × I) : Spread.Contact I (Bool → Bool) where
  left := p.1
  right := p.2
  apply x i b := if i = p.1 ∨ i = p.2 then x p.1 b && x p.2 b else x i b
  outside x k l r := by funext b;simp [l,r]
  localPair x y a b := by constructor <;> funext k <;> simp [a,b]

theorem oneMeeting (p : I × I) (v : I → Option E → Prop) (r : Option E → Prop) :
    (bothAt p).apply (encode v r) = encode (joinAt p v) r := by
  funext i b
  exact congrFun (Spread.carries p v (part b r)) i

theorem schedule (L : List (I × I)) (v : I → Option E → Prop) (r : Option E → Prop) :
    run (L.map bothAt) (encode v r) = encode (toDate L v) r := by
  induction L generalizing v with
  | nil => rfl
  | cons p L ih =>
    change run (L.map bothAt) ((bothAt p).apply (encode v r)) = _
    rw [oneMeeting]
    exact ih _

def read (z : I → Option (Bool → Bool)) (b : Bool) :=
  unanimous (fun i => (z i).map (fun f => f b))

variable {v : I → Option E → Prop} {L : List (I × I)}
    {allowed : (I → Prop) → Prop}

theorem gather (enough : survives L v allowed) (r : Option E → Prop)
    (l : I → Prop) (valid : allowed l) (b : Bool) :
    read (erase l (run (L.map bothAt) (encode v r))) b ↔ ∀ e, part b r e := by
  classical
  rw [schedule,read]
  have eq : (fun i => (erase l (encode (toDate L v) r) i).map (fun f => f b)) =
      erase l (allHere (toDate L v) (part b r)) := by
    funext i
    by_cases h : l i <;> simp [erase,h,encode]
  rw [eq,certified]
  constructor
  · intro all e
    obtain ⟨i,live,known⟩ := enough e l valid
    exact all i live e known
  exact fun all _ _ e _ => all e

def isSame (z : I → Option (Bool → Bool)) := read z false ↔ read z true

/-- A single ordered pass through the actual pairs carries both
questions. No site initially needs to see the whole request. -/
theorem intact (enough : survives L v allowed) (r : Option E → Prop)
    (l : I → Prop) (valid : allowed l) :
    isSame (erase l (run (L.map bothAt) (encode v r))) ↔
      (r none ↔ ∀ e, r (some e)) := by
  rw [isSame,gather enough r l valid,gather enough r l valid]
  apply iff_congr
  · exact ⟨fun h => h none,fun h e => by cases e <;> simp [part,h]⟩
  exact ⟨fun h e => h (some e),fun h e => by cases e <;> simp [part,h]⟩

end
end InTime.Arrivals.Review

/-! From a minimal loss of joint possibilities to a later
physical response. The use of the older partner as the response
to such a loss is an explicit convention, not a law of motion. -/
namespace InTime.Arrivals.Review
open Composite JointDecision Intrinsic Intrinsic.System Possibility Missing Spread
noncomputable section
universe u v w z
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {E : Type v} {S : Type w} {Z : Type z} {I : Type} [DecidableEq I]
    {D : System S} {a : E → S} {x y : S} {access : I → Option E → Prop}
    {pairs : List (I × I)} {allowed : (I → Prop) → Prop}
    {n : ℕ} {safe : Bool} {issue : (E → Prop) → Prop}

/-- Local memories and pairwise updates may be designed; access,
pair opportunities and admissible losses are fixed. -/
def realizable (d : Two G) (p q : Past) (n : ℕ) (safe : Bool)
    (issue : (E → Prop) → Prop) (access : I → Option E → Prop)
    (pairs : List (I × I)) (allowed : (I → Prop) → Prop) :=
  ∃ (V : Type) (init : (Option E → Prop) → I → V) (L : List (Spread.Contact I V)),
    respects access init ∧ orderOf L = pairs ∧
      accomplish d p q n safe issue (fun r => Spread.run L (init r)) allowed

/-- Every input, including the orientation, can change the
required comparison. No assumption on the designed alphabet. -/
theorem allNeeded (what : ∀ r, issue r ↔ full r)
    (yes : achievable access pairs allowed (question issue)) :
    survives pairs access allowed := by
  intro k
  apply essential yes k
  let smaller : Option E → Prop := fun t => t ≠ k
  refine ⟨fun _ => True,smaller,iff_of_true trivial ((what _).mpr (fun _ => trivial)),
    ?_,fun t h => iff_of_true trivial h⟩
  intro works
  unfold question smaller at works
  rw [what] at works
  cases k with
  | none => exact works.mpr (fun _ => by simp) rfl
  | some i => exact (works.mp (by simp)) i rfl

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem unavoidable (losses : ∃ l, allowed l) (what : ∀ r, issue r ↔ full r)
    (ok : realizable d p q n safe issue access pairs allowed) :
    2 ≤ n ∧ survives pairs access allowed := by
  obtain ⟨V,init,L,loc,order,act⟩ := ok
  obtain ⟨time,read⟩ := onMarked fr ne losses act
  exact ⟨time,allNeeded what ⟨V,init,L,loc,order,read⟩⟩

theorem usingTwo (what : ∀ r, issue r ↔ full r) (h : survives pairs access allowed)
    (time : 2 ≤ n) (safe : Bool) :
    accomplish d p q n safe issue
      (fun r => Spread.run (pairs.map bothAt) (encode access r)) allowed := by
  apply useAnswer fr ne time
  refine ⟨isSame,?_⟩
  intro r l valid
  exact (intact h r l valid).trans (iff_congr Iff.rfl (what _).symm)

theorem decision (what : ∀ r, issue r ↔ full r)
    (losses : ∃ l, allowed l) (n : ℕ) (safe : Bool) :
    realizable d p q n safe issue access pairs allowed ↔
    2 ≤ n ∧ survives pairs access allowed := by
  refine ⟨unavoidable fr ne losses what,fun ⟨time,h⟩ => ?_⟩
  exact ⟨Bool → Bool,encode access,pairs.map bothAt,localStart _,
    by simp [orderOf,List.map_map,Function.comp_def,bothAt],usingTwo fr ne what h time safe⟩

/-- The same conclusion when the rule is specified by actual
joint loss or by the failure of a fixed comparison of the two
acts in the paired trials. Neither follows from silence. -/
theorem atLoss (key : Critical D a x y) (losses : ∃ l, allowed l)
    (label : Bool → Z) (n : ℕ) (safe : Bool) :
    let due := fun r => ¬ fixedLabelEnds label (trials key r)
    (realizable d p q n safe (loss D a x y) access pairs allowed ↔
      2 ≤ n ∧ survives pairs access allowed) ∧
    (realizable d p q n safe due access pairs allowed ↔
      2 ≤ n ∧ survives pairs access allowed) :=
  ⟨decision fr ne key.lossIff losses n safe,decision fr ne (fun r => fixedIff key r label)
    losses n safe⟩

/-- Begin with the unlabelled relation. Different minimal
families can be extracted. Access remains an independent input. -/
theorem through (laws : D.Laws) (lost : ¬ Keeps D x y) :
    ∃ xs : List D.Event, xs ≠ [] ∧
      let source := restrictTo (fun e : D.Event => e.val) xs
      Critical D source x y ∧
      ∀ (obs : I → Option {e // e ∈ xs} → Prop) (order : List (I × I))
        (masks : (I → Prop) → Prop), (∃ l, masks l) → ∀ n safe,
        realizable d p q n safe (loss D source x y) obs order masks ↔
        2 ≤ n ∧ survives order obs masks := by
  obtain ⟨xs,h,key⟩ := (intrinsic laws).mp lost
  exact ⟨xs,h,key,fun _ _ _ valid n safe => decision fr ne key.lossIff valid n safe⟩

end
end InTime.Arrivals.Review
