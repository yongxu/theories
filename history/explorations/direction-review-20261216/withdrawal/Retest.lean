import ActingNames
import LaterNotice

/-!
Record the reasons during the first event, or try to reconstruct them by
exposing the repaired controller again. A second encounter may be safe or
still hazardous. Its signals are the original ones except for shields
chosen by the investigator. Only the action is reported, one bit per trial.
-/

namespace Retest

open EncounterEntry PendingEntry AfterLoss Relearned ActingNames Dao.Core.Observation

abbrev Input := Revocable.fired Bool
abbrev Mask := Finset Bool
abbrev Tree := InquiryTree Mask Bool Mask

theorem survivesOne (x : Input) (i : Bool) : (¬ x.val ⊆ {!i}) ↔ i ∈ x.val := by
  constructor
  · intro no
    obtain ⟨j, mem, ne⟩ := Finset.not_subset.mp no
    have e : j = i := by cases i <;> cases j <;> simp_all
    exact e ▸ mem
  · intro mem sub
    have eq := Finset.mem_singleton.mp (sub mem)
    cases i <;> contradiction

/-- While the event is still present, use both installed tests separately.
This is more access than inspection of the post-action state. -/
def recordNow (st : ProcState) (w : World) : Mask :=
  Finset.univ.filter fun i => matchesInstalled (omitNames {!i} st).installed w

theorem observed (p : Pair) (r s : Nat) (h : Bool) (x : Input) :
    (patch p (r+15) (s+5) h true).map (fun st => recordNow st (event x)) = some x.val := by
  rw [show patch p (r+15) (s+5) h true = some (finished p r (s+1) h true) from
    (Relearned.installed p r (s+1) h true).1]
  apply congrArg some
  ext i
  simp only [recordNow, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (second p r (s+1) h _ rfl _ x).trans (survivesOne x i)

/-- Two distinct firing profiles can be separated by retaining just the
slot whose membership differs. -/
theorem sufficientIff {M : Type} (p : Pair) (r s : Nat) (h : Bool) (say : Input → M) :
    ExactSummary (answer p r s h 1) say ↔ Function.Injective say := by
  rw [reads]
  refine (WenBridges.ExactSummaryIffFibers.daoFromWen _ _ _ _ say).trans ?_
  constructor
  · intro exact x y same
    apply Subtype.ext
    ext i
    exact (survivesOne x i).symm.trans
      ((exact x y same ⟨{!i}, (Finset.card_singleton _).le⟩).trans (survivesOne y i))
  · intro inj x y same
    have e := inj same
    subst y
    exact fun _ => Iff.rfl

def left : Input := ⟨{false}, by simp⟩
def right : Input := ⟨{true}, by simp⟩
def both : Input := ⟨Finset.univ, by simp⟩

theorem late (p : Pair) (r s : Nat) (h : Bool) {M : Type} (read : Option ProcState → M) :
    ¬ ExactSummary (answer p r s h 1) (fun x => read (firstAct p r s h x)) := by
  rw [sufficientIff]
  intro inj
  have eq : left.val = right.val := congrArg Subtype.val (inj (a₁ := left) (a₂ := right)
    (by simp only [reached]))
  exact (by decide : left.val ≠ right.val) eq

def response (x : Input) (d : Mask) := decide (¬ x.val ⊆ d)

def emitted (tree : Tree) (x : Input) := runTree (response x) tree

/-- On repeated tests the root has the same menu of masks at every visit.
If a test misses a real danger the archived actuator draws six units. -/
def miss (risk : Bool) := if risk then 6 else 1
def draw (risk hit : Bool) := if hit then 1 else miss risk

def bill (risk : Bool) (x : Input) : Tree → ℕ × ℕ
  | .stop _ => (0,0)
  | .ask d next =>
    let b := response x d
    let tail := bill risk x (next b)
    (draw risk b + tail.1, 1 + tail.2)

/-- On some branch a separating question must receive a negative answer.
Repeated or uninformative questions and arbitrary stopping are allowed. -/
theorem pair (risk : Bool) (x y : Input) (tree : Tree)
    (diff : emitted tree x ≠ emitted tree y) :
    ∃ z, (z = x ∨ z = y) ∧ miss risk ≤ (bill risk z tree).1 ∧ 1 ≤ (bill risk z tree).2 := by
  induction tree with
  | stop _ => exact (diff rfl).elim
  | ask d next ih =>
    by_cases eq : response x d = response y d
    · have ne : emitted (next (response x d)) x ≠ emitted (next (response x d)) y := by
        simpa only [emitted, runTree, ← eq] using diff
      obtain ⟨z, choice, costly, long⟩ := ih (response x d) ne
      have common : response z d = response x d := by rcases choice with rfl | rfl; rfl; exact eq.symm
      refine ⟨z, choice, ?_⟩
      simp only [bill, common]
      omega
    · cases a : response x d
      · exact ⟨x, .inl rfl, by simp [bill, a, draw]⟩
      · have b : response y d = false := by cases u : response y d <;> simp_all
        exact ⟨y, .inr rfl, by simp [bill, b, draw]⟩

theorem collision (f : Input → Bool) : ∃ x y, x ≠ y ∧ f x = f y := by
  have lr : left ≠ right := fun e => (by decide : left.val ≠ right.val) (congrArg Subtype.val e)
  have lb : left ≠ both := fun e => (by decide : left.val ≠ both.val) (congrArg Subtype.val e)
  have rb : right ≠ both := fun e => (by decide : right.val ≠ both.val) (congrArg Subtype.val e)
  by_cases a : f left = f right
  · exact ⟨left, right, lr, a⟩
  by_cases b : f left = f both
  · exact ⟨left, both, lb, b⟩
  refine ⟨right, both, rb, ?_⟩
  cases h : f left <;> cases l : f right <;> cases r : f both <;> simp_all

theorem unavoidable (risk : Bool) (tree : Tree) (inj : Function.Injective (emitted tree)) :
    ∃ z, 1 + miss risk ≤ (bill risk z tree).1 ∧ 2 ≤ (bill risk z tree).2 := by
  cases tree with
  | stop msg =>
    have eq : left.val = right.val := congrArg Subtype.val (inj (a₁ := left) (a₂ := right) rfl)
    exact ((by decide : left.val ≠ right.val) eq).elim
  | ask d next =>
    obtain ⟨x, y, ne, same⟩ := collision (fun z => response z d)
    change response x d = response y d at same
    have diff : emitted (next (response x d)) x ≠ emitted (next (response x d)) y := by
      intro eq
      apply ne
      apply inj
      simpa only [emitted, runTree, ← same] using eq
    obtain ⟨z, choice, costly, long⟩ := pair risk x y _ diff
    have common : response z d = response x d := by rcases choice with rfl | rfl; rfl; exact same.symm
    have pos : 1 ≤ draw risk (response x d) := by
      cases risk <;> cases response x d <;> decide
    refine ⟨z, ?_⟩
    simp only [bill, common]
    omega

def finishTest (a : Bool) : Tree :=
  .ask {false} fun b => .stop (Finset.univ.filter fun i => if i then b else a)

def two : Tree := .ask {true} finishTest

theorem upper (x : Input) (risk : Bool) :
    emitted two x = x.val ∧ (bill risk x two).1 ≤ 1 + miss risk ∧ (bill risk x two).2 = 2 := by
  constructor
  · ext i
    cases i
    · simpa [emitted, runTree, two, finishTest, response] using survivesOne x false
    · simpa [emitted, runTree, two, finishTest, response] using survivesOne x true
  · have hit : response x {true} = true ∨ response x {false} = true := by
      obtain ⟨i, mem⟩ := x.property
      cases i
      · exact .inl (decide_eq_true ((survivesOne x false).mpr mem))
      · exact .inr (decide_eq_true ((survivesOne x true).mpr mem))
    cases a : response x {true} <;> cases b : response x {false} <;>
      cases risk <;> simp_all [two, finishTest, bill, draw, miss]

#print axioms observed
#print axioms sufficientIff
#print axioms late
#print axioms unavoidable
#print axioms upper

end Retest
