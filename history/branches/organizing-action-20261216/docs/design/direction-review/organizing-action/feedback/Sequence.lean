import Auto

/-! Successive visits reuse both wires and the complete desk.
A later visitor may attach earlier or later, the delivery may be
crossed afresh, and the visitor may turn or keep their direction. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

structure Trial where
  late : Bool
  fault : Bool
  change : Bool

namespace Trial

def need (t : Trial) := key t.change t.late t.fault

def attend (b old : Bool) (t : Trial) := if b = t.change then t.need else old

def last (b old : Bool) (xs : List Trial) := xs.foldl (attend b) old

/-- Variation of the requested answer on one subsequence only,
including the initial step from the answer already in the wires. -/
def flips (b old : Bool) : List Trial → Nat
  | [] => 0
  | t::ts =>
    if b = t.change then (via old t.need).toNat + flips b t.need ts
    else flips b old ts

theorem add (b old : Bool) (t : Trial) (xs : List Trial) :
    flips b old (t::xs) =
      (if b = t.change then (via old t.need).toNat else 0) + flips b (attend b old t) xs := by
  unfold attend
  rw [flips]
  split <;> simp

def ConstantOn (b k : Bool) (xs : List Trial) := ∀ t ∈ xs, b = t.change → t.need = k

theorem flat (b old k : Bool) (xs : List Trial) (same : ConstantOn b k xs) :
    flips b old xs = if ∃ t ∈ xs, b = t.change then (via old k).toNat else 0 := by
  induction xs generalizing old with
  | nil => simp [flips]
  | cons t ts ih =>
    have tail : ConstantOn b k ts := fun u h => same u (List.mem_cons_of_mem _ h)
    rw [flips]
    by_cases yes : b = t.change
    · have here : ∃ u ∈ t::ts, b = u.change := ⟨t,List.mem_cons_self,yes⟩
      rw [if_pos yes,if_pos here,same t List.mem_cons_self yes,ih k tail]
      have zero : via k k = false := by cases k <;> rfl
      simp [zero]
    · simp [yes,ih old tail]

end Trial

variable {w : Work}

namespace Field

def act (s : Field w) (t : Trial) : Field w where
  desk := (cycle (s.lesson t.late t.change) t.fault s.wires).1
  ready := by rw [physical]; exact (reuse _ _ _ _).1
  wires := (cycle (s.lesson t.late t.change) t.fault s.wires).2

theorem effect (s : Field w) (t : Trial) (b : Bool) (wide : 2 ≤ count w) :
    code (s.act t).wires b = Trial.attend b (code s.wires b) t := by
  dsimp only [act]
  rw [update _ _ _ _ wide,when_changed,when_attached,Trial.attend]
  split
  next e => rw [e]; rfl
  next => rfl

theorem expense_now (s : Field w) (t : Trial) (wide : 2 ≤ count w) :
    let err := (via (code s.wires t.change) t.need).toNat
    s.due t.late t.fault t.change = 2*err ∧
    charge (s.act t).wires = charge s.wires + weight (route t.change)*err := by
  have p := pays (s.lesson t.late t.change) t.fault s.wires wide
  rw [when_changed,when_attached] at p
  exact p

/-- Count new receiver corrections. The two earlier corrections
in preparing each trial are kept separate. -/
def series (s : Field w) : List Trial → Field w × Nat
  | [] => (s,0)
  | t::ts =>
    let u := series (s.act t) ts
    (u.1,s.due t.late t.fault t.change + u.2)

theorem retains (s : Field w) (xs : List Trial) (b : Bool) (wide : 2 ≤ count w) :
    code (s.series xs).1.wires b = Trial.last b (code s.wires b) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [series,ih,effect _ _ _ wide]
    rfl

theorem costs (s : Field w) (xs : List Trial) (wide : 2 ≤ count w) :
    let n := fun b => Trial.flips b (code s.wires b) xs
    (s.series xs).2 = 2*(n false + n true) ∧
    charge (s.series xs).1.wires = charge s.wires + 2*n false + n true := by
  induction xs generalizing s with
  | nil => simp [Trial.flips,series]
  | cons t ts ih =>
    obtain ⟨recover,packets⟩ := s.expense_now t wide
    obtain ⟨time,cost⟩ := ih (s.act t)
    simp only [effect _ _ _ wide,packets] at time cost
    simp only [series,recover,time,cost,Trial.add]
    cases t.change <;> simp [route,weight,ruleOnly,both] <;> omega

/-- The two kinds may actually have different histories of hidden
causes. It is enough that each always demands its own same answer. -/
theorem bounded (s : Field w) (xs : List Trial) (wide : 2 ≤ count w)
    (fixed : ∀ b, ∃ k, Trial.ConstantOn b k xs) :
    (s.series xs).2 ≤ 4 ∧ charge (s.series xs).1.wires ≤ charge s.wires + 3 := by
  have bound (b : Bool) : Trial.flips b (code s.wires b) xs ≤ 1 := by
    obtain ⟨k,h⟩ := fixed b
    rw [Trial.flat _ _ _ _ h]
    split
    · cases via (code s.wires b) k <;> decide
    · decide
  obtain ⟨a,c⟩ := s.costs xs wide
  simp only [a,c]
  have e := bound true
  have f := bound false
  omega

end Field
end Organizing.Ports.Drafts.Feedback.Arrival.Repair
