import Dao.Core.Kernel.Observation

/-!
First feasible offer in the retrospective timing replay. Each test reads one
amount at a threshold. No seed, eventual reward or decision label is observable.
-/
namespace PaidConcepts.Offer

structure Quote where
  cash : Nat
  gap : Nat
  deriving DecidableEq

inductive Test where
  | cash (k : Nat)
  | gap (k : Nat)

def Test.read : Test → Quote → Bool
  | .cash k, p => decide (k ≤ p.cash)
  | .gap k, p => decide (k ≤ p.gap)

def pair (p q : Test) (answer : Bool → Bool → Bool) (x : Quote) :=
  answer (p.read x) (q.read x)

/-- Six observations in two strict orders. The signs in each order are
    + - + - + +. The first five rows do not have the same order. -/
def ordered (a b c d e f : Quote) :=
  a.cash < b.cash ∧ b.cash < c.cash ∧ c.cash < d.cash ∧ d.cash < e.cash ∧ e.cash < f.cash ∧
  c.gap < b.gap ∧ b.gap < e.gap ∧ e.gap < d.gap ∧ d.gap < a.gap ∧ a.gap < f.gap

def split (g : Quote → Bool) (a b c d e f : Quote) :=
  g a = true ∧ g b = false ∧ g c = true ∧ g d = false ∧ g e = true ∧ g f = true

private theorem separate (p q : Test) (g : Bool → Bool → Bool) {x y : Quote}
    (yes : pair p q g x = true) (no : pair p q g y = false) :
    ¬ ((p.read x = true ↔ p.read y = true) ∧ (q.read x = true ↔ q.read y = true)) := by
  rintro ⟨r,s⟩
  unfold pair at yes no
  rw [Bool.eq_iff_iff.mpr r, Bool.eq_iff_iff.mpr s, no] at yes
  contradiction

/-- Any thresholds, repetitions allowed, with an arbitrary joint decoder. -/
theorem obstruction (a b c d e f : Quote) (h : ordered a b c d e f)
    (p q : Test) (g : Bool → Bool → Bool) : ¬ split (pair p q g) a b c d e f := by
  rintro ⟨ha,hb,hc,hd,he,hf⟩
  have ab := separate p q g ha hb
  have ad := separate p q g ha hd
  have cb := separate p q g hc hb
  have cd := separate p q g hc hd
  have eb := separate p q g he hb
  have ed := separate p q g he hd
  have fb := separate p q g hf hb
  have fd := separate p q g hf hd
  unfold ordered at h
  clear ha hb hc hd he hf
  cases p <;> cases q <;>
    simp only [Test.read, decide_eq_true_eq] at ab ad cb cd eb ed fb fd <;> omega

def next : Bool → Test
  | true => .gap 767000
  | false => .cash 1940000

def follow (x : Quote) : Bool := (next ((Test.gap 680000).read x)).read x

def fixed (p q r : Test) (answer : Bool → Bool → Bool → Bool) (x : Quote) :=
  answer (p.read x) (q.read x) (r.read x)

def three := fixed (.gap 680000) (.gap 767000) (.cash 1940000)
  (fun g h b => if g then h else b)

theorem sameRule (x : Quote) : three x = follow x := by
  unfold follow three fixed
  cases (Test.gap 680000).read x <;> rfl

/-- Endpoints of the two actual branches. The policy can read only the quote.
    Refusal means no further transfers. On all thirteen rows the independent
    run of the changing learner ends before 90. -/
structure Entry where
  quote : Quote
  agreeS : Nat
  agreeT : Nat
  repaid : Bool
  soloS : Nat
  soloT : Nat
  deriving DecidableEq

def keeps (r : Entry) (yes : Bool) : Bool :=
  if yes then
    (r.soloS != 90 || r.agreeS == 90) && (r.soloT != 90 || r.agreeT == 90)
  else
    !(r.repaid && r.agreeS == 90 && r.agreeT == 90) || (r.soloS == 90 && r.soloT == 90)

def fits (book : List Entry) (policy : Quote → Bool) : Bool :=
  book.all fun r => keeps r (policy r.quote)

theorem forced {book : List Entry} {policy : Quote → Bool}
    (ok : fits book policy = true) (r : Entry) (v : Bool)
    (member : r ∈ book) (lost : keeps r (!v) = false) : policy r.quote = v := by
  have pass : keeps r (policy r.quote) = true := List.all_eq_true.mp ok r member
  cases v <;> cases eq : policy r.quote <;> simp [eq] at pass lost ⊢ <;> simp [pass] at lost

open Dao.Core.Kernel.Observation.Response

/-- A retrospective outcome. It is never part of the borrower's quote. -/
def joint (r : Entry) := r.repaid && r.agreeS == 90 && r.agreeT == 90

/-- Some offers could allow both votes. Check uniqueness on the actual book. -/
def strict (r : Entry) := keeps r true == joint r && keeps r false == !joint r

theorem voteIff {book : List Entry} (checked : book.all strict = true)
    (r : Entry) (hr : r ∈ book) (v : Bool) : keeps r v = true ↔ v = joint r := by
  have h : strict r = true := List.all_eq_true.mp checked r hr
  simp only [strict, Bool.and_eq_true, beq_iff_eq] at h
  cases v
  · rw [h.2]; cases joint r <;> decide
  · rw [h.1]; cases joint r <;> decide

/-- An arbitrary observation, as opposed to a particular fitted pair of tests. -/
theorem recordIff {book : List Entry} (checked : book.all strict = true)
    {M : Type} (read : Entry → M) :
    Shared (fun r => r ∈ book) read (fun r v => keeps r v = true) ↔
      ∃ f : M → Bool, ∀ r ∈ book, f (read r) = joint r :=
  sharedIffDecode _ _ _ joint id id
    (fun r h v => (voteIff checked r h v).mp)
    (fun r h => (voteIff checked r h _).mpr rfl)

/-- A change-side finisher who loses that opportunity when the vote is no. -/
def lost (r : Entry) (v : Bool) := !v && r.agreeT == 90 && r.soloT != 90

theorem sameLosses {book : List Entry} (checked : book.all strict = true)
    (vote : Entry → Bool) (h : ∀ r ∈ book, keeps r (vote r) = true) :
    book.filter (fun r => lost r (vote r)) = book.filter (fun r => lost r (joint r)) :=
  List.filter_congr fun r hr => congrArg (lost r) ((voteIff checked r hr _).mp (h r hr))

#print axioms voteIff
#print axioms recordIff
#print axioms sameLosses
#print axioms obstruction
#print axioms sameRule
#print axioms forced

end PaidConcepts.Offer
