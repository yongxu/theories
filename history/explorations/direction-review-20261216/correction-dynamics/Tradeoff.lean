/-!
Finite ledger theorem. Inputs are seven measured grades per branch
and work option, plus the pre-purchase observations. The parser,
physical simulation and grading of measured outcomes are outside Lean.
No distribution, independence or prediction on unseen rows is assumed.
-/
namespace Correction.Tradeoff

inductive Origin | first | second | third | fourth
inductive Proposal | keep | reverse | retire
  deriving DecidableEq
inductive Choice
  | none | leftIgnore | leftVeto | leftReview | rightIgnore | rightVeto | rightReview

structure Menu where
  left : Nat
  proposal : Proposal
  unspent : Nat
  leftIgnore : Nat
  leftVeto : Nat
  leftReview : Nat
  rightIgnore : Nat
  rightVeto : Nat
  rightReview : Nat

def value (m : Menu) : Choice → Nat
  | .none => m.unspent
  | .leftIgnore => m.leftIgnore
  | .leftVeto => m.leftVeto
  | .leftReview => m.leftReview
  | .rightIgnore => m.rightIgnore
  | .rightVeto => m.rightVeto
  | .rightReview => m.rightReview

def best (m : Menu) :=
  max (max (max m.unspent m.leftIgnore) (max m.leftVeto m.leftReview))
    (max (max m.rightIgnore m.rightVeto) m.rightReview)

theorem ceiling (m : Menu) (a : Choice) : value m a ≤ best m := by
  cases a <;> simp only [value, best] <;> omega

structure Row where
  id : Nat
  equalShares : Menu
  advance : Menu

/-- Work must be fixed per origin. The later choice is allowed to
see even the branch number and the grades of every counterfactual. -/
abbrev Data := Origin → List Row
abbrev Work := Origin → Bool
abbrev Later := Origin → Row → Choice
abbrev Loss := Nat × Nat

def menu (r : Row) (w : Bool) := if w then r.advance else r.equalShares
def target (r : Row) := max (best r.advance) (best r.equalShares)
def add (p q : Loss) : Loss := (p.1 + q.1, p.2 + q.2)
def fits (p q : Loss) := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def misses (r : Row) (grade : Nat) : Loss :=
  (if grade < min 1 (target r) then 1 else 0, if grade < target r then 1 else 0)

def count (grade : Row → Nat) : List Row → Loss
  | [] => (0,0)
  | r :: rs => add (misses r (grade r)) (count grade rs)

def total (f : Origin → Loss) : Loss :=
  add (add (f .first) (f .second)) (add (f .third) (f .fourth))

def score (data : Data) (w : Work) (f : Later) : Loss :=
  total fun s => count (fun r => value (menu r (w s)) (f s r)) (data s)

/-- Fitted after inspecting the table. Uses the initial proposal and
one account only. It chooses the entire purchase and disposition before
seeing either private opinion. -/
def choose (p : Proposal) (l : Nat) : Choice :=
  match p with
  | .retire => if l = 315712 ∨ l = 112407 ∨ l = 88168 then .leftReview else .rightReview
  | .keep => if l = 329204 then .rightIgnore else .none
  | .reverse => .none

def publicPlan (w : Work) : Later := fun s r =>
  let m := menu r (w s)
  choose m.proposal m.left

def hitsBest (m : Menu) := value m (choose m.proposal m.left) = best m

def floor (s : Origin) (advance : Bool) : Loss :=
  match s, advance with
  | .first, false => (0,24)
  | .first, true => (11,11)
  | .second, false => (0,2)
  | .third, false => (4,58)
  | .third, true => (3,3)
  | _, _ => (0,0)

/-- Recompute the grades, the pointwise witness and the two floors
for each origin from all 64 rows. ID = 2 * repetition + orientation. -/
def Checked (s : Origin) (rows : List Row) :=
  rows.map Row.id = List.range 64 ∧
  (∀ r ∈ rows, hitsBest r.equalShares ∧ hitsBest r.advance) ∧
  count (fun r => best r.equalShares) rows = floor s false ∧
  count (fun r => best r.advance) rows = floor s true

private theorem countLe (rows : List Row) (f h : Row → Nat)
    (le : ∀ r ∈ rows, h r ≤ f r) : fits (count f rows) (count h rows) := by
  induction rows with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons r rs ih =>
    have here := le r (by simp)
    obtain ⟨g,t⟩ := ih fun x hx => le x (by simp [hx])
    simp only [count,add,fits,misses]
    split <;> split <;> split <;> split <;> omega

private theorem countEq (rows : List Row) (f h : Row → Nat)
    (eq : ∀ r ∈ rows, f r = h r) : count f rows = count h rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [count,count,eq r (by simp),ih fun x hx => eq x (by simp [hx])]

private theorem addLe {p q r t : Loss} (a : fits p q) (b : fits r t) :
    fits (add p r) (add q t) :=
  ⟨Nat.add_le_add a.1 b.1, Nat.add_le_add a.2 b.2⟩

variable {data : Data} (verified : ∀ s, Checked s (data s))
include verified

theorem attained (w : Work) :
    score data w (publicPlan w) = total (fun s => floor s (w s)) := by
  unfold score
  apply congrArg total
  funext s
  have h := verified s
  refine Eq.trans (countEq _ _ (fun r => best (menu r (w s))) ?_) ?_
  · intro r hr
    unfold publicPlan
    cases w s
    · exact (h.2.1 r hr).1
    · exact (h.2.1 r hr).2
  · cases w s
    · exact h.2.2.1
    · exact h.2.2.2

theorem lower (w : Work) (f : Later) :
    fits (total fun s => floor s (w s)) (score data w f) := by
  have one (s : Origin) : fits (floor s (w s))
      (count (fun r => value (menu r (w s)) (f s r)) (data s)) := by
    have h := verified s
    have eq : count (fun r => best (menu r (w s))) (data s) = floor s (w s) := by
      cases w s
      · exact h.2.2.1
      · exact h.2.2.2
    rw [← eq]
    exact countLe _ _ _ (fun _ _ => ceiling ..)
  exact addLe (addLe (one _) (one _)) (addLe (one _) (one _))

def frontier (b : Loss) := fits (3,27) b ∨ fits (14,14) b

/-- Exact possible loss budgets. Even full hindsight after the choice
of work gives precisely the same two minimal pairs as the public rule. -/
theorem exact (b : Loss) :
    ((∃ w f, fits (score data w f) b) ↔ frontier b) ∧
    ((∃ w, fits (score data w (publicPlan w)) b) ↔ frontier b) := by
  have necessary : (∃ w f, fits (score data w f) b) → frontier b := by
    rintro ⟨w, f, bound⟩
    have h := lower verified w f
    have lim : fits (total fun s => floor s (w s)) b :=
      ⟨Nat.le_trans h.1 bound.1,Nat.le_trans h.2 bound.2⟩
    simp only [total] at lim
    cases a : w .first <;> cases c : w .second <;> cases d : w .third <;>
      simp only [a,c,d,frontier,floor,add,fits] at lim ⊢ <;> omega
  have possible : frontier b → ∃ w, fits (score data w (publicPlan w)) b := by
    rintro (g|all)
    · let w : Work := fun s => match s with | .first => false | _ => true
      exact ⟨w, by rw [attained verified]; exact g⟩
    · exact ⟨fun _ => true, by rw [attained verified]; exact all⟩
  have forget : (∃ w, fits (score data w (publicPlan w)) b) →
      ∃ w f, fits (score data w f) b := fun ⟨w,h⟩ => ⟨w,_,h⟩
  exact ⟨⟨necessary, forget ∘ possible⟩, ⟨necessary ∘ forget,possible⟩⟩

theorem cannotCombine : ¬ ∃ w f, fits (score data w f) (3,14) := by
  rw [(exact verified _).1]
  simp [frontier,fits]

#print axioms attained
#print axioms lower
#print axioms exact
#print axioms cannotCombine
end Correction.Tradeoff
