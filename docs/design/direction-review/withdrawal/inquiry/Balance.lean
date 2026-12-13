import Quote
import InquiryCost

/-!
Both parties independently use the same binary comparisons of their
pre-offer cash. Each leaf quotes a maximum lender share. The borrower
pays the difference. No seed, unpaid demand, or future bill enters
these comparisons. Only the borrower's subsequent report is priced.
-/
namespace Balance
open EncounterEntry (runTree)
open ShortPaths (Tree Oracle cost fork)
open Quote

def probe (cash : Int) : Oracle := fun k => decide ((k : Int) ≤ cash)

/-- The index of the binary prefix, with early leaves padded by zeros. -/
def rank : Nat → Tree → Int → Nat
  | 0, _, _ => 0
  | _+1, .stop _, _ => 0
  | d+1, .ask k u, z =>
    if (k : Int) ≤ z then 2^d + rank d (u true) z else rank d (u false) z

theorem small (d : Nat) (t : Tree) (z : Int) : rank d t z < 2^d := by
  induction d generalizing t with
  | zero => simp [rank]
  | succ d ih =>
    cases t with
    | stop x => rw [rank]; exact Nat.two_pow_pos _
    | ask k u =>
      have a := ih (u false)
      have b := ih (u true)
      rw [rank,Nat.pow_succ]
      split <;> omega

theorem ordered (d : Nat) (t : Tree) (a b : Int) (le : a ≤ b) :
    rank d t a ≤ rank d t b := by
  induction d generalizing t with
  | zero => simp [rank]
  | succ d ih =>
    cases t with
    | stop x => simp [rank]
    | ask k u =>
      have lo := ih (u false)
      have hi := ih (u true)
      have cap := small d (u false) a
      rw [rank,rank]
      split <;> split <;> omega

theorem same (d : Nat) (t : Tree) (a b : Int)
    (ta : cost (probe a) t ≤ d) (tb : cost (probe b) t ≤ d)
    (eq : rank d t a = rank d t b) : runTree (probe a) t = runTree (probe b) t := by
  induction d generalizing t with
  | zero =>
    cases t with
    | stop x => rfl
    | ask k u => simp [cost] at ta
  | succ d ih =>
    cases t with
    | stop x => rfl
    | ask k u =>
      rw [rank,rank] at eq
      rw [cost,Nat.succ_le_succ_iff] at ta tb
      rw [runTree,runTree]
      have lo := small d (u false) a
      have hi := small d (u false) b
      by_cases x : (k : Int) ≤ a <;> by_cases y : (k : Int) ≤ b <;>
        simp only [probe,x,y,decide_true,decide_false,if_true,if_false] at ta tb eq ⊢
      · exact ih (u true) ta tb (by omega)
      · omega
      · omega
      · exact ih (u false) ta tb eq

def share (t : Tree) (p : Nat) (z : Int) := min p (runTree (probe z) t)

def works (rs : List Row) (t : Tree) (d p : Nat) :=
  ∀ r ∈ rs, cost (probe r.cash) t ≤ d ∧
    keeps r (share t p r.cash) (p - share t p r.cash)

def allowed (rs : List Row) (d p : Nat) := ∃ t, works rs t d p

/-- A cell containing a and b has to meet both budgets at once.
The restrictive lender and borrower can come from different pairs. -/
theorem cross {rs : List Row} {t : Tree} {d p : Nat}
    (w : works rs t d p) (a b : Row) (ma : a ∈ rs) (mb : b ∈ rs)
    (ha : valid a = true) (hb : valid b = true)
    (e : rank d t a.cash = rank d t b.cash) : (p : Int) ≤ left a + right b := by
  have s : share t p a.cash = share t p b.cash := by
    rw [share,share,same d t _ _ (w a ma).1 (w b mb).1 e]
  have x := (Quote.exact a ha _ _).mp (w a ma).2
  have y := (Quote.exact b hb _ _).mp (w b mb).2
  omega

def fits (rs : List Row) (t : Tree) (d p : Nat) : Bool :=
  rs.all fun r =>
    let x := share t p r.cash
    decide (cost (probe r.cash) t ≤ d ∧ (x : Int) ≤ left r ∧ ((p - x : Nat) : Int) ≤ right r)

theorem attain {rs : List Row} (h : ∀ r ∈ rs, valid r = true)
    {t : Tree} {d p : Nat} (ok : fits rs t d p = true) (steps price : Nat)
    (time : d ≤ steps) (money : price ≤ p) : allowed rs steps price := by
  refine ⟨t,?_⟩
  intro r mem
  have this := List.all_eq_true.mp ok r mem
  simp only [decide_eq_true_eq,share] at this
  rw [Quote.exact r (h r mem),share]
  omega

#print axioms small
#print axioms ordered
#print axioms same
#print axioms cross
#print axioms attain
end Balance
