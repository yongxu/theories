import Price

/-!
# Can actual use produce the next review?

PC1's PaidConcepts.exact assumes a positive floor and a finite cap. Shift
every balance by one tick and take a provably non-binding cap. Each signed
payment gets its own floor. This prevents a later surplus from curing a
prior default, including at the very last payment.

The two purses move by identical deltas after C, without transfers between
them. We compare three *specified* paths, with exactly the same charges:
D, E and F as delivered, E compelled to copy and F still independent, and
the same outlays with no usage income at all. Only the first must actually
be able to pay for the next two alternative uses.
-/
namespace Funded
open PaidConcepts

def clears : List Int → Int → Prop
  | [], r => 0 ≤ r
  | x :: xs, r => 0 ≤ r ∧ clears xs (r+x)

def upside : List Int → Int
  | [] => 0
  | x :: xs => max x 0 + upside xs

def invoice (x : Int) : Bill where
  floor := 1 + max 0 (-x)
  positive := by omega
  flow := x
  delivery := false
  review := false

theorem shifted (xs : List Int) (cap : Nat) (r : Int)
    (big : r+1+upside xs ≤ cap) :
    clears xs r ↔ 0 ≤ r ∧ survives cap 0 (xs.map invoice) (r+1) := by
  induction xs generalizing r with
  | nil => simp [clears,survives]
  | cons x xs ih =>
    have nonneg (t : List Int) : 0 ≤ upside t := by
      induction t with
      | nil => exact Int.le_refl _
      | cons u t k => rw [upside]; omega
    rw [upside] at big
    have tail := ih (r+x) (by omega)
    have room := nonneg xs
    simp only [clears, List.map_cons, survives, Bill.toll, invoice, Bool.false_eq_true,
      ↓reduceIte, Int.add_zero, Int.zero_add, Int.sub_zero]
    rw [tail]
    constructor
    · rintro ⟨hr,hx,k⟩
      refine ⟨hr,by omega,?_⟩
      rwa [show min (cap:Int) (max 0 (r+1+x)) = r+x+1 by omega]
    · rintro ⟨hr,hx,k⟩
      refine ⟨hr,by omega,?_⟩
      rwa [show min (cap:Int) (max 0 (r+1+x)) = r+x+1 by omega] at k

theorem separate (xs : List Int) (a b : Int) :
    clears xs (min a b) ↔ clears xs a ∧ clears xs b := by
  induction xs generalizing a b with
  | nil => simp only [clears]; omega
  | cons x xs ih =>
    rw [clears,clears,clears,show min a b + x = min (a+x) (b+x) by omega,ih]
    rw [show 0 ≤ min a b ↔ 0 ≤ a ∧ 0 ≤ b by omega]
    exact ⟨fun ⟨⟨u,v⟩,x,y⟩ => ⟨⟨u,x⟩,v,y⟩,fun ⟨⟨u,x⟩,v,y⟩ => ⟨⟨u,v⟩,x,y⟩⟩

def check (xs : List Int) (r : Int) : Bool :=
  decide (0 ≤ r) &&
    match required (r+1+upside xs).toNat 0 (xs.map invoice) with
    | none => false
    | some m => decide (m ≤ r+1)

theorem fromPrice (xs : List Int) (r : Int) : check xs r = true ↔ clears xs r := by
  let cap := (r+1+upside xs).toNat
  rw [shifted xs cap r (by unfold cap; omega),check,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right fun hr => ?_
  rw [PaidConcepts.exact cap 0 (xs.map invoice) (r+1) (by omega)]
  unfold cap
  cases h : required (r+1+upside xs).toNat 0 (xs.map invoice) <;> simp

def paid (left right : Int) (xs : List Int) := clears xs left ∧ clears xs right

theorem both (xs : List Int) (a b : Int) :
    check xs (min a b) = true ↔ paid a b xs :=
  (fromPrice xs _).trans (separate ..)

/-- Common debits and two possible incomes. The third path has none. -/
inductive Event
  | debit (ticks : Nat)
  | returns (chosen forced : Int)

inductive Way | chosen | forced | unpaid

def delta (w : Way) : Event → Int
  | .debit n => -(n:Int)
  | .returns x y => match w with
    | .chosen => x
    | .forced => y
    | .unpaid => 0

def path (log : List Event) (w : Way) := log.map (delta w)

-- Each review is a separate continuation of F, at the same price.
def review : List Int := [-16384,-8192,-24576]

def separation (a b : Int) (log : List Event) (keep flip : Int) :=
  paid a b (path log .chosen ++ review ++ [keep]) ∧
  paid a b (path log .chosen ++ review ++ [flip]) ∧
  paid a b (path log .forced) ∧ ¬paid a b (path log .forced ++ review) ∧
  paid a b (path log .unpaid) ∧ ¬paid a b (path log .unpaid ++ review)

def witnessed (a b : Int) (log : List Event) (keep flip : Int) :=
  let ok := fun xs => check xs (min a b)
  ok (path log .chosen ++ review ++ [keep]) &&
    ok (path log .chosen ++ review ++ [flip]) &&
    ok (path log .forced) && !(ok (path log .forced ++ review)) &&
    ok (path log .unpaid) && !(ok (path log .unpaid ++ review))

theorem witnessedIff (a b : Int) (log : List Event) (keep flip : Int) :
    witnessed a b log keep flip = true ↔ separation a b log keep flip := by
  simp only [witnessed, separation, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, both, and_assoc]

/-- Accounting for an entire route including a paid return to inquiry.
The lower floor is charged on money remaining *after* subtracting the
promised reserve. The full balance, not just that slack, is carried on. -/
def route (a b floor : Int) (xs : List Int) (u v : Int) :=
  paid (a-floor) (b-floor) xs ∧ a + xs.sum = u ∧ b + xs.sum = v

def inspect (a b floor : Int) (xs : List Int) (u v : Int) :=
  check xs (min (a-floor) (b-floor)) && decide (a + xs.sum = u ∧ b + xs.sum = v)

theorem routeIff (a b floor : Int) (xs : List Int) (u v : Int) :
    inspect a b floor xs u v = true ↔ route a b floor xs u v := by
  simp only [inspect, route, Bool.and_eq_true, both, decide_eq_true_eq]

def restored (a b : Int) (prior jobs watch reject later : List Int)
    (fl fr freeL freeR keepL keepR revL revR lastL lastR : Int) :=
  route a b 0 prior fl fr ∧
  route fl fr 49152 jobs freeL freeR ∧
  route freeL freeR 0 watch keepL keepR ∧
  route freeL freeR 0 reject revL revR ∧
  a ≤ keepL ∧ b ≤ keepR ∧ a ≤ revL ∧ b ≤ revR ∧
  route keepL keepR 0 later lastL lastR

def verify (a b : Int) (prior jobs watch reject later : List Int)
    (fl fr freeL freeR keepL keepR revL revR lastL lastR : Int) :=
  inspect a b 0 prior fl fr &&
  inspect fl fr 49152 jobs freeL freeR &&
  inspect freeL freeR 0 watch keepL keepR &&
  inspect freeL freeR 0 reject revL revR &&
  decide (a ≤ keepL ∧ b ≤ keepR ∧ a ≤ revL ∧ b ≤ revR) &&
  inspect keepL keepR 0 later lastL lastR

theorem restoredIff (a b : Int) (prior jobs watch reject later : List Int)
    (fl fr freeL freeR keepL keepR revL revR lastL lastR : Int) :
    verify a b prior jobs watch reject later fl fr freeL freeR keepL keepR revL revR
      lastL lastR = true ↔
    restored a b prior jobs watch reject later fl fr freeL freeR keepL keepR revL revR
      lastL lastR := by
  simp only [verify,restored,Bool.and_eq_true,routeIff,decide_eq_true_eq,and_assoc]

end Funded
