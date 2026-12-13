import Settlement

/-!
Two accounts face the same unit price. A preassigned division must cover both
orders of the two histories. The middle segment includes every operating floor,
flow, review charge and storage bound up to (but excluding) the second payment.
-/
namespace SharedLearning
open PaidConcepts PaidConcepts.Settlement

structure Segment where
  opening : Int
  bills : List Bill

def makes (cap : Nat) (s : Segment) (payment : Nat) : Prop :=
  funded cap s.bills (s.opening - payment)

def room (cap total : Nat) (s : Segment) : Nat :=
  upfront cap total s.bills s.opening

theorem lower (cap : Nat) (s : Segment) {small large : Nat} (le : small ≤ large)
    (ok : makes cap s large) : makes cap s small := by
  have lr : s.opening - (large : Int) ≤ s.opening - (small : Int) := by omega
  exact ⟨Int.le_trans ok.1 lr, cheaper cap 0 0 (by decide) _ _ _ lr ok.2⟩

theorem ceiling (cap total x : Nat) (s : Segment) (e : x ≤ total) :
    makes cap s x ↔ makes cap s 0 ∧ x ≤ room cap total s := by
  constructor
  · intro h
    exact ⟨lower cap s (Nat.zero_le x) h, (greatest cap total x s.bills s.opening e h).1⟩
  · rintro ⟨h0,hx⟩
    exact lower cap s hx (greatest cap total 0 s.bills s.opening (Nat.zero_le _) h0).2

/-- Suppose the two histories can be told apart before the allocation. -/
theorem oriented (cap total : Nat) (a b : Segment) :
    (∃ x y : Nat, x+y = total ∧ makes cap a x ∧ makes cap b y) ↔
      makes cap a 0 ∧ makes cap b 0 ∧ total ≤ room cap total a + room cap total b := by
  constructor
  · rintro ⟨x,y,he,ha,hb⟩
    obtain ⟨za,xa⟩ := (ceiling cap total x a (by omega)).mp ha
    obtain ⟨zb,yb⟩ := (ceiling cap total y b (by omega)).mp hb
    exact ⟨za,zb,by omega⟩
  · rintro ⟨za,zb,h⟩
    let x := min total (room cap total a)
    exact ⟨x,total-x,by unfold x; omega,
      (ceiling cap total x a (by unfold x; omega)).mpr ⟨za,by unfold x; omega⟩,
      (ceiling cap total (total-x) b (by omega)).mpr ⟨zb,by unfold x; omega⟩⟩

/-- Arbitrary nonnegative instalments, including choices other than the
    registered 0 / half / all. The split must work even if the roles swap. -/
theorem unseen (cap price : Nat) (a b : Segment) :
    (∃ x y : Nat, x+y = 2*price ∧ makes cap a x ∧ makes cap b y ∧
      makes cap b x ∧ makes cap a y) ↔ makes cap a price ∧ makes cap b price := by
  constructor
  · rintro ⟨x,y,he,hax,hby,hbx,hay⟩
    by_cases h : price ≤ x
    · exact ⟨lower _ _ h hax, lower _ _ h hbx⟩
    · exact ⟨lower _ _ (by omega) hay, lower _ _ (by omega) hby⟩
  · rintro ⟨ha,hb⟩
    exact ⟨price,price,by omega,ha,hb,hb,ha⟩

/-- The first batch exposes only one affordability bit apiece. It selects
    among the three registered splits, with the full next 30 bills unknown. -/
def quote (price : Nat) (a : Segment) : Bool :=
  affordable 3300000 (a.bills.take 1) (a.opening - price)

def route (price : Nat) (a b : Segment) : Nat :=
  if quote price a == quote price b then price
  else if quote price a then 2*price else 0

theorem conserved (price : Nat) (a b : Segment) :
    route price a b + route price b a = 2*price := by
  unfold route
  cases quote price a <;> cases quote price b <;> simp <;> omega

def enters (a : Segment) (x : Nat) : Prop :=
  makes 3300000 ⟨a.opening, a.bills.take 1⟩ x

theorem flag (a : Segment) (p : Nat) : quote p a = true ↔ enters a p :=
  checkFunded _ _ _

theorem firstLower (a : Segment) {x y : Nat} (le : x ≤ y) (h : enters a y) : enters a x :=
  lower _ _ le h

/-- Even a full credit does not cover the opening gate. No nonnegative
    first price (including every partial advance) will cover it. -/
theorem veto (a : Segment) (h : quote 0 a = false) (x : Nat) : ¬ enters a x := by
  intro hx
  have : quote 0 a = true := (flag a 0).mpr (firstLower a (Nat.zero_le x) hx)
  simp [h] at this

/-- Optimality is just for the opening gate and the three choices. It does not
    imply that a later loan is repaid or that a donor can reach its next gate. -/
theorem firstIff (p : Nat) (a b : Segment) :
    (enters a (route p a b) ∧ enters b (route p b a)) ↔
      (enters a p ∧ enters b p) ∨ (enters a (2*p) ∧ enters b 0) ∨
      (enters a 0 ∧ enters b (2*p)) := by
  have ha := flag a p
  have hb := flag b p
  have la := firstLower a (x := p) (y := 2*p) (by omega)
  have lb := firstLower b (x := p) (y := 2*p) (by omega)
  unfold route
  cases e : quote p a <;> cases f : quote p b <;> simp [e,f] at ha hb ⊢ <;> grind

/-- A single blind split is impossible if either would fail its own first
    batch. We allow any nonnegative split of the joint first price. -/
theorem separation (p : Nat) (a b : Segment) (h : quote p a ≠ quote p b) :
    ¬ ∃ x y : Nat, x+y = 2*p ∧ enters a x ∧ enters b y ∧ enters b x ∧ enters a y := by
  intro pair
  obtain ⟨ha,hb⟩ := (unseen 3300000 p ⟨a.opening, a.bills.take 1⟩
                      ⟨b.opening, b.bills.take 1⟩).mp pair
  exact h (((flag a p).mpr ha).trans ((flag b p).mpr hb).symm)

/-- A full payment back at the second gate is exactly a postponed bill
    for the borrower, so it cannot beat the one-account viability bound. -/
theorem repaidAtSecond (cap p : Nat) (first middle last : List Bill) (r : Int) :
    (∃ d ≤ p, plan cap first middle last r (p-d) (p+d)) ↔
    let x := upfront cap p middle (finish cap first r)
    testPlan cap first middle last r x (2*p-x) = true := by
  simp only [checkedChoice cap (2*p) p first middle last r (by omega)]
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨p-d, by omega, by rw [show 2*p-(p-d)=p+d by omega]; exact h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨p-x, by omega, by rw [show p-(p-x)=x by omega, show p+(p-x)=2*p-x by omega]; exact h⟩

/-- Cash just after reserving the ordinary price and before subtracting the
    review toll, which is already on the first bill. The settlement guard
    (cash and storage for the transfer) is checked separately on the records. -/
def lasts (cap : Nat) (a b : Segment) (k : Nat) : Prop :=
  funded cap a.bills (a.opening + k) ∧ makes cap b k

/-- On both tapes, survival through the last update is an interval in the
    repayment made at the second gate. The interval may be empty. -/
theorem repayment (cap : Nat) (a b : Segment) (u v : Int) (k : Nat)
    (ha : required cap 0 a.bills = some u) (hb : required cap 0 b.bills = some v) :
    lasts cap a b k ↔ max 0 u - a.opening ≤ (k : Int) ∧ (k : Int) ≤ b.opening - max 0 v := by
  unfold lasts makes funded
  constructor
  · rintro ⟨⟨ha0,fa⟩,hb0,fb⟩
    obtain ⟨x,hx,lex⟩ := (PaidConcepts.exact cap 0 a.bills _ ha0).mp fa
    obtain ⟨y,hy,ley⟩ := (PaidConcepts.exact cap 0 b.bills _ hb0).mp fb
    rw [ha] at hx
    rw [hb] at hy
    injection hx
    injection hy
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨⟨by omega, (PaidConcepts.exact cap 0 a.bills _ (by omega)).mpr ⟨u,ha,by omega⟩⟩,
             by omega, (PaidConcepts.exact cap 0 b.bills _ (by omega)).mpr ⟨v,hb,by omega⟩⟩

def clearsLast (cap loan : Nat) (a b : Segment) (k : Nat) : Prop :=
  k ≤ loan ∧
  finish cap a.bills (a.opening+k) + ((loan-k : Nat) : Int) ≤ (cap : Int) ∧
  ((loan-k : Nat) : Int) ≤ finish cap b.bills (b.opening-k)

/-- Paying more before operation makes the remaining final payment no harder
    for either account, provided the accounts reach that last settlement. -/
theorem endMonotone (cap loan : Nat) (a b : Segment) (i j : Nat)
    (h : clearsLast cap loan a b i) (hij : i ≤ j) (hj : j ≤ loan) :
    clearsLast cap loan a b j := by
  have hl := limited cap a.bills (a.opening+j) (a.opening+i) ((j : Int)-i) (by omega) (by omega)
  have hr := limited cap b.bills (b.opening-i) (b.opening-j) ((j : Int)-i) (by omega) (by omega)
  unfold clearsLast at h ⊢
  omega

end SharedLearning
