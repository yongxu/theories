import Price

/-!
PC2 after the batch 30 tolls, before the loan. In this panel the two
parties have the same pre-offer cash. They each pay for the extra reply
before trading. A refusal should keep the lender through batch 89.
An acceptance should preserve both starts at 30. The two demands differ.
-/
namespace Quote
open PaidConcepts

structure Row where
  cash : Int
  first : Bill
  rest : List Bill
  ask : Int
  need : Int

def actual (r : Row) (y : Nat) : Prop := r.ask ≤ r.cash - y + 720000

/-- What a successful check must do. The borrower tests its own
balance after the fee, without using future bills. -/
def keeps (r : Row) (x y : Nat) : Prop :=
  (x : Int) ≤ r.cash ∧ (y : Int) ≤ r.cash ∧
  (actual r y ↔ r.ask ≤ r.cash + 720000) ∧
  (actual r y → 720000 ≤ r.cash - x ∧ r.cash - y + 720000 ≤ 3300000 ∧
    r.first.floor ≤ r.cash - x - 720000) ∧
  (¬actual r y → r.cash - y < r.ask ∧
    survives 3300000 720000 (r.first :: r.rest) (r.cash - x))

def left (r : Row) := r.cash - r.need
def right (r : Row) :=
  if r.ask ≤ r.cash + 720000 then min r.cash (r.cash + 720000 - r.ask) else r.cash

def valid (r : Row) : Bool := decide (
  0 ≤ r.cash ∧ r.cash < r.ask ∧ r.cash + 720000 ≤ 3300000 ∧
  r.first.delivery = false ∧ r.first.review = false ∧
  0 ≤ r.need ∧ r.need ≤ r.cash ∧
  (if r.ask ≤ r.cash + 720000 then r.need = 720000 + r.first.floor
   else required 3300000 720000 (r.first :: r.rest) = some r.need))

/-- In particular the refusal margin includes every later bill. -/
theorem exact (r : Row) (h : valid r = true) (x y : Nat) :
    keeps r x y ↔ (x : Int) ≤ left r ∧ (y : Int) ≤ right r := by
  unfold valid at h
  rw [decide_eq_true_eq] at h
  obtain ⟨_,old,capacity,_,_,nonneg,_,target⟩ := h
  unfold keeps actual left right
  by_cases yes : r.ask ≤ r.cash + 720000
  · rw [if_pos yes] at target ⊢
    have pos := r.first.positive
    constructor
    · rintro ⟨a,b,e,paid,_⟩
      have got := e.mpr yes
      have := paid got
      omega
    · intro room
      have now : r.ask ≤ r.cash - y + 720000 := by omega
      exact ⟨by omega,by omega,⟨fun _ => yes,fun _ => now⟩,
        fun _ => ⟨by omega,by omega,by omega⟩,fun h => (h now).elim⟩
  · rw [if_neg yes] at target ⊢
    have no : ¬r.ask ≤ r.cash - y + 720000 := by omega
    have ledger (paid : 0 ≤ r.cash - x) :
        survives 3300000 720000 (r.first :: r.rest) (r.cash - x) ↔ r.need ≤ r.cash - x := by
      rw [PaidConcepts.exact _ _ _ _ paid,target]
      simp
    constructor
    · rintro ⟨a,b,_,_,declined⟩
      have := (ledger (by omega)).mp (declined no).2
      omega
    · intro room
      exact ⟨by omega,by omega,⟨fun h => (no h).elim,fun h => (yes h).elim⟩,
        fun h => (no h).elim,fun _ => ⟨by omega,(ledger (by omega)).mpr (by omega)⟩⟩

def fixed (rs : List Row) (x y : Nat) := ∀ r ∈ rs, keeps r x y

def bounds (rs : List Row) (a b : Nat) :=
  rs.all (fun r => valid r && decide ((a : Int) ≤ left r ∧ (b : Int) ≤ right r)) &&
  rs.any (fun r => decide (left r = (a : Int))) &&
  rs.any (fun r => decide (right r = (b : Int)))

theorem uniform (rs : List Row) (a b : Nat) (ok : bounds rs a b = true) (x y : Nat) :
    fixed rs x y ↔ x ≤ a ∧ y ≤ b := by
  simp only [bounds,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨all,⟨s,ms,eq⟩⟩,t,mt,eq'⟩ := ok
  constructor
  · intro f
    have u := (exact s (all s ms).1 x y).mp (f s ms)
    have v := (exact t (all t mt).1 x y).mp (f t mt)
    omega
  · intro room r mem
    obtain ⟨h,h1,h2⟩ := all r mem
    exact (exact r h x y).mpr (by omega)

theorem total (rs : List Row) (a b : Nat) (ok : bounds rs a b = true) (p : Nat) :
    (∃ x y, x + y = p ∧ fixed rs x y) ↔ p ≤ a+b := by
  constructor
  · rintro ⟨x,y,e,f⟩
    have := (uniform rs a b ok x y).mp f
    omega
  · intro h
    exact ⟨min a p,p - min a p,by omega,(uniform rs a b ok _ _).mpr (by omega)⟩

#print axioms exact
#print axioms uniform
#print axioms total

end Quote
