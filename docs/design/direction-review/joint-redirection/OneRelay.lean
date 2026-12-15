import AcrossPositions

/-! A loss from the actual two-request system. Site 0 has
the input of the first attempt, site 1 knows request 0,
site 2 knows request 1. Sites 0 and 2 do not meet. Only site 2 is heard at the end. -/
set_option autoImplicit false
namespace InTime.Arrivals.Review.Late
open JointDecision Composite Spread Missing
noncomputable section
open Classical
universe u

def issue := loss (JointLoss.sys 1) (others 1) (JointLoss.sys 1).root (JointLoss.first 1)

theorem what (r : Fin 2 → Prop) : issue r ↔ full r := (anySize 1).lossIff r

def access (i : Fin 3) : Option (Fin 2) → Prop
  | none => i = 0
  | some j => if j = 0 then i = 1 else i = 2

def late (i : Fin 3) := i ≠ 2
def masks (l : Fin 3 → Prop) := l = late
def order : List (Fin 3 × Fin 3) := [(0,1),(1,2)]

theorem travels : survives order access masks := by
  rintro e l (rfl : l = late)
  refine ⟨2,by simp [late],?_⟩
  cases e with
  | none => simp [toDate,order,joinAt,access]
  | some i => fin_cases i <;> simp [toDate,order,joinAt,access]

theorem tooSoon : ¬survives order.reverse access masks := by
  intro can
  obtain ⟨i,heard,hit⟩ := can none late rfl
  have e : i = 2 := Classical.byContradiction heard
  subst i
  simp [toDate,order,joinAt,access] at hit

/-- The orientation and the first request are independent.
The other request can still arrive in either form. -/
def inputs (a : Bool × Bool) (b : Bool) : Option (Fin 2) → Prop
  | none => a.1 = true
  | some i => if i = 0 then a.2 = true else b = true

theorem response (a : Bool × Bool) (b : Bool) :
    question issue (inputs a b) ↔ (a.1 = true ↔ (a.2 = true ∧ b = true)) := by
  rw [question,what]
  apply iff_congr Iff.rfl
  exact ⟨fun h => ⟨h 0,h 1⟩,fun h i => by fin_cases i;exact h.1;exact h.2⟩

theorem separates (a c : Bool × Bool)
    (same : ∀ b, question issue (inputs a b) ↔ question issue (inputs c b)) : a = c := by
  have s := same false
  have t := same true
  rw [response,response] at s t
  obtain ⟨_|_,_|_⟩ := a <;> obtain ⟨_|_,_|_⟩ := c <;> simp_all

/-- These are genuine tests of the policies, not unreachable
formal inputs. Each can arise with precisely the same delivery. -/
theorem sameDelivery {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    (fr : d.Free) (ne : p ≠ q) (a : Bool × Bool) (b : Bool) :
    let r := inputs a b
    let w := diagonal r
    observedAt d p q w (fun e => r (some e)) = r ∧
    Later.delivered d p q w = JointDecision.Hidden.Delivery.givenStock d powers p q true :=
  ⟨realizes fr ne _,(Later.outcome fr ne _).1.trans (by rw [sameMaterial])⟩

end
end InTime.Arrivals.Review.Late

/-! Only the last participant can act. Regardless of the chosen
local update, the middle participant has to carry four different
states after the first meeting. Each had only one initial fact. -/
namespace InTime.Arrivals.Review.Late
open Composite Spread Missing
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
  {V : Type} {start : (Option (Fin 2) → Prop) → Fin 3 → V}
  {n : ℕ} {safe : Bool}

theorem four (A B : Spread.Contact (Fin 3) V) (la : A.left = 0) (ra : A.right = 1)
    (lb : B.left = 1) (rb : B.right = 2) (locality : respects access start)
    (h : possible (fun r => Spread.run [A,B] (start r)) masks
      (fun r z => z ↔ question issue r)) :
    Function.Injective (fun a => A.apply (start (inputs a true)) 1) := by
  obtain ⟨read,correct⟩ := h
  let step := fun a b => A.apply (start (inputs a b))
  have early (a : Bool × Bool) (b : Bool) : step a b 1 = step a true 1 := by
    rw [← ra]
    apply (A.localPair _ _ ?_ ?_).2
    · rw [la]
      apply locality
      intro e
      cases e with
      | none => exact fun _ => Iff.rfl
      | some i => fin_cases i <;> simp [access]
    · rw [ra]
      apply locality
      intro e
      cases e with
      | none => simp [access]
      | some i => fin_cases i <;> simp [inputs,access]
  intro a c eq
  apply separates
  intro b
  have atOne : step a b 1 = step c b 1 :=
    (early a b).trans (eq.trans (early c b).symm)
  have atTwo : step a b 2 = step c b 2 := by
    have x : (2 : Fin 3) ≠ A.left := by simp [la]
    have y : (2 : Fin 3) ≠ A.right := by simp [ra]
    dsimp only [step]
    rw [A.outside _ 2 x y,A.outside _ 2 x y]
    apply locality
    intro e
    cases e with
    | none => simp [access]
    | some i => fin_cases i <;> simp [access,inputs]
  have eqEnd : erase late (B.apply (step a b)) = erase late (B.apply (step c b)) := by
    apply same.mpr
    refine ⟨rfl,?_⟩
    intro k live
    have hk : k = 2 := Classical.byContradiction live
    rw [hk,← rb]
    exact (B.localPair _ _ (by rw [lb];exact atOne) (by rw [rb];exact atTwo)).2
  have ca : read (erase late (B.apply (step a b))) ↔ question issue (inputs a b) :=
    correct _ late rfl
  have cc : read (erase late (B.apply (step c b))) ↔ question issue (inputs c b) :=
    correct _ late rfl
  rw [eqEnd] at ca
  exact ca.symm.trans cc

theorem middle [Fintype V] (fr : d.Free) (ne : p ≠ q)
    (L : List (Spread.Contact (Fin 3) V)) (locality : respects access start)
    (used : orderOf L = order)
    (act : accomplish d p q n safe issue (fun r => Spread.run L (start r)) masks) :
    4 ≤ Fintype.card V := by
  have seen := (onMarked fr ne (show ∃ l, masks l from ⟨late,rfl⟩) act).2
  rcases L with _ | ⟨A,_ | ⟨B,_ | ⟨C,L⟩⟩⟩ <;> simp [orderOf,order] at used
  obtain ⟨⟨la,ra⟩,lb,rb⟩ := used
  simpa using Fintype.card_le_of_injective _ (four A B la ra lb rb locality seen)

theorem succeeds (fr : d.Free) (ne : p ≠ q) (safe : Bool) :
    accomplish d p q 2 safe issue (fun r => Spread.run (order.map bothAt) (encode access r))
      masks :=
  usingTwo fr ne what travels le_rfl safe

theorem reversed (fr : d.Free) (ne : p ≠ q) (n : ℕ) (safe : Bool) :
    ¬realizable d p q n safe issue access order.reverse masks :=
  fun yes => tooSoon (unavoidable fr ne (show ∃ l, masks l from ⟨late,rfl⟩) what yes).2

end InTime.Arrivals.Review.Late
