import Agreement

/-!
A fourth claim on the same three transfer dates. Require a borrower
who originally reached 63 updates to keep those three additional starts,
even though this pair cannot finish together. The advance stays at 720000.
No extension of the observed tape is used.
-/
namespace Protection

open SharedLearning SharedLearning.Terms PaidConcepts PaidConcepts.Settlement
open Observed Agreement
open ShortPaths (Tree fork cost)
open EncounterEntry (runTree)

theorem offer306 : seen a2076306 b2076306 18000 18000 ∧
    cash a2076306 = 1906024 ∧ cash b2076306 = 1906024 := by
  unfold seen; decide

def lender (x : Nat) := SharedLearning.Terms.next 3300000 720000
  (shift a2076306 (-(x:Int))) 1440000 S2076306.bills
def borrower (y : Nat) := SharedLearning.Terms.next 3300000 720000
  (shift b2076306 (-(y:Int))) 0 (T2076306.bills.take 3)

/-- Clear the initial loan, both middle runs and the second transfer.
The borrower must also complete batches 60, 61 and 62. -/
def keeps63 (x y k : Nat) :=
  let a := shift a2076306 (-(x:Int))
  let b := shift b2076306 (-(y:Int))
  k ≤ 720000 ∧ send 3300000 (shift a (-720000)) (shift b (-720000)) 720000 ∧
    makes 3300000 a 1440000 ∧ makes 3300000 b 0 ∧
    send 3300000 (borrower y) (lender x) k ∧ makes 3300000 (borrower y) k

def keeps90 (x k : Nat) :=
  funded 3300000 (lender x).bills ((lender x).opening + k)

theorem balances (x y : Nat) (fee : x+y ≤ 38483) :
    (lender x).opening = 540188 - x ∧ (borrower y).opening = 1350438 - y := by
  have a : band 3300000 a2076306.bills 913549 1942024 38164 :=
    by unfold band; decide +kernel
  have b : band 3300000 b2076306.bills 2285303 2662024 (-591586) :=
    by unfold band; decide +kernel
  have s : a2076306.opening = 2662024 := rfl
  have t : b2076306.opening = 2662024 := rfl
  dsimp only [lender,borrower,SharedLearning.Terms.next,shift]
  rw [s,t,outcome a (by omega) (by omega),outcome b (by omega) (by omega)]
  omega

theorem limits (x y k : Nat) (fee : x+y ≤ 38483) :
    (keeps63 x y k ↔ k+y ≤ 379718) ∧ (keeps90 x k ↔ 373742+x ≤ k) := by
  have a : band 3300000 a2076306.bills 913549 1942024 38164 :=
    by unfold band; decide +kernel
  have b : band 3300000 b2076306.bills 2285303 2662024 (-591586) :=
    by unfold band; decide +kernel
  have s : a2076306.opening = 2662024 := rfl
  have t : b2076306.opening = 2662024 := rfl
  have l : band 3300000 (lender x).bills 913930 1260188 136602 := by
    change band _ S2076306.bills _ _ _
    unfold band; decide +kernel
  have r : required 3300000 0 (borrower y).bills = some 970720 := by
    change required _ _ (T2076306.bills.take 3) = _
    decide +kernel
  have enter (z : Int) : funded 3300000 (borrower y).bills z ↔ 970720 ≤ z := by
    constructor
    · intro h
      obtain ⟨m,e,q⟩ := (PaidConcepts.exact _ _ _ _ h.1).mp h.2
      rw [r] at e
      cases e
      exact q
    · intro h
      exact ⟨by omega,(PaidConcepts.exact _ _ _ _ (by omega)).mpr ⟨970720,r,h⟩⟩
  obtain ⟨u,v⟩ := balances x y fee
  have ta (z : Int) : till ⟨z,a2076306.bills⟩ = 36000 := rfl
  have tb (z : Int) : till ⟨z,b2076306.bills⟩ = 36000 := rfl
  have tu : till (lender x) = 36000 := rfl
  have tv : till (borrower y) = 36000 := rfl
  dsimp only [keeps63,keeps90,send,makes,shift]
  simp only [s,t,ta,tb,tu,tv,u,v,permit a,permit b,permit l,enter]
  omega

theorem joint (x y : Nat) (fee : x+y ≤ 38483) :
    (∃ k, keeps63 x y k ∧ keeps90 x k) ↔ x+y ≤ 5976 := by
  constructor
  · rintro ⟨k,h⟩
    rw [(limits x y k fee).1,(limits x y k fee).2] at h
    omega
  · intro h
    refine ⟨373742+x,?_⟩
    rw [(limits x y _ fee).1,(limits x y _ fee).2]
    omega

/-- The four stated obligations. This promise does not include the
fourth pair's lender completing 90, nor all other loans being harmless. -/
def protects (f : Int → Nat) :=
  done324 18000 18000 720000 (f (cash a1262324)) ∧
  done308 18000 18000 720000 (f (cash a2076308)) ∧
  done320 18000 18000 720000 (f (cash a2076320)) ∧
  keeps63 18000 18000 (f (cash a2076306))

def offer (t : Tree) (z : Int) := runTree (Balance.probe z) t

def interval : Tree := fork 1910000 (.stop 360000) (fork 2020000 (.stop 428820) (.stop 360000))

theorem twoValues (z : Int) :
    cost (Balance.probe z) interval ≤ 2 ∧
    (offer interval z = 360000 ∨ offer interval z = 428820) := by
  unfold offer interval fork
  cases a : Balance.probe z 1910000 <;> cases b : Balance.probe z 2020000 <;>
    simp [runTree,cost,a,b]

theorem success : protects (offer interval) := by
  have a : offer interval (cash a1262324) = 428820 := rfl
  have b : offer interval (cash a2076308) = 428820 := rfl
  have c : offer interval (cash a2076320) = 360000 := rfl
  have d : offer interval (cash a2076306) = 360000 := rfl
  rw [protects,a,b,c,d,done324,taxed,terms308,terms320,(limits 18000 18000 _ (by decide)).1]
  decide

/-- One threshold is inadequate even with arbitrary numeric leaves.
Bounds are only imposed on the four actual paths. -/
theorem frontier (d : Nat) :
    (∃ t : Tree, protects (offer t) ∧
      ∀ z ∈ [cash a2076306,cash a1262324,cash a2076308,cash a2076320],
        cost (Balance.probe z) t ≤ d) ↔ 2 ≤ d := by
  constructor
  · rintro ⟨t,⟨old,_,right,left⟩,time⟩
    by_cases h : 2 ≤ d
    · exact h
    have lo : cost (Balance.probe (cash a2076306)) t ≤ 1 :=
      Nat.le_trans (time _ (by simp)) (by omega)
    have mid : cost (Balance.probe (cash a1262324)) t ≤ 1 :=
      Nat.le_trans (time _ (by simp)) (by omega)
    have hi : cost (Balance.probe (cash a2076320)) t ≤ 1 :=
      Nat.le_trans (time _ (by simp)) (by omega)
    have one := Balance.ordered 1 t (cash a2076306) (cash a1262324) (by decide)
    have two := Balance.ordered 1 t (cash a1262324) (cash a2076320) (by decide)
    have bound := Balance.small 1 t (cash a2076320)
    change _ < 2 at bound
    by_cases e : Balance.rank 1 t (cash a2076306) = Balance.rank 1 t (cash a1262324)
    · have same : offer t (cash a2076306) = offer t (cash a1262324) :=
        Balance.same 1 t _ _ lo mid e
      rw [same,(limits 18000 18000 _ (by decide)).1] at left
      rw [done324,taxed] at old
      omega
    · have same : offer t (cash a1262324) = offer t (cash a2076320) :=
        Balance.same 1 t _ _ mid hi (by omega)
      rw [same] at old
      exact (conflict _ _ _ _ ⟨old,right⟩).elim
  · intro h
    exact ⟨interval,success,fun z _ => Nat.le_trans (twoValues z).1 h⟩

#print axioms offer306
#print axioms balances
#print axioms limits
#print axioms joint
#print axioms twoValues
#print axioms success
#print axioms frontier

end Protection
