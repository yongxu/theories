import TheHiddenPair
import NoFreeRecord

/-! A different residue for each history. Both future choices
are possible again, and every positive deadline of the plain
stock is recovered. We pay one more attempt for exact selection. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Hidden JointDecision.Hidden.Delivery
open JointDecision.Attempts JointDecision.Attempts.Futures Later

def w : M := sr 8
def left := insert k stock
def right := insert w stock

theorem newBoth : k ∉ stock ∧ w ∉ stock ∧ k ≠ w ∧ canMake stock k ∧ canMake stock w :=
  by decide

theorem reciprocal : crosses stock k w ∧ crosses stock w k := by
  exact ⟨⟨r 2,k,by decide,.inr rfl,by decide⟩,⟨w,r 2,by decide,.inl rfl,by decide⟩⟩

theorem samePowers : ∀ goal n, serves left right goal n ↔ within stock goal n := by
  obtain ⟨x,y,neq,l,r⟩ := newBoth
  exact (allDeadlines x y neq l r).mpr ⟨reciprocal.2,reciprocal.1⟩

/-- In particular, the old joint loss vanishes, with the same
number of attempts. No indication of the origin is supplied. -/
theorem regained : ¬serves stock left {a,b} 3 ∧ serves left right {a,b} 3 :=
  ⟨joint.2.2.1,(samePowers _ _).mpr before⟩

def present (first : Bool) := if first then left else right

def prepare : Plan M :=
  .ask (sr 4) (r 6) (fixed [(r 4,k)]) (fixed [(sr 6,r 2),(r 4,w)])

def select (old : Bool) : Plan M :=
  if old then .ask (r 4) k (fixed [(sr 4,r 6)]) (fixed [(r 4,w),(sr 6,r 2)])
  else .ask (r 6) k (fixed [(sr 6,r 4)]) (fixed [(r 2,w),(sr 4,r 4)])

def startWith (first : Bool) := if first then stock.erase (sr 6) else stock.erase (sr 4)

theorem sameStart (h : Route) : Later.before d p q h = startWith h.earlier := by
  rw [Later.before,realStart free ne]
  cases h.earlier <;> decide

theorem stage (first : Bool) : finish (startWith first) 3 prepare = present first := by
  cases first <;> decide

theorem later (old first : Bool) :
    finish (present first) 3 (select old) = startWith (if old then first else !first) := by
  cases old <;> cases first <;> decide

theorem handoff (h : Route) (old : Bool) :
    let s := finish (Later.before d p q h) 3 prepare
    s = present h.earlier ∧ stock ⊆ s ∧
      finish s 3 (select old) = want d powers p q (result old h) := by
  dsimp only
  rw [sameStart,stage,later]
  unfold result
  cases old <;> cases h.earlier <;> decide

/-- A fixed sequence of four also makes these deliveries. -/
def fixedFour : Script M := [(sr 4,r 6),(sr 6,r 2),(r 4,k),(r 4,w)]

theorem noFeedback (first : Bool) : run (startWith first) fixedFour = present first := by
  cases first <;> decide

/-- One step of waiting room for either exact choice has been
spent. This is a statement about the number of attempted contacts. -/
theorem cannotHurry (old : Bool) :
    ¬∃ tree, ∀ first, finish (present first) 2 tree =
      startWith (if old then first else !first) := by
  rintro ⟨tree,h⟩
  cases old
  · apply price (s := stock) (t := right) (u := left) (a := sr 6) (b := sr 4)
      (by decide) (by decide) (by decide)
      (fun goal n yes => servesComm.mp ((samePowers goal n).mpr yes))
    exact ⟨tree,h false,h true⟩
  apply price (s := stock) (t := left) (u := right) (a := sr 6) (b := sr 4)
    (by decide) (by decide) (by decide)
    (fun goal n => (samePowers goal n).mpr)
  exact ⟨tree,h true,h false⟩

theorem needsResponse (L : Script M) (l : ({k,w} : State M) ⊆ run left L)
    (r : ({k,w} : State M) ⊆ run right L) : 3 ≤ L.length := by
  obtain ⟨absK,absW,neq,_⟩ := newBoth
  exact coveredPair (s := left) (t := right) k w neq (mem_insert_self ..) (by simp [right,neq,absK])
    (by simp [left,neq.symm,absW])
    (fun x a b => by simp [left,right,a,b]) l r

theorem pairInTwo : serves left right {k,w} 2 := by
  apply (samePowers _ _).mpr
  exact ⟨[(sr 4,r 6),(sr 4,r 4)],le_rfl,by decide⟩

end InTime.Arrivals.Remainder
