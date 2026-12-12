import JointTrace

/-!
# What is still available after a double inward draw?

One round lasts three ticks. In addition to both original cuts, a party
may leave its pair alone. No write to the work line is available, even
after a breakdown. The alternatives below describe the entire integer
line. Each surviving outside light can be collected once, at any date.
-/

namespace WorkReserve

open Dao.Core.LocalRegeneration ReturnSupport PlacementTable OtherWrite DistributedReturn JointTrace

inductive Cut where
  | skip | outer | inner

def inside : Cut → Bool
  | .skip => false
  | .outer => false
  | .inner => true

def outside : Cut → Bool
  | .skip => false
  | .outer => true
  | .inner => false

def request (f : Bool → Int) : Cut → List Int
  | .skip => []
  | .outer => [f false]
  | .inner => [f true]

def cuts (b : Bool) (x y : Cut) :=
  request (pickL b) x ++ request (pickR b) y

def collect (t : State) (b : Bool) (x y : Cut) :=
  evolve (remove (cuts b x y) t) 3

def full (b : Bool) : State := light (second b B) (if b then [-9,-6] else [-8,-7])

theorem reached (b r s : Bool) : Same (six b r B s) (full b) := by
  apply (optimal b r B s).2.1.trans
  intro i
  unfold goal full light
  rw [secondEq]

/-- The two flags are remaining, uncollected outer ends. -/
def remnant (b l r : Bool) : State := fun i =>
  if i = pickL b false then l else if i = pickR b false then r else holes b true true i

def outcome (b : Bool) (x y : Cut) :=
  if inside x && inside y then remnant (!b) true true else full (!b)

theorem available (b u v : Bool) :
    full b (pickL b u) = true ∧ full b (pickR b v) = true ∧
    pickL b u ≠ pickR b v := by
  cases b <;> cases u <;> cases v <;> exact ⟨rfl,rfl,by decide⟩

theorem stock (b l r : Bool) :
    remnant b l r (pickL b true) = false ∧ remnant b l r (pickR b true) = false ∧
    remnant b l r (pickL b false) = l ∧ remnant b l r (pickR b false) = r := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem phase (b l r : Bool) :
    full b 7 = b ∧ remnant b l r 7 = b := by cases b <;> exact ⟨rfl,rfl⟩

private theorem beforeLast (b : Bool) (x y : Cut) :
    Same (evolve (remove (cuts b x y) (full b)) 2)
      (holes b (inside x && inside y) (inside x && inside y)) := by
  -- With both cuts present this is precisely the earlier two-site calculation.
  have both (u v : Bool) :
      Same (evolve (remove [pickL b u,pickR b v] (full b)) 2)
        (holes b (u && v) (u && v)) :=
    ((reached b false false).symm.remove _).step.step.trans (joint b false false u v)
  have one (z : List Int) (h : Same (step (remove z (full b))) (holes (!b) false false)) :
      Same (evolve (remove z (full b)) 2) (holes b false false) := by
    apply h.step.trans
    cases b <;> exact collapse _ _ _
  cases x <;> cases y
  all_goals first | exact both false false | exact both false true |
    exact both true false | exact both true true |
    (apply one; cases b <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | 2 | 3 | _+4 => rfl)

private theorem third (b h : Bool) :
    Same (step (holes b h h)) (if h then remnant (!b) true true else full (!b)) := by
  cases b <;> cases h <;> refine checked rfl ?_ <;> intro n <;>
    match n with | 0 | 1 | 2 | 3 | _+4 => rfl

theorem live {t : State} {b : Bool} (h : Same t (full b)) (x y : Cut) :
    Same (collect t b x y) (outcome b x y) :=
  (h.remove _).step.step.step.trans ((beforeLast b x y).step.trans (third b _))

private theorem drift (b l r : Bool) :
    Same (step (remnant b l r)) (remnant (!b) l r) := by
  cases b <;> cases l <;> cases r <;> refine checked rfl ?_ <;> intro n <;>
    match n with | 0 | 1 | 2 | 3 | _+4 => rfl

private theorem depletedStep (b l r : Bool) (x y : Cut) :
    Same (step (remove (cuts b x y) (remnant b l r)))
      (remnant (!b) (l && !(outside x)) (r && !(outside y))) := by
  apply Same.trans _ (drift b _ _)
  apply Same.step
  intro i
  by_cases hl : i = pickL b false
  · rw [hl]
    cases b <;> cases x <;> cases y <;> first | rfl | (cases l <;> rfl)
  by_cases hr : i = pickR b false
  · rw [hr]
    cases b <;> cases x <;> cases y <;> first | rfl | (cases r <;> rfl)
  by_cases il : i = pickL b true
  · rw [il,remove,(stock b l r).1,(stock b _ _).1]
    rfl
  by_cases ir : i = pickR b true
  · rw [ir,remove,(stock b l r).2.1,(stock b _ _).2.1]
    rfl
  have miss {j : Int} {t : List Int} (u : i ≠ j) (rest : t.contains i = false) :
      (j :: t).contains i = false := by
    change ((i == j) || t.contains i) = false
    cases e : (i == j)
    · exact rest
    · exact False.elim (u (of_decide_eq_true e))
  have quiet : (cuts b x y).contains i = false := by
    have tail : (request (pickR b) y).contains i = false := by
      cases y
      · rfl
      · exact miss hr (t := []) rfl
      · exact miss ir (t := []) rfl
    cases x
    · exact tail
    · exact miss hl tail
    · exact miss il tail
  unfold remove remnant
  rw [quiet,if_neg hl,if_neg hr,if_neg hl,if_neg hr]
  cases holes b true true i <;> rfl

theorem depleted {t : State} {b l r : Bool} (h : Same t (remnant b l r)) (x y : Cut) :
    Same (collect t b x y)
      (remnant (!b) (l && !(outside x)) (r && !(outside y))) := by
  apply (h.remove _).step.step.step.trans
  apply (depletedStep b l r x y).step.step.trans
  apply (drift _ _ _).step.trans
  cases b <;> exact drift _ _ _

/-- Even arbitrary additional deletions, between as well as at the round
boundaries, can never bring the facing ends back. -/
def Below (s t : State) := ∀ i, s i = true → t i = true

theorem belowStep {s t : State} (h : Below s t) : Below (step s) (step t) := by
  have inc (i : Int) : (s i).toNat ≤ (t i).toNat := by
    cases u : s i
    · exact Nat.zero_le _
    · rw [h i u]
      exact Nat.le_refl _
  intro i lit
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true lit)
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (inc _) (inc _)) (inc _)) (inc _)))

def erode (s : State) (ds : List (List Int)) :=
  ds.foldl (fun t z => step (remove z t)) s

def nextPhase (b : Bool) (ds : List (List Int)) :=
  ds.foldl (fun p _ => !p) b

theorem neverBack {s : State} {b l r : Bool} (h : Below s (remnant b l r))
    (ds : List (List Int)) :
    Below (erode s ds) (remnant (nextPhase b ds) l r) := by
  induction ds generalizing s b with
  | nil => exact h
  | cons z ds ih =>
    have v : Below (remove z s) (remnant b l r) := by
      intro i a
      apply h
      unfold remove at a
      cases e : s i
      · rw [e] at a
        exact False.elim (Bool.noConfusion a)
      · rfl
    exact ih (b := !b) (s := step (remove z s))
      (fun i u => (drift b l r i).symm.trans (belowStep v i u))

#print axioms belowStep
#print axioms reached
#print axioms available
#print axioms stock
#print axioms phase
#print axioms live
#print axioms depleted
#print axioms neverBack

end WorkReserve
