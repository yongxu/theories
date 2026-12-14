import Potential
import ReturnReading

/-!
# Two neighboring transports can change and return without a shared distinction

Use the equal-rank branch of Square.solve throughout the field. No control
over the interior. A record is local to one of two consecutive south edges.
Only fields in which the first crossing changed the west input and the
second really restored it are retained. Boundary streams are unrestricted.
-/

namespace FieldReturn

open Contact Contact.Square ReturnReading
open Dao.Core.CommonReading
open Dao.Core.Unfolding (Reach)

universe u
variable {G Z : Type u} [Group G]

def trial (G : Type u) [Group G] : Test G G G where
  act := carry
  back y := carry y⁻¹
  read := id
  accepts t v := v ≠ t

theorem faithful : Faithful (trial G) := by
  refine ⟨undo,?_⟩
  intro x t u
  change carry x⁻¹ t = carry x⁻¹ u ↔ t = u
  refine ⟨fun h => ?_,congrArg _⟩
  simpa only [undo] using congrArg (carry (x⁻¹)⁻¹) h

theorem difference (x y t : G) : carry y⁻¹ (carry x t) = t ↔ Commute (y⁻¹*x) t := by
  rw [← compose,fixed]

/-- An overlap cannot be dismissed as an unchanged or empty input.
The relative operation itself is an admissible witness. -/
theorem touch {x y : G} (h : ¬ Commute x y) : (overlap (trial G)).step x () y := by
  let t := y⁻¹*x
  have moved : carry x t ≠ t := by
    intro e
    have c := (fixed _ _).mp e
    have z := c.mul_right (Commute.refl x).inv_right
    have cy : Commute x y⁻¹ := by simpa only [t,mul_inv_cancel_right] using z
    exact h (by simpa using cy.inv_right)
  exact ⟨t,moved,(returnIff faithful x y t).mp ((difference x y t).mpr (Commute.refl _))⟩

/-- Any two noncentral operations have a common noncommuting partner. -/
theorem partner {x y a b : G} (ha : ¬ Commute x a) (hb : ¬ Commute y b) :
    ∃ c, ¬ Commute x c ∧ ¬ Commute c y := by
  by_cases h : Commute x b
  · by_cases k : Commute a y
    · refine ⟨a*b,fun e => ha ?_,fun e => hb ?_⟩
      · simpa only [mul_inv_cancel_right] using e.mul_right h.inv_right
      · simpa only [inv_mul_cancel_left] using k.symm.inv_right.mul_right e.symm
    · exact ⟨a,ha,k⟩
  · exact ⟨b,h,fun c => hb c.symm⟩

theorem linked (s t : Returned (trial G)) :
    Linked Returned.first Returned.second s t := by
  have effect (a : Returned (trial G)) : ¬ Commute a.first a.input :=
    fun eq => a.seen ((fixed _ _).mpr eq)
  obtain ⟨c,sc,ct⟩ := partner (effect s) (effect t)
  apply (ReturnReading.linkedIff faithful s t).mpr
  exact Reach.trans (Reach.ofStep (a := ()) (touch sc)) (Reach.ofStep (a := ()) (touch ct))

/-- Put the same transport law at every cell. -/
def grid (s t : Nat → G) := run (fun _ => 0) s t

theorem horizontal (s t : Nat → G) (i j : Nat) : (grid s t).h i j = s i := by
  induction j with
  | zero => exact (runs _ _ _).bottom _
  | succ j ih =>
    unfold grid at *
    rw [(runs _ s t).up]
    simp only [solve,le_refl,if_true,ih]

theorem crossing (s t : Nat → G) (i j : Nat) :
    (grid s t).v (i+1) j = carry (s i) ((grid s t).v i j) := by
  have h := horizontal s t i j
  unfold grid at *
  rw [(runs _ s t).across,h]
  simp only [solve,le_refl,if_true]

/-- The first input need not be injected at the cell. Each requested
input has a west boundary value, however far away the cell lies. -/
theorem feed (s : Nat → G) (i : Nat) (v : Nat → G) : ∃ t, ∀ j, (grid s t).v i j = v j := by
  induction i generalizing v with
  | zero => exact ⟨v,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨t,eq⟩ := ih (fun j => carry (s i)⁻¹ (v j))
    refine ⟨t,fun j => ?_⟩
    rw [crossing,eq]
    simpa only [inv_inv] using undo (s i)⁻¹ (v j)

structure Passage (G : Type u) [Group G] (i j : Nat) where
  south : Nat → G
  west : Nat → G
  changed : (grid south west).v (i+1) j ≠ (grid south west).v i j
  restored : (grid south west).v (i+2) j = (grid south west).v i j

variable {i j : Nat}

def left (p : Passage G i j) := (grid p.south p.west).h i j

def right (p : Passage G i j) := (grid p.south p.west).h (i+1) j

def extract (p : Passage G i j) : Returned (trial G) := by
  refine ⟨left p,(right p)⁻¹,(grid p.south p.west).v i j,?_,?_⟩
  · change carry (left p) _ ≠ _
    rw [left,horizontal,← crossing]
    exact p.changed
  · change carry ((right p)⁻¹)⁻¹ (carry (left p) _) = _
    rw [inv_inv,right,left,horizontal,horizontal,← crossing,← crossing]
    exact p.restored

theorem realize (i j : Nat) (a : Returned (trial G)) :
    ∃ p : Passage G i j, left p = a.first ∧ right p = a.second⁻¹ ∧
      (grid p.south p.west).v i j = a.input := by
  let s (k : Nat) := if k = i then a.first else a.second⁻¹
  have x : s i = a.first := if_pos rfl
  have y : s (i+1) = a.second⁻¹ := if_neg (Nat.succ_ne_self _)
  obtain ⟨t,h⟩ := feed s i (fun _ => a.input)
  have eq := h j
  have ch : (grid s t).v (i+1) j ≠ (grid s t).v i j := by
    rw [crossing,eq,x]
    exact a.seen
  have ret : (grid s t).v (i+2) j = (grid s t).v i j := by
    rw [crossing,crossing,eq,x,y]
    exact a.done
  exact ⟨⟨s,t,ch,ret⟩,(horizontal s t i j).trans x,(horizontal s t (i+1) j).trans y,eq⟩

/-- The two sides are allowed different decoders. Every independent
answer on these real fields is constant at this pair of locations. -/
theorem constant (q : Passage G i j → Z) (dec : Independent left right q)
    (p r : Passage G i j) : q p = q r := by
  obtain ⟨⟨f,h⟩,⟨g,k⟩⟩ := dec
  have both : Independent Returned.first Returned.second
      (fun a : Returned (trial G) => f a.first) := by
    refine ⟨⟨f,fun _ => rfl⟩,fun y => g y⁻¹,fun a => ?_⟩
    obtain ⟨w,x,y,_⟩ := realize i j a
    exact (congrArg g y.symm).trans ((k w).trans ((h w).symm.trans (congrArg f x)))
  exact (h p).symm.trans ((forced _ _ both (linked (extract p) (extract r))).trans (h r))

#print axioms faithful
#print axioms difference
#print axioms touch
#print axioms partner
#print axioms linked
#print axioms horizontal
#print axioms crossing
#print axioms feed
#print axioms realize
#print axioms constant

end FieldReturn
