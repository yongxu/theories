import Access

/-!
# A reader who has not been told the delay

Keep the same readout, both devices and the single line. Let the
reader retain the answers on a walk at speed at most two. A route
may depend on observations. A record that suffices for an answer
must exclude every opposite answer along that very route.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open ReturnPass (Piece)
open Dao.Core

structure Past where
  delay : Nat
  here : Bool

def boundary (p : Past) := p.delay + (!p.here).toNat

/-- Elapsed time t starts at arrival, displacement x at the old register. -/
def see (p : Past) (t : Nat) (x : Int) :=
  register (path false p.here (15+(p.delay+t))).field (10+x)

theorem what (p : Past) (t : Nat) (x : Int) :
    see p t x = true ↔ (boundary p : Int) + t ≤ x ∨ x ≤ -(28+p.delay+(t:Int)) := by
  have off (i : Int) : (path false p.here (15+(p.delay+t))).field i = false ↔
      ¬ (-16-((p.delay+t:Nat):Int) ≤ i ∧ i ≤ tip p.here + ((p.delay+t:Nat):Int)) := by
    rw [Bool.eq_false_iff,Ne,front]
  rw [see,register,Bool.not_eq_true',Bool.or_eq_false_iff,off,off]
  rcases p with ⟨d,h⟩
  cases h <;> simp [tip,boundary] <;> omega

structure Trip where
  atTime : Nat → Int
  home : atTime 0 = 0
  speed : ∀ i, -2 ≤ atTime (i+1)-atTime i ∧ atTime (i+1)-atTime i ≤ 2

def Trip.test (r : Trip) (p : Past) (t : Nat) := see p t (r.atTime t)

def Trip.word (r : Trip) : Nat → List (Move 2)
  | 0 => []
  | t+1 => r.word t ++ [⟨r.atTime (t+1)-r.atTime t,r.speed t⟩]

theorem visit (r : Trip) (u z : Piece) (p : Past) (t : Nat) :
    (r.word t).foldl (walk false 2) (arrive u z false p.here (15+p.delay) 10) =
      arrive u z false p.here (15+(p.delay+t)) (10+r.atTime t) := by
  induction t with
  | zero => rw [r.home]; rfl
  | succ t ih =>
    rw [Trip.word,List.foldl_append,ih]
    change arrive u z false p.here (15+(p.delay+t)+1)
      (10+r.atTime t+(r.atTime (t+1)-r.atTime t)) = _
    rw [show 10+r.atTime t+(r.atTime (t+1)-r.atTime t) = 10+r.atTime (t+1) by omega]
    rfl

theorem actualTest (r : Trip) (u z : Piece) (p : Past) (t : Nat) :
    Continuation.after (walk false 2) ask (r.word t,())
      (arrive u z false p.here (15+p.delay) 10) ↔ r.test p t = true := by
  change ask () ((r.word t).foldl _ _) ↔ _
  rw [visit]
  change register (machines u z false p.here (15+(p.delay+t))).line (10+r.atTime t) = true ↔ _
  rw [(followsPath u z false p.here _).1]
  rfl

theorem speedBound (r : Trip) (i j : Nat) (l : i ≤ j) :
    r.atTime i-2*((j:Int)-i) ≤ r.atTime j ∧ r.atTime j ≤ r.atTime i+2*((j:Int)-i) := by
  induction l with
  | refl => omega
  | @step t _ ih =>
    have h := r.speed t
    rw [← Nat.succ_eq_add_one] at h
    omega

def sweep (turn : Nat) : Trip where
  atTime t := if t ≤ turn then 2*(t:Int) else 4*(turn:Int)-2*t
  home := by simp
  speed := by intro i; split <;> split <;> omega

theorem firstEdge (p : Past) {t turn : Nat} (l : t ≤ turn) :
    (sweep turn).test p t = true ↔ boundary p ≤ t := by
  rw [Trip.test,what]
  simp only [sweep,if_pos l]
  omega

theorem farEdge (p : Past) (turn : Nat) :
    (sweep turn).test p (4*turn+27+boundary p) = !p.here := by
  rw [Bool.eq_iff_iff,Trip.test,what]
  simp only [sweep,if_neg (show ¬ 4*turn+27+boundary p ≤ turn by omega)]
  rcases p with ⟨d,h⟩
  cases h <;> simp [boundary] <;> omega

#print axioms what
#print axioms actualTest
#print axioms speedBound
#print axioms firstEdge
#print axioms farEdge

end ReturnFuel.Rebuild.Fault.Front
