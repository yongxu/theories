import VisitField

/-!
# Travel along the line with a translating two-site detector

A signed displacement not exceeding v in absolute value per tick.
Count actual distance in addition to the elapsed time. A prescribed
rightward distance up to v·n is attainable without backtracking.
-/
namespace ReturnFuel.Rebuild.Fault.Front

abbrev Move (v : Nat) := {j : Int // -(v:Int) ≤ j ∧ j ≤ (v:Int)}

variable {v : Nat}

def offset : List (Move v) → Int
  | [] => 0
  | j::t => j.val + offset t

def distance : List (Move v) → Nat
  | [] => 0
  | j::t => j.val.natAbs + distance t

theorem travel (word : List (Move v)) :
    offset word ≤ (distance word : Int) ∧ distance word ≤ v * word.length := by
  induction word with
  | nil => simp [offset,distance]
  | cons j t ih =>
    rw [offset,distance,List.length_cons,Nat.mul_succ]
    obtain ⟨lo,hi⟩ := j.property
    omega

theorem forward (v n k : Nat) (can : k ≤ v*n) :
    ∃ word : List (Move v), word.length = n ∧ offset word = (k : Int) ∧ distance word = k := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := by simpa using can
    subst k
    exact ⟨[],rfl,rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ] at can
    obtain ⟨word,len,off,cost⟩ := ih (k-v) (by omega)
    let m : Move v := ⟨((min v k : Nat) : Int),by omega⟩
    refine ⟨m::word,by rw [List.length_cons,len],?_⟩
    rw [offset,distance,off,cost]
    dsimp only [m]
    omega

#print axioms travel
#print axioms forward

end ReturnFuel.Rebuild.Fault.Front
