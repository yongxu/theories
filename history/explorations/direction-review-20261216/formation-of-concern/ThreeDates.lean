import TakingEarlier

/- Three strictly decreasing weights a,b,c. E permits taking both things
   earlier, M only moving the first, O omitting the first, L taking the
   first alone on the final date. The four possibilities need not come
   from independent switches. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates

def ahead (a b c : Nat) (E M O L : Prop) (w x y : Nat) :=
  let original := a*w + b*x + c*y
  a*w + b*w + c*w < original ∧
  a*x + b*w + c*w < original ∧
  a*w + b*x + c*w < original ∧
  (E → a*x + b*y + c*w < original) ∧
  (M → a*x + b*w + c*y < original) ∧
  (O → a*w + b*w + c*y < original) ∧
  (L → a*w + b*w + c*x < original)

def boundary (a b c : Nat) (E M O : Prop) :=
  ¬(M ∧ O) ∧ (E → ¬O ∧ b*b < a*c)

variable {a b c w x y : Nat} {E M O L : Prop}

private theorem middleGap (ab : b < a) (bc : c < b)
    (xh : x < w) (yh : w < y)
    (idles : a*w + b*w + c*w < a*w + b*x + c*y)
    (early : a*x + b*y + c*w < a*w + b*x + c*y) :
    b*b < a*c := by
  have h : (b-c)*b < (a-b)*c := by
    obtain ⟨g,eg⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ab)
    obtain ⟨f,ef⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt bc)
    obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt xh)
    obtain ⟨m,em⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt yh)
    have first : b*n < c*m := by
      rw [em,en] at idles
      simp only [Nat.mul_add] at idles
      omega
    have second : f*m < g*n := by
      rw [em,en,eg,ef] at early
      simp only [Nat.add_mul,Nat.mul_add] at early
      omega
    have fpos : 0 < f := by omega
    have chain : (f*b)*n < (g*c)*n := by
      have h1 := Nat.mul_lt_mul_of_pos_left first fpos
      have h2 := Nat.mul_le_mul_left c (Nat.le_of_lt second)
      rw [← Nat.mul_assoc f c,Nat.mul_comm f c,Nat.mul_assoc c f] at h1
      rw [Nat.mul_comm g c,Nat.mul_assoc c g,Nat.mul_assoc f b]
      exact Nat.lt_of_lt_of_le h1 h2
    rw [show b-c=f by omega,show a-b=g by omega]
    exact Nat.lt_of_mul_lt_mul_right chain
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm c b] at h
  have := Nat.mul_le_mul_left b (Nat.le_of_lt bc)
  have := Nat.mul_le_mul_right c (Nat.le_of_lt ab)
  omega

theorem restriction (ab : b < a) (bc : c < b) (h : ahead a b c E M O L w x y) :
    boundary a b c E M O := by
  obtain ⟨idle,_,last,both,move,drop,_⟩ := h
  have ypos : w < y := Nat.lt_of_mul_lt_mul_left (by
    show c*w < c*y; omega)
  have low (m : M) : x < w := by
    apply Nat.lt_of_not_ge
    intro ge
    have := swap_mul (Nat.le_of_lt ab) ge
    have := move m
    omega
  have high (o : O) : w < x := Nat.lt_of_mul_lt_mul_left (by
    show b*w < b*x; have := drop o; omega)
  refine ⟨fun ⟨m,o⟩ => Nat.lt_asymm (low m) (high o),?_⟩
  intro e
  have cost : x < w := by
    apply Nat.lt_of_not_ge
    intro ge
    have := swap_mul (Nat.le_of_lt ab) ge
    have := swap_mul (Nat.le_of_lt bc) (Nat.le_of_lt ypos)
    have := both e
    omega
  exact ⟨fun o => Nat.lt_asymm cost (high o),middleGap ab bc cost ypos idle (both e)⟩

/-- The valuation is constructed for the given weights. No bound on
    the size of the weights or a separately posited ordering of goods. -/
theorem threeDates (ab : b < a) (bc : c < b) (positive : 0 < c) :
    (∃ w x y, ahead a b c E M O L w x y) ↔ boundary a b c E M O := by
  constructor
  · rintro ⟨w,x,y,h⟩; exact restriction ab bc h
  · rintro ⟨separate,shape⟩
    by_cases both : E
    · obtain ⟨no,curve⟩ := shape both
      have h := Nat.mul_lt_mul_of_pos_right ab (show 0 < b by omega)
      refine ⟨b,0,a+b,?_⟩
      simp only [ahead,Nat.mul_add,Nat.mul_zero,Nat.mul_comm b a,Nat.mul_comm c a]
      exact ⟨by omega,by omega,by omega,fun _ => by omega,fun _ => by omega,
        fun o => (no o).elim,fun _ => by omega⟩
    by_cases yes : O
    · have no : ¬M := fun m => separate ⟨m,yes⟩
      have h : a+1 ≤ c*(a+1) := Nat.le_mul_of_pos_left _ positive
      refine ⟨0,1,a+1,?_⟩
      simp only [ahead,Nat.mul_zero,Nat.mul_one]
      exact ⟨by omega,by omega,by omega,fun e => (both e).elim,fun m => (no m).elim,
        fun _ => by omega,fun _ => by omega⟩
    · have h : b+1 ≤ c*(b+1) := Nat.le_mul_of_pos_left _ positive
      refine ⟨1,0,b+1+1,?_⟩
      simp only [ahead,Nat.mul_zero,Nat.mul_succ]
      rw [Nat.mul_succ] at h
      exact ⟨by omega,by omega,by omega,fun e => (both e).elim,fun _ => by omega,
        fun o => (yes o).elim,fun _ => by omega⟩

#print axioms threeDates
end OrbitAudit.Stock.Dates
