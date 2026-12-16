import Turns

/-! A turn is a pair of equal consecutive inputs. The alternating
effect of delivery makes it a reversal in the motion towards zero.
Count how much progress all the turns together permit. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def turns (xs : List Bool) := (targets xs).length
def starts (b : Bool) (xs : List Bool) : Nat := if xs.head? = some b then 1 else 0

theorem add_turn (b : Bool) (xs : List Bool) :
    turns (b::xs) = turns xs + starts b xs := by
  simp only [turns,targets,List.length_append,List.length_map,starts]
  split <;> simp [Nat.add_comm]

theorem capacity (b : Bool) (xs : List Bool) : turns (b::xs) ≤ xs.length := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [add_turn,List.length_cons]
    have bound : starts b (a::xs) ≤ 1 := by unfold starts; split <;> decide
    have := ih a
    omega

theorem last_turn (b : Bool) (xs : List Bool) :
    turns (xs++[b]) = turns xs + starts b xs.reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,add_turn,ih,add_turn,List.reverse_cons]
    cases xs with
    | nil => cases a <;> cases b <;> decide
    | cons c xs =>
      have same : starts b ((c::xs).reverse ++ [a]) = starts b (c::xs).reverse := by
        have live : (c::xs).reverse ≠ [] := by simp
        cases z : (c::xs).reverse with
        | nil => contradiction
        | cons => rfl
      rw [same,show starts a ((c::xs)++[b]) = starts a (c::xs) from rfl]
      omega

theorem reverse_turns (xs : List Bool) : turns xs.reverse = turns xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.reverse_cons,last_turn,List.reverse_reverse,ih,add_turn]

theorem join (xs ys : List Bool) : turns (xs++ys) ≤ turns xs + turns ys + 1 := by
  induction xs with
  | nil => rw [List.nil_append]; omega
  | cons b xs ih =>
    rw [List.cons_append,add_turn,add_turn]
    cases xs with
    | nil =>
      rw [List.nil_append]
      have h : starts b ys ≤ 1 := by unfold starts; split <;> decide
      omega
    | cons a xs =>
      rw [show starts b ((a::xs)++ys) = starts b (a::xs) from rfl]
      omega

theorem turn_size (h : H) (a b : Bool) (on : port h = some b) :
    size (hit h a) = if a = b then size h+1 else size h-1 := by
  rw [read_outside] at on
  rw [size,hit_outside,size]
  unfold sign at on
  split at on
  · cases on; cases a <;> simp <;> omega
  · split at on
    · cases on; cases a <;> simp <;> omega
    · contradiction

/-- Starting by moving farther away incurs an additional unit in
this joint bound on distance and turns. -/
theorem towards (h : H) (b : Bool) (xs : List Bool)
    (on : port h = some b) (zero : outside (walk h xs) = 0) :
    size h + turns xs + starts b xs ≤ xs.length := by
  induction xs generalizing h b with
  | nil =>
    have x : outside h = 0 := zero
    rw [read_outside,x] at on
    contradiction
  | cons a xs ih =>
    rw [walk_cons] at zero
    rw [List.length_cons]
    have inc := turn_size h a b on
    by_cases same : a = b
    · subst a
      have sign : port (hit h b) = some (!b) := by
        rw [read_outside] at on
        rw [read_outside,hit_outside]
        unfold sign at *
        split at on
        · cases on; simp; repeat' first | omega | split | rfl
        · split at on
          · cases on; simp; omega
          · contradiction
      have cost := ih _ _ sign zero
      rw [if_pos rfl] at inc
      rw [add_turn,show starts b (b::xs) = 1 by simp [starts]]
      have bound : starts b xs ≤ 1 := by unfold starts; split <;> decide
      omega
    · rw [if_neg same] at inc
      rw [show starts b (a::xs) = 0 by simp [starts,same]]
      by_cases long : 1 < size h
      · have live : port (hit h a) = some a := by
          unfold hit
          rw [invisible h long,on]; cases a <;> cases b <;> first | rfl | contradiction
        have cost := ih _ _ live zero
        rw [add_turn]
        omega
      · have bound := capacity a xs
        omega

/-- Reaching silence at some point, possibly on the last pulse. -/
def Touch (h : H) (xs : List Bool) :=
  ∃ u v : List Bool, xs = u++v ∧ outside (walk h u) = 0

theorem allowances (h : H) (b : Bool) (xs : List Bool)
    (on : port h = some b) (inside : Touch h xs) :
    size h + turns xs + starts b xs ≤ xs.length ∧
    (outside (walk h xs) = outside h →
      2*size h + turns xs + starts b xs ≤ xs.length + 1) := by
  obtain ⟨u,v,rfl,zero⟩ := inside
  have there := towards h b u on zero
  have first : starts b (u++v) = starts b u := by
    cases u with
    | nil =>
      have z : outside h = 0 := zero
      rw [read_outside,z] at on; contradiction
    | cons => rfl
  have bound : turns (u++v) ≤ turns u + v.length := by
    cases v with
    | nil => simp
    | cons a xs =>
      have capacity := capacity a xs
      have extra := join u (a::xs)
      rw [List.length_cons]; omega
  have extra := join u v
  rw [List.length_append,first]
  refine ⟨by omega,?_⟩
  intro ends
  have back : outside (walk h v.reverse) = 0 := (return_middle h h u v ends).trans zero
  have cost := towards h b v.reverse on back
  rw [reverse_turns,List.length_reverse] at cost
  omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
