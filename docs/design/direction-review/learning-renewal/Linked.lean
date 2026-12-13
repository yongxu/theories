import Init

/-!
A price pair gives the cost before uptake and the cost of the handoff
after the yield arrives. The learned prices below are inputs. The ledger
does not infer periodicity of a world or of a learning procedure.
-/
namespace Linked

abbrev Bill := Nat × Nat

def «prefix» : List Bill :=
  [(50,5), (28,6), (27,7), (26,8), (29,8), (16,8), (27,8),
   (17,8), (16,8), (17,8), (17,8), (16,8), (17,8), (17,8),
   (28,8), (17,8), (17,8), (17,8), (27,8)]

def cycle : List Bill := [(17,8), (17,8), (18,8)]

def laps : Nat → List Bill
  | 0 => []
  | n + 1 => cycle ++ laps n

/-- Exact cash conservation with a natural-number balance after every
    handoff. No borrowing from the yield to pay for the visit itself. -/
def Run (y : Nat) : List Bill → Nat → Nat → Prop
  | [], b, z => z = b
  | (p,f) :: xs, b, z => p ≤ b ∧ ∃ c, p + f + c = b + y ∧ Run y xs c z

/-- Minimum starting balance to leave at least k after a finite trace. -/
def need (y k : Nat) : List Bill → Nat
  | [] => k
  | (p,f) :: xs => p + (f + need y k xs - y)

theorem needIff (y k : Nat) (xs : List Bill) (b : Nat) :
    (∃ z, Run y xs b z ∧ k ≤ z) ↔ need y k xs ≤ b := by
  induction xs generalizing b with
  | nil =>
    change (∃ z, z = b ∧ k ≤ z) ↔ k ≤ b
    exact ⟨fun ⟨_,eq,ok⟩ => eq ▸ ok, fun ok => ⟨b,rfl,ok⟩⟩
  | cons x xs ih =>
    obtain ⟨p,f⟩ := x
    rw [need]
    constructor
    · rintro ⟨z, ⟨pre,c,paid,run⟩,ok⟩
      have := (ih c).mp ⟨z,run,ok⟩
      omega
    · intro ok
      obtain ⟨z,run,left⟩ := (ih (b + y - (p + f))).mpr (by omega)
      exact ⟨z,⟨by omega,_,by omega,run⟩,left⟩

/-- Each complete lap includes all of its intermediate prepayments. -/
def Lasts (b y : Nat) : Prop :=
  ∃ c, Run y Linked.prefix b c ∧ ∀ n, ∃ z, Run y (laps n) c z

private theorem tailIff (b y : Nat) :
    (∀ n, ∃ z, Run y (laps n) b z) ↔ 26 ≤ y ∧ 17 ≤ b := by
  constructor
  · intro runs
    have bound (n : Nat) : need y 0 (laps n) ≤ b := by
      obtain ⟨z,h⟩ := runs n
      exact (needIff y 0 _ _).mp ⟨z,h,Nat.zero_le _⟩
    refine ⟨Nat.le_of_not_lt (fun low => ?_), ?_⟩
    · have drains (n : Nat) : n ≤ need y 0 (laps n) := by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          simp only [laps, cycle, List.cons_append, List.nil_append, need]
          omega
      exact Nat.not_succ_le_self b (Nat.le_trans (drains (b+1)) (bound (b+1)))
    · exact Nat.le_trans (Nat.le_add_right 17 _) (bound 1)
  · rintro ⟨gain, cash⟩ n
    have enough : need y 0 (laps n) ≤ 17 := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        simp only [laps, cycle, List.cons_append, List.nil_append, need]
        omega
    obtain ⟨z,run,_⟩ := (needIff y 0 _ _).mpr (Nat.le_trans enough cash)
    exact ⟨z,run⟩

theorem lastsIff (b y : Nat) : Lasts b y ↔ 26 ≤ y ∧ need y 17 Linked.prefix ≤ b := by
  constructor
  · rintro ⟨c,run,tail⟩
    obtain ⟨gain,cash⟩ := (tailIff c y).mp tail
    exact ⟨gain, (needIff y 17 Linked.prefix b).mp ⟨c,run,cash⟩⟩
  · rintro ⟨gain,cash⟩
    obtain ⟨c,run,left⟩ := (needIff y 17 Linked.prefix b).mpr cash
    exact ⟨c,run,(tailIff c y).mpr ⟨gain,left⟩⟩

theorem at26 (b : Nat) : Lasts b 26 ↔ 96 ≤ b :=
  (lastsIff b 26).trans ⟨fun h => h.2, fun h => ⟨Nat.le_refl _,h⟩⟩

#print axioms needIff
#print axioms lastsIff
#print axioms at26

end Linked
