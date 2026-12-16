import AnswerBack

/-! The fixed sender is the case with no checks. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem choose_line {m k n : Nat} {encode : Bool → List Bool}
    (ok : ByBeat m k n encode) : Fits m 0 k n (fun b => line (encode b)) := by
  obtain ⟨le,len,ret,read,live,works⟩ := ok
  refine ⟨⟨le,?_,read,live,?_⟩,?_⟩
  · intro h sm b; unfold perform; rw [run_line]
    exact ⟨len b,ret h sm b⟩
  · intro h sm b; unfold perform; rw [run_line]
    exact works h sm b
  · exact fun b h _ => Nat.le_of_eq (cost_line h _)

theorem fixed_price (m k n : Nat) :
    Price m 0 k n ↔ k ≤ n ∧ 2*m+1 ≤ k ∧ n%2 = 0 ∧ 2 ≤ n ∧ 3*m ≤ n := by
  unfold Price Budget
  omega

theorem by_beat_iff (m k n : Nat) :
    (∃ encode, ByBeat m k n encode) ↔
    k ≤ n ∧ 2*m+1 ≤ k ∧ n%2 = 0 ∧ 2 ≤ n ∧ 3*m ≤ n := by
  rw [← fixed_price]
  refine ⟨fun ⟨_,ok⟩ => price (choose_line ok),?_⟩
  intro ok
  let enc := fun b => code m b ++ reflect ((n-(2*m+m))/2) (!b)
  have eq (b : Bool) (h : H) : perform (policy m 0 n) b h = enc b := by
    simp [perform,policy,flex,run_line,enc]
  obtain ⟨le,paid,read,stable,yes⟩ := (achieve m 0 k n ok).1
  refine ⟨enc,le,?_,?_,read,stable,?_⟩
  · intro b; rw [← eq b []]; exact (paid [] (Nat.zero_le _) b).1
  · intro h sm b; rw [← eq b h]; exact (paid h sm b).2
  · intro h sm b; dsimp only; rw [← eq b h]; exact yes h sm b

theorem without_end_iff (m n : Nat) :
    (∃ encode, WithoutEnd m n encode) ↔ n%2 = 0 ∧ 2 ≤ n ∧ 3*m ≤ n := by
  have eq : (∃ encode, ByBeat m n n encode) ↔ ∃ encode, WithoutEnd m n encode := by
    constructor
    · rintro ⟨enc,_,len,ret,read,live,yes⟩
      refine ⟨enc,len,ret,read,live,?_⟩
      intro h sm b
      have act := yes h sm b
      dsimp only at act
      rw [List.take_of_length_le (Nat.le_of_eq (len b))] at act
      exact act
    · rintro ⟨enc,len,ret,read,live,yes⟩
      refine ⟨enc,Nat.le_refl _,len,ret,read,live,?_⟩
      intro h sm b
      dsimp only
      rw [List.take_of_length_le (Nat.le_of_eq (len b))]
      exact yes h sm b
  rw [← eq,by_beat_iff]; omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
