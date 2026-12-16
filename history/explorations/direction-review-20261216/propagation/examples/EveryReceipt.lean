import ReadEvents

/-! Check the state even before the first blue reception,
in the middle of a block and at simultaneous arrivals. -/
namespace Radar.Radiation.Signal.Memory

def blues (s : List Reception) := (s.filter fun a => decide (a ≠ .red)).length

theorem add_red (s : List Reception) (r : ℕ) :
    blues (s ++ List.replicate r .red) = blues s := by
  simp [blues]

theorem at_blue (k : ℕ → ℕ) (tie : ℕ → Bool) (n : ℕ) :
    blues (events k tie n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [events,block]
    have step (s : List Reception) (a : Reception) (l : a ≠ .red) :
        blues (s ++ [a]) = blues s + 1 := by simp [blues,l]
    split_ifs <;> rw [← List.append_assoc,step _ _ (by decide),add_red,ih]

theorem receipt {k : ℕ → ℕ} {tie : ℕ → Bool} {n : ℕ} {s : List Reception}
    (h : s <+: events k tie n) :
    ∃ i ≤ n, ∃ r, s = events k tie i ++ List.replicate r .red := by
  induction n with
  | zero => exact ⟨0,le_rfl,0,h.eq_of_length_le (Nat.zero_le _)⟩
  | succ n ih =>
    rcases lt_or_ge s.length (events k tie (n+1)).length with l|l
    · rw [events] at h l
      let p := List.prefix_append (events k tie n) (block (k n) (tie n))
      rcases le_total s.length (events k tie n).length with a|a
      · obtain ⟨i,g,b⟩ := ih (List.prefix_of_prefix_length_le h p a)
        exact ⟨i,Nat.le_succ_of_le g,b⟩
      obtain ⟨u,rfl⟩ := List.prefix_of_prefix_length_le p h a
      have b := (List.prefix_append_right_inj _).mp h
      refine ⟨n,Nat.le_succ _,u.length,congrArg (events k tie n ++ ·) ?_⟩
      rw [block] at b l
      split_ifs at b l <;> simp only [List.length_append,List.length_singleton] at l <;>
        exact (List.prefix_replicate_iff.mp (List.prefix_of_prefix_length_le b
          (List.prefix_append _ _) (by omega))).2
    refine ⟨n+1,le_rfl,0,?_⟩
    simpa using h.eq_of_length_le l

end Radar.Radiation.Signal.Memory
