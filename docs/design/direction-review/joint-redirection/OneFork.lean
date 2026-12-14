import OneOpen
import OutOfReach

/-! A criterion for existence, not a strategy to discover the
right third place and not a prediction for the actual schedule. -/
set_option autoImplicit false
namespace Division.Return.Amount
open Finset GroupOfFour
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {m b : I} {v : Values I}

theorem threeOnly {i : I} (m b : I) (n : ℕ) :
    seen m b (rotate i m b) (n+1) = insert i ({m,b} : Finset I) := by
  ext a
  rw [seenIff,mem_insert,mem_insert,mem_singleton]
  constructor
  · rintro (e|e|⟨k,_,e⟩)
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    subst a
    unfold rotate
    split
    · exact .inl rfl
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (e|e|e)
    · exact .inr (.inr ⟨0,by omega,by simpa [rotate] using e.symm⟩)
    · exact .inl e
    · exact .inr (.inl e)

theorem thirdAmount (h : Hub s m) (bm : b ≠ m) (nz : v m ≠ 0) :
    (∃ seq, ongoing (starts s m b v) seq) ↔
    v b + v m ≠ 0 ∧ ∃ i, i ≠ b ∧ i ≠ m ∧ v i + (v b + v m) ≠ 0 := by
  have two : ∑ i ∈ ({m,b} : Finset I), v i = v b + v m := by
    rw [sum_insert (by simpa using bm.symm),sum_singleton,add_comm]
  constructor
  · rintro ⟨seq,go⟩
    obtain ⟨many,ok⟩ := (fromInput h bm nz seq).mp go
    refine ⟨by simpa only [seen,two] using ok 0,?_⟩
    have firstOther : ∃ k, seq k ≠ b ∧ seq k ≠ m := by
      obtain ⟨k,_,p⟩ := many 0 b m
      exact ⟨k,p⟩
    let n := Nat.find firstOther
    obtain ⟨ib,im⟩ := Nat.find_spec firstOther
    have prev : seen m b seq n = {m,b} := by
      ext a
      rw [seenIff,mem_insert,mem_singleton]
      refine ⟨?_,fun p => p.imp_right Or.inl⟩
      rintro (e|e|⟨k,l,rfl⟩)
      · exact .inl e
      · exact .inr e
      by_cases em : seq k = m
      · exact .inl em
      exact .inr (Classical.byContradiction fun eb => Nat.find_min firstOther l ⟨eb,em⟩)
    refine ⟨seq n,ib,im,?_⟩
    have a := ok (n+1)
    rw [seen,prev,sum_insert (by simp [show seq n ≠ m from im,show seq n ≠ b from ib]),two] at a
    exact a
  · rintro ⟨now,i,ib,im,alive⟩
    refine ⟨rotate i m b,(fromInput h bm nz _).mpr ⟨rotates im.symm ib.symm bm,?_⟩⟩
    intro n
    cases n with
    | zero => rwa [seen,two]
    | succ n => rwa [threeOnly m b,sum_insert (by simp [im,ib]),two]

theorem forkWithAmount (h : Hub s m) (bm : b ≠ m) (nz : v m ≠ 0) :
    (∃ seq, ongoing (starts s m b v) seq) ↔
    v b + v m ≠ 0 ∧ ∃ i, responds (packetLeft (structural h bm)) (step s m b i) ∧
      v i + (v b + v m) ≠ 0 := by
  simp only [thirdAmount h bm nz,candidate h bm,and_assoc]

end Division.Return.Amount
