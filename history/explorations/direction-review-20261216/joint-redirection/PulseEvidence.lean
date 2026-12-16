import JointPoll
import Opportunity

/-!
One voter sees the first request. The other has access only to a local
response to a possible remote input. Compare to a supplied reference
reading under the same plan and background. Preparing or obtaining this
reference and choosing the input code are not explained by the transfer law.
-/
set_option autoImplicit false
namespace JointDecision.PulseEvidence
open Division
open JointPoll (Profile different)
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {a b : I} {L : Plan I} {v : Values I} {x : ℤ}

open Classical in
/-- The second request can affect a local observation only through play. -/
noncomputable def evidence (s : Stock I K) (a b : I) (L : Plan I) (x : ℤ) (v : Values I)
    (i : Nat) (r : Profile) :=
  (i = 1 ∧ r 0) ∨ (i = 3 ∧
    play s (if r 1 then adjust v a x else v) L b ≠ play s v L b)

theorem atOne (r : Profile) : evidence s a b L x v 1 r ↔ r 0 := by
  simp [evidence]

theorem atThree (r : Profile) : evidence s a b L x v 3 r ↔
    r 1 ∧ x * influence s L a b ≠ 0 := by
  classical
  by_cases on : r 1 <;> simp [evidence,on,actual]

theorem distinguishes :
    different (evidence s a b L x v) ↔ x * influence s L a b ≠ 0 := by
  constructor
  · intro split zero
    have missing : ¬ full (fun i : Fin 2 => i = 0) := fun h => (by decide : (1 : Fin 2) ≠ 0) (h 1)
    rcases split _ missing with ne | ne
    · apply ne
      apply propext
      rw [atOne,atOne]
      simp
    · apply ne
      apply propext
      simp only [atThree,zero,ne_eq,not_true_eq_false,and_false]
  · intro seen r no
    by_cases h : r 0
    · have miss : ¬ r 1 := by
        intro yes
        apply no
        intro i
        have e : i = 0 ∨ i = 1 := by omega
        exact e.elim (fun eq => eq.symm ▸ h) (fun eq => eq.symm ▸ yes)
      exact .inr fun eq => miss ((atThree ..).mp
        (eq.symm ▸ (atThree (s := s) (a := a) (b := b) (L := L) (x := x)
          (v := v) (fun _ => True)).mpr ⟨trivial,seen⟩)).1
    · exact .inl fun eq => h ((atOne ..).mp
        (eq.symm ▸ (atOne (s := s) (a := a) (b := b) (L := L) (x := x)
          (v := v) (fun _ => True)).mpr trivial))

theorem notAlone (i : Nat) :
    ∃ r, ¬ full r ∧ evidence s a b L x v i r = evidence s a b L x v i (fun _ => True) := by
  by_cases left : i = 1
  · subst i
    refine ⟨fun e => e = 0,fun h => (by decide : (1 : Fin 2) ≠ 0) (h 1),?_⟩
    simp [atOne]
  · refine ⟨fun e => e = 1,fun h => (by decide : (0 : Fin 2) ≠ 1) (h 0),?_⟩
    simp [evidence,left]

/-- All inputs and active sequences, including arbitrary repeated
attempts on the two remaining endpoints. If any sequence can supply
the required distinction, a single contact with unit input suffices. -/
theorem shortest (ne : a ≠ b) :
    (∃ L x, Active s (Division.both a b) L ∧
      different (evidence s a b L x v)) ↔ gain (s a) (s b) ≠ 0 := by
  constructor
  · rintro ⟨L,x,ok,clear⟩ zero
    have dvd : Correct s (Division.both a b) a b (influence s L a b) :=
      ⟨L,ok,dvd_refl _⟩
    have h := (exact_two ne _).mp dvd
    rw [zero,zero_dvd_iff] at h
    exact distinguishes.mp clear (by rw [h,mul_zero])
  · intro nonzero
    refine ⟨[(a,b)],1,⟨⟨.inl rfl,.inr rfl,ne,nonzero⟩,trivial⟩,distinguishes.mpr ?_⟩
    simpa [influence,play,effect,spike,ne.symm] using nonzero

theorem direct (ne : a ≠ b) (nonzero : gain (s a) (s b) ≠ 0) :
    Active s (Division.both a b) [(a,b)] ∧
      ∀ v, different (evidence s a b [(a,b)] 1 v) := by
  refine ⟨⟨⟨.inl rfl,.inr rfl,ne,nonzero⟩,trivial⟩, fun _ => distinguishes.mpr ?_⟩
  simpa [influence,play,effect,spike,ne.symm] using nonzero

end JointDecision.PulseEvidence
