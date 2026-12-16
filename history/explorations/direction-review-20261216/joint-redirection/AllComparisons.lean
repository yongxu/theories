import CommonScale

/-!
For the net comparison operation the exact price of discarding the
common origin is arithmetic. The scale can depend on the input pair,
but cannot depend on the downstream diagram or on its test outcomes.
-/
set_option autoImplicit false
namespace JointDecision.Field.Currents
open Intrinsic.Formation
variable {U : ℤ → Prop}

def multiples (U : ℤ → Prop) := ∀ d : ℤ, ∃ c : ℤ, 0 < c ∧ U (c*d)

theorem allComparisons (ok : ∃ x, U x) : Safe U ↔ multiples U := by
  rw [safeIff ok]
  constructor
  · intro h d
    obtain ⟨y,actual,B,sim,points⟩ := h (inputs (d+1) 1)
    have base : B 1 (y false) := points false
    have first : B (d+1) (y true) := points true
    have diff := subtract sim first base
    rw [add_sub_cancel_right] at diff
    have scale := forced sim base diff
    exact ⟨y false,scalePos sim base,scale ▸ (show U (y true - y false) from actual)⟩
  · intro all z
    obtain ⟨c,pos,enough⟩ := all (net z)
    refine ⟨fun i => c * z i,?_,_,scaled pos,fun _ => rfl⟩
    simpa only [net,mul_sub] using enough

/-- An allowed difference does not have to hit every integer.
All multiples of any one fixed positive integer suffice. -/
theorem lattice {m : ℤ} (positive : 0 < m) :
    Safe (fun x => m ∣ x) :=
  (allComparisons ⟨0,dvd_zero m⟩).mpr fun d => ⟨m,positive,dvd_mul_right m d⟩

/-- No bounded nonempty menu can remove the need to keep correlations
under unrestricted recombination of the comparison activity. -/
theorem limited (ok : ∃ x, U x) (bound : ℤ) (finite : ∀ x, U x → x ≤ bound) :
    ¬ Safe U := by
  intro safe
  let d := max 1 (bound + 1)
  obtain ⟨c,pos,real⟩ := (allComparisons ok).mp safe d
  have upper := finite _ real
  have low : (1 : ℤ)*d ≤ c*d := mul_le_mul_of_nonneg_right (by omega) (by unfold d;omega)
  rw [one_mul] at low
  have high : bound + 1 ≤ d := le_max_right _ _
  exact absurd (le_trans high (le_trans low upper)) (by omega)

def oneUse (U : ℤ → Prop) := ∀ r,
  (∃ f, recombine (supply U) f ∧ shows r (net f)) ↔
    ∃ f, supply U f ∧ shows r (net f)

theorem justOnce (ok : ∃ x, U x) : oneUse U ↔ ∀ r, ∃ d, U d ∧ shows r d := by
  constructor
  · intro one r
    have all : ∃ f, recombine (supply U) f ∧ shows r (net f) := by
      have e : ∃ x, shows r x := by
        cases r
        · exact ⟨1,by change (0 : ℤ) < 1; decide⟩
        · exact ⟨0,rfl⟩
        · exact ⟨-1,by change (-1 : ℤ) < 0; decide⟩
      obtain ⟨x,h⟩ := e
      exact ⟨inputs x 0,apart ok _,by rwa [netInputs,sub_zero]⟩
    obtain ⟨f,real,pattern⟩ := (one r).mp all
    exact ⟨_,(source ..).mp real,pattern⟩
  · intro cover r
    obtain ⟨x,h,showed⟩ := cover r
    have e : net (inputs x 0) = x := sub_zero x
    exact ⟨fun _ => ⟨_,(source ..).mpr (by rwa [e]),by rwa [e]⟩,
      fun ⟨_,s,g⟩ => ⟨_,subset_recombine _ s,g⟩⟩

end JointDecision.Field.Currents
