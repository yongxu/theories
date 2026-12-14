import LocalNames
import HowMany

/-! Keep the initial stock, all three directed contacts, the times
of injection and voting, and the local recording convention. Change
only the order of the two encounters before injection. -/
set_option autoImplicit false
namespace JointDecision.Raw.Four
open Division Reports

def swapped : Plan J := [(middle,fromA),(fromA,first)]
def together (q : ℤ) : Maps (Values J) Trace :=
  watch (family q) fromA first last swapped afterInput
def secondChange (t : Trace) := t.1 2 - t.1 1
def scale (q : ℤ) := 1-q*q

theorem start (q : ℤ) :
    gain (retain (family q) middle fromA fromA) (retain (family q) middle fromA first)
      = scale q := by
  simp [gain,family,fromA,first,middle,Demo.m,Demo.a,retain,effect,Fintype.sum_option,scale]
  ring

theorem endGain (q : ℤ) :
    gain (stock (family q) swapped fromA) (stock (family q) swapped last) = factor q := by
  simp [swapped,stock,gain,family,fromA,first,middle,last,Demo.a,Demo.b,Demo.m,
    Fintype.sum_option,retain,effect,factor]
  ring_nf
  simp

variable {q : ℤ}

theorem scaleNonzero (big : 2 ≤ q) : scale q ≠ 0 :=
  left_ne_zero_of_mul (nonzero big : scale q * q ≠ 0)

theorem enabled (big : 2 ≤ q) :
    Active (family q) (fun _ => True) (swapped ++ afterInput) := by
  refine ⟨⟨trivial,trivial,by decide,by rw [intervenes];omega⟩,
    ⟨trivial,trivial,by decide,by rw [start];exact scaleNonzero big⟩,
    ⟨trivial,trivial,by decide,?_⟩,trivial⟩
  change gain (stock (family q) swapped fromA) (stock (family q) swapped last) ≠ 0
  rw [endGain]
  exact nonzero big

theorem changes (q : ℤ) (v : Values J) (x : ℤ) :
    let d := v fromA - q * v middle
    secondChange (together q false v x) = d * scale q ∧
    lateChange (together q true v x) = (d + x) * factor q := by
  have early (u : Values J) : Division.send (family q) u middle fromA fromA =
      u fromA - q * u middle := by simp [effect,intervenes];ring
  have inner : play (family q) v swapped fromA = v fromA - q * v middle := by
    rw [swapped,play,play,play,untouchedValue _ _ (by decide : fromA ≠ first),early]
  constructor
  · rw [secondChange]
    change Division.send (retain (family q) middle fromA)
        (Division.send (family q) v middle fromA) fromA first first -
      Division.send (family q) v middle fromA first = _
    rw [effect,if_pos rfl,start,early,add_sub_cancel_left]
  · simp [lateChange,together,watch,trace,reads,afterInput,play,effect,
      endGain,adjust,spike,inner]

theorem distinguish (big : 2 ≤ q) (x : ℤ) (bad : hidden (together q) x) : x = 0 := by
  obtain ⟨v,w,l,r⟩ := bad
  have a := congrArg secondChange l
  have b := congrArg lateChange r
  rw [(changes ..).1,(changes ..).1] at a
  rw [(changes ..).2,(changes ..).2] at b
  have := mul_right_cancel₀ (scaleNonzero big) a
  have := mul_right_cancel₀ (nonzero big) b
  omega

theorem swappedTwo (big : 2 ≤ q) :
    Active (family q) (fun _ => True) (swapped ++ afterInput) ∧
    single (Reports.read (together q)) yes Bool := by
  refine ⟨enabled big,(twoEnough (physical (family q) fromA first last swapped afterInput)).mpr
    (.inr fun x bad => ?_)⟩
  rw [distinguish big x bad]
  rfl

/-- Even the *one-receiver* lower bound is about the given schedule.
With three contacts and freedom to change partners, C can do it alone. -/
theorem otherPlan (big : 2 ≤ q) : possible (family q) fromA last 3 := by
  rw [time _ (by decide : fromA ≠ last)]
  have g : gain (family q fromA) (family q last) = q := by
    simp [gain,family,fromA,last,Demo.a,Demo.b,Fintype.sum_option]
  have b : gain (family q last) (family q last) = -(q*q) := by
    simp [gain,family,last,Demo.b,Fintype.sum_option]
  have bound := mul_le_mul_of_nonneg_left big (le_trans (by decide) big)
  rw [g,b]
  omega

end JointDecision.Raw.Four
