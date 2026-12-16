import Init

set_option autoImplicit false

/-!
Two incompatible activities consume one unit of each when they meet.
A terminal state need not retain either one. No choice is inferred from silence.
-/
namespace Concern.Reaction

structure Pulses where
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def mix (p q : Pulses) : Pulses := ⟨p.l + q.l, p.r + q.r⟩
def swap (p : Pulses) : Pulses := ⟨p.r, p.l⟩
def diff (p : Pulses) : Int := (p.l : Int) - p.r

/-- Repeated pair removal until no encounter remains. -/
inductive Settles : Pulses → Pulses → Prop where
  | noL (j) : Settles ⟨0,j⟩ ⟨0,j⟩
  | noR (i) : Settles ⟨i,0⟩ ⟨i,0⟩
  | cancel {i j z} : Settles ⟨i,j⟩ z → Settles ⟨i+1,j+1⟩ z

theorem settles (p : Pulses) : ∃ z, Settles p z := by
  obtain ⟨i,j⟩ := p
  induction i generalizing j with
  | zero => exact ⟨_, .noL _⟩
  | succ i ih =>
    cases j with
    | zero => exact ⟨_, .noR _⟩
    | succ j =>
      obtain ⟨z,h⟩ := ih j
      exact ⟨z,.cancel h⟩

theorem invariant {p z : Pulses} (h : Settles p z) :
    diff p = diff z ∧ (z.l = 0 ∨ z.r = 0) := by
  induction h with
  | noL => exact ⟨rfl, .inl rfl⟩
  | noR => exact ⟨rfl, .inr rfl⟩
  | cancel _ ih =>
    refine ⟨?_,ih.2⟩
    simp only [diff] at *
    omega

theorem terminal_iff (p z : Pulses) :
    Settles p z ↔ diff p = diff z ∧ (z.l = 0 ∨ z.r = 0) := by
  refine ⟨invariant, ?_⟩
  intro hz
  obtain ⟨w,hw⟩ := settles p
  have facts := invariant hw
  have eq : w = z := by
    cases w
    cases z
    simp only [diff] at facts hz
    congr 1 <;> omega
  exact eq ▸ hw

/-- Physical tests for whether a side can run alone and what survives together. -/
def Both (p : Pulses) := 0 < p.l ∧ 0 < p.r
def Left (p : Pulses) := ∃ z, Settles p z ∧ 0 < z.l
def Right (p : Pulses) := ∃ z, Settles p z ∧ 0 < z.r
def Opposite (p q : Pulses) := (Left p ∧ Right q) ∨ (Right p ∧ Left q)

theorem left_iff (p : Pulses) : Left p ↔ 0 < diff p := by
  constructor
  · rintro ⟨z,h,hz⟩
    have a := invariant h
    unfold diff at *
    omega
  · intro h
    obtain ⟨z,hz⟩ := settles p
    refine ⟨z,hz,?_⟩
    have a := invariant hz
    unfold diff at *
    omega

theorem right_iff (p : Pulses) : Right p ↔ diff p < 0 := by
  constructor
  · rintro ⟨z,h,hz⟩
    have a := invariant h
    unfold diff at *
    omega
  · intro h
    obtain ⟨z,hz⟩ := settles p
    refine ⟨z,hz,?_⟩
    have a := invariant hz
    unfold diff at *
    omega

theorem silent_iff (p : Pulses) : Settles p ⟨0,0⟩ ↔ diff p = 0 := by
  simp [terminal_iff, diff]

theorem diff_mix (p q : Pulses) : diff (mix p q) = diff p + diff q := by
  simp only [diff,mix]
  omega

theorem swap_left (p : Pulses) : Left (swap p) ↔ Right p := by
  simp only [left_iff,right_iff,diff,swap]
  omega

/-- A common background of pulses, unchanged between the two trials.
    It can include inputs to both sides. -/
def test (background p : Pulses) := mix background (mix p p)

/-- Two copies suffice even for a difference of one. The balancing background
    is built from both raw responses with sides exchanged and a neutral pair. -/
theorem distinguish_iff (p q : Pulses) :
    (∃ b, Both b ∧ Opposite (test b p) (test b q)) ↔ diff p ≠ diff q := by
  simp only [Opposite,left_iff,right_iff,test,diff_mix]
  constructor
  · rintro ⟨_,_,hs⟩
    omega
  · intro h
    refine ⟨mix ⟨1,1⟩ (swap (mix p q)), ?_, ?_⟩
    · simp only [Both,mix]; omega
    · simp only [diff,swap,mix] at *
      omega

end Concern.Reaction
