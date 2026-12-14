import OneSignature
import LocalNames

/-! Exactly one locally computed name or silence. The activity,
duration and readings here use the same ordered list of contacts. -/
set_option autoImplicit false
namespace JointDecision.Raw
open Division Reports Actuation Concern.Reaction

theorem Fork.signed {I K : Type} [Fintype K] [DecidableEq I]
    {s : Stock I K} {a b c : I} (h : Fork s a b c)
    (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) (p since : Bool) (due : Nat) :
    follows n z p s a b c [(a,b)] [(a,c)] Fork.mark since due ↔
      duration n z p + (if since then 4 else 5) ≤ due := by
  rw [followsIff n z band p (P := [(a,b)]) (L := [(a,c)]) h.liveBoth _ h.compare]
  cases since <;> rfl

namespace Four

variable {q : ℤ}

def twoMarks (q : ℤ) (i : Bool) (t : Raw.Trace) := parity (number q i t)
def threeMarks (q : ℤ) (i : Bool) (t : Raw.Trace) := code q (number q i t)

theorem twoSigned (big : 2 ≤ q) (even : q % 2 = 0)
    (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) (p since : Bool) (due : Nat) :
    follows n z p (family q) fromA first last prior afterInput (twoMarks q) since due ↔
      duration n z p + (if since then 4 else 6) ≤ due := by
  have ok : selects (observed q) (twoMarks q) :=
    byNumber big parity (evenCode even) neighbor
  rw [followsIff n z band p (actual big).2 _ ok]
  cases since <;> rfl

theorem threeSigned (big : 2 ≤ q)
    (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) (p since : Bool) (due : Nat) :
    follows n z p (family q) fromA first last prior afterInput (threeMarks q) since due ↔
      duration n z p + (if since then 4 else 6) ≤ due := by
  have ok : selects (observed q) (threeMarks q) :=
    byNumber big (code q) (skip q) (neighborThree big)
  rw [followsIff n z band p (actual big).2 _ ok]
  cases since <;> rfl

end Four
end JointDecision.Raw
