import TwoNames
import BornTogether

/-!
A single intervening encounter. The initial stock comes from three
divisions. The same directed contacts are active for every q at least
two. Their local observations hide different multiples of the input.
-/
set_option autoImplicit false
namespace JointDecision.Raw.Four
open Division Reports

def prior : Plan J := [(fromA,first),(middle,fromA)]
def afterInput : Plan J := [(fromA,last)]
def observed (q : ℤ) : Maps (Values J) Trace :=
  watch (family q) fromA first last prior afterInput
def factor (q : ℤ) := (1-q*q)*q

variable {q : ℤ}

theorem additive (q : ℤ) : Reports.linear (observed q) :=
  physical (family q) fromA first last prior afterInput

theorem fromFirst (q : ℤ) : gain (family q fromA) (family q first) = 1 := by
  simp [gain,family,fromA,first,Demo.a,Fintype.sum_option]

theorem intervenes (q : ℤ) :
    gain (family q middle) (family q fromA) = -q := by
  simp [gain,family,fromA,middle,Demo.a,Demo.m,Fintype.sum_option]

theorem lastGain (q : ℤ) :
    gain (stock (family q) prior fromA) (stock (family q) prior last) = factor q := by
  simp [prior,stock,gain,family,fromA,first,middle,last,Demo.a,Demo.b,Demo.m,
    Fintype.sum_option,retain,effect,factor]
  ring_nf
  simp

theorem nonzero (big : 2 ≤ q) : factor q ≠ 0 := by
  have h : factor q = ((1-q)*(1+q))*q := by rw [factor];ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)

theorem actual (big : 2 ≤ q) :
    Formed (family q) ∧ Active (family q) (fun _ => True) (prior ++ afterInput) := by
  refine ⟨formed (by omega),⟨trivial,trivial,by decide,by rw [fromFirst];decide⟩,
    ⟨trivial,trivial,by decide,?_⟩,⟨trivial,trivial,by decide,?_⟩,trivial⟩
  · rw [untouched _ (by decide : middle ≠ first),untouched _ (by decide : fromA ≠ first),
      intervenes]
    omega
  · change gain (stock (family q) prior fromA) (stock (family q) prior last) ≠ 0
    rw [lastGain]
    exact nonzero big

theorem left (q : ℤ) (v : Values J) (x : ℤ) :
    early (observed q false v x) = v fromA := by
  simp [early,observed,watch,trace,reads,prior,play,effect,fromFirst]

theorem changed (q : ℤ) (v : Values J) :
    play (family q) v prior fromA = v fromA - q * v middle := by
  simp [prior,play,effect,untouched _ (by decide : middle ≠ first),
    untouched _ (by decide : fromA ≠ first),intervenes,
    (by decide : middle ≠ first),(by decide : fromA ≠ first)]
  ring

theorem right (q : ℤ) (v : Values J) (x : ℤ) :
    lateChange (observed q true v x) = (v fromA - q * v middle + x) * factor q := by
  simp [lateChange,observed,watch,trace,reads,afterInput,play,effect,
    lastGain,adjust,spike,changed]

theorem rightSame (q : ℤ) (v w : Values J) (x : ℤ)
    (same : v last = w last)
    (eq : v fromA - q * v middle + x = w fromA - q * w middle) :
    observed q true v x = observed q true w 0 := by
  have old (v : Values J) (j : Nat) : reads (family q) v prior last j = v last := by
    match j with
    | 0 | 1 | _+2 =>
      simp [reads,prior,play,effect,(by decide : last ≠ first),(by decide : last ≠ fromA)]
  have end' (v : Values J) : play (family q) v prior last = v last := old v 2
  apply Prod.ext
  · funext j; simp [observed,watch,trace,old,same]
  · funext j
    cases j <;> simp [observed,watch,trace,reads,afterInput,play,effect,
      end',changed,zero,adjust,spike,(by decide : last ≠ fromA),eq,same]

theorem leftSame (q : ℤ) (v : Values J) (x : ℤ) :
    observed q false v x = observed q false v 0 := by
  refine Prod.ext rfl (funext fun j => ?_)
  cases j <;> simp [observed,watch,trace,reads,afterInput,play,effect,zero,adjust,spike,
    (by decide : first ≠ last),(by decide : first ≠ fromA)]

end JointDecision.Raw.Four
