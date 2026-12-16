import FromTransmission

/-! One intervention, two readings. The direction of a
single carrier is available at the port. A later test may also
have a reference from before the intervention. Its probability
is deliberately not a function of the local channel. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

structure Test (V P : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  port : P → V →ₗ[ℝ] V
  accept : P → ℝ
  prob : ∀ a, 0 ≤ accept a ∧ accept a ≤ 1
  keep : P
  reset : P
  through : port keep = LinearMap.id
  empty : port reset = 0

namespace Test
variable (T : Test V P)

def direct := T.accept T.keep
def base := T.accept T.reset

/-- A uniform lottery. There are k untouched copies of the
protocol and one slot for each of n other choices. -/
def Erases (k : ℕ) (a : Fin n → P) :=
  ∀ x, (k:ℝ) • x + ∑ i, T.port (a i) x = 0

/-- Error tolerance on the mean acceptance probability, required
only for the specified kind of local equivalence and receiver. -/
def Stable (ε : ℝ) :=
  0 ≤ ε ∧ ∀ (n k : ℕ) (a : Fin n → P), T.Erases k a →
    |(k:ℝ)*T.direct + ∑ i, T.accept (a i) - ((k:ℝ)+n)*T.base| ≤ ((k:ℝ)+n)*ε

def Contrast (ε : ℝ) := 8*(T.base + ε) < 3*T.direct

theorem lower : 0 ≤ T.base := (T.prob _).1

theorem upper : T.direct ≤ 1 := (T.prob _).2

variable {T} {a : Fin n → P}

theorem Stable.bound (c : T.Stable ε) (b : T.Erases k a) :
    (k:ℝ)*T.direct ≤ ((k:ℝ)+n)*(T.base+ε) := by
  have u := (abs_le.mp (c.2 n k a b)).2
  have p : 0 ≤ ∑ i, T.accept (a i) := Finset.sum_nonneg (fun _ _ => (T.prob _).1)
  linarith only [p,u]

theorem Stable.rare (c : T.Stable ε) (h : T.Contrast ε) (b : T.Erases k a) (l : 0 < k) :
    5*k < 3*n := by
  have z := c.bound b
  have w := mul_lt_mul_of_pos_left h (by exact_mod_cast l : 0 < (k:ℝ))
  have p : 0 ≤ T.base + ε := add_nonneg T.lower c.1
  by_contra! e
  have m : 3*(n:ℝ) ≤ 5*k := by exact_mod_cast e
  linarith only [w,z,mul_le_mul_of_nonneg_right m p]

end Test

end
end Radar.Carrier
