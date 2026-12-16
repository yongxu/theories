import ProofAudit
import KeepOrRemove
import FiniteLifetime
import FirstRise

open Music.Chain Real Set

-- A concrete pair of runs with the same second input and upper tone.
example :
    ∃ x y z : Track,
      let r := -upper 1 x 168
      let T : ℝ := 184320
      (From x 1 2 ∧ Live 1 168 x) ∧ r ∈ Icc (3/4:ℝ) 1 ∧
      (From y (1+2*r) (1/8) ∧ Live 1 T y) ∧
      (From z r (1/8) ∧ Live (-r) T z) ∧
      lower 1 y 0 = lower 1 x 168 ∧ lower (-r) z 0 = 0 ∧
      upper 1 y 0 = -r ∧ upper (-r) z 0 = -r ∧
      (∀ t ∈ Icc (0:ℝ) T, (y.b t)^2 ≤ (1/8:ℝ)^2) ∧
      (∃ t ∈ Icc (0:ℝ) T, (z.b t)^2 = (1/8:ℝ)^2 + r^2/2 ∧ 1/2 < |z.b t|) := by
  have h := sameSeed (1/8) ⟨by norm_num,le_rfl⟩
  norm_num at h ⊢
  exact h

-- Even if the lower tone is ample, a fresh middle tone of at most 1/8
-- cannot replenish an upper tone of magnitude 3/4, however long one waits.
example {x : Track} {s e T t : ℝ} (p : Live s T x) (i : From x s e)
    (hs : 0 < s) (he : |e| ≤ 1/8) (ht : t ∈ Icc (0:ℝ) T) :
    |upper s x t| < 3/4 := by
  obtain ⟨l,u⟩ := abs_le.mp he
  have eq := (p.rebuild i hs ht).2
  by_contra! bad
  nlinarith [sq_nonneg (x.b t),mul_nonneg hs.le (abs_nonneg (upper s x t))]

-- The no-trigger comparison also admits a live trajectory.
example (r T : ℝ) : ∃ z, Live r T z ∧ From z (-r) 0 := by
  refine ⟨⟨fun _ => -r,fun _ => 0,fun _ => 0⟩, ?_,rfl,rfl,rfl⟩
  intro u _
  simpa using And.intro (hasDerivAt_const u (-r)) (And.intro
    (hasDerivAt_const u (0:ℝ)) (hasDerivAt_const u (0:ℝ)))

run_cmd Audit.auditModules [`ResonantChain, `ChainLaunch, `Fading,
  `ReturnCost, `ClockReplay, `KeepOrRemove, `FiniteLifetime, `FirstRise]
