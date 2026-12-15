import ResonantChain
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Exact boundary for any strict rise, distinct from reaching a fixed
large target before a given time. No special phase-sign convention,
radius bound or quantitative fading estimate is needed. -/
set_option autoImplicit false
noncomputable section
namespace Music.Chain
open Set Filter Topology
variable {x : Track} {s h e T t : ℝ}

theorem Live.margin (p : Live s T x) (i : From x h e) (ht : t ∈ Icc (0:ℝ) T) :
    s*h + x.c t^2 ≤ s*x.h t := by
  have loss := Rates.loss p (fun _ => zero_le_one) ht
  rw [i.1,i.2.2] at loss
  linarith

/-- A nonzero middle input rises above its own initial magnitude at
some point in each positive interval iff the upper mode starts stronger. -/
theorem Live.riseIff (p : Live s T x) (i : From x h e) (he : e ≠ 0) (hT : 0 < T) :
    (∃ t ∈ Ioc (0:ℝ) T, e^2 < (x.b t)^2) ↔
    (lower s x 0)^2 < (upper s x 0)^2 := by
  have starts : (lower s x 0)^2 < (upper s x 0)^2 ↔ s*h < 0 := by
    unfold lower upper
    rw [i.1]
    constructor <;> intro r <;> nlinarith
  rw [starts]
  constructor
  · rintro ⟨t,⟨ht,u⟩,rise⟩
    have ht' : t ∈ Icc (0:ℝ) T := ⟨ht.le,u⟩
    have rad := Rates.radius p ht'
    rw [i.1,i.2.1] at rad
    have diff : (x.h t)^2 < h^2 := by linarith
    have m := p.margin i ht'
    by_contra! old
    have le : s*h ≤ s*x.h t := by linarith [sq_nonneg (x.c t)]
    by_cases hs : s = 0
    · subst s
      have cz (v : ℝ) (hv : v ∈ Icc (0:ℝ) T) : x.c v = 0 := by
        nlinarith [p.margin i hv]
      have same : x.h t = x.h 0 := by
        refine constant (f := x.h) ?_ ht'
        intro v hv
        simpa [cz v hv] using (p v hv).1
      rw [same,i.1] at diff
      exact (lt_irrefl _) diff
    · have sq : (s*h)^2 ≤ (s*x.h t)^2 := pow_le_pow_left₀ old le 2
      rw [mul_pow,mul_pow] at sq
      exact (not_lt.mpr sq) (mul_lt_mul_of_pos_left diff (sq_pos_of_ne_zero hs))
  · intro neg
    have hs : s ≠ 0 := by intro z; rw [z,zero_mul] at neg; exact (lt_irrefl _) neg
    obtain ⟨dh,_,dc⟩ := p 0 ⟨le_rfl,hT.le⟩
    have ch : ∀ᶠ u in 𝓝[>] (0:ℝ), s*x.h u < 0 := by
      have root : s*x.h 0 < 0 := by rwa [i.1]
      exact (dh.const_mul s).continuousAt.continuousWithinAt.eventually (gt_mem_nhds root)
    have d : HasDerivAt x.c (s*e) 0 := by simpa [i.2.1,i.2.2] using dc
    have nz : ∀ᶠ u in 𝓝[>] (0:ℝ), x.c u ≠ 0 :=
      (d.eventually_ne (mul_ne_zero hs he)).filter_mono (nhdsGT_le_nhdsNE _)
    have seg : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioc (0:ℝ) T := Ioc_mem_nhdsGT hT
    obtain ⟨u,hu,n,hi⟩ := (ch.and (nz.and seg)).exists
    have time : u ∈ Icc (0:ℝ) T := ⟨hi.1.le,hi.2⟩
    have a : s*h < s*x.h u := by linarith [p.margin i time,sq_pos_of_ne_zero n]
    have d2 : (s*x.h u)^2 < (s*h)^2 := by nlinarith
    rw [mul_pow,mul_pow] at d2
    have small := lt_of_mul_lt_mul_left d2 (sq_nonneg s)
    have rad := Rates.radius p time
    rw [i.1,i.2.1] at rad
    exact ⟨u,hi,by linarith⟩

end Music.Chain
