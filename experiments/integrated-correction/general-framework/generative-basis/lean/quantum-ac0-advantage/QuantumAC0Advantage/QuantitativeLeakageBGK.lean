import QuantumShallowAdvantage.ClassicalLightCone
import KRWComposition.FrontierBridge
import Mathlib.Tactic

/-!
# WKST1 Module 1: Quantitative Leakage-Tolerant BGK (`QuantitativeLeakageBGK`)

**Phase-1 status: pure text, not yet compiled (no Lean run has touched this file).**

`BGK1` proves a binary dichotomy: on a light-cone *isolated* grid specification, the classical
circuit collapses to a local deterministic Mermin–GHZ strategy (`≤ 3` of `4` promise triples,
`QuantumShallowAdvantage.ghz_local_strategy_win_count_le_three`); on a non-isolated specification
nothing is claimed. This module proves a **measurement-dependence ceiling** for finite games: a
classical strategy whose hidden variable carries bounded information `B` (mutual information, a
weighted KL divergence) about the input — a `LeakyStrategy`, the *measurement-dependent* local model
— wins at most along an explicit curve in `B`. On the Mermin–GHZ promise relation (`4` inputs,
`ω = 3/4`), `B = 0` is exactly `BGK1`'s isolated local ceiling `≤ 3/4`. What is proved is the
ceiling for `LeakyStrategy`; that a classical circuit whose light cones overlap on a general grid
induces a `LeakyStrategy` with a bounded `B` is the **bridging premise**, stated here and not proved
(the next step, below). So `BGK1`'s dichotomy is *not* yet turned into a curve end-to-end across
grids; the curve is proved for the game, in `B`.

1. **Universal Donsker–Varadhan line (`leaky_dv_win_bound`):** for every finite game in which every
   deterministic response wins on at most a fraction `ω` of the uniformly drawn inputs, every
   leaky strategy satisfies `c * win ≤ B + log (ω e^c + 1 - ω)` for every `c > 0`
   (via `ProbabilityCore.DonskerVaradhan.dv_legendre_le`).
2. **Perfect-win threshold (`leaky_perfect_win_requires_leakage`, `leaky_win_lt_one_of_leakage_lt`):**
   winning with probability `1` forces `B ≥ log (1 / ω)`; this is exactly `KRW1`'s `SC5` support-density
   lemma `KRWComposition.kl_support_density_lower_bound` applied to each posterior.
3. **Isolated limit (`leaky_zero_leakage_win_le`):** `B = 0` recovers the local ceiling `win ≤ ω`.
4. **GHZ instances (`ω = 3/4`) joined to `BGK1`:** `leaky_ghz_win_lt_one` (`B < log (4/3) → win < 1`),
   `leaky_ghz_explicit_curve` (`win ≤ (B + log (5/2)) / log 3`), `leaky_ghz_isolated_three_quarters`,
   `leaky_pauli_framed_win_lt_one` (the Pauli-framed relation that `BGK1`'s isolated grid
   specifications reduce to), and sharpness `leaky_ghz_threshold_tight`: an explicit leaky strategy
   with `B = log (4/3)` wins with probability exactly `1`.

What is not proved here (Rule 2): the bridging premise — that a classical circuit on a general grid
with overlapping light cones induces a `LeakyStrategy` on the Mermin–GHZ relation with leakage at
most some `B` (computed from the overlap) — so no grid-level bound for non-isolated specifications
follows from this module alone; that any physical device or circuit family realizes a given
leakage `B` (a recognition, to be tested); any quantum statement.
-/

namespace QuantumAC0Advantage

open ProbabilityCore.DonskerVaradhan
open scoped BigOperators

noncomputable section

/-! ## 1. Leaky (measurement-dependent) strategies for finite games -/

/-- Uniform reference law on a finite input type. -/
def uniformLaw (T : Type*) [Fintype T] : T → ℝ :=
  fun _ => (1 : ℝ) / ((Finset.univ : Finset T).card : ℝ)

/-- A leaky classical strategy: hidden variable `l` with weight `weight l`, posterior `post l` on the
game inputs, consistent with uniformly drawn inputs. A deterministic response family is supplied
separately as `wins : Λ → T → Bool`. -/
structure LeakyStrategy (T Λ : Type*) [Fintype T] [Fintype Λ] where
  weight : Λ → ℝ
  post : Λ → T → ℝ
  weight_nonneg : ∀ l, 0 ≤ weight l
  weight_sum : ∑ l, weight l = 1
  post_simplex : ∀ l, IsSimplexDist Finset.univ (post l)
  marginal : ∀ t, ∑ l, weight l * post l t = uniformLaw T t

variable {T Λ : Type*} [Fintype T] [Fintype Λ] [DecidableEq T]

/-- Leakage `B`: the mutual information between hidden variable and input,
`∑ l, weight l * KL (post l ‖ uniform)`. -/
def leakage (S : LeakyStrategy T Λ) : ℝ :=
  ∑ l, S.weight l * ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T)

/-- Inputs on which response `l` wins. -/
def wonSet (wins : Λ → T → Bool) (l : Λ) : Finset T :=
  Finset.univ.filter fun t => wins l t = true

/-- Posterior winning mass of response `l`. -/
def postWin (S : LeakyStrategy T Λ) (wins : Λ → T → Bool) (l : Λ) : ℝ :=
  ∑ t, S.post l t * (if t ∈ wonSet wins l then 1 else 0)

/-- Winning probability of the leaky strategy. -/
def winProb (S : LeakyStrategy T Λ) (wins : Λ → T → Bool) : ℝ :=
  ∑ l, S.weight l * postWin S wins l

omit [DecidableEq T] in
theorem uniformLaw_isFullSupportPrior [Nonempty T] :
    IsFullSupportPrior Finset.univ (uniformLaw T) := by
  have hN : (0 : ℝ) < ((Finset.univ : Finset T).card : ℝ) := by
    exact_mod_cast Finset.univ_nonempty.card_pos
  refine ⟨fun _ _ => by unfold uniformLaw; positivity, ?_⟩
  unfold uniformLaw
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem postWin_nonneg (S : LeakyStrategy T Λ) (wins : Λ → T → Bool) (l : Λ) :
    0 ≤ postWin S wins l := by
  unfold postWin
  refine Finset.sum_nonneg fun t _ => mul_nonneg ((S.post_simplex l).1 t (Finset.mem_univ t)) ?_
  split_ifs <;> norm_num

theorem postWin_le_one (S : LeakyStrategy T Λ) (wins : Λ → T → Bool) (l : Λ) :
    postWin S wins l ≤ 1 := by
  unfold postWin
  calc ∑ t, S.post l t * (if t ∈ wonSet wins l then 1 else 0)
      ≤ ∑ t, S.post l t := by
        refine Finset.sum_le_sum fun t _ => ?_
        have h0 := (S.post_simplex l).1 t (Finset.mem_univ t)
        split_ifs <;> nlinarith
    _ = 1 := (S.post_simplex l).2

theorem winProb_le_one (S : LeakyStrategy T Λ) (wins : Λ → T → Bool) :
    winProb S wins ≤ 1 := by
  unfold winProb
  calc ∑ l, S.weight l * postWin S wins l ≤ ∑ l, S.weight l :=
        Finset.sum_le_sum fun l _ =>
          mul_le_of_le_one_right (S.weight_nonneg l) (postWin_le_one S wins l)
    _ = 1 := S.weight_sum

/-! ## 2. Per-posterior Donsker–Varadhan inequality -/

/-- **Per-posterior DV line:** for a posterior `q` on `T` and a set `E` of density at most `ω`,
`c * q(E) ≤ KL (q ‖ uniform) + log (ω e^c + 1 - ω)` for every `c > 0`. -/
theorem posterior_mass_dv_bound [Nonempty T] (q : T → ℝ) (hq : IsSimplexDist Finset.univ q)
    (E : Finset T) {ω c : ℝ}
    (hE : (E.card : ℝ) ≤ ω * ((Finset.univ : Finset T).card : ℝ)) (hc : 0 < c) :
    c * ∑ t, q t * (if t ∈ E then 1 else 0) ≤
      ProbabilityCore.klDiv Finset.univ q (uniformLaw T) +
        Real.log (ω * Real.exp c + (1 - ω)) := by
  have hN : (0 : ℝ) < ((Finset.univ : Finset T).card : ℝ) := by
    exact_mod_cast Finset.univ_nonempty.card_pos
  let ℓ : T → ℝ := fun t => c * (if t ∈ E then 1 else 0)
  have hdv := dv_legendre_le Finset.univ (uniformLaw T) q ℓ uniformLaw_isFullSupportPrior hq
  have hlhs : (∑ t, q t * ℓ t) = c * ∑ t, q t * (if t ∈ E then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ℓ]
    ring
  have hexp : ∀ t, Real.exp (1 * ℓ t) = 1 + (Real.exp c - 1) * (if t ∈ E then 1 else 0) := by
    intro t
    by_cases h : t ∈ E <;> simp [ℓ, h]
  have hcard : (∑ t : T, (if t ∈ E then (1 : ℝ) else 0)) = (E.card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hpart : partitionFn Finset.univ (uniformLaw T) ℓ 1 =
      1 + (Real.exp c - 1) * ((E.card : ℝ) / ((Finset.univ : Finset T).card : ℝ)) := by
    have h1 : partitionFn Finset.univ (uniformLaw T) ℓ 1 =
        ∑ t : T, (1 / ((Finset.univ : Finset T).card : ℝ) +
          (1 / ((Finset.univ : Finset T).card : ℝ)) * (Real.exp c - 1) *
            (if t ∈ E then 1 else 0)) := by
      unfold partitionFn uniformLaw
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hexp t]
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard]
    field_simp
  have hec : 0 ≤ Real.exp c - 1 := by
    have := Real.add_one_le_exp c
    linarith
  have hdens : (E.card : ℝ) / ((Finset.univ : Finset T).card : ℝ) ≤ ω := by
    rw [div_le_iff₀ hN]
    linarith
  have hpos : 0 < partitionFn Finset.univ (uniformLaw T) ℓ 1 := by
    rw [hpart]
    have : 0 ≤ (E.card : ℝ) / ((Finset.univ : Finset T).card : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hN.le
    nlinarith
  have hmono : Real.log (partitionFn Finset.univ (uniformLaw T) ℓ 1) ≤
      Real.log (ω * Real.exp c + (1 - ω)) := by
    refine Real.log_le_log hpos ?_
    rw [hpart]
    nlinarith
  rw [hlhs] at hdv
  linarith

/-! ## 3. Universal leaky bounds -/

/-- **Universal DV line (`leaky_dv_win_bound`):** if every response wins on at most a fraction `ω`
of the inputs, then `c * win ≤ leakage + log (ω e^c + 1 - ω)` for every `c > 0`. -/
theorem leaky_dv_win_bound [Nonempty T] (S : LeakyStrategy T Λ) (wins : Λ → T → Bool) {ω c : ℝ}
    (hcount : ∀ l, ((wonSet wins l).card : ℝ) ≤ ω * ((Finset.univ : Finset T).card : ℝ))
    (hc : 0 < c) :
    c * winProb S wins ≤ leakage S + Real.log (ω * Real.exp c + (1 - ω)) := by
  unfold winProb leakage
  have hterm : ∀ l, S.weight l * (c * postWin S wins l) ≤
      S.weight l * (ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T) +
        Real.log (ω * Real.exp c + (1 - ω))) :=
    fun l => mul_le_mul_of_nonneg_left
      (posterior_mass_dv_bound (S.post l) (S.post_simplex l) (wonSet wins l) (hcount l) hc)
      (S.weight_nonneg l)
  calc c * ∑ l, S.weight l * postWin S wins l
      = ∑ l, S.weight l * (c * postWin S wins l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ∑ l, S.weight l * (ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T) +
          Real.log (ω * Real.exp c + (1 - ω))) := Finset.sum_le_sum fun l _ => hterm l
    _ = (∑ l, S.weight l * ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T)) +
          Real.log (ω * Real.exp c + (1 - ω)) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, S.weight_sum, one_mul]

/-- Winning with certainty forces every positively weighted posterior onto its won set. -/
theorem post_supported_of_win_one (S : LeakyStrategy T Λ) (wins : Λ → T → Bool)
    (hwin : winProb S wins = 1) (l : Λ) (hl : 0 < S.weight l) :
    ∀ t, t ∉ wonSet wins l → S.post l t = 0 := by
  have hgap : ∑ l', S.weight l' * (1 - postWin S wins l') = 0 := by
    have h1 : ∑ l', S.weight l' * (1 - postWin S wins l') = 1 - winProb S wins := by
      unfold winProb
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, S.weight_sum]
    rw [h1, hwin, sub_self]
  have hnonneg : ∀ l' ∈ Finset.univ, 0 ≤ S.weight l' * (1 - postWin S wins l') :=
    fun l' _ => mul_nonneg (S.weight_nonneg l') (by linarith [postWin_le_one S wins l'])
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hgap l (Finset.mem_univ l)
  have hfull : postWin S wins l = 1 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h hl.ne'
    · linarith
  have hrest : ∑ t, S.post l t * (1 - (if t ∈ wonSet wins l then 1 else 0)) = 0 := by
    have h2 : ∑ t, S.post l t * (1 - (if t ∈ wonSet wins l then (1 : ℝ) else 0)) =
        (∑ t, S.post l t) - postWin S wins l := by
      unfold postWin
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib]
    rw [h2, (S.post_simplex l).2, hfull, sub_self]
  have hnn : ∀ t ∈ Finset.univ, 0 ≤ S.post l t * (1 - (if t ∈ wonSet wins l then (1 : ℝ) else 0)) := by
    intro t _
    have h0 := (S.post_simplex l).1 t (Finset.mem_univ t)
    split_ifs <;> nlinarith
  intro t ht
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrest t (Finset.mem_univ t)
  simpa [ht] using this

/-- **Perfect-win threshold (`leaky_perfect_win_requires_leakage`), the `SC5` join:** if every
response wins on at most a fraction `ω > 0` of the inputs and the leaky strategy wins with
probability `1`, then `leakage ≥ log (1 / ω)`. Each positively weighted posterior is supported on
a set of density `≤ ω`, so `KRWComposition.kl_support_density_lower_bound` gives
`exp (-KL) ≤ ω`. -/
theorem leaky_perfect_win_requires_leakage [Nonempty T] (S : LeakyStrategy T Λ)
    (wins : Λ → T → Bool) {ω : ℝ}
    (hcount : ∀ l, ((wonSet wins l).card : ℝ) ≤ ω * ((Finset.univ : Finset T).card : ℝ))
    (hwin : winProb S wins = 1) :
    Real.log (1 / ω) ≤ leakage S := by
  have hN : (0 : ℝ) < ((Finset.univ : Finset T).card : ℝ) := by
    exact_mod_cast Finset.univ_nonempty.card_pos
  have hkl : ∀ l, 0 < S.weight l →
      Real.log (1 / ω) ≤ ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T) := by
    intro l hl
    have hdens := KRWComposition.kl_support_density_lower_bound Finset.univ (wonSet wins l)
      (S.post l) (B := ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T))
      (Finset.subset_univ _) Finset.univ_nonempty (S.post_simplex l)
      (fun t _ ht => post_supported_of_win_one S wins hwin l hl t ht) (le_of_eq rfl)
    have hω' : ((wonSet wins l).card : ℝ) / ((Finset.univ : Finset T).card : ℝ) ≤ ω := by
      rw [div_le_iff₀ hN]
      linarith [hcount l]
    have hexp := le_trans hdens hω'
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    rw [one_div, Real.log_inv]
    linarith
  unfold leakage
  calc Real.log (1 / ω) = ∑ l, S.weight l * Real.log (1 / ω) := by
        rw [← Finset.sum_mul, S.weight_sum, one_mul]
    _ ≤ ∑ l, S.weight l * ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rcases (S.weight_nonneg l).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hkl l hpos) hpos.le

/-- **Contrapositive threshold:** leakage strictly below `log (1 / ω)` keeps winning strictly
below certainty. -/
theorem leaky_win_lt_one_of_leakage_lt [Nonempty T] (S : LeakyStrategy T Λ)
    (wins : Λ → T → Bool) {ω : ℝ}
    (hcount : ∀ l, ((wonSet wins l).card : ℝ) ≤ ω * ((Finset.univ : Finset T).card : ℝ))
    (hlt : leakage S < Real.log (1 / ω)) :
    winProb S wins < 1 := by
  refine lt_of_le_of_ne (winProb_le_one S wins) fun hone => ?_
  have := leaky_perfect_win_requires_leakage S wins hcount hone
  linarith

/-- **Isolated limit (`leaky_zero_leakage_win_le`):** zero leakage recovers the local ceiling `ω`. -/
theorem leaky_zero_leakage_win_le [Nonempty T] (S : LeakyStrategy T Λ) (wins : Λ → T → Bool)
    {ω : ℝ}
    (hcount : ∀ l, ((wonSet wins l).card : ℝ) ≤ ω * ((Finset.univ : Finset T).card : ℝ))
    (hzero : leakage S = 0) :
    winProb S wins ≤ ω := by
  have hN : (0 : ℝ) < ((Finset.univ : Finset T).card : ℝ) := by
    exact_mod_cast Finset.univ_nonempty.card_pos
  have hU := (uniformLaw_isFullSupportPrior (T := T))
  have hklnn : ∀ l, 0 ≤ ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T) := fun l =>
    ProbabilityCore.klDiv_nonneg Finset.univ (S.post l) (uniformLaw T)
      (S.post_simplex l).1 (S.post_simplex l).2 (fun i hi => (hU.1 i hi).le) hU.2
      (fun i hi h0 => absurd h0 (hU.1 i hi).ne')
  have hterms : ∀ l ∈ Finset.univ,
      0 ≤ S.weight l * ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T) :=
    fun l _ => mul_nonneg (S.weight_nonneg l) (hklnn l)
  have hpost : ∀ l, 0 < S.weight l → postWin S wins l ≤ ω := by
    intro l hl
    have hprod := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hzero l (Finset.mem_univ l)
    have hkl0 : ProbabilityCore.klDiv Finset.univ (S.post l) (uniformLaw T) = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd h hl.ne'
      · exact h
    have heq := (ProbabilityCore.klDiv_eq_zero_iff Finset.univ (S.post l) (uniformLaw T)
      (S.post_simplex l).1 (S.post_simplex l).2 (fun i hi => (hU.1 i hi).le) hU.2
      (fun i hi h0 => absurd h0 (hU.1 i hi).ne')).mp hkl0
    have hpt : ∀ t, S.post l t = uniformLaw T t := fun t => heq t (Finset.mem_univ t)
    have hval : postWin S wins l =
        ((wonSet wins l).card : ℝ) / ((Finset.univ : Finset T).card : ℝ) := by
      unfold postWin
      simp_rw [hpt]
      unfold uniformLaw
      rw [← Finset.mul_sum, Finset.sum_boole]
      have hfilt : (Finset.univ.filter fun t => t ∈ wonSet wins l) = wonSet wins l := by
        ext t; simp
      rw [hfilt]
      ring
    rw [hval, div_le_iff₀ hN]
    linarith [hcount l]
  unfold winProb
  calc ∑ l, S.weight l * postWin S wins l ≤ ∑ l, S.weight l * ω := by
        refine Finset.sum_le_sum fun l _ => ?_
        rcases (S.weight_nonneg l).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hpost l hpos) hpos.le
    _ = ω := by rw [← Finset.sum_mul, S.weight_sum, one_mul]

/-! ## 4. Mermin–GHZ instances joined to `BGK1` (`ω = 3/4`) -/

/-- The four Mermin–GHZ promise triples (`x₁ ⊕ x₂ ⊕ x₃ = false`), indexed by `Fin 4`, in the
order of `QuantumShallowAdvantage.ghzPromiseTriples`. -/
def ghzTriple : Fin 4 → Bool × Bool × Bool :=
  ![(false, false, false), (false, true, true), (true, false, true), (true, true, false)]

/-- Counting a predicate over the four triples equals `BGK1`'s list-filter count. -/
theorem ghz_card_eq_listFilter (p : Bool × Bool × Bool → Bool) :
    (Finset.univ.filter fun i : Fin 4 => p (ghzTriple i) = true).card =
      (QuantumShallowAdvantage.listFilter p QuantumShallowAdvantage.ghzPromiseTriples).length := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  show (if p (false, false, false) = true then 1 else 0) + (if p (false, true, true) = true then 1 else 0) +
      (if p (true, false, true) = true then 1 else 0) + (if p (true, true, false) = true then 1 else 0) =
    (QuantumShallowAdvantage.listFilter p
      [(false, false, false), (false, true, true), (true, false, true), (true, true, false)]).length
  cases ha : p (false, false, false) <;> cases hb : p (false, true, true) <;>
    cases hc : p (true, false, true) <;> cases hd : p (true, true, false) <;>
    simp [QuantumShallowAdvantage.listFilter, ha, hb, hc, hd]

/-- A deterministic local Mermin–GHZ response `(f₁, f₂, f₃)`. -/
abbrev LocalGHZ : Type := (Bool → Bool) × (Bool → Bool) × (Bool → Bool)

/-- Winning predicate of a local response on promise triple `i`, via `BGK1`'s `ghzWins`. -/
def ghzLocalWins (f : LocalGHZ) (i : Fin 4) : Bool :=
  QuantumShallowAdvantage.ghzWins (ghzTriple i).1 (ghzTriple i).2.1 (ghzTriple i).2.2
    (f.1 (ghzTriple i).1) (f.2.1 (ghzTriple i).2.1) (f.2.2 (ghzTriple i).2.2)

omit [Fintype Λ] in
/-- Every local response wins at most `3` of the `4` triples (`BGK1`'s wall, as a density). -/
theorem ghz_local_won_density (resp : Λ → LocalGHZ) (l : Λ) :
    ((wonSet (fun l i => ghzLocalWins (resp l) i) l).card : ℝ) ≤
      (3 / 4 : ℝ) * ((Finset.univ : Finset (Fin 4)).card : ℝ) := by
  have h := ghz_card_eq_listFilter
    (fun t => QuantumShallowAdvantage.ghzWins t.1 t.2.1 t.2.2
      ((resp l).1 t.1) ((resp l).2.1 t.2.1) ((resp l).2.2 t.2.2))
  have h3 := QuantumShallowAdvantage.ghz_local_strategy_win_count_le_three
    (resp l).1 (resp l).2.1 (resp l).2.2
  have hle : (wonSet (fun l i => ghzLocalWins (resp l) i) l).card ≤ 3 :=
    (le_of_eq h).trans h3
  rw [Finset.card_univ, Fintype.card_fin]
  have : ((wonSet (fun l i => ghzLocalWins (resp l) i) l).card : ℝ) ≤ 3 := by exact_mod_cast hle
  linarith

/-- **Leaky GHZ DV line:** `c * win ≤ B + log ((3/4) e^c + 1/4)` for every `c > 0`. -/
theorem leaky_ghz_win_dv (S : LeakyStrategy (Fin 4) Λ) (resp : Λ → LocalGHZ) {c : ℝ} (hc : 0 < c) :
    c * winProb S (fun l i => ghzLocalWins (resp l) i) ≤
      leakage S + Real.log ((3 / 4 : ℝ) * Real.exp c + (1 - 3 / 4)) :=
  leaky_dv_win_bound S _ (ghz_local_won_density resp) hc

/-- **Explicit leaky GHZ curve (`c = log 3`):** `win ≤ (B + log (5/2)) / log 3`. -/
theorem leaky_ghz_explicit_curve (S : LeakyStrategy (Fin 4) Λ) (resp : Λ → LocalGHZ) :
    winProb S (fun l i => ghzLocalWins (resp l) i) ≤ (leakage S + Real.log (5 / 2)) / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := leaky_ghz_win_dv S resp hlog3
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h
  have h52 : (3 / 4 : ℝ) * 3 + (1 - 3 / 4) = 5 / 2 := by norm_num
  rw [h52] at h
  rw [le_div_iff₀ hlog3]
  linarith

/-- **Leaky GHZ threshold:** leakage below `log (4/3)` keeps every leaky local strategy strictly
below certainty. -/
theorem leaky_ghz_win_lt_one (S : LeakyStrategy (Fin 4) Λ) (resp : Λ → LocalGHZ)
    (hlt : leakage S < Real.log (4 / 3)) :
    winProb S (fun l i => ghzLocalWins (resp l) i) < 1 := by
  have h43 : Real.log (1 / (3 / 4 : ℝ)) = Real.log (4 / 3) := by norm_num
  exact leaky_win_lt_one_of_leakage_lt S _ (ghz_local_won_density resp)
    (by rw [h43]; exact hlt)

/-- **Isolated GHZ limit:** zero leakage recovers `BGK1`'s `3/4` ceiling. -/
theorem leaky_ghz_isolated_three_quarters (S : LeakyStrategy (Fin 4) Λ) (resp : Λ → LocalGHZ)
    (hzero : leakage S = 0) :
    winProb S (fun l i => ghzLocalWins (resp l) i) ≤ 3 / 4 :=
  leaky_zero_leakage_win_le S _ (ghz_local_won_density resp) hzero

/-- Pauli-framed local response: `(y_ℓ, s_ℓ, t_ℓ)` functions of `x_ℓ` and constants `(m₀, m₂, m₃)`,
the form to which `BGK1`'s isolated grid specifications reduce. -/
structure PauliFramedResponse : Type where
  y₁ : Bool → Bool
  y₂ : Bool → Bool
  y₃ : Bool → Bool
  s₁ : Bool → Bool
  s₂ : Bool → Bool
  s₃ : Bool → Bool
  t₁ : Bool → Bool
  t₂ : Bool → Bool
  t₃ : Bool → Bool
  m₀ : Bool
  m₂ : Bool
  m₃ : Bool

/-- Winning predicate of a Pauli-framed response, via `BGK1`'s `pauliGHZWin`. -/
def pauliFramedWins (r : PauliFramedResponse) (i : Fin 4) : Bool :=
  QuantumShallowAdvantage.pauliGHZWin (ghzTriple i).1 (ghzTriple i).2.1 (ghzTriple i).2.2
    (r.y₁ (ghzTriple i).1) (r.y₂ (ghzTriple i).2.1) (r.y₃ (ghzTriple i).2.2)
    (r.s₁ (ghzTriple i).1) (r.s₂ (ghzTriple i).2.1) (r.s₃ (ghzTriple i).2.2)
    (r.t₁ (ghzTriple i).1) (r.t₂ (ghzTriple i).2.1) (r.t₃ (ghzTriple i).2.2) r.m₀ r.m₂ r.m₃

/-- **Leaky Pauli-framed GHZ (measurement-dependence ceiling on the Pauli-framed relation):** for a
`LeakyStrategy` on the `4` promise triples whose hidden variable drives Pauli-framed endpoint
responses and carries less than `log (4/3)` nats about the triple, winning stays strictly below
certainty (`BGK1`'s `ghz_pauli_framed_local_bound` as density; `B = 0` is `BGK1`'s isolated case).
This is a statement about `LeakyStrategy`, not about grids: that a non-isolated grid specification
induces such a strategy with bounded leakage is the bridging premise, not proved here. -/
theorem leaky_pauli_framed_win_lt_one (S : LeakyStrategy (Fin 4) Λ) (resp : Λ → PauliFramedResponse)
    (hlt : leakage S < Real.log (4 / 3)) :
    winProb S (fun l i => pauliFramedWins (resp l) i) < 1 := by
  have hcount : ∀ l, ((wonSet (fun l i => pauliFramedWins (resp l) i) l).card : ℝ) ≤
      (3 / 4 : ℝ) * ((Finset.univ : Finset (Fin 4)).card : ℝ) := by
    intro l
    have h := ghz_card_eq_listFilter
      (fun p => QuantumShallowAdvantage.pauliGHZWin p.1 p.2.1 p.2.2
        ((resp l).y₁ p.1) ((resp l).y₂ p.2.1) ((resp l).y₃ p.2.2)
        ((resp l).s₁ p.1) ((resp l).s₂ p.2.1) ((resp l).s₃ p.2.2)
        ((resp l).t₁ p.1) ((resp l).t₂ p.2.1) ((resp l).t₃ p.2.2)
        (resp l).m₀ (resp l).m₂ (resp l).m₃)
    have h3 := QuantumShallowAdvantage.ghz_pauli_framed_local_bound
      (resp l).y₁ (resp l).y₂ (resp l).y₃ (resp l).s₁ (resp l).s₂ (resp l).s₃
      (resp l).t₁ (resp l).t₂ (resp l).t₃ (resp l).m₀ (resp l).m₂ (resp l).m₃
    have hle : (wonSet (fun l i => pauliFramedWins (resp l) i) l).card ≤ 3 :=
      (le_of_eq h).trans h3
    rw [Finset.card_univ, Fintype.card_fin]
    have : ((wonSet (fun l i => pauliFramedWins (resp l) i) l).card : ℝ) ≤ 3 := by exact_mod_cast hle
    linarith
  have h43 : Real.log (1 / (3 / 4 : ℝ)) = Real.log (4 / 3) := by norm_num
  exact leaky_win_lt_one_of_leakage_lt S _ hcount (by rw [h43]; exact hlt)

/-! ## 5. Sharpness: the `log (4/3)` threshold is attained -/

/-- Four local responses, response `k` losing exactly promise triple `k`. -/
def thresholdResp : Fin 4 → LocalGHZ :=
  ![(fun _ => false, fun _ => false, fun _ => true),
    (fun _ => false, id, id),
    (fun _ => false, id, fun _ => false),
    (fun _ => false, fun _ => false, id)]

/-- The excluded-triple strategy: hidden variable `k` uniform, posterior uniform on the other three
triples. -/
def thresholdStrategy : LeakyStrategy (Fin 4) (Fin 4) where
  weight := fun _ => 1 / 4
  post := fun k t => if t = k then 0 else 1 / 3
  weight_nonneg := fun _ => by norm_num
  weight_sum := by norm_num [Fin.sum_univ_four]
  post_simplex := fun k => by
    refine ⟨fun t _ => ?_, ?_⟩
    · show (0 : ℝ) ≤ if t = k then 0 else 1 / 3
      split_ifs <;> norm_num
    · fin_cases k <;> simp [Fin.sum_univ_four] <;> norm_num
  marginal := fun t => by
    fin_cases t <;> simp [Fin.sum_univ_four, uniformLaw] <;> norm_num

/-- **Sharpness of the threshold (`leaky_ghz_threshold_tight`):** the excluded-triple strategy has
leakage exactly `log (4/3)` and wins every promise triple with probability `1`. -/
theorem leaky_ghz_threshold_tight :
    leakage thresholdStrategy = Real.log (4 / 3) ∧
      winProb thresholdStrategy (fun l i => ghzLocalWins (thresholdResp l) i) = 1 := by
  have hlog : Real.log (4 / 3) = Real.log 4 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hkl : ∀ k : Fin 4,
      ProbabilityCore.klDiv Finset.univ (thresholdStrategy.post k) (uniformLaw (Fin 4)) =
        Real.log (4 / 3) := by
    intro k
    fin_cases k <;>
      simp [ProbabilityCore.klDiv, thresholdStrategy, uniformLaw, Fin.sum_univ_four] <;>
      linarith [hlog]
  refine ⟨?_, ?_⟩
  · -- no `simp` here: `hkl` is used pointwise, then `weight_sum` (no unfolding of the strategy)
    have hsum : leakage thresholdStrategy =
        ∑ k : Fin 4, thresholdStrategy.weight k * Real.log (4 / 3) := by
      unfold leakage
      exact Finset.sum_congr rfl fun k _ => by rw [hkl k]
    rw [hsum, ← Finset.sum_mul, thresholdStrategy.weight_sum, one_mul]
  · have hwin : ∀ k : Fin 4,
        postWin thresholdStrategy (fun l i => ghzLocalWins (thresholdResp l) i) k = 1 := by
      intro k
      unfold postWin wonSet thresholdStrategy
      rw [Fin.sum_univ_four]
      fin_cases k <;>
        simp [thresholdResp, ghzLocalWins, ghzTriple, QuantumShallowAdvantage.ghzWins,
          QuantumShallowAdvantage.ghzTarget] <;>
        norm_num
    unfold winProb
    simp_rw [hwin, mul_one]
    exact thresholdStrategy.weight_sum

end

end QuantumAC0Advantage
