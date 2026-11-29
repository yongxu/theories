import ConstructiveSynthesis.VilleSupermartingale
import Becoming.Kernel.DissipativeOpen

/-!
# Stochastic Dissipativity: Ville's Bound as Stochastic Sublevel Invariance
(`ConstructiveSynthesis.StochasticDissipativity`)

AI-written (Round A, lane A3, 29 November 2026).

The kernel's dissipativity law (`Becoming.Kernel.DissipativeOpen`) reads, in paired-additive form,
`storage x' + supply ≤ storage x + draw`; under neutrality `draw ≤ supply` every storage sublevel
is closed under steps (`neutral_pair_invariant`), and along a run the inequality telescopes
(`nat_stretch_balance`).

This file states the same paired law *in expectation* on the observation tree of
`ConstructiveSynthesis.Ville` (histories `List Obs`, reverse chronological, kernel
`K : List Obs → FinDist Obs`) and shows what each kernel conclusion becomes:

1. `ExpectedDissipative K V draw supply`: the one-step conditional expectation of `V` at the
   extended history, plus `supply h`, is at most `V h + draw h`.
2. **Neutral case** (`stochastic_sublevel_exit_bound`): with `draw ≤ supply`, `V` is a nonnegative
   supermartingale, and by Ville's inequality (`ville_inequality_live`) the probability that the
   process leaves the sublevel `{V < c}` (reaches `V ≥ c`) within any horizon is at most `V [] / c`.
   Sublevel invariance is not lost but weakened to a quantitative exit bound.
3. **Budgeted case** (`stochastic_stretch_balance`, `stochastic_horizon_markov`): with net draw
   `draw - supply ≤ ε` per step, `E[V at horizon n] ≤ V [] + n ε` by `treeExp_le_of_additive_slack`
   (the stochastic telescoped stretch balance), and a Markov bound on `V` at horizon `n` follows.
4. **Sure case** (`sure_sublevel_invariant`, `sure_storage_le_initial`, `sure_crossing_prob_zero`):
   if the paired inequality holds for every next observation, the history tree *is* a kernel
   `DiscreteDissipative` component over `ℝ`, its sublevels are closed by `neutral_pair_invariant`
   itself, `V` never rises above `V []`, and every crossing of a threshold above `V []` has
   probability `0`. The deterministic law is the point-mass case of the expected law
   (`SureDissipative.toExpected` holds for every kernel `K`).
-/

namespace ConstructiveSynthesis.StochasticDissipativity

open scoped BigOperators
open ConstructiveSynthesis.Ville
open Classical

/-! ## 1. The paired law in expectation -/

/-- **Expected paired dissipativity.** A nonnegative storage `V` on histories, with `draw` and
`supply` read at the current history `h`, obeys the kernel's paired-additive inequality with the
next storage replaced by its one-step conditional expectation under `K h`:
`E[V (o :: h) | h] + supply h ≤ V h + draw h`. -/
structure ExpectedDissipative {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V draw supply : List Obs → ℝ) : Prop where
  nonneg : ∀ h, 0 ≤ V h
  dissipative : ∀ h, (∑ o : Obs, (K h).w o * V (o :: h)) + supply h ≤ V h + draw h

/-- The one-step conditional expectation used in `ExpectedDissipative` is the file's own
`treeExp` at horizon `1`. -/
theorem stepExp_eq_treeExp_one {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs) (V : List Obs → ℝ) (h : List Obs) :
    (∑ o : Obs, (K h).w o * V (o :: h)) = treeExp K V h 1 :=
  rfl

/-! ## 2. Neutral case: supermartingale and Ville's exit bound -/

/-- Under neutrality `draw ≤ supply`, an expected-dissipative storage is a nonnegative
supermartingale. -/
theorem ExpectedDissipative.isNonnegSupermartingale {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs} {V draw supply : List Obs → ℝ}
    (hD : ExpectedDissipative K V draw supply)
    (hNeutral : ∀ h, draw h ≤ supply h) :
    IsNonnegSupermartingale K V :=
  ⟨hD.nonneg, fun h => by linarith [hD.dissipative h, hNeutral h]⟩

/-- **Stochastic sublevel exit bound (`stochastic_sublevel_exit_bound`).**
Neutral expected dissipativity (`draw ≤ supply`) makes the sublevel `{V < c}` invariant up to
probability `V [] / c`: within every horizon `T`, the probability that `V` reaches `c > 0` at some
prefix is at most `V [] / c`. Proof: the supermartingale step from the paired law, then
`ville_inequality_live`. -/
theorem stochastic_sublevel_exit_bound {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs} {V draw supply : List Obs → ℝ}
    (hD : ExpectedDissipative K V draw supply)
    (hNeutral : ∀ h, draw h ≤ supply h)
    {c : ℝ} (hc : 0 < c) (T : ℕ) :
    treeProb K (crossed V c) [] T ≤ V [] / c :=
  ville_inequality_live K V hc hD.nonneg
    (fun h _ => (hD.isNonnegSupermartingale hNeutral).2 h) T

/-- Live form: neutrality and the paired law are needed only at histories that have not yet left
the sublevel `{V < c}`. -/
theorem stochastic_sublevel_exit_bound_live {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs} {V draw supply : List Obs → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hnonneg : ∀ h, 0 ≤ V h)
    (hDiss : ∀ h, ¬ crossed V c h →
      (∑ o : Obs, (K h).w o * V (o :: h)) + supply h ≤ V h + draw h)
    (hNeutral : ∀ h, ¬ crossed V c h → draw h ≤ supply h) (T : ℕ) :
    treeProb K (crossed V c) [] T ≤ V [] / c :=
  ville_inequality_live K V hc hnonneg
    (fun h hlive => by linarith [hDiss h hlive, hNeutral h hlive]) T

/-- Normalized significance form, by the flagship `anytime_ville_inequality`: if `V [] ≤ 1`,
the probability of reaching `1 / α` within any horizon is at most `α`. -/
theorem stochastic_sublevel_exit_bound_alpha {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs} {V draw supply : List Obs → ℝ}
    (hD : ExpectedDissipative K V draw supply)
    (hNeutral : ∀ h, draw h ≤ supply h)
    (hinit : V [] ≤ 1) {α : ℝ} (hα : 0 < α) (T : ℕ) :
    treeProb K (crossed V (1 / α)) [] T ≤ α :=
  anytime_ville_inequality K V hα (hD.isNonnegSupermartingale hNeutral) hinit T

/-! ## 3. Budgeted case: the stochastic stretch balance -/

/-- **Stochastic stretch balance (`stochastic_stretch_balance`).** If the net draw per step is at
most `ε` (`draw h ≤ supply h + ε`), the expected storage at horizon `n` is at most the initial
storage plus the accumulated slack `n ε`. This is the expected form of the kernel's telescoped
`nat_stretch_balance`, obtained from `treeExp_le_of_additive_slack`. Nonnegativity of `V` is not
used here. -/
theorem stochastic_stretch_balance {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs} {V draw supply : List Obs → ℝ}
    (hDiss : ∀ h, (∑ o : Obs, (K h).w o * V (o :: h)) + supply h ≤ V h + draw h)
    {ε : ℝ} (hBudget : ∀ h, draw h ≤ supply h + ε) (h : List Obs) (n : ℕ) :
    treeExp K V h n ≤ V h + (n : ℝ) * ε :=
  treeExp_le_of_additive_slack K V ε
    (fun h' => by linarith [hDiss h', hBudget h']) h n

/-- **Markov bound at a horizon (`stochastic_horizon_markov`).** Under the per-step budget `ε`,
the probability that `V ≥ c > 0` at horizon `n` is at most `(V [] + n ε) / c`. -/
theorem stochastic_horizon_markov {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs} {V draw supply : List Obs → ℝ}
    (hD : ExpectedDissipative K V draw supply)
    {ε : ℝ} (hBudget : ∀ h, draw h ≤ supply h + ε)
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    treeProb K (fun h => c ≤ V h) [] n ≤ (V [] + (n : ℝ) * ε) / c := by
  have hpt : ∀ h', c * (if c ≤ V h' then (1 : ℝ) else 0) ≤ V h' := by
    intro h'
    by_cases hcv : c ≤ V h'
    · rw [if_pos hcv, mul_one]; exact hcv
    · rw [if_neg hcv, mul_zero]; exact hD.nonneg h'
  have hmul : c * treeProb K (fun h => c ≤ V h) [] n ≤ V [] + (n : ℝ) * ε := by
    calc
      c * treeProb K (fun h => c ≤ V h) [] n
          = treeExp K (fun h => c * (if c ≤ V h then (1 : ℝ) else 0)) [] n :=
            (treeExp_smul K c (fun h => if c ≤ V h then (1 : ℝ) else 0) [] n).symm
      _ ≤ treeExp K V [] n := treeExp_mono K hpt [] n
      _ ≤ V [] + (n : ℝ) * ε := stochastic_stretch_balance hD.dissipative hBudget [] n
  rw [le_div_iff₀ hc]
  linarith

/-! ## 4. Sure case: the kernel's own sublevel closure -/

/-- The kernel's additive order nucleus on `ℝ`. -/
def realOrderedScale : Becoming.Kernel.DissipativeOpen.OrderedScale ℝ where
  zero := 0
  add := fun a b => a + b
  le := fun a b => a ≤ b
  le_refl := fun a => le_refl a
  le_trans := fun h₁ h₂ => le_trans h₁ h₂
  zero_add := fun a => zero_add a
  add_zero := fun a => add_zero a
  add_le_add := fun h₁ h₂ => add_le_add h₁ h₂

theorem realOrderedScale_rightCancellative :
    Becoming.Kernel.DissipativeOpen.RightCancellative realOrderedScale :=
  fun h => le_of_add_le_add_right h

/-- **Sure paired dissipativity:** the paired inequality holds for every next observation. -/
def SureDissipative {Obs : Type*} (V draw supply : List Obs → ℝ) : Prop :=
  ∀ h (o : Obs), V (o :: h) + supply h ≤ V h + draw h

/-- The sure law implies the expected law under every kernel `K`. Read in reverse: the
deterministic kernel law is the point-mass case of `ExpectedDissipative` (when `K h` is a point
mass on one next observation, the expectation is that one value). -/
theorem SureDissipative.toExpected {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs) {V draw supply : List Obs → ℝ}
    (hS : SureDissipative V draw supply) (hnonneg : ∀ h, 0 ≤ V h) :
    ExpectedDissipative K V draw supply := by
  refine ⟨hnonneg, fun h => ?_⟩
  have hle : (∑ o : Obs, (K h).w o * V (o :: h)) ≤
      ∑ o : Obs, (K h).w o * (V h + draw h - supply h) :=
    Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (by linarith [hS h o]) ((K h).nonneg o)
  have hsum : (∑ o : Obs, (K h).w o * (V h + draw h - supply h)) = V h + draw h - supply h := by
    rw [← Finset.sum_mul, (K h).sum_eq_one, one_mul]
  linarith

/-- The history tree under a sure paired law, as a kernel `DiscreteDissipative` component over
`ℝ`: state = history, input = next observation, output = the current history (so `draw` and
`supply` read it), step `h ↦ o :: h`. -/
def historyComponent {Obs : Type*} (V draw supply : List Obs → ℝ)
    (hS : SureDissipative V draw supply) :
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative ℝ realOrderedScale
      (List Obs) Obs (List Obs) :=
  Becoming.Kernel.DissipativeOpen.DiscreteDissipative.ofDet
    (fun h o => o :: h) (fun h _ => h) V (fun _ y => draw y) (fun _ y => supply y)
    (fun h o => hS h o)

/-- **Sure sublevel invariance is `neutral_pair_invariant`.** Under the sure law and
`draw ≤ supply`, every sublevel `{V ≤ R}` is `Modal.Closed` under the history steps; the proof
is the kernel theorem applied to `historyComponent`. -/
theorem sure_sublevel_invariant {Obs : Type*} {V draw supply : List Obs → ℝ}
    (hS : SureDissipative V draw supply) (hNeutral : ∀ h, draw h ≤ supply h) (R : ℝ) :
    Becoming.Kernel.Modal.Closed
      ((historyComponent V draw supply hS).allowedStepRel (fun _ _ => True))
      ((historyComponent V draw supply hS).sublevel R) :=
  Becoming.Kernel.DissipativeOpen.neutral_pair_invariant (historyComponent V draw supply hS) R
    realOrderedScale_rightCancellative (fun h _ _ => hNeutral h)

/-- Unfolded: a history in `{V ≤ R}` stays there after every next observation. -/
theorem sure_sublevel_step {Obs : Type*} {V draw supply : List Obs → ℝ}
    (hS : SureDissipative V draw supply) (hNeutral : ∀ h, draw h ≤ supply h)
    {R : ℝ} {h : List Obs} (hR : V h ≤ R) (o : Obs) :
    V (o :: h) ≤ R :=
  sure_sublevel_invariant hS hNeutral R h hR (o :: h) ⟨o, trivial, rfl⟩

/-- Under the sure neutral law, `V` never rises above its initial value along any history. -/
theorem sure_storage_le_initial {Obs : Type*} {V draw supply : List Obs → ℝ}
    (hS : SureDissipative V draw supply) (hNeutral : ∀ h, draw h ≤ supply h) :
    ∀ h : List Obs, V h ≤ V []
  | [] => le_refl _
  | o :: h => sure_sublevel_step hS hNeutral (sure_storage_le_initial hS hNeutral h) o

/-- **Sure case of the exit bound (`sure_crossing_prob_zero`).** Under the sure neutral law, the
crossing event for any threshold above `V []` is empty, so its probability is `0` under every
kernel and horizon: the stochastic bound `V [] / c` collapses to the kernel's exact invariance. -/
theorem sure_crossing_prob_zero {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs) {V draw supply : List Obs → ℝ}
    (hS : SureDissipative V draw supply) (hNeutral : ∀ h, draw h ≤ supply h)
    {c : ℝ} (hc : V [] < c) (T : ℕ) :
    treeProb K (crossed V c) [] T = 0 := by
  have hnot : ∀ h, ¬ crossed V c h := by
    intro h hcr
    obtain ⟨k, _, hk⟩ := (crossed_iff_exists_drop V c h).mp hcr
    have := sure_storage_le_initial hS hNeutral (h.drop k)
    linarith
  unfold treeProb
  calc
    treeExp K (fun h' => if crossed V c h' then (1 : ℝ) else 0) [] T
        = treeExp K (fun _ => (0 : ℝ)) [] T :=
          treeExp_congr K (fun h' => if_neg (hnot h')) [] T
    _ = 0 := treeExp_const K 0 [] T

end ConstructiveSynthesis.StochasticDissipativity

#print axioms ConstructiveSynthesis.StochasticDissipativity.stochastic_sublevel_exit_bound
#print axioms ConstructiveSynthesis.StochasticDissipativity.stochastic_sublevel_exit_bound_live
#print axioms ConstructiveSynthesis.StochasticDissipativity.stochastic_sublevel_exit_bound_alpha
#print axioms ConstructiveSynthesis.StochasticDissipativity.stochastic_stretch_balance
#print axioms ConstructiveSynthesis.StochasticDissipativity.stochastic_horizon_markov
#print axioms ConstructiveSynthesis.StochasticDissipativity.SureDissipative.toExpected
#print axioms ConstructiveSynthesis.StochasticDissipativity.sure_sublevel_invariant
#print axioms ConstructiveSynthesis.StochasticDissipativity.sure_storage_le_initial
#print axioms ConstructiveSynthesis.StochasticDissipativity.sure_crossing_prob_zero
