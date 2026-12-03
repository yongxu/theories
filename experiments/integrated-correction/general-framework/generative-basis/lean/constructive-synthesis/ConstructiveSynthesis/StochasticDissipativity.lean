import ConstructiveSynthesis.VilleSupermartingale
import Becoming.Kernel.DissipativeOpen
import OperationalSpace.RealScale

/-!
# Stochastic Dissipativity: Ville's Bound as Stochastic Sublevel Invariance
(`ConstructiveSynthesis.StochasticDissipativity`)

Round A, lane A3, 29 November 2026.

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

/-- The kernel's additive order nucleus on `ℝ`: `OperationalSpace.realOrderedScale` under this module's name. -/
abbrev realOrderedScale : Becoming.Kernel.DissipativeOpen.OrderedScale ℝ :=
  _root_.OperationalSpace.realOrderedScale

theorem realOrderedScale_rightCancellative :
    Becoming.Kernel.DissipativeOpen.RightCancellative realOrderedScale :=
  _root_.OperationalSpace.realOrderedScale_rightCancellative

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

/-! ## 5. Composition: two components dissipative in expectation, coupled

Round A, lane B4, 29 November 2026.

The stochastic form of the kernel's `coupledPair` / `cyclic_pair_dissipative_invariant`. Two
storages on the *same* history tree (one shared kernel `K`) that are each expected-dissipative
compose: the sum of storages is expected-dissipative with the summed draw and supply. The proof is
linearity of the one-step expectation (`treeExp_add` at horizon `1`). Under *pooled* neutrality
(`draw₁ + draw₂ ≤ supply₁ + supply₂`, neither component neutral alone) the file's own
`stochastic_sublevel_exit_bound`, applied to the composed component, bounds the probability that
the summed storage reaches a threshold. -/

/-- **Stochastic coupled pair (`ExpectedDissipative.add`).** Two expected-dissipative components
over the same kernel `K` compose into one with storage `V₁ + V₂`, draw `draw₁ + draw₂` and supply
`supply₁ + supply₂`. The step is `treeExp_add` at horizon `1`. -/
theorem ExpectedDissipative.add {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs}
    {V₁ draw₁ supply₁ V₂ draw₂ supply₂ : List Obs → ℝ}
    (h₁ : ExpectedDissipative K V₁ draw₁ supply₁)
    (h₂ : ExpectedDissipative K V₂ draw₂ supply₂) :
    ExpectedDissipative K (fun h => V₁ h + V₂ h) (fun h => draw₁ h + draw₂ h)
      (fun h => supply₁ h + supply₂ h) := by
  refine ⟨fun h => add_nonneg (h₁.nonneg h) (h₂.nonneg h), fun h => ?_⟩
  have hlin : (∑ o : Obs, (K h).w o * (V₁ (o :: h) + V₂ (o :: h))) =
      (∑ o : Obs, (K h).w o * V₁ (o :: h)) + ∑ o : Obs, (K h).w o * V₂ (o :: h) := by
    rw [stepExp_eq_treeExp_one K (fun h' => V₁ h' + V₂ h') h, treeExp_add K V₁ V₂ h 1,
      ← stepExp_eq_treeExp_one K V₁ h, ← stepExp_eq_treeExp_one K V₂ h]
  show (∑ o : Obs, (K h).w o * (V₁ (o :: h) + V₂ (o :: h))) + (supply₁ h + supply₂ h) ≤
    (V₁ h + V₂ h) + (draw₁ h + draw₂ h)
  rw [hlin]
  linarith [h₁.dissipative h, h₂.dissipative h]

/-- A nonnegative constant multiple of an expected-dissipative component is expected-dissipative
(storage, draw and supply scaled alike). The step is `treeExp_smul` at horizon `1`. -/
theorem ExpectedDissipative.smul {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs} {V draw supply : List Obs → ℝ}
    (hD : ExpectedDissipative K V draw supply) {a : ℝ} (ha : 0 ≤ a) :
    ExpectedDissipative K (fun h => a * V h) (fun h => a * draw h) (fun h => a * supply h) := by
  refine ⟨fun h => mul_nonneg ha (hD.nonneg h), fun h => ?_⟩
  have hlin : (∑ o : Obs, (K h).w o * (a * V (o :: h))) = a * ∑ o : Obs, (K h).w o * V (o :: h) := by
    rw [stepExp_eq_treeExp_one K (fun h' => a * V h') h, treeExp_smul K a V h 1,
      ← stepExp_eq_treeExp_one K V h]
  show (∑ o : Obs, (K h).w o * (a * V (o :: h))) + a * supply h ≤ a * V h + a * draw h
  rw [hlin, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hD.dissipative h) ha

/-- **Stochastic weighted coupled pair (`ExpectedDissipative.weighted`).** With nonnegative real
weights `a, b`, the weighted storage `a V₁ + b V₂` is expected-dissipative with the weighted draw
and supply: `ExpectedDissipative.smul` twice, then `ExpectedDissipative.add`. -/
theorem ExpectedDissipative.weighted {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs}
    {V₁ draw₁ supply₁ V₂ draw₂ supply₂ : List Obs → ℝ}
    (h₁ : ExpectedDissipative K V₁ draw₁ supply₁)
    (h₂ : ExpectedDissipative K V₂ draw₂ supply₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ExpectedDissipative K (fun h => a * V₁ h + b * V₂ h) (fun h => a * draw₁ h + b * draw₂ h)
      (fun h => a * supply₁ h + b * supply₂ h) :=
  (h₁.smul ha).add (h₂.smul hb)

/-- **Pooled exit bound (`coupled_stochastic_sublevel_exit_bound`).** If the pooled draw is within
the pooled supply at every history (neither component need be neutral alone), the probability that
`V₁ + V₂` reaches `c > 0` within any horizon is at most `(V₁ [] + V₂ []) / c`. Proof: the file's
`stochastic_sublevel_exit_bound` applied to the composed component `ExpectedDissipative.add`. -/
theorem coupled_stochastic_sublevel_exit_bound {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs}
    {V₁ draw₁ supply₁ V₂ draw₂ supply₂ : List Obs → ℝ}
    (h₁ : ExpectedDissipative K V₁ draw₁ supply₁)
    (h₂ : ExpectedDissipative K V₂ draw₂ supply₂)
    (hPooled : ∀ h, draw₁ h + draw₂ h ≤ supply₁ h + supply₂ h)
    {c : ℝ} (hc : 0 < c) (T : ℕ) :
    treeProb K (crossed (fun h => V₁ h + V₂ h) c) [] T ≤ (V₁ [] + V₂ []) / c :=
  stochastic_sublevel_exit_bound (h₁.add h₂) hPooled hc T

/-- Weighted pooled exit bound: under pooled weighted neutrality, the probability that
`a V₁ + b V₂` reaches `c > 0` is at most `(a V₁ [] + b V₂ []) / c`; again the existing exit bound
applied to `ExpectedDissipative.weighted`. -/
theorem weighted_stochastic_sublevel_exit_bound {Obs : Type*} [Fintype Obs]
    {K : List Obs → ObservationalFidelity.FinDist Obs}
    {V₁ draw₁ supply₁ V₂ draw₂ supply₂ : List Obs → ℝ}
    (h₁ : ExpectedDissipative K V₁ draw₁ supply₁)
    (h₂ : ExpectedDissipative K V₂ draw₂ supply₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPooled : ∀ h, a * draw₁ h + b * draw₂ h ≤ a * supply₁ h + b * supply₂ h)
    {c : ℝ} (hc : 0 < c) (T : ℕ) :
    treeProb K (crossed (fun h => a * V₁ h + b * V₂ h) c) [] T ≤ (a * V₁ [] + b * V₂ []) / c :=
  stochastic_sublevel_exit_bound (h₁.weighted h₂ ha hb) hPooled hc T

/-! ### n components indexed by a finite type -/

/-- **Finite family (`ExpectedDissipative.finsetSum`).** Expected-dissipative components indexed by
a `Fintype` on one shared kernel compose: the summed storage is expected-dissipative with the
summed draw and supply. The step exchanges the two finite sums (`Finset.sum_comm`). -/
theorem ExpectedDissipative.finsetSum {Obs ι : Type*} [Fintype Obs] [Fintype ι]
    {K : List Obs → ObservationalFidelity.FinDist Obs}
    {V draw supply : ι → List Obs → ℝ}
    (hD : ∀ i, ExpectedDissipative K (V i) (draw i) (supply i)) :
    ExpectedDissipative K (fun h => ∑ i, V i h) (fun h => ∑ i, draw i h)
      (fun h => ∑ i, supply i h) := by
  refine ⟨fun h => Finset.sum_nonneg fun i _ => (hD i).nonneg h, fun h => ?_⟩
  have hlin : (∑ o : Obs, (K h).w o * ∑ i, V i (o :: h)) =
      ∑ i, ∑ o : Obs, (K h).w o * V i (o :: h) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  show (∑ o : Obs, (K h).w o * ∑ i, V i (o :: h)) + ∑ i, supply i h ≤
    (∑ i, V i h) + ∑ i, draw i h
  rw [hlin, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (hD i).dissipative h

/-- Pooled exit bound for a finite family: if the summed draw is within the summed supply at
every history, the probability that the summed storage reaches `c > 0` is at most
`(∑ i, V i []) / c`, by `stochastic_sublevel_exit_bound` on `ExpectedDissipative.finsetSum`. -/
theorem finset_stochastic_sublevel_exit_bound {Obs ι : Type*} [Fintype Obs] [Fintype ι]
    {K : List Obs → ObservationalFidelity.FinDist Obs}
    {V draw supply : ι → List Obs → ℝ}
    (hD : ∀ i, ExpectedDissipative K (V i) (draw i) (supply i))
    (hPooled : ∀ h, ∑ i, draw i h ≤ ∑ i, supply i h)
    {c : ℝ} (hc : 0 < c) (T : ℕ) :
    treeProb K (crossed (fun h => ∑ i, V i h) c) [] T ≤ (∑ i, V i []) / c :=
  stochastic_sublevel_exit_bound (ExpectedDissipative.finsetSum hD) hPooled hc T

/-! ### A non-vacuous witness: the bound holds for the pair and not for a part

On a fair coin, two components exchange 2 units of storage (0 ↔ 2) depending on the latest coin flip `o : Bool`:
initially at `[]` component 1 holds `0` and component 2 holds `2`; after `o :: _` component 1 holds
`2` if `o = true` and `0` if `o = false`, while component 2 holds `0` if `o = true` and `2` if
`o = false`. Thus each component's next storage genuinely depends on the coin flip (`pingV₁ [true] = 2 ≠ 0 = pingV₁ [false]`)
and has conditional expectation `1` at every history, so each alone rises in expectation at some
history (`pingV₁ [] = 0 < 1`, `pingV₂ [true] = 0 < 1`, not a supermartingale, and its own draw
exceeds its own supply there), while the pair is pooled-neutral and its summed storage is the
constant `2`. -/

/-- The fair coin on `Bool`, the same kernel at every history. -/
noncomputable def fairCoin : List Bool → ObservationalFidelity.FinDist Bool :=
  fun _ => bernoulliDist (1 / 2) (by norm_num) (by norm_num)

/-- Storage of component 1: `0` at `[]`, `2` after `true`, `0` after `false`. -/
noncomputable def pingV₁ : List Bool → ℝ
  | [] => 0
  | o :: _ => if o then 2 else 0
/-- Storage of component 2: `2` at `[]`, `0` after `true`, `2` after `false`. -/
noncomputable def pingV₂ : List Bool → ℝ
  | [] => 2
  | o :: _ => if o then 0 else 2
/-- Component 1 draws `1` at `[]` or after `false`, and `0` after `true`. -/
noncomputable def pingDraw₁ : List Bool → ℝ
  | [] => 1
  | o :: _ => if o then 0 else 1
/-- Component 1 supplies `1` after `true`, and `0` at `[]` or after `false`. -/
noncomputable def pingSupply₁ : List Bool → ℝ
  | [] => 0
  | o :: _ => if o then 1 else 0
/-- Component 2 draws `1` after `true`, and `0` at `[]` or after `false`. -/
noncomputable def pingDraw₂ : List Bool → ℝ
  | [] => 0
  | o :: _ => if o then 1 else 0
/-- Component 2 supplies `1` at `[]` or after `false`, and `0` after `true`. -/
noncomputable def pingSupply₂ : List Bool → ℝ
  | [] => 1
  | o :: _ => if o then 0 else 1

theorem fairCoin_stepExp_pingV₁ (h : List Bool) :
    (∑ o : Bool, (fairCoin h).w o * pingV₁ (o :: h)) = 1 := by
  simp only [Fintype.sum_bool, fairCoin, bernoulliDist, pingV₁, ↓reduceIte, Bool.false_eq_true]
  norm_num

theorem fairCoin_stepExp_pingV₂ (h : List Bool) :
    (∑ o : Bool, (fairCoin h).w o * pingV₂ (o :: h)) = 1 := by
  simp only [Fintype.sum_bool, fairCoin, bernoulliDist, pingV₂, ↓reduceIte, Bool.false_eq_true]
  norm_num

theorem ping₁_expectedDissipative :
    ExpectedDissipative fairCoin pingV₁ pingDraw₁ pingSupply₁ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | nil => simp [pingV₁]
    | cons o h' => cases o <;> simp [pingV₁]
  · rw [fairCoin_stepExp_pingV₁ h]
    cases h with
    | nil => simp [pingV₁, pingDraw₁, pingSupply₁]
    | cons o h' =>
        cases o
        · simp [pingV₁, pingDraw₁, pingSupply₁]
        · simp [pingV₁, pingDraw₁, pingSupply₁]; norm_num

theorem ping₂_expectedDissipative :
    ExpectedDissipative fairCoin pingV₂ pingDraw₂ pingSupply₂ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | nil => simp [pingV₂]
    | cons o h' => cases o <;> simp [pingV₂]
  · rw [fairCoin_stepExp_pingV₂ h]
    cases h with
    | nil => simp [pingV₂, pingDraw₂, pingSupply₂]; norm_num
    | cons o h' =>
        cases o
        · simp [pingV₂, pingDraw₂, pingSupply₂]; norm_num
        · simp [pingV₂, pingDraw₂, pingSupply₂]

/-- **The pair is pooled-neutral** at every history (with equality). -/
theorem ping_pooled_neutral :
    ∀ h, pingDraw₁ h + pingDraw₂ h ≤ pingSupply₁ h + pingSupply₂ h := by
  intro h
  cases h with
  | nil => simp [pingDraw₁, pingDraw₂, pingSupply₁, pingSupply₂]
  | cons o h' => cases o <;> simp [pingDraw₁, pingDraw₂, pingSupply₁, pingSupply₂]

/-- **Each component genuinely depends on the coin flip `o : Bool`.** -/
theorem ping_depends_on_coin :
    pingV₁ [true] ≠ pingV₁ [false] ∧ pingV₂ [true] ≠ pingV₂ [false] := by
  simp [pingV₁, pingV₂]

/-- **Neither part is neutral alone**: component 1's draw exceeds its supply at `[]`, component 2's
at `[true]`. -/
theorem ping_parts_not_neutral :
    pingSupply₁ [] < pingDraw₁ [] ∧ pingSupply₂ [true] < pingDraw₂ [true] := by
  simp [pingSupply₁, pingDraw₁, pingSupply₂, pingDraw₂]

/-- **Neither part is a supermartingale** under the fair coin. -/
theorem ping_parts_not_supermartingale :
    ¬ IsNonnegSupermartingale fairCoin pingV₁ ∧ ¬ IsNonnegSupermartingale fairCoin pingV₂ := by
  constructor
  · rintro ⟨_, hsm⟩
    have h0 := hsm []
    rw [fairCoin_stepExp_pingV₁ []] at h0
    simp [pingV₁] at h0
    norm_num at h0
  · rintro ⟨_, hsm⟩
    have h0 := hsm [true]
    rw [fairCoin_stepExp_pingV₂ [true]] at h0
    simp [pingV₂] at h0
    norm_num at h0

/-- **The bound holds for the sum** (`ping_pair_exit_bound`): by
`coupled_stochastic_sublevel_exit_bound`, the probability that `pingV₁ + pingV₂` reaches `c > 0`
within any horizon is at most `(pingV₁ [] + pingV₂ []) / c = 2 / c`. -/
theorem ping_pair_exit_bound {c : ℝ} (hc : 0 < c) (T : ℕ) :
    treeProb fairCoin (crossed (fun h => pingV₁ h + pingV₂ h) c) [] T ≤
      (pingV₁ [] + pingV₂ []) / c :=
  coupled_stochastic_sublevel_exit_bound ping₁_expectedDissipative ping₂_expectedDissipative
    ping_pooled_neutral hc T

/-- **The same bound fails for a part** (`ping_part_exit_bound_fails`): component 1 starts at
`pingV₁ [] = 0`, so its own Ville bound would be `0 / 1 = 0`, yet it reaches `1` within one step
with probability `1 / 2 > 0`. -/
theorem ping_part_exit_bound_fails :
    pingV₁ [] / 1 < treeProb fairCoin (crossed pingV₁ 1) [] 1 := by
  have hP : treeProb fairCoin (crossed pingV₁ 1) [] 1 = 1 / 2 := by
    have htrue : crossed pingV₁ 1 [true] :=
      crossed_of_ge pingV₁ 1 (by simp [pingV₁])
    have hfalse : ¬ crossed pingV₁ 1 [false] := by
      simp [crossed, pingV₁]
    unfold treeProb
    rw [treeExp_succ]
    simp only [treeExp_zero, Fintype.sum_bool, fairCoin, bernoulliDist, ↓reduceIte,
      Bool.false_eq_true]
    rw [if_pos htrue, if_neg hfalse]
    norm_num
  rw [hP]
  simp [pingV₁]

/-- **The three facts together (`stochastic_pair_nonvacuous_witness`).** On the fair coin:
(1) each part is expected-dissipative, yet neither is neutral alone nor a supermartingale;
(2) the pair is pooled-neutral; (3) the exit bound holds for the sum and fails for a part. -/
theorem stochastic_pair_nonvacuous_witness :
    (ExpectedDissipative fairCoin pingV₁ pingDraw₁ pingSupply₁ ∧
      ExpectedDissipative fairCoin pingV₂ pingDraw₂ pingSupply₂ ∧
      pingSupply₁ [] < pingDraw₁ [] ∧ pingSupply₂ [true] < pingDraw₂ [true] ∧
      ¬ IsNonnegSupermartingale fairCoin pingV₁ ∧ ¬ IsNonnegSupermartingale fairCoin pingV₂) ∧
    (∀ h, pingDraw₁ h + pingDraw₂ h ≤ pingSupply₁ h + pingSupply₂ h) ∧
    ((∀ {c : ℝ}, 0 < c → ∀ T : ℕ,
        treeProb fairCoin (crossed (fun h => pingV₁ h + pingV₂ h) c) [] T ≤
          (pingV₁ [] + pingV₂ []) / c) ∧
      pingV₁ [] / 1 < treeProb fairCoin (crossed pingV₁ 1) [] 1) :=
  ⟨⟨ping₁_expectedDissipative, ping₂_expectedDissipative, ping_parts_not_neutral.1,
      ping_parts_not_neutral.2, ping_parts_not_supermartingale.1,
      ping_parts_not_supermartingale.2⟩,
    ping_pooled_neutral,
    ⟨fun hc T => ping_pair_exit_bound hc T, ping_part_exit_bound_fails⟩⟩

end ConstructiveSynthesis.StochasticDissipativity
