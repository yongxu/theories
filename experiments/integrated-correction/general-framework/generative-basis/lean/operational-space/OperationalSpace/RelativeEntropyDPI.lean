import OperationalSpace.DonskerVaradhan

/-!
# Relative entropy cannot increase under coarse-graining (`OperationalSpace.RelativeEntropyDPI`)

AI-written (Round A, lane A4b, 29 November 2026). A join inside Core Kernel II: the finite
Donsker–Varadhan bound `OperationalSpace.DonskerVaradhan.dvObjective_le_riskSensitiveValue`
yields the data-processing inequality for relative entropy
(`Becoming.FreeEnergy.divergence`) along any map `f : U → W` of finite supports.

Mechanism: a test function `ℓ* : W → ℝ` on the coarse space pulls back to `ℓ* ∘ f` on the fine
space. At `θ = 1` with `ℓ* w = log (f#q w) - log (f#π w)`, the Donsker–Varadhan objective of `q`
is `KL (f#q ‖ f#π) - KL (q ‖ π)` and the log-partition term is `log 1 = 0`.

* `divergence_push_le_of_pos` — the inequality where `f#q` is positive on `f '' S`; it is
  obtained by calling `dvObjective_le_riskSensitiveValue`.
* `divergence_push_le` — the inequality with no positivity premise: the support of `f#q` is cut
  out and the prior renormalised on it, and the positive case is applied there.
* `divergence_push_push_le` — monotonicity along a tower `f` then `g`.
-/

namespace OperationalSpace.RelativeEntropyDPI

open OperationalSpace.DonskerVaradhan

/-- Push-forward of weights `a` on `S` along `f`: the sum over each fibre. -/
noncomputable def push {U W : Type*} [DecidableEq W] (S : Finset U) (f : U → W) (a : U → ℝ)
    (w : W) : ℝ :=
  ∑ u ∈ S.filter (fun u => f u = w), a u

/-- A pulled-back integrand sums fibrewise: `∑_S a · (h ∘ f) = ∑_T (f#a) · h`. -/
theorem sum_mul_comp_eq_sum_push {U W : Type*} [DecidableEq W] (S : Finset U) (T : Finset W)
    (f : U → W) (hf : ∀ u ∈ S, f u ∈ T) (a : U → ℝ) (h : W → ℝ) :
    ∑ u ∈ S, a u * h (f u) = ∑ w ∈ T, push S f a w * h w := by
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  apply Finset.sum_congr rfl
  intro w _
  unfold push
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [(Finset.mem_filter.mp hu).2]

/-- The push-forward keeps the total. -/
theorem sum_push {U W : Type*} [DecidableEq W] (S : Finset U) (T : Finset W)
    (f : U → W) (hf : ∀ u ∈ S, f u ∈ T) (a : U → ℝ) :
    ∑ w ∈ T, push S f a w = ∑ u ∈ S, a u :=
  Finset.sum_fiberwise_of_maps_to hf a

/-- The push-forward of a simplex distribution is a simplex distribution. -/
theorem push_isSimplexDist {U W : Type*} [DecidableEq W] {S : Finset U} {T : Finset W}
    {f : U → W} (hf : ∀ u ∈ S, f u ∈ T) {q : U → ℝ} (hq : IsSimplexDist S q) :
    IsSimplexDist T (push S f q) :=
  ⟨fun _ _ => Finset.sum_nonneg (fun u hu => hq.1 u (Finset.mem_filter.mp hu).1),
    (sum_push S T f hf q).trans hq.2⟩

/-- The push-forward of a full-support prior onto a set that `f` covers is a full-support prior. -/
theorem push_isFullSupportPrior {U W : Type*} [DecidableEq W] {S : Finset U} {T : Finset W}
    {f : U → W} (hf : ∀ u ∈ S, f u ∈ T) (hcover : ∀ w ∈ T, ∃ u ∈ S, f u = w)
    {π : U → ℝ} (hπ : IsFullSupportPrior S π) :
    IsFullSupportPrior T (push S f π) := by
  refine ⟨fun w hw => ?_, (sum_push S T f hf π).trans hπ.2⟩
  obtain ⟨u, hu, hfu⟩ := hcover w hw
  exact Finset.sum_pos (fun v hv => hπ.1 v (Finset.mem_filter.mp hv).1)
    ⟨u, Finset.mem_filter.mpr ⟨hu, hfu⟩⟩

/-- A weight is at most the push-forward at its own fibre. -/
theorem le_push_self {U W : Type*} [DecidableEq W] {S : Finset U} {f : U → W} {a : U → ℝ}
    (ha : ∀ u ∈ S, 0 ≤ a u) {u : U} (hu : u ∈ S) : a u ≤ push S f a (f u) :=
  Finset.single_le_sum (f := a) (fun v hv => ha v (Finset.mem_filter.mp hv).1)
    (Finset.mem_filter.mpr ⟨hu, rfl⟩)

/-- **Data processing for relative entropy, positive case, from Donsker–Varadhan.** For a
full-support prior `π` and a distribution `q` on `S`, a map `f` of `S` into `T` with `f#q`
positive at every image point `f u` (`u ∈ S`):
`KL (f#q ‖ f#π) ≤ KL (q ‖ π)`. The proof is `dvObjective_le_riskSensitiveValue` at `θ = 1` for
the pulled-back test function `u ↦ log (f#q (f u)) - log (f#π (f u))`. -/
theorem divergence_push_le_of_pos {U W : Type*} [DecidableEq W] (S : Finset U) (T : Finset W)
    (f : U → W) (hf : ∀ u ∈ S, f u ∈ T) (π q : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q)
    (hpos : ∀ u ∈ S, 0 < push S f q (f u)) :
    Becoming.FreeEnergy.divergence T (push S f q) (push S f π) ≤
      Becoming.FreeEnergy.divergence S q π := by
  set L : W → ℝ := fun w => Real.log (push S f q w) - Real.log (push S f π w) with hL
  have hDV := dvObjective_le_riskSensitiveValue S π (fun u => L (f u)) q hπ hq one_pos
  unfold dvObjective riskSensitiveValue partitionFn at hDV
  -- the pulled-back expectation is the coarse divergence
  have hExp : ∑ u ∈ S, q u * L (f u) =
      Becoming.FreeEnergy.divergence T (push S f q) (push S f π) := by
    rw [sum_mul_comp_eq_sum_push S T f hf q L]
    rfl
  -- the partition function is one
  have hZ : ∑ u ∈ S, π u * Real.exp (1 * L (f u)) = 1 := by
    rw [sum_mul_comp_eq_sum_push S T f hf π (fun w => Real.exp (1 * L w))]
    refine Eq.trans ?_ (push_isSimplexDist hf hq).2
    apply Finset.sum_congr rfl
    intro w _
    rcases (S.filter (fun u => f u = w)).eq_empty_or_nonempty with hE | ⟨u, hu⟩
    · have h1 : push S f π w = 0 := by unfold push; rw [hE, Finset.sum_empty]
      have h2 : push S f q w = 0 := by unfold push; rw [hE, Finset.sum_empty]
      rw [h1, h2, zero_mul]
    · obtain ⟨huS, hfu⟩ := Finset.mem_filter.mp hu
      have hp : 0 < push S f π w :=
        Finset.sum_pos (fun v hv => hπ.1 v (Finset.mem_filter.mp hv).1) ⟨u, hu⟩
      have hqw : 0 < push S f q w := hfu ▸ hpos u huS
      rw [one_mul, hL]
      simp only
      rw [Real.exp_sub, Real.exp_log hqw, Real.exp_log hp]
      field_simp
  rw [hExp, hZ, Real.log_one] at hDV
  linarith

/-- Divergence against a prior divided by a positive constant. -/
theorem divergence_div_const {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {c : ℝ}
    (hb : ∀ i ∈ s, b i ≠ 0) (hc : c ≠ 0) (ha : ∑ i ∈ s, a i = 1) :
    Becoming.FreeEnergy.divergence s a (fun i => b i / c) =
      Becoming.FreeEnergy.divergence s a b + Real.log c := by
  unfold Becoming.FreeEnergy.divergence
  have hTerm : ∀ i ∈ s, a i * (Real.log (a i) - Real.log (b i / c)) =
      a i * (Real.log (a i) - Real.log (b i)) + a i * Real.log c := by
    intro i hi
    rw [Real.log_div (hb i hi) hc]
    ring
  rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, ha, one_mul]

/-- Divergence restricted to where the first argument does not vanish. -/
theorem divergence_filter_ne_zero {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (p : ι → Prop)
    [DecidablePred p] (hp : ∀ i ∈ s, a i ≠ 0 → p i) :
    Becoming.FreeEnergy.divergence (s.filter p) a b = Becoming.FreeEnergy.divergence s a b := by
  unfold Becoming.FreeEnergy.divergence
  apply Finset.sum_filter_of_ne
  intro i hi hne
  exact hp i hi (fun h0 => hne (by rw [h0, zero_mul]))

/-- **Data processing for relative entropy (no positivity premise).** For a full-support prior
`π` and a distribution `q` on `S` and any map `f` of `S` into `T`:
`KL (f#q ‖ f#π) ≤ KL (q ‖ π)`. The support `S' = {u ∈ S | f#q (f u) ≠ 0}` is cut out, `π` is
renormalised on it, and `divergence_push_le_of_pos` (hence Donsker–Varadhan) is applied there;
the renormalising constant enters both sides as the same `log c`. -/
theorem divergence_push_le {U W : Type*} [DecidableEq W] (S : Finset U) (T : Finset W)
    (f : U → W) (hf : ∀ u ∈ S, f u ∈ T) (π q : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) :
    Becoming.FreeEnergy.divergence T (push S f q) (push S f π) ≤
      Becoming.FreeEnergy.divergence S q π := by
  classical
  set pq := push S f q with hpq
  set pp := push S f π with hpp
  set S' := S.filter (fun u => pq (f u) ≠ 0) with hS'
  set T' := T.filter (fun w => pq w ≠ 0) with hT'
  -- `q` vanishes off `S'`
  have hqOff : ∀ u ∈ S, q u ≠ 0 → pq (f u) ≠ 0 := by
    intro u hu hne h0
    have hle : q u ≤ pq (f u) := le_push_self hq.1 hu
    exact hne (le_antisymm (h0 ▸ hle) (hq.1 u hu))
  have hqS' : ∑ u ∈ S', q u = 1 := (Finset.sum_filter_of_ne hqOff).trans hq.2
  -- fibres over the support are unchanged by the cut
  have hFib : ∀ w, pq w ≠ 0 → S'.filter (fun u => f u = w) = S.filter (fun u => f u = w) := by
    intro w hw
    rw [hS', Finset.filter_filter]
    apply Finset.filter_congr
    intro u _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hw, h⟩
  have hPushCut : ∀ (a : U → ℝ) w, pq w ≠ 0 → push S' f a w = push S f a w := by
    intro a w hw
    unfold push
    rw [hFib w hw]
  -- the renormalising constant
  set c := ∑ u ∈ S', π u with hc
  have hS'ne : S'.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hqS']; exact one_ne_zero)
  have hcpos : 0 < c := Finset.sum_pos (fun u hu => hπ.1 u (Finset.mem_filter.mp hu).1) hS'ne
  have hπ' : IsFullSupportPrior S' (fun u => π u / c) := by
    refine ⟨fun u hu => div_pos (hπ.1 u (Finset.mem_filter.mp hu).1) hcpos, ?_⟩
    rw [← Finset.sum_div, ← hc]
    exact div_self hcpos.ne'
  have hq' : IsSimplexDist S' q := ⟨fun u hu => hq.1 u (Finset.mem_filter.mp hu).1, hqS'⟩
  have hf' : ∀ u ∈ S', f u ∈ T' := by
    intro u hu
    obtain ⟨huS, hne⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hf u huS, hne⟩
  have hpos' : ∀ u ∈ S', 0 < push S' f q (f u) := by
    intro u hu
    obtain ⟨huS, hne⟩ := Finset.mem_filter.mp hu
    rw [hPushCut q (f u) hne]
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun v hv => hq.1 v (Finset.mem_filter.mp hv).1))
      (Ne.symm hne)
  have hCut := divergence_push_le_of_pos S' T' f hf' (fun u => π u / c) q hπ' hq' hpos'
  -- rewrite the cut coarse side
  have hppPos : ∀ w ∈ T', pp w ≠ 0 := by
    intro w hw
    have hne : pq w ≠ 0 := (Finset.mem_filter.mp hw).2
    obtain ⟨u, hu⟩ := Finset.nonempty_of_sum_ne_zero hne
    exact (Finset.sum_pos (fun v hv => hπ.1 v (Finset.mem_filter.mp hv).1) ⟨u, hu⟩).ne'
  have hpqT' : ∑ w ∈ T', pq w = 1 :=
    (Finset.sum_filter_ne_zero T).trans (push_isSimplexDist hf hq).2
  have hLeft : Becoming.FreeEnergy.divergence T' (push S' f q) (push S' f (fun u => π u / c)) =
      Becoming.FreeEnergy.divergence T pq pp + Real.log c := by
    have hCongr : Becoming.FreeEnergy.divergence T' (push S' f q)
        (push S' f (fun u => π u / c)) =
        Becoming.FreeEnergy.divergence T' pq (fun w => pp w / c) := by
      unfold Becoming.FreeEnergy.divergence
      apply Finset.sum_congr rfl
      intro w hw
      have hne : pq w ≠ 0 := (Finset.mem_filter.mp hw).2
      have hpi : push S' f (fun u => π u / c) w = pp w / c := by
        rw [hPushCut _ w hne]
        rw [hpp]
        unfold push
        exact (Finset.sum_div _ _ _).symm
      rw [hpi, hPushCut q w hne]
    rw [hCongr, divergence_div_const T' pq pp hppPos hcpos.ne' hpqT',
      divergence_filter_ne_zero T pq pp _ (fun _ _ h => h)]
  have hRight : Becoming.FreeEnergy.divergence S' q (fun u => π u / c) =
      Becoming.FreeEnergy.divergence S q π + Real.log c := by
    rw [divergence_div_const S' q π (fun u hu => (hπ.1 u (Finset.mem_filter.mp hu).1).ne')
      hcpos.ne' hqS', divergence_filter_ne_zero S q π _ hqOff]
  rw [hLeft, hRight] at hCut
  linarith

/-- **Monotonicity along a tower.** Coarse-graining by `f` and then by `g` lowers relative entropy
at each stage: `KL (g#f#q ‖ g#f#π) ≤ KL (f#q ‖ f#π) ≤ KL (q ‖ π)`. The middle stage needs `f#π`
to be a full-support prior on `T`, which holds when `f` covers `T`. -/
theorem divergence_push_push_le {U W X : Type*} [DecidableEq W] [DecidableEq X]
    (S : Finset U) (T : Finset W) (R : Finset X) (f : U → W) (g : W → X)
    (hf : ∀ u ∈ S, f u ∈ T) (hcover : ∀ w ∈ T, ∃ u ∈ S, f u = w) (hg : ∀ w ∈ T, g w ∈ R)
    (π q : U → ℝ) (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) :
    Becoming.FreeEnergy.divergence R (push T g (push S f q)) (push T g (push S f π)) ≤
        Becoming.FreeEnergy.divergence T (push S f q) (push S f π) ∧
      Becoming.FreeEnergy.divergence T (push S f q) (push S f π) ≤
        Becoming.FreeEnergy.divergence S q π :=
  ⟨divergence_push_le T R g hg (push S f π) (push S f q)
      (push_isFullSupportPrior hf hcover hπ) (push_isSimplexDist hf hq),
    divergence_push_le S T f hf π q hπ hq⟩

/-! ## Stretch: a row-stochastic kernel in place of a map -/

/-- Push-forward of weights `a` on `S` through a kernel `K`: `(K#a) w = ∑_u a u · K u w`. -/
noncomputable def kpush {U W : Type*} (S : Finset U) (K : U → W → ℝ) (a : U → ℝ) (w : W) : ℝ :=
  ∑ u ∈ S, a u * K u w

/-- A row-stochastic kernel from `S` to `T`. -/
def IsRowStochastic {U W : Type*} (S : Finset U) (T : Finset W) (K : U → W → ℝ) : Prop :=
  (∀ u ∈ S, ∀ w ∈ T, 0 ≤ K u w) ∧ ∀ u ∈ S, ∑ w ∈ T, K u w = 1

/-- **Data processing for relative entropy through a row-stochastic kernel.** For a full-support
prior `π`, a distribution `q` on `S` and a row-stochastic `K` from `S` to `T`:
`KL (K#q ‖ K#π) ≤ KL (q ‖ π)`. The proof applies the deterministic law `divergence_push_le` to
the joint weights `a u · K u w` on the support `{(u, w) ∈ S × T | K u w ≠ 0}` and the projection
`Prod.snd`; the joint divergence equals `KL (q ‖ π)` because the kernel factor cancels. -/
theorem divergence_kpush_le {U W : Type*} [DecidableEq W] (S : Finset U) (T : Finset W)
    (K : U → W → ℝ) (hK : IsRowStochastic S T K) (π q : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) :
    Becoming.FreeEnergy.divergence T (kpush S K q) (kpush S K π) ≤
      Becoming.FreeEnergy.divergence S q π := by
  classical
  set P := (S ×ˢ T).filter (fun p => K p.1 p.2 ≠ 0) with hP
  let joint : (U → ℝ) → U × W → ℝ := fun a p => a p.1 * K p.1 p.2
  -- sums over `P` of anything carrying the kernel factor are sums over `S × T`
  have hSumP : ∀ g : U × W → ℝ, (∀ p ∈ S ×ˢ T, K p.1 p.2 = 0 → g p = 0) →
      ∑ p ∈ P, g p = ∑ u ∈ S, ∑ w ∈ T, g (u, w) := by
    intro g hg
    exact (Finset.sum_filter_of_ne (p := fun p : U × W => K p.1 p.2 ≠ 0)
      (fun p hp hne h0 => hne (hg p hp h0))).trans (Finset.sum_product S T g)
  have hJointSum : ∀ a : U → ℝ, ∑ p ∈ P, joint a p = ∑ u ∈ S, a u := by
    intro a
    rw [hSumP (joint a) (fun p _ h0 => by simp only [joint, h0, mul_zero])]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [joint]
    rw [← Finset.mul_sum, hK.2 u hu, mul_one]
  have hπP : IsFullSupportPrior P (joint π) := by
    refine ⟨fun p hp => ?_, (hJointSum π).trans hπ.2⟩
    obtain ⟨hpST, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hpST
    exact mul_pos (hπ.1 _ hu) (lt_of_le_of_ne (hK.1 _ hu _ hw) (Ne.symm hne))
  have hqP : IsSimplexDist P (joint q) := by
    refine ⟨fun p hp => ?_, (hJointSum q).trans hq.2⟩
    obtain ⟨hpST, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hpST
    exact mul_nonneg (hq.1 _ hu) (hK.1 _ hu _ hw)
  have hmaps : ∀ p ∈ P, p.2 ∈ T :=
    fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hDPI := divergence_push_le P T Prod.snd hmaps (joint π) (joint q) hπP hqP
  -- the coarse side: the projected joint weights are the kernel push-forward
  have hPush : ∀ a : U → ℝ, ∀ w ∈ T, push P Prod.snd (joint a) w = kpush S K a w := by
    intro a w hw
    unfold push kpush
    rw [Finset.sum_filter]
    rw [hSumP (fun p => if p.2 = w then joint a p else 0)
      (fun p _ h0 => by simp only [joint, h0, mul_zero, ite_self])]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_ite_eq' T w (fun w' => joint a (u, w')), if_pos hw]
  have hLeft : Becoming.FreeEnergy.divergence T (push P Prod.snd (joint q))
      (push P Prod.snd (joint π)) =
      Becoming.FreeEnergy.divergence T (kpush S K q) (kpush S K π) := by
    unfold Becoming.FreeEnergy.divergence
    apply Finset.sum_congr rfl
    intro w hw
    rw [hPush q w hw, hPush π w hw]
  -- the fine side: the kernel factor cancels inside the logarithm
  have hRight : Becoming.FreeEnergy.divergence P (joint q) (joint π) =
      Becoming.FreeEnergy.divergence S q π := by
    unfold Becoming.FreeEnergy.divergence
    have hTerm : ∀ p ∈ P, joint q p * (Real.log (joint q p) - Real.log (joint π p)) =
        K p.1 p.2 * (q p.1 * (Real.log (q p.1) - Real.log (π p.1))) := by
      intro p hp
      obtain ⟨hpST, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, _⟩ := Finset.mem_product.mp hpST
      simp only [joint]
      by_cases hq0 : q p.1 = 0
      · rw [hq0]; ring
      · rw [Real.log_mul hq0 hne, Real.log_mul (hπ.1 _ hu).ne' hne]
        ring
    rw [Finset.sum_congr rfl hTerm,
      hSumP (fun p => K p.1 p.2 * (q p.1 * (Real.log (q p.1) - Real.log (π p.1))))
        (fun p _ h0 => by simp only [h0, zero_mul])]
    apply Finset.sum_congr rfl
    intro u hu
    show ∑ w ∈ T, K u w * (q u * (Real.log (q u) - Real.log (π u))) = _
    rw [← Finset.sum_mul, hK.2 u hu, one_mul]
  rw [hLeft, hRight] at hDPI
  exact hDPI

end OperationalSpace.RelativeEntropyDPI

#print axioms OperationalSpace.RelativeEntropyDPI.divergence_push_le_of_pos
#print axioms OperationalSpace.RelativeEntropyDPI.divergence_push_le
#print axioms OperationalSpace.RelativeEntropyDPI.divergence_push_push_le
#print axioms OperationalSpace.RelativeEntropyDPI.divergence_kpush_le
