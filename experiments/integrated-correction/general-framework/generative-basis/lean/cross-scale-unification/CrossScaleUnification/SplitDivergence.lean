import ProbabilityCore.RelativeEntropyDPI
import ScaleRenormalization.RenormalizationCore

/-!
# Bridge — A fibre split is a zero of coarse divergence that a property still sees
(`CrossScaleUnification.SplitDivergence`)

Joins the qualitative window order (`ScaleRenormalization.RenormalizationCore.FiberSplit`,
`Becoming.Kernel.Modal.reads_off_iff_fibers`) to the quantitative one
(`ProbabilityCore.RelativeEntropyDPI.push`, `ProbabilityCore.klDiv`).

On `main`, relative entropy cannot increase under coarse-graining
(`divergence_push_le`, `divergence_push_push_le`), so a Boolean property `p` read off a window `q`
(`p = d ∘ q`) has `KL(p#μ ‖ p#ν) ≤ KL(q#μ ‖ q#ν)` for all distributions. What is proved here goes
one way, from a split pair to a divergence witness:

* **`push_massShift`:** moving mass `ε` from `t` to `s` changes the push-forward along `f` only
  through the fibres of `f` containing `s` and `t`.
* **`fiber_split_kl_witness` (split ⇒ witness):** if `q s = q t` while `p s ≠ p t`, then for
  every full-support `ν` there is a full-support `μ` with `KL(q#μ ‖ q#ν) = 0` and
  `0 < KL(p#μ ‖ p#ν)`. So every split pair yields a distribution at which the coarse divergence
  vanishes while the property's divergence does not, and `p` then violates the data-processing
  inequality through `q`.
* **`fiberSplit_kl_witness`:** the same statement from a `FiberSplit` on a finite carrier.
* **`kl_witness_implies_fiberSplit`, `fiberSplit_iff_exists_kl_witness`:** the converse on finite
  carriers, making qualitative `FiberSplit` and positive divergence under zero coarse divergence
  an exact biconditional (`↔`).
-/

namespace CrossScaleUnification

open ProbabilityCore.DonskerVaradhan
open ProbabilityCore.RelativeEntropyDPI
open ScaleRenormalization.RenormalizationCore

noncomputable section

/-- Move mass `ε` from `t` to `s` in the weights `ν`. -/
def massShift {U : Type*} [DecidableEq U] (ν : U → ℝ) (s t : U) (ε : ℝ) (u : U) : ℝ :=
  ν u + ε * ((if u = s then 1 else 0) - (if u = t then 1 else 0))

/-- **Push-forward of a mass shift.** Along any map `f`, the shift changes the fibre of `w` by
`ε` times the difference of the indicators of `s` and `t` lying in that fibre. -/
theorem push_massShift {U W : Type*} [DecidableEq U] [DecidableEq W] (S : Finset U)
    (f : U → W) (ν : U → ℝ) (s t : U) (ε : ℝ) (w : W) :
    push S f (massShift ν s t ε) w =
      push S f ν w + ε * ((if s ∈ S.filter (fun u => f u = w) then 1 else 0) -
        (if t ∈ S.filter (fun u => f u = w) then 1 else 0)) := by
  unfold push massShift
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- A half-mass shift between two distinct points of the support keeps a full-support prior. -/
theorem massShift_isFullSupportPrior {U : Type*} [DecidableEq U] {S : Finset U} {ν : U → ℝ}
    (hν : IsFullSupportPrior S ν) {s t : U} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) :
    IsFullSupportPrior S (massShift ν s t (ν t / 2)) := by
  have hνt := hν.1 t ht
  refine ⟨fun u hu => ?_, ?_⟩
  · have hνu := hν.1 u hu
    unfold massShift
    by_cases hus : u = s
    · have hut : ¬ u = t := fun h => hst (hus.symm.trans h)
      rw [if_pos hus, if_neg hut]
      linarith
    · by_cases hut : u = t
      · rw [if_neg hus, if_pos hut, hut]
        linarith
      · rw [if_neg hus, if_neg hut]
        linarith
  · unfold massShift
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hs, if_pos ht, sub_self, mul_zero,
      add_zero, hν.2]

/-- **A fibre split is a zero of coarse divergence that the property still sees.** If `q s = q t`
while `p s ≠ p t` (both points in `S`), then for every full-support prior `ν` on `S` there is a
full-support `μ` on `S` whose push-forward along `q` equals that of `ν` (so its divergence on any
`T` is `0`), while its push-forward along `p` lies at positive divergence from that of `ν`. -/
theorem fiber_split_kl_witness {U W : Type*} [DecidableEq U] [DecidableEq W]
    (S : Finset U) (T : Finset W) (q : U → W) (p : U → Bool) (ν : U → ℝ)
    (hν : IsFullSupportPrior S ν) {s t : U} (hs : s ∈ S) (ht : t ∈ S)
    (hq : q s = q t) (hp : p s ≠ p t) :
    ∃ μ : U → ℝ, IsFullSupportPrior S μ ∧
      ProbabilityCore.klDiv T (push S q μ) (push S q ν) = 0 ∧
      0 < ProbabilityCore.klDiv (S.image p) (push S p μ) (push S p ν) := by
  have hst : s ≠ t := fun h => hp (congrArg p h)
  have hε : 0 < ν t / 2 := half_pos (hν.1 t ht)
  have hμ := massShift_isFullSupportPrior hν hs ht hst
  refine ⟨massShift ν s t (ν t / 2), hμ, ?_, ?_⟩
  · have hpush : push S q (massShift ν s t (ν t / 2)) = push S q ν := by
      funext w
      rw [push_massShift]
      by_cases hw : q s = w
      · have hsF : s ∈ S.filter (fun u => q u = w) := Finset.mem_filter.mpr ⟨hs, hw⟩
        have htF : t ∈ S.filter (fun u => q u = w) :=
          Finset.mem_filter.mpr ⟨ht, hq.symm.trans hw⟩
        rw [if_pos hsF, if_pos htF, sub_self, mul_zero, add_zero]
      · have hsF : s ∉ S.filter (fun u => q u = w) := fun h => hw (Finset.mem_filter.mp h).2
        have htF : t ∉ S.filter (fun u => q u = w) :=
          fun h => hw (hq.trans (Finset.mem_filter.mp h).2)
        rw [if_neg hsF, if_neg htF, sub_self, mul_zero, add_zero]
    rw [hpush]
    exact ProbabilityCore.klDiv_self T (push S q ν)
  · have hf : ∀ u ∈ S, p u ∈ S.image p := fun u hu => Finset.mem_image_of_mem p hu
    have hcover : ∀ b ∈ S.image p, ∃ u ∈ S, p u = b := fun b hb => Finset.mem_image.mp hb
    have hνp := push_isFullSupportPrior hf hcover hν
    have hμp := push_isSimplexDist hf (isSimplexDist_of_isFullSupportPrior hμ)
    have hne : push S p (massShift ν s t (ν t / 2)) (p s) ≠ push S p ν (p s) := by
      rw [push_massShift]
      have hsF : s ∈ S.filter (fun u => p u = p s) := Finset.mem_filter.mpr ⟨hs, rfl⟩
      have htF : t ∉ S.filter (fun u => p u = p s) :=
        fun h => hp (Eq.symm (Finset.mem_filter.mp h).2)
      rw [if_pos hsF, if_neg htF]
      intro h
      linarith
    have hsupp : ∀ b ∈ S.image p, push S p ν b = 0 → push S p (massShift ν s t (ν t / 2)) b = 0 :=
      fun b hb h0 => absurd h0 (hνp.1 b hb).ne'
    have hNonneg := ProbabilityCore.klDiv_nonneg (S.image p) (push S p (massShift ν s t (ν t / 2)))
      (push S p ν) hμp.1 hμp.2 (fun b hb => (hνp.1 b hb).le) hνp.2 hsupp
    have hNotZero : ProbabilityCore.klDiv (S.image p) (push S p (massShift ν s t (ν t / 2)))
        (push S p ν) ≠ 0 := fun h0 =>
      hne ((ProbabilityCore.klDiv_eq_zero_iff (S.image p) _ _ hμp.1 hμp.2
        (fun b hb => (hνp.1 b hb).le) hνp.2 hsupp).mp h0 (p s) (Finset.mem_image_of_mem p hs))
    exact lt_of_le_of_ne hNonneg (Ne.symm hNotZero)

/-- **From a `FiberSplit` on a finite carrier.** A Boolean property splitting a fibre of `q`
admits, for every full-support `ν`, a full-support `μ` invisible to `q` and visible to `p`. -/
theorem fiberSplit_kl_witness {U W : Type*} [Fintype U] [DecidableEq U] [DecidableEq W]
    (T : Finset W) (q : U → W) (p : U → Bool) (ν : U → ℝ)
    (hν : IsFullSupportPrior Finset.univ ν) (hSplit : FiberSplit q (fun u => p u = true)) :
    ∃ μ : U → ℝ, IsFullSupportPrior Finset.univ μ ∧
      ProbabilityCore.klDiv T (push Finset.univ q μ) (push Finset.univ q ν) = 0 ∧
      0 < ProbabilityCore.klDiv (Finset.univ.image p) (push Finset.univ p μ)
        (push Finset.univ p ν) := by
  obtain ⟨s, t, hq, hs, ht⟩ := hSplit
  have hs' : p s = true := hs
  have ht' : ¬ p t = true := ht
  exact fiber_split_kl_witness Finset.univ T q p ν hν (Finset.mem_univ s) (Finset.mem_univ t) hq
    (fun h => ht' (h ▸ hs'))

/-- **Zero coarse divergence with positive property divergence yields a split pair.** If `μ`
and `ν` have equal `q`-pushforward (`KL = 0`) and distinct `p`-pushforwards (`0 < KL`), then `p`
cannot factor through `q` on `S`, so some `s, t ∈ S` satisfy `q s = q t` and `p s ≠ p t`. -/
theorem kl_witness_implies_fiberSplit {U W : Type*} [DecidableEq U] [DecidableEq W]
    (S : Finset U) (T : Finset W) (q : U → W) (p : U → Bool) (ν μ : U → ℝ)
    (hqS : ∀ u ∈ S, q u ∈ T) (hcover : ∀ w ∈ T, ∃ u ∈ S, q u = w)
    (hν : IsFullSupportPrior S ν) (hμ : IsSimplexDist S μ)
    (hZero : ProbabilityCore.klDiv T (push S q μ) (push S q ν) = 0)
    (hPos : 0 < ProbabilityCore.klDiv (S.image p) (push S p μ) (push S p ν)) :
    ∃ s ∈ S, ∃ t ∈ S, q s = q t ∧ p s ≠ p t := by
  classical
  by_contra hNo
  push_neg at hNo
  let d : W → Bool := fun w =>
    if hw : ∃ u ∈ S, q u = w then p (Classical.choose hw) else false
  have hFactor : ∀ u ∈ S, p u = d (q u) := by
    intro u hu
    have hw : ∃ v ∈ S, q v = q u := ⟨u, hu, rfl⟩
    dsimp only [d]
    rw [dif_pos hw]
    exact hNo u hu (Classical.choose hw) (Classical.choose_spec hw).1
      ((Classical.choose_spec hw).2.symm)
  have hμq := push_isSimplexDist hqS hμ
  have hνq := push_isFullSupportPrior hqS hcover hν
  have hAgree : ∀ w ∈ T, push S q μ w = push S q ν w :=
    (ProbabilityCore.klDiv_eq_zero_iff T (push S q μ) (push S q ν)
      hμq.1 hμq.2 (fun w hw => (hνq.1 w hw).le) hνq.2
      (fun w hw h0 => absurd h0 (hνq.1 w hw).ne')).mp hZero
  have hPushEq : ∀ b : Bool, push S p μ b = push S p ν b := by
    intro b
    have hAsSum : ∀ a : U → ℝ,
        push S p a b = ∑ w ∈ T, push S q a w * (if d w = b then (1 : ℝ) else 0) := by
      intro a
      rw [← sum_mul_comp_eq_sum_push S T q hqS a (fun w => if d w = b then (1 : ℝ) else 0)]
      unfold push
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hFactor u hu]
      by_cases hdb : d (q u) = b <;> simp [hdb]
    rw [hAsSum μ, hAsSum ν]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hAgree w hw]
  have hKLZero : ProbabilityCore.klDiv (S.image p) (push S p μ) (push S p ν) = 0 := by
    rw [ProbabilityCore.klDiv_congr (S.image p) (fun b _ => hPushEq b) (fun _ _ => rfl)]
    exact ProbabilityCore.klDiv_self (S.image p) (push S p ν)
  exact hPos.ne' hKLZero

/-- **Exact biconditional between qualitative `FiberSplit` and quantitative divergence witness.**
On finite carriers, `p` splits a fibre of `q` if and only if for a full-support prior `ν` there
exists a full-support distribution `μ` invisible to `q` (`KL = 0`) and visible to `p` (`0 < KL`). -/
theorem fiberSplit_iff_exists_kl_witness {U W : Type*} [Fintype U] [DecidableEq U] [DecidableEq W]
    (q : U → W) (p : U → Bool) (ν : U → ℝ)
    (hν : IsFullSupportPrior Finset.univ ν) :
    Becoming.Kernel.Modal.FiberSplit q (fun u => p u = true) ↔
      ∃ μ : U → ℝ, IsFullSupportPrior Finset.univ μ ∧
        ProbabilityCore.klDiv (Finset.univ.image q)
          (push Finset.univ q μ) (push Finset.univ q ν) = 0 ∧
        0 < ProbabilityCore.klDiv (Finset.univ.image p)
          (push Finset.univ p μ) (push Finset.univ p ν) := by
  constructor
  · intro hSplit
    exact fiberSplit_kl_witness (Finset.univ.image q) q p ν hν hSplit
  · rintro ⟨μ, hμ, hZero, hPos⟩
    have hqS : ∀ u ∈ (Finset.univ : Finset U), q u ∈ Finset.univ.image q :=
      fun u hu => Finset.mem_image_of_mem q hu
    have hcover : ∀ w ∈ Finset.univ.image q, ∃ u ∈ (Finset.univ : Finset U), q u = w :=
      fun w hw => Finset.mem_image.mp hw
    obtain ⟨s, _, t, _, hq, hp⟩ :=
      kl_witness_implies_fiberSplit Finset.univ (Finset.univ.image q) q p ν μ hqS hcover
        hν (isSimplexDist_of_isFullSupportPrior hμ) hZero hPos
    cases hps : p s <;> cases hpt : p t
    · exact False.elim (hp (hps.trans hpt.symm))
    · exact ⟨t, s, hq.symm, hpt, fun h => Bool.noConfusion (hps.symm.trans h)⟩
    · exact ⟨s, t, hq, hps, fun h => Bool.noConfusion (hpt.symm.trans h)⟩
    · exact False.elim (hp (hps.trans hpt.symm))

end

end CrossScaleUnification
