import Dao.Analysis.Probability.Recovery

/-!
# What did an update leave for a later observer?

**Main theorem.** `lossSplit`: KL divergence lost upon delivering `v` decomposes exactly into what revealing trace `t` restores and the residual loss unrecovered by the pair `(v, t)`.

For a finite source, let v be the delivered state and t a trace. The evidence
lost on delivery splits exactly into what reading that trace would restore and
what even the pair cannot recover. Relative entropy is in nats. Domination is
explicit throughout.

The final results cover exact additive updates. States and observations are
finite labels, but their representations may live in an infinite space. The
result needs cancellation on the written side. The update need not be invertible.
-/

namespace Dao.Analysis.Probability.WriteTrace

open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Coding
open Dao.Analysis.Probability.Recovery
open Classical

variable {X Y T : Type*} [Fintype X] [Fintype Y] [Fintype T]
noncomputable section

theorem absContMap (v : X → Y) {p q : FinDist X} (h : AbsCont p q) :
    AbsCont (pushMap v p) (pushMap v q) := by
  simp only [pushMapEqPushKernelDirac]
  exact absContPushKernel _ h

/-- An injective encoding preserves KL even when its image is a strict subset. -/
theorem klOfInjective (v : X → Y) (hv : Function.Injective v)
    (p q : FinDist X) (h : AbsCont p q) :
    klDiv (pushMap v p) (pushMap v q) = klDiv p q := by
  haveI : Nonempty X := by
    by_contra! he
    have h₀ := p.sumEqOne
    simp at h₀
  apply le_antisymm (klDivPushMapLe _ _ _ h)
  have hi : Function.invFun v ∘ v = id := funext (Function.leftInverse_invFun hv)
  have h' := klDivPushMapLe (Function.invFun v) _ _ (absContMap v h)
  rwa [← pushMapComp, ← pushMapComp, hi, pushMapId, pushMapId] at h'

/-- One full-support reference suffices for testing *all* source distinctions.
A single pair of hypotheses need not expose every merger. -/
theorem injectiveIffDirac (v : X → Y) (q : FinDist X) (hq : IsFullSupport q) :
    Function.Injective v ↔ ∀ x, klDiv (diracDist x) q =
      klDiv (pushMap v (diracDist x)) (pushMap v q) := by
  refine ⟨fun hv x => (klOfInjective v hv _ _ (hq.absCont _)).symm, ?_⟩
  intro h x z hx
  by_contra hne
  have h' := h x
  rw [pushMapEqPushKernelDirac, pushMapEqPushKernelDirac] at h'
  have edge := (klLossZeroIffSufficient _ _ _ (hq.absCont (diracDist x))).mp
    (sub_eq_zero.mpr h') z (v z) (by simp [diracDist])
  rw [← pushMapEqPushKernelDirac, ← pushMapEqPushKernelDirac, pushMapDirac, hx] at edge
  have hz := hq z
  simp [diracDist, Ne.symm hne] at edge
  exact hz.ne edge

/-- Law of the trace conditional on the delivered state. On impossible states
the choice of conditional law is immaterial. -/
def given (v : X → Y) (t : X → T) (p : FinDist X) (y : Y) : FinDist T :=
  pushMap t (bayesRecover p (fun x => diracDist (v x)) y)

def pair (v : X → Y) (t : X → T) (x : X) := (v x, t x)

theorem jointGiven (v : X → Y) (t : X → T) (p : FinDist X) :
    jointOfKernel (pushMap v p) (given v t p) = pushMap (pair v t) p := by
  refine FinDist.ext fun ⟨y,u⟩ => ?_
  change (pushMap v p).w y * (given v t p y).w u = _
  rw [pushMapEqPushKernelDirac]
  simp only [given, pushMap, Finset.mul_sum, pair, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ht : t x = u
  · rw [if_pos ht, bayesRecoverJointIdentity]
    by_cases hv : v x = y
    · simp [diracDist, ht, hv]
    · simp [diracDist, ht, hv, Ne.symm hv]
  · simp [ht]

/-- A trace can add evidence without resolving every original sample. -/
theorem lossSplit (v : X → Y) (t : X → T) (p q : FinDist X) (h : AbsCont p q) :
    klDiv p q - klDiv (pushMap v p) (pushMap v q) =
      (∑ y, (pushMap v p).w y * klDiv (given v t p y) (given v t q y)) +
      (klDiv p q - klDiv (pushMap (pair v t) p) (pushMap (pair v t) q)) := by
  have h' := absContMap (pair v t) h
  rw [← jointGiven, ← jointGiven] at h' ⊢
  rw [klDivJointChain _ _ _ _ h']
  ring

theorem lossOfReconstructible (v : X → Y) (t : X → T) (hi : Function.Injective (pair v t))
    (p q : FinDist X) (h : AbsCont p q) :
    klDiv p q - klDiv (pushMap v p) (pushMap v q) =
      ∑ y, (pushMap v p).w y * klDiv (given v t p y) (given v t q y) := by
  rw [lossSplit v t p q h, klOfInjective _ hi _ _ h, sub_self, add_zero]

omit [Fintype X] [Fintype Y] [Fintype T] in
/-- The trace may be the readout, the actual increment, or any labels from
which the increment can be reconstructed using the delivered state. -/
theorem additivePair {G : Type*} [AddRightCancelSemigroup G]
    (v : X → Y) (t : X → T) (before : X → G) (after : Y → G)
    (write : Y → T → G) (hi : Function.Injective before)
    (update : ∀ x, after (v x) = before x + write (v x) (t x)) :
    Function.Injective (pair v t) := by
  intro x z hx
  obtain ⟨hv, ht⟩ := Prod.mk.inj hx
  have he := update x
  rw [hv, ht, update z] at he
  exact hi (add_right_cancel he.symm)

theorem residualLoss {G : Type*} [AddRightCancelSemigroup G]
    (v : X → Y) (c : X → T) (before : X → G) (after : Y → G)
    (f : T → G) (hi : Function.Injective before)
    (update : ∀ x, after (v x) = before x + f (c x))
    (p q : FinDist X) (h : AbsCont p q) :
    klDiv p q - klDiv (pushMap v p) (pushMap v q) =
      ∑ y, (pushMap v p).w y * klDiv (given v c p y) (given v c q y) :=
  lossOfReconstructible v c (additivePair v c before after (fun _ => f) hi update) p q h

end
end Dao.Analysis.Probability.WriteTrace
