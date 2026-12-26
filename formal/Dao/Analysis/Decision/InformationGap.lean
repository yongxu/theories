import Dao.Core.Kernel.Continuation
import Dao.Analysis.Decision.ActionValue
import Dao.Analysis.Probability.Coding
import Dao.Analysis.Probability.Recovery

/-!
# Which future choices survive a finite message channel?

**Main theorem.** `gapZeroIffTickets`: the expected target information gap vanishes iff every binary sure-vs-outcome ticket menu suffers zero loss through the message channel.

Fix a prior `μ` on sources. Given `x`, sample a target from `P x` and a message
from `K x` independently. The target information lost in replacing the source
by the message is the mean KL from source law to message posterior, in nats.
Only positive-mass paths matter. On those paths the required support inclusion
is proved below.

One can detect a loss by choosing between a sure payment and a unit payment
on one outcome. With no loss, any finite nonempty menu admits a simultaneous
optimum. A menu can score the target law at each source. For outcome payoffs
we can also evaluate expected rewards directly on the message posterior.

Adapted from the December 2026 InformationGap and DecisionSufficiency proofs.
-/

namespace Dao.Analysis.Decision.InformationGap

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open Dao.Analysis.Probability.Recovery
open Dao.Analysis.Decision.ActionValue

noncomputable section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y)

/-- Possible sources of one message agree on the target law. -/
def Preserved : Prop :=
  ∀ y x t, 0 < μ.w x → 0 < (K x).w y → 0 < μ.w t → 0 < (K t).w y → P x = P t

/-- Mix the target laws with the conditional source weights.
An impossible message gets the marginal target law by convention. -/
def posterior : FinKernel Y Z :=
  fun y => pushKernel P (bayesRecover μ K y)

/-- Conditional mutual information `I(Z;X | Y)` under the stated joint law. -/
def gap : ℝ :=
  ∑ y, ∑ x, μ.w x * (K x).w y * klDiv (P x) (posterior μ P K y)

/-- The message and target joint mass, including at null messages. -/
theorem posteriorJointIdentity (y : Y) (z : Z) :
    (pushKernel K μ).w y * (posterior μ P K y).w z =
      ∑ x, μ.w x * (K x).w y * (P x).w z := by
  change _ * (∑ x, (bayesRecover μ K y).w x * (P x).w z) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, bayesRecoverJointIdentity]

theorem sumJoint (r : X → ℝ) :
    ∑ y, ∑ x, μ.w x * (K x).w y * r x = ∑ x, μ.w x * r x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, (K x).sumEqOne, mul_one]

theorem targetLawEq : pushKernel (posterior μ P K) (pushKernel K μ) = pushKernel P μ := by
  refine FinDist.ext fun z => ?_
  change (∑ y, (pushKernel K μ).w y * (posterior μ P K y).w z) = _
  simp_rw [posteriorJointIdentity]
  exact sumJoint μ K (fun x => (P x).w z)

/-- The support condition for real-valued KL is automatic on every positive path. -/
theorem sourceAbsCont {x : X} {y : Y} (hx : 0 < μ.w x) (hxy : 0 < (K x).w y) :
    AbsCont (P x) (posterior μ P K y) := by
  intro z hz
  have h := posteriorJointIdentity μ P K y z
  rw [hz, mul_zero] at h
  have zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (mul_nonneg (μ.nonneg a) ((K a).nonneg y))
      ((P a).nonneg z))).mp h.symm x (Finset.mem_univ _)
  exact (mul_eq_zero.mp zero).resolve_left (mul_pos hx hxy).ne'

theorem posteriorOfPreserved (h : Preserved μ P K) {x : X} {y : Y}
    (hx : 0 < μ.w x) (hxy : 0 < (K x).w y) :
    posterior μ P K y = P x := by
  have hy : 0 < (pushKernel K μ).w y :=
    (mul_pos hx hxy).trans_le (Finset.single_le_sum
      (fun a _ => mul_nonneg (μ.nonneg a) ((K a).nonneg y)) (Finset.mem_univ x))
  refine FinDist.ext fun z => mul_left_cancel₀ hy.ne' ?_
  rw [posteriorJointIdentity]
  change _ = (∑ a, μ.w a * (K a).w y) * _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases (μ.nonneg a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul, zero_mul]
  rcases ((K a).nonneg y).eq_or_lt with hay | hay
  · rw [← hay, mul_zero, zero_mul, zero_mul]
  rw [h y a x ha hay hx hxy]

private theorem termNonneg (y : Y) (x : X) :
    0 ≤ μ.w x * (K x).w y * klDiv (P x) (posterior μ P K y) := by
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  rcases ((K x).nonneg y).eq_or_lt with hxy | hxy
  · rw [← hxy, mul_zero, zero_mul]
  exact mul_nonneg (mul_pos hx hxy).le (klDivNonneg _ _ (sourceAbsCont μ P K hx hxy))

theorem gapNonneg : 0 ≤ gap μ P K :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => termNonneg μ P K y x

theorem gapZeroIff : gap μ P K = 0 ↔ Preserved μ P K := by
  constructor
  · intro h
    have eq (y : Y) (x : X) (hx : 0 < μ.w x) (hxy : 0 < (K x).w y) :
        P x = posterior μ P K y := by
      have row := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => Finset.sum_nonneg fun a _ => termNonneg μ P K b a)).mp h y (Finset.mem_univ _)
      have term := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => termNonneg μ P K y a)).mp row x (Finset.mem_univ _)
      exact (klDivEqZeroIff _ _ (sourceAbsCont μ P K hx hxy)).mp
        ((mul_eq_zero.mp term).resolve_left (mul_pos hx hxy).ne')
    intro y x t hx hxy ht hty
    exact (eq y x hx hxy).trans (eq y t ht hty).symm
  · intro h
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    rcases ((K x).nonneg y).eq_or_lt with hxy | hxy
    · rw [← hxy, mul_zero, zero_mul]
    rw [posteriorOfPreserved μ P K h hx hxy, klDivSelf, mul_zero]

/-! ## Expected rewards and the loss of target information -/

def reward (u : Z → ℝ) (p : FinDist Z) : ℝ := ∑ z, p.w z * u z

theorem rewardJoint (u : Z → ℝ) (y : Y) :
    (pushKernel K μ).w y * reward u (posterior μ P K y) =
      ∑ x, μ.w x * (K x).w y * reward u (P x) := by
  unfold reward
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, posteriorJointIdentity, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _

/-- The average KL to the common target marginal drops by exactly `gap`. -/
theorem gapEqExpectedKlLoss :
    gap μ P K = (∑ x, μ.w x * klDiv (P x) (pushKernel P μ)) -
      ∑ y, (pushKernel K μ).w y *
        klDiv (posterior μ P K y) (pushKernel (posterior μ P K) (pushKernel K μ)) := by
  rw [targetLawEq, ← sumJoint μ K (fun x => klDiv (P x) (pushKernel P μ)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  let u := fun z => Real.log ((posterior μ P K y).w z) - Real.log ((pushKernel P μ).w z)
  change _ = _ - (pushKernel K μ).w y * reward u (posterior μ P K y)
  rw [rewardJoint, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub]
  congr 1
  simp only [klDiv, klDivFinset, reward, u, ← Finset.sum_sub_distrib, ← mul_sub,
    sub_sub_sub_cancel_right]

/-- Under conditional independence the gap equals `I(X;Z) - I(Y;Z)`.
The second joint law uses only the delivered message and its posterior. -/
theorem gapEqInformationLoss :
    gap μ P K = mutualInfo (jointOfKernel μ P) -
      mutualInfo (jointOfKernel (pushKernel K μ) (posterior μ P K)) := by
  rw [gapEqExpectedKlLoss, rateMatched, rateMatched]

/-! ## Which pairs of actions detect a loss? -/

/-- The source law is scored before averaging over the sources of a message. -/
def weighted (r : FinDist Z → ℝ) (x : X) : ℝ := μ.w x * r (P x)

/-- Observing the message suffices for the same optimal expected payoff. -/
def Keeps (u v : FinDist Z → ℝ) : Prop :=
  value (through K (weighted μ P u)) (through K (weighted μ P v)) =
    value (weighted μ P u) (weighted μ P v)

/-- Choose between a sure payment and one unit exactly when `z` occurs. -/
def Ticket (z : Z) (price : ℝ) : Prop :=
  Keeps μ P K (fun _ => price) (fun p => p.w z)

theorem keepsOfPreserved (h : Preserved μ P K) (u v : FinDist Z → ℝ) :
    Keeps μ P K u v := by
  apply (valueThroughEqIff _ _ _).mpr
  intro y x t hxy hty prefers
  unfold weighted at *
  rcases (μ.nonneg x).eq_or_lt with zero | hx
  · simp [← zero] at prefers
  rcases (μ.nonneg t).eq_or_lt with zero | ht
  · simp [← zero]
  rw [← h y x t hx hxy ht hty]
  exact mul_le_mul_of_nonneg_left (lt_of_mul_lt_mul_left prefers hx.le).le ht.le

/-- Given two sources of the same signal and a discrepancy in a single
coordinate, *any* intervening price makes loss strict. -/
theorem strictLoss {x t : X} {y : Y} {z : Z} {c : ℝ}
    (hx : 0 < μ.w x) (hxy : 0 < (K x).w y)
    (ht : 0 < μ.w t) (hty : 0 < (K t).w y)
    (lo : (P x).w z < c) (hi : c < (P t).w z) :
    let u := weighted μ P (fun _ => c)
    let v := weighted μ P (fun p => p.w z)
    value (through K u) (through K v) < value u v := by
  intro u v
  refine lt_of_le_of_ne (valueThroughLe K u v) ?_
  intro eq
  have wrong := (valueThroughEqIff K u v).mp eq y t x hty hxy
    (mul_lt_mul_of_pos_left hi ht)
  exact (mul_lt_mul_of_pos_left lo hx).not_ge wrong

theorem midpointIff :
    (∀ z x t, Ticket μ P K z (((P x).w z + (P t).w z) / 2)) ↔ Preserved μ P K := by
  constructor
  · intro ok y x t hx hxy ht hty
    apply FinDist.ext
    intro z
    rcases lt_trichotomy ((P x).w z) ((P t).w z) with lt | eq | gt
    · exact False.elim ((strictLoss μ P K (z := z) (c := ((P x).w z + (P t).w z) / 2)
        hx hxy ht hty (by linarith) (by linarith)).ne (ok z x t))
    · exact eq
    · exact False.elim ((strictLoss μ P K (z := z) (c := ((P x).w z + (P t).w z) / 2)
        ht hty hx hxy (by linarith) (by linarith)).ne (ok z x t))
  · exact fun h _ _ _ => keepsOfPreserved μ P K h _ _

theorem gapZeroIffTickets : gap μ P K = 0 ↔
    ∀ z x t, Ticket μ P K z (((P x).w z + (P t).w z) / 2) :=
  (gapZeroIff μ P K).trans (midpointIff μ P K).symm

theorem gapZeroIffAllPairs : gap μ P K = 0 ↔ ∀ u v, Keeps μ P K u v := by
  constructor
  · intro h
    exact keepsOfPreserved μ P K ((gapZeroIff μ P K).mp h)
  · exact fun h => (gapZeroIffTickets μ P K).mpr (fun _ _ _ => h _ _)

/-- For payoffs on outcomes, propagating the weighted rewards through the
message channel agrees with taking the reward under the message posterior. -/
theorem throughReward (u : Z → ℝ) :
    through K (weighted μ P (reward u)) =
      weighted (pushKernel K μ) (posterior μ P K) (reward u) := by
  funext y
  change _ = (pushKernel K μ).w y * reward u (posterior μ P K y)
  rw [rewardJoint]
  exact Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _

/-- Even if both options must pay on actual outcomes, equality of optimal
values for every pair detects exactly zero information loss. -/
theorem gapZeroIffOutcomePairs : gap μ P K = 0 ↔ ∀ u v : Z → ℝ,
    value (weighted (pushKernel K μ) (posterior μ P K) (reward u))
      (weighted (pushKernel K μ) (posterior μ P K) (reward v)) =
      value (weighted μ P (reward u)) (weighted μ P (reward v)) := by
  classical
  simp_rw [← throughReward]
  constructor
  · exact fun h u v => (gapZeroIffAllPairs μ P K).mp h (reward u) (reward v)
  · intro h
    apply (gapZeroIffTickets μ P K).mpr
    intro z x t
    let c := ((P x).w z + (P t).w z) / 2
    have fixed : reward (fun _ : Z => c) = fun _ => c := by
      funext p
      rw [reward, ← Finset.sum_mul, p.sumEqOne, one_mul]
    have event : reward (fun a : Z => if a = z then 1 else 0) = fun p => p.w z := by
      funext p
      simp [reward]
    have opt := h (fun _ => c) (fun a => if a = z then 1 else 0)
    rw [fixed, event] at opt
    exact opt

/-- A finite menu evaluated on the target law. A single response per message
is simultaneously optimal at every positive-mass source of that message. -/
theorem menu {A : Type*} [Fintype A] [Nonempty A] (r : FinDist Z → A → ℝ)
    (h : gap μ P K = 0) :
    ∃ d : Y → A, ∀ y x, 0 < μ.w x → 0 < (K x).w y →
      ∀ a, r (P x) a ≤ r (P x) (d y) := by
  have best (y : Y) : ∃ a, ∀ b, r (posterior μ P K y) b ≤ r (posterior μ P K y) a := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
      (r (posterior μ P K y)) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ _)⟩
  choose d opt using best
  refine ⟨d, fun y x hx hxy a => ?_⟩
  rw [← posteriorOfPreserved μ P K ((gapZeroIff μ P K).mp h) hx hxy]
  exact opt y a

/-! ## Deterministic tests and agreement after every finite continuation -/

open Dao.Core.Kernel.Continuation Dao.Core.Kernel.Observation Classical

private theorem diracEqIff {z t : Z} : diracDist z = diracDist t ↔ z = t := by
  refine ⟨fun h => ?_, congrArg diracDist⟩
  have w := congrArg (fun p : FinDist Z => p.w z) h
  by_contra ne
  simp [diracDist, ne] at w

/-- Deterministic targets and messages recover the ordinary fiber condition
on the prior support. -/
theorem deterministic (f : X → Z) (q : X → Y) :
    gap μ (fun x => diracDist (f x)) (fun x => diracDist (q x)) = 0 ↔
      ∀ x t, 0 < μ.w x → 0 < μ.w t → q x = q t → f x = f t := by
  rw [gapZeroIff]
  constructor
  · intro h x t hx ht eq
    exact diracEqIff.mp (h (q x) x t hx (by simp [diracDist]) ht (by simp [diracDist, eq]))
  · intro h y x t hx hxy ht hty
    have a : y = q x := by
      by_contra n
      simp [diracDist, n] at hxy
    have b : y = q t := by
      by_contra n
      simp [diracDist, n] at hty
    exact congrArg diracDist (h x t hx ht (a.symm.trans b))

variable {A C : Type*} (step : X → A → X) (ask : C → X → Prop)

/-- The channel can be stochastic and the set of tests infinite. Each test is
a separate binary target. Agreement only concerns sources of positive mass. -/
theorem gapZeroIffSame :
    (∀ k, gap μ (fun x => diracDist (decide (after step ask k x))) K = 0) ↔
      ∀ y x t, 0 < μ.w x → 0 < (K x).w y → 0 < μ.w t → 0 < (K t).w y →
        Same step ask x t := by
  simp_rw [gapZeroIff, Preserved, diracEqIff, decide_eq_decide]
  exact ⟨fun h y x t hx hxy ht hty k => h k y x t hx hxy ht hty,
    fun h k y x t hx hxy ht hty => h y x t hx hxy ht hty k⟩

/-- With full support and a deterministic message, the zero-loss tests are
exactly the kernel condition for decoding all finite continuations. -/
theorem gapZeroIffExactSummary (q : X → Y) (hμ : IsFullSupport μ) :
    (∀ k, gap μ (fun x => diracDist (decide (after step ask k x)))
      (fun x => diracDist (q x)) = 0) ↔ ExactSummary (after step ask) q := by
  rw [exactSummaryIffSame]
  simp_rw [deterministic, decide_eq_decide]
  exact ⟨fun h x t eq k => h k x t (hμ x) (hμ t) eq,
    fun h k x t _ _ eq => h x t eq k⟩

end

end Dao.Analysis.Decision.InformationGap
