import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Real.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How many events can be distinguished by sending and receiving?

**Main theorem.** `capacity`: in the flat propagation model on real inner product space `V`, `m` events admit full pairwise send/receive subset separation iff `m ≤ finrank ℝ V + 1`.

Keep the same events for all tests. For each subset, one test event must be
able to receive from exactly that subset, and another to send to exactly it.
The tests use pairwise reachability. They impose no simultaneous routing
requirement. In a flat model with one real time coordinate and a real inner
product space for positions, the maximum is the spatial dimension plus one.

The upper bound permits different anchor times. If all anchors and testers
are confined to a subspace, the tests need only see the subspace dimension.

Adapted from Ren and AI collaborators, December 2026, propagation/dimension,
CUTS.zh.md and the finite part of the OrderDimension proof.
-/

namespace Dao.Analysis.Geometry.SignalDimension

open Module
open scoped RealInnerProductSpace

noncomputable section

variable {X I V : Type*} [NormedAddCommGroup V]
local notation "Event" => ℝ × V

/-- The two test events can depend on the subset. -/
def Splits (R : X → X → Prop) (p : I → X) : Prop :=
  ∀ A : Set I, (∃ y, ∀ i, R (p i) y ↔ i ∈ A) ∧ (∃ z, ∀ i, R z (p i) ↔ i ∈ A)

def Allows (R : X → X → Prop) (m : ℕ) : Prop :=
  ∃ p : Fin m → X, Splits R p

theorem Splits.restrict {R : X → X → Prop} {p : I → X} (h : Splits R p)
    {J : Type*} {a : J → I} (inj : Function.Injective a) : Splits R (p ∘ a) := by
  intro B
  obtain ⟨⟨y, r⟩, ⟨z, s⟩⟩ := h (a '' B)
  exact ⟨⟨y, fun i => (r _).trans inj.mem_set_image⟩,
    ⟨z, fun i => (s _).trans inj.mem_set_image⟩⟩

/-- Unit propagation speed, with arrivals at the deadline included. -/
def Reaches (x y : Event) : Prop := ‖y.2 - x.2‖ ≤ y.1 - x.1

private theorem Reaches.trans {x y z : ℝ × V} (h : Reaches x y) (k : Reaches y z) :
    Reaches x z := by
  unfold Reaches at *
  rw [← dist_eq_norm] at *
  exact (dist_triangle _ y.2 _).trans ((add_le_add k h).trans_eq (by ring))

private theorem Reaches.time {x y : ℝ × V} (h : Reaches x y) : x.1 ≤ y.1 :=
  sub_nonneg.mp ((norm_nonneg _).trans h)

private def interval (x : Event) : ℝ := x.1 ^ 2 - ‖x.2‖ ^ 2

private theorem Reaches.nonneg {x y : ℝ × V} (h : Reaches x y) :
    0 ≤ interval (y - x) :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)

private theorem outside {x y : ℝ × V} (h : ¬ Reaches x y) (k : ¬ Reaches y x) :
    interval (y - x) < 0 := by
  unfold Reaches at h k
  rw [norm_sub_rev] at k
  change (y.1 - x.1) ^ 2 - ‖y.2 - x.2‖ ^ 2 < 0
  nlinarith [mul_pos (sub_pos.mpr (not_le.mp h)) (sub_pos.mpr (not_le.mp k))]

variable {p : I → ℝ × V}

theorem Splits.apart (h : Splits Reaches p) {i j} (ne : i ≠ j) : ¬ Reaches (p i) (p j) := by
  obtain ⟨y, r⟩ := (h {j}).1
  exact fun b => ne ((r i).mp (b.trans ((r j).mpr rfl)))

/-! ## A receiver for one subset and a sender for its complement -/

private def contrast (y z x : Event) : ℝ := interval (y - x) - interval (x - z)

private structure Opposite (p : I → Event) (A : Set I) (y z : Event) : Prop where
  later : ∀ i ∈ A, (p i).1 ≤ y.1
  earlier : ∀ i ∉ A, z.1 ≤ (p i).1
  pos : ∀ i ∈ A, 0 < contrast y z (p i)
  neg : ∀ i ∉ A, contrast y z (p i) < 0

private theorem Splits.opposite (h : Splits Reaches p) (A : Set I)
    (a : A.Nonempty) (b : Aᶜ.Nonempty) : ∃ y z, Opposite p A y z := by
  obtain ⟨y, r⟩ := (h A).1
  obtain ⟨z, s⟩ := (h Aᶜ).2
  refine ⟨y, z, fun i j => ((r i).mpr j).time, fun i j => ((s i).mpr j).time, ?_, ?_⟩
  · intro i j
    have u : ¬ Reaches z (p i) := fun t => (s i).mp t j
    obtain ⟨k, w⟩ := b
    have q : ¬ Reaches (p i) z := fun e => h.apart
      (show i ≠ k from fun eq => w (eq ▸ j)) (e.trans ((s k).mpr w))
    exact sub_pos.mpr ((outside u q).trans_le ((r i).mpr j).nonneg)
  intro i j
  have u : ¬ Reaches (p i) y := fun t => j ((r i).mp t)
  obtain ⟨k, w⟩ := a
  have q : ¬ Reaches y (p i) := fun e => h.apart
    (show k ≠ i from fun eq => j (eq ▸ w)) (((r k).mpr w).trans e)
  exact sub_neg.mpr ((outside u q).trans_le ((s i).mpr j).nonneg)

/-- The constant coordinate lets linear independence detect affine
independence of positions, regardless of the time coordinates. -/
def row (x : Event) : Event := (1, x.2)

section Upper

variable [Fintype I] {a : I → ℝ}

private theorem balanced [InnerProductSpace ℝ V]
    (eq : ∑ i, a i • row (p i) = 0) : ∑ i, a i = 0 := by
  have e := congrArg (LinearMap.fst ℝ ℝ V) eq
  simpa only [map_sum, map_smul, smul_eq_mul, row, LinearMap.fst_apply, mul_one, map_zero] using e

/-- When the receiver is earlier than the sender, compare all times to
the sender's time. This keeps the sign without assuming the testers are ordered. -/
private theorem Opposite.duration {y z : ℝ × V} (h : Opposite p {i | 0 < a i} y z)
    (b : ∑ i, a i = 0) (t : 0 ≤ ∑ i, a i * (p i).1) :
    0 ≤ (y.1 - z.1) * ∑ i, a i * (p i).1 := by
  rcases le_total z.1 y.1 with r | r
  · exact mul_nonneg (sub_nonneg.mpr r) t
  have e : (∑ i, a i * ((p i).1 - z.1)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases k : 0 < a i
    · exact mul_nonpos_of_nonneg_of_nonpos k.le (sub_nonpos.mpr ((h.later i k).trans r))
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt k) (sub_nonneg.mpr (h.earlier i k))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, b, zero_mul, sub_zero] at e
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr r) e

variable [InnerProductSpace ℝ V]

/-- In the difference of squared intervals, the anchor squares cancel. A linear
relation on the augmented positions then cancels all terms except time. -/
private theorem cancelled (eq : ∑ i, a i • row (p i) = 0) (y z : Event) :
    ∑ i, a i * contrast y z (p i) = -2 * (y.1 - z.1) * (∑ i, a i * (p i).1) := by
  let L : (Event) →ₗ[ℝ] ℝ := (interval y - interval z) • LinearMap.fst ℝ ℝ V +
    (2 : ℝ) • (innerₗ V (y.2 - z.2)).comp (LinearMap.snd ℝ ℝ V)
  have e := congrArg L eq
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at e
  calc
    _ = (∑ i, a i * L (row (p i))) + -2 * (y.1 - z.1) * ∑ i, a i * (p i).1 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [contrast, interval, Prod.fst_sub, Prod.snd_sub, L, row, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        smul_eq_mul, norm_sub_sq_real, innerₗ_apply_apply, inner_sub_left, real_inner_comm z.2 (p i).2]
      ring
    _ = _ := by rw [e, zero_add]

private theorem Splits.zero (h : Splits Reaches p)
    (eq : ∑ i, a i • row (p i) = 0) (t : 0 ≤ ∑ i, a i * (p i).1) (i : I) : a i = 0 := by
  by_contra bad
  have b := balanced eq
  have u : ∃ j, 0 < a j := by
    by_contra! e
    have z : 0 < ∑ j, -a j := Finset.sum_pos'
      (fun j _ => neg_nonneg.mpr (e j))
      ⟨i, Finset.mem_univ _, neg_pos.mpr ((e i).lt_of_ne bad)⟩
    simp [b] at z
  have v : ∃ k, ¬ 0 < a k := by
    by_contra! e
    exact b.not_gt (Finset.sum_pos' (fun j _ => (e j).le) ⟨i, Finset.mem_univ _, e i⟩)
  obtain ⟨y, z, d⟩ := h.opposite {j | 0 < a j} u v
  have q : 0 < ∑ j, a j * contrast y z (p j) := by
    obtain ⟨k, hk⟩ := u
    refine Finset.sum_pos' ?_ ⟨k, Finset.mem_univ _, mul_pos hk (d.pos k hk)⟩
    intro j _
    by_cases r : 0 < a j
    · exact (mul_pos r (d.pos j r)).le
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt r) (d.neg j r).le
  rw [cancelled eq, mul_assoc] at q
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0)
    (d.duration b t))) q

theorem Splits.independent (h : Splits Reaches p) :
    LinearIndependent ℝ (fun i => row (p i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a e i
  rcases le_total 0 (∑ j, a j * (p j).1) with r | r
  · exact h.zero e r i
  apply neg_eq_zero.mp
  exact h.zero (a := fun j => -a j) (by simp only [neg_smul, Finset.sum_neg_distrib, e, neg_zero])
    (by simpa only [neg_mul, Finset.sum_neg_distrib, neg_nonneg] using r) i

theorem Splits.bound [FiniteDimensional ℝ V] (h : Splits Reaches p) :
    Fintype.card I ≤ finrank ℝ V + 1 := by
  simpa [finrank_prod, add_comm] using h.independent.fintype_card_le_finrank

end Upper

/-! ## The origin and an orthonormal basis at time zero attain the bound -/

variable [InnerProductSpace ℝ V]

section Lower

variable [Fintype I] (B : OrthonormalBasis I ℝ V)

/-- Use the origin for the extra event and a basis vector for each remaining event. -/
def site : Option I → V
  | none => 0
  | some i => B i

private theorem margins (b : Option I → ℝ) :
    ∃ y : V, ∀ i, ‖y - site B i‖ ^ 2 + b i = ‖y‖ ^ 2 + b none := by
  let c : EuclideanSpace ℝ I :=
    WithLp.toLp 2 (fun i => (‖B i‖ ^ 2 + b (some i) - b none) / 2)
  let y := B.repr.symm c
  refine ⟨y, ?_⟩
  rintro (_ | i)
  · simp [site]
  have e : ⟪y, B i⟫ = (‖B i‖ ^ 2 + b (some i) - b none) / 2 := by
    rw [real_inner_comm, ← B.repr_apply_apply]
    simp [y, c]
  rw [site, norm_sub_sq_real, e]
  ring

/-- An empty subset can use a negative time budget. All nonempty subsets
use genuine balls, placing the receiver and sender at opposite times. -/
theorem simplex : Splits Reaches (fun i => ((0, site B i) : Event)) := by
  classical
  intro A
  have select : ∃ y : V, ∃ r : ℝ, ∀ i, ‖y - site B i‖ ≤ r ↔ i ∈ A := by
    by_cases h : A.Nonempty
    · let b (i : Option I) : ℝ := if i ∈ A then 1 else -1
      obtain ⟨y, t⟩ := margins B b
      let u := ‖y‖ ^ 2 + b none
      obtain ⟨k, d⟩ := h
      have a : 0 ≤ u := by
        unfold u
        rw [← t k, show b k = 1 from if_pos d]
        positivity
      refine ⟨y, Real.sqrt u, fun i => ?_⟩
      rw [Real.le_sqrt (norm_nonneg _) a]
      unfold u
      rw [← t i]
      by_cases j : i ∈ A <;> simp [b, j]
    refine ⟨0, -1, fun i => iff_of_false ?_ (fun t => h ⟨i, t⟩)⟩
    linarith [norm_nonneg ((0 : V) - site B i)]
  obtain ⟨y, r, h⟩ := select
  refine ⟨⟨(r, y), fun i => ?_⟩, ⟨(-r, y), fun i => ?_⟩⟩
  · change ‖y - site B i‖ ≤ r - 0 ↔ i ∈ A
    rw [sub_zero, h]
  change ‖site B i - y‖ ≤ 0 - -r ↔ i ∈ A
  rw [zero_sub, neg_neg, norm_sub_rev, h]

end Lower

variable [FiniteDimensional ℝ V]

/-- Exact capacity of the unrestricted model. The upper bound includes
anchor families whose events occur at different times. -/
theorem capacity (m : ℕ) :
    Allows (Reaches (V := V)) m ↔ m ≤ finrank ℝ V + 1 := by
  constructor
  · rintro ⟨p, h⟩
    simpa using h.bound
  intro r
  exact ⟨_, (simplex (stdOrthonormalBasis ℝ V)).restrict
    ((finSuccEquiv _).injective.comp (Fin.castLEEmb r).injective)⟩

theorem four :
    (Allows (Reaches (V := V)) 4 ∧ ¬ Allows (Reaches (V := V)) 5) ↔ finrank ℝ V = 3 := by
  rw [capacity, capacity]
  omega

/-- Reachability in the ambient space, with all devices confined to `U`. -/
def restricted (U : Submodule ℝ V) (x y : ℝ × U) : Prop :=
  Reaches (x.1, (x.2 : V)) (y.1, (y.2 : V))

theorem restrictedCapacity (U : Submodule ℝ V) (m : ℕ) :
    Allows (restricted U) m ↔ m ≤ finrank ℝ U + 1 :=
  capacity (V := U) m

/-- In every higher-dimensional ambient space a slice exists with exactly
the same pairwise answers as an `n`-dimensional model. Allowing devices
outside the slice changes the answer to the very next capacity test. -/
theorem hiddenDimensions {n : ℕ} (h : n < finrank ℝ V) :
    ∃ U : Submodule ℝ V, finrank ℝ U = n ∧
      (∀ x y : ℝ × U, restricted U x y ↔ Reaches x y) ∧
      ¬ Allows (restricted U) (n + 2) ∧ Allows (Reaches (V := V)) (n + 2) := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank h.le
  let U := Submodule.span ℝ (Set.range b)
  have dim : finrank ℝ U = n := (finrank_span_eq_card hb).trans (Fintype.card_fin n)
  refine ⟨U, dim, fun _ _ => Iff.rfl, ?_, ?_⟩
  · rw [restrictedCapacity, dim]
    omega
  · rw [capacity]
    omega

end

end Dao.Analysis.Geometry.SignalDimension
