import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Becoming.Context

/-!
# Dual gluing: completeness of the separable obstruction over fields and groups of prime exponent

`Becoming.LinearGluing` (core) shows that a witness, contexts each read through an additive map
whose readings of every claim's contributions total nothing while those of the required totals do
not, excludes every context-free reading; `Becoming.FieldElimination` (core) shows by elimination
that over a decided field with coefficients in the field such weighted selections are the only
obstruction. This file states the completeness half on the Mathlib side, for additive
contributions (a non-additive offset defeats every witness, `Offset.no_witness` in the core).

* **A witness excludes every context-free reading** (`DualGluing.noGlobal_of_witness`), over
  commutative monoids, read into any commutative monoid: the Mathlib-side twin of the core's
  `LinearSystem.contradicts_noGlobal`, with each context listed once.
* **Over a field**, readings into the field itself suffice: linear functionals
  (`DualGluing.noGlobal_iff_dual_witness`; the proof separates the required totals from the range
  of the reading-to-totals map by a functional vanishing on it,
  `Submodule.exists_dual_map_eq_bot_of_notMem`). Where the contributions are coefficients times
  values, the functionals are weights (`DualGluing.noGlobal_iff_weights`), the Fredholm
  alternative, the Mathlib-side twin of the core's `DiscreteField.noGlobal_iff`.
* **Over groups of prime exponent** (modules over `ZMod p`, `p` prime), additive readings into the
  one fixed group `ZMod p` suffice (`DualGluing.noGlobal_iff_prime_witness`), every additive map
  of such groups being linear; at `p = 2`, `DualGluing.noGlobal_iff_two_witness`. Gluing's parity
  systems and Klein's four-group system, read over `ZMod 2` and `ZMod 2 × ZMod 2`, would be its
  instances, and Klein's coordinate witness one of its witnesses (a reading: no bridge from the
  core's `Bool` and `Bool × Bool` is proved, and no Klein instance is stated here), while
  selections read as themselves are not complete there (`Klein.no_selection_witness`, core).
* **Over every abelian group, only a restatement.** `DualGluing.noGlobal_iff_additive_witness`
  says that no context-free reading exists exactly where additive readings into some abelian group
  form a witness. Its proof reads each context into the cokernel of the reading-to-totals map,
  the totals of every context modulo those some reading reaches: the cokernel's universal
  property. It carries nothing beyond "the required totals lie outside the range", and its witness
  group is built from the system.

Not stated: completeness with one witness group fixed in advance for every abelian group,
characters into `ℚ/ℤ` (`CharacterModule`), or for a finite group its dual; `CharacterModule` and
`Mathlib.Algebra.Module.Injective` are not built at the pin. The bridge between these statements
and the core's `LinearSystem` is owed until `Becoming.LinearGluing` lands. The choice in Mathlib's
separation lemma is not removed. That at two values the weights are Gluing's selections, so that
`noGlobal_iff_weights` at `ZMod 2` is Gluing's `ParitySystem.noGlobal_iff`, is a reading, not
proved here. No ethical predicate or ranking occurs.
-/

open Module

namespace DualGluing

universe u v

section Groups

variable {K : Type u} {C : Type*} {G : Type*} {M : Type v}

/-- **A witness excludes every context-free reading**, over commutative monoids read into any
commutative monoid: where additive readings of the contexts read every claim's contributions to
totals of nothing at every value and the required totals not, no context-free reading lies within
every context's possibilities. -/
theorem noGlobal_of_witness [Fintype K] [Fintype C] [AddCommMonoid G] [AddCommMonoid M]
    {N : Type*} [AddCommMonoid N] (part : K → C → G →+ M) (target : K → M) (χ : K → M →+ N)
    (ann : ∀ c g, ∑ k, χ k (part k c g) = 0) (sep : ∑ k, χ k (target k) ≠ 0) :
    Becoming.NoGlobal (fun k (v : C → G) => ∑ c, part k c (v c) = target k) := by
  rintro ⟨v, hv⟩
  apply sep
  calc ∑ k, χ k (target k) = ∑ k, χ k (∑ c, part k c (v c)) :=
        Finset.sum_congr rfl fun k _ => by rw [hv k]
    _ = ∑ k, ∑ c, χ k (part k c (v c)) := Finset.sum_congr rfl fun k _ => map_sum _ _ _
    _ = ∑ c, ∑ k, χ k (part k c (v c)) := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun c _ => ann c (v c)

/-- The totals of a reading at every context, as an additive map. -/
def totals [Fintype C] [AddCommMonoid G] [AddCommMonoid M] (part : K → C → G →+ M) :
    (C → G) →+ (K → M) where
  toFun v k := ∑ c, part k c (v c)
  map_zero' := by
    funext k
    simp
  map_add' v w := by
    funext k
    simp [Finset.sum_add_distrib]

theorem totals_apply [Fintype C] [AddCommMonoid G] [AddCommMonoid M] (part : K → C → G →+ M)
    (v : C → G) (k : K) : totals part v k = ∑ c, part k c (v c) := rfl

/-- **Over every abelian group, the cokernel restatement.** No context-free reading lies within
every context's possibilities exactly where additive readings of the contexts into some abelian
group read every claim's contributions to totals of nothing at every value while their readings
of the required totals do not total nothing. The readings go into the cokernel of the
reading-to-totals map, each context through its place: this is the cokernel's universal property,
and says no more than that the required totals lie outside the range. The witness group depends
on the system; a fixed one is not stated. -/
theorem noGlobal_iff_additive_witness [Fintype K] [Fintype C] [AddCommGroup G] [AddCommGroup M]
    (part : K → C → G →+ M) (target : K → M) :
    Becoming.NoGlobal (fun k (v : C → G) => ∑ c, part k c (v c) = target k) ↔
      ∃ (N : Type (max u v)) (_ : AddCommGroup N) (χ : K → M →+ N),
        (∀ c g, ∑ k, χ k (part k c g) = 0) ∧ ∑ k, χ k (target k) ≠ 0 := by
  classical
  constructor
  · intro none
    have hx : target ∉ (totals part).range := by
      rintro ⟨v, hv⟩
      exact none ⟨v, fun k => (totals_apply part v k).symm.trans (congrFun hv k)⟩
    have hsum : ∀ m : K → M, ∑ k, QuotientAddGroup.mk' (totals part).range (Pi.single k (m k)) =
        QuotientAddGroup.mk' (totals part).range m := by
      intro m
      rw [← map_sum]
      congr 1
      funext i
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single i m
    have hval : ∀ c g, (fun k => part k c g) = totals part (Pi.single c g) := by
      intro c g
      funext k
      rw [totals_apply, Finset.sum_congr rfl fun c' _ =>
        Pi.apply_single (fun c => part k c) (fun c => map_zero (part k c)) c g c']
      exact (Fintype.sum_pi_single' c (part k c g)).symm
    refine ⟨(K → M) ⧸ (totals part).range, inferInstance,
      fun k => (QuotientAddGroup.mk' (totals part).range).comp
        (AddMonoidHom.single (fun _ : K => M) k),
      fun c g => ?_, ?_⟩
    · change ∑ k, QuotientAddGroup.mk' (totals part).range (Pi.single k (part k c g)) = 0
      exact (hsum fun k => part k c g).trans
        ((congrArg (QuotientAddGroup.mk' (totals part).range) (hval c g)).trans
          ((QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨Pi.single c g, rfl⟩)))
    · change ∑ k, QuotientAddGroup.mk' (totals part).range (Pi.single k (target k)) ≠ 0
      exact fun h => hx ((QuotientAddGroup.eq_zero_iff _).mp ((hsum target).symm.trans h))
  · rintro ⟨N, _, χ, ann, sep⟩
    exact noGlobal_of_witness part target χ ann sep

end Groups

section Field

variable {F K C G M : Type*} [Field F] [Fintype K] [Fintype C]
  [AddCommGroup G] [Module F G] [AddCommGroup M] [Module F M]

/-- The totals of a reading at every context, as a linear map. -/
def values (part : K → C → G →ₗ[F] M) : (C → G) →ₗ[F] (K → M) where
  toFun v k := ∑ c, part k c (v c)
  map_add' v w := by
    funext k
    simp [Finset.sum_add_distrib]
  map_smul' r v := by
    funext k
    simp [Finset.smul_sum]

omit [Fintype K] in
theorem values_apply (part : K → C → G →ₗ[F] M) (v : C → G) (k : K) :
    values part v k = ∑ c, part k c (v c) := rfl

/-- **The only obstruction over a field.** No context-free reading lies within every context's
possibilities exactly where linear functionals, one for each context, read every claim's
contributions to totals of nothing at every value while their readings of the required totals do
not total nothing. -/
theorem noGlobal_iff_dual_witness (part : K → C → G →ₗ[F] M) (target : K → M) :
    Becoming.NoGlobal (fun k (v : C → G) => ∑ c, part k c (v c) = target k) ↔
      ∃ χ : K → Dual F M, (∀ c g, ∑ k, χ k (part k c g) = 0) ∧ ∑ k, χ k (target k) ≠ 0 := by
  classical
  constructor
  · intro none
    have hx : target ∉ LinearMap.range (values part) := by
      rintro ⟨v, hv⟩
      exact none ⟨v, fun k => (values_apply part v k).symm.trans (congrFun hv k)⟩
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    have hzero : ∀ x, f (values part x) = 0 := by
      intro x
      have hmem : f (values part x) ∈ (LinearMap.range (values part)).map f :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)
      rw [hmap] at hmem
      exact (Submodule.mem_bot F).mp hmem
    have hsum : ∀ m : K → M, ∑ k, f (Pi.single k (m k)) = f m := by
      intro m
      rw [← map_sum]
      congr 1
      funext i
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single i m
    have hval : ∀ c g, (fun k => part k c g) = values part (Pi.single c g) := by
      intro c g
      funext k
      rw [values_apply, Finset.sum_congr rfl fun c' _ => LinearMap.apply_single (part k) c c' g]
      exact (Fintype.sum_pi_single' c (part k c g)).symm
    refine ⟨fun k => f.comp (LinearMap.single F (fun _ : K => M) k), fun c g => ?_, ?_⟩
    · change ∑ k, f (Pi.single k (part k c g)) = 0
      exact (hsum fun k => part k c g).trans ((congrArg f (hval c g)).trans (hzero _))
    · change ∑ k, f (Pi.single k (target k)) ≠ 0
      exact fun h => hf ((hsum target).symm.trans h)
  · rintro ⟨χ, ann, sep⟩ ⟨v, hv⟩
    apply sep
    calc ∑ k, χ k (target k) = ∑ k, χ k (∑ c, part k c (v c)) :=
          Finset.sum_congr rfl fun k _ => by rw [hv k]
      _ = ∑ k, ∑ c, χ k (part k c (v c)) := Finset.sum_congr rfl fun k _ => map_sum _ _ _
      _ = ∑ c, ∑ k, χ k (part k c (v c)) := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun c _ => ann c (v c)

/-- **The Fredholm alternative over a field.** No context-free reading meets every context of a
system with coefficients `a` and required totals `b` exactly where weights on the contexts
annihilate every claim's coefficients and not the required totals. -/
theorem noGlobal_iff_weights (a : K → C → F) (b : K → F) :
    Becoming.NoGlobal (fun k (v : C → F) => ∑ c, a k c * v c = b k) ↔
      ∃ w : K → F, (∀ c, ∑ k, w k * a k c = 0) ∧ ∑ k, w k * b k ≠ 0 := by
  have h := noGlobal_iff_dual_witness (F := F) (G := F) (M := F)
    (fun k c => LinearMap.mulLeft F (a k c)) b
  simp only [LinearMap.mulLeft_apply] at h
  rw [h]
  constructor
  · rintro ⟨χ, ann, sep⟩
    have hχ : ∀ k y, χ k y = χ k 1 * y := fun k y => by
      have e := map_smul (χ k) y 1
      rw [smul_eq_mul, smul_eq_mul, mul_one] at e
      rw [e, mul_comm]
    refine ⟨fun k => χ k 1, fun c => ?_, ?_⟩
    · have hc := ann c 1
      simp only [mul_one] at hc
      exact (Finset.sum_congr rfl fun k _ => (hχ k (a k c)).symm).trans hc
    · exact fun hz => sep ((Finset.sum_congr rfl fun k _ => hχ k (b k)).trans hz)
  · rintro ⟨w, ann, sep⟩
    refine ⟨fun k => w k • LinearMap.id, fun c g => ?_, ?_⟩
    · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      calc ∑ k, w k * (a k c * g) = (∑ k, w k * a k c) * g := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
        _ = 0 := by rw [ann c, zero_mul]
    · simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] using sep

end Field

section Prime

variable {K C G M : Type*}

/-- **Over groups of prime exponent, readings into `ZMod p` suffice.** For a prime `p` and
modules over `ZMod p`, no context-free reading lies within every context's possibilities exactly
where additive readings of the contexts into `ZMod p` read every claim's contributions to totals
of nothing at every value while their readings of the required totals do not total nothing: the
case `F = ZMod p` of `noGlobal_iff_dual_witness`, every additive map of such groups being
linear. -/
theorem noGlobal_iff_prime_witness (p : ℕ) [Fact p.Prime] [Fintype K] [Fintype C]
    [AddCommGroup G] [Module (ZMod p) G] [AddCommGroup M] [Module (ZMod p) M]
    (part : K → C → G →+ M) (target : K → M) :
    Becoming.NoGlobal (fun k (v : C → G) => ∑ c, part k c (v c) = target k) ↔
      ∃ χ : K → M →+ ZMod p, (∀ c g, ∑ k, χ k (part k c g) = 0) ∧ ∑ k, χ k (target k) ≠ 0 := by
  constructor
  · intro none
    obtain ⟨χ, ann, sep⟩ := (noGlobal_iff_dual_witness (F := ZMod p)
      (fun k c => (part k c).toZModLinearMap p) target).mp none
    exact ⟨fun k => (χ k).toAddMonoidHom, ann, sep⟩
  · rintro ⟨χ, ann, sep⟩
    exact noGlobal_of_witness part target χ ann sep

/-- **Over groups in which everything doubled is nothing, readings into two values suffice**: the
case `p = 2` of `noGlobal_iff_prime_witness`. -/
theorem noGlobal_iff_two_witness [Fintype K] [Fintype C] [AddCommGroup G] [Module (ZMod 2) G]
    [AddCommGroup M] [Module (ZMod 2) M] (part : K → C → G →+ M) (target : K → M) :
    Becoming.NoGlobal (fun k (v : C → G) => ∑ c, part k c (v c) = target k) ↔
      ∃ χ : K → M →+ ZMod 2, (∀ c g, ∑ k, χ k (part k c g) = 0) ∧ ∑ k, χ k (target k) ≠ 0 :=
  noGlobal_iff_prime_witness 2 part target

end Prime

end DualGluing
