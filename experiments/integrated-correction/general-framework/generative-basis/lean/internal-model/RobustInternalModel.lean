import LinearInternalModel
import Becoming.InternalModel
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Internal models forced by variation of the exosystem couplings

For a fixed discrete-time linear loop over a field, suppose every coupling into the error
admits an invariant zero-error course with zero coupling into the plant. If the plant and
exosystem steps are nonresonant, controller annihilators transfer to the exosystem for
nontrivial output. Each eigenvalue of the exosystem step has a controller eigenspace into
which the output space embeds. Independent output directions give independent controller copies of
a cyclic exosystem with an observable scalar readout. Such a readout exists on every
finite-dimensional excited span and extends to the whole exosystem space.

When the closed-loop step is nonresonant with the exosystem, every forcing admits a unique
invariant course. Regulation is then equivalent to annihilation of every run's error by the
loop polynomial in the nonresonance witness. Regulation for every coupling is equivalent to
a condition on the controller alone. A monic exosystem annihilator of positive degree gives a
companion controller satisfying that condition, with one scalar companion per output basis element.
For nontrivial output, carrying the model alone transfers controller annihilators to the exosystem.
For a nontrivial exosystem it makes the error input injective, and if the output is also
nontrivial the controller step cannot be nonresonant with the exosystem.
A scalar integrator over every field meets both nonresonance premises and regulates all couplings.
For finite real coordinate spaces, an open nonempty set of error matrices at fixed plant
coupling suffices for regulation of all error couplings at zero plant coupling.

The results concern discrete time. They establish no connection between the polynomial error
criterion and real stability or error decay. In the necessity theorems only the exosystem
couplings vary and the plant maps are fixed. The one statement over varying plants
(`CarriesInternalModel.regulates_plant`) assumes loop nonresonance for each plant and involves
no neighbourhood. Existence of a controller making an arbitrary given plant's loop nonresonant
is not proved.
-/

namespace Becoming.RobustInternalModel

open Becoming.LinearInternalModel Polynomial
open scoped Polynomial

variable {𝕜 W P U Y V Q : Type*} [Field 𝕜]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup P] [Module 𝕜 P]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup Y] [Module 𝕜 Y]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup Q] [Module 𝕜 Q]

/-- The fixed plant and controller maps, in plant, input, error and controller spaces. -/
structure Loop (𝕜 P U Y V : Type*) [Field 𝕜] [AddCommGroup P] [Module 𝕜 P]
    [AddCommGroup U] [Module 𝕜 U] [AddCommGroup Y] [Module 𝕜 Y]
    [AddCommGroup V] [Module 𝕜 V] where
  A : Module.End 𝕜 P
  B : U →ₗ[𝕜] P
  C : P →ₗ[𝕜] Y
  F : Module.End 𝕜 V
  G : Y →ₗ[𝕜] V
  K : V →ₗ[𝕜] U

variable (L : Loop 𝕜 P U Y V) (S : Module.End 𝕜 W)

/-- Two state maps form a course when both updates hold and the entire error map vanishes. -/
structure RegulatedCourse (E : W →ₗ[𝕜] P) (D : W →ₗ[𝕜] Y)
    (π : W →ₗ[𝕜] P) (σ : W →ₗ[𝕜] V) : Prop where
  plant : π ∘ₗ S = L.A ∘ₗ π + L.B ∘ₗ L.K ∘ₗ σ + E
  controller : σ ∘ₗ S = L.F ∘ₗ σ + L.G ∘ₗ (L.C ∘ₗ π + D)
  error : L.C ∘ₗ π + D = 0

/-- A pair of couplings admits some linear invariant course with zero error. -/
def Regulates (E : W →ₗ[𝕜] P) (D : W →ₗ[𝕜] Y) : Prop :=
  ∃ π σ, RegulatedCourse L S E D π σ

/-- A polynomial kills the first step and has a polynomial inverse at the second step. -/
def Nonresonant (T : Module.End 𝕜 Q) (S : Module.End 𝕜 W) : Prop :=
  ∃ a u : 𝕜[X], aeval T a = 0 ∧ aeval S (u * a) = 1

variable {L S} {T : Module.End 𝕜 Q} {E : W →ₗ[𝕜] P} {D : W →ₗ[𝕜] Y}
  {π : W →ₗ[𝕜] P} {σ : W →ₗ[𝕜] V}

/-- On a regulated course, zero error leaves the controller running by its own step. -/
theorem RegulatedCourse.intertwines (h : RegulatedCourse L S E D π σ) :
    σ ∘ₗ S = L.F ∘ₗ σ := by simpa [h.error] using h.controller

/-- An intertwiner carries every polynomial in the source step to the same polynomial
in the target step, evaluated on the image of the state. -/
theorem intertwines_polynomial {f : W →ₗ[𝕜] Q} (h : f ∘ₗ S = T ∘ₗ f)
    (p : 𝕜[X]) (x : W) : f (aeval S p x) = aeval T p (f x) := by
  have gen : Generates S f x T LinearMap.id (f x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [pow_succ', Module.End.mul_apply, LinearMap.id_apply] using
        (LinearMap.congr_fun h ((S ^ n) x)).trans (congrArg T ih)
  exact gen.polynomial_output p

/-- From each start on a regulated course the controller generates the prescribed input. -/
theorem RegulatedCourse.generates (h : RegulatedCourse L S E D π σ) (w : W) :
    Generates L.F L.K (σ w) S (L.K ∘ₗ σ) w := by
  intro n
  simpa using congrArg L.K (intertwines_polynomial h.intertwines (X ^ n) w).symm

/-- Starting on a regulated course satisfies both closed-loop updates and has zero error
at every natural time. -/
theorem RegulatedCourse.run (h : RegulatedCourse L S E D π σ) (w : W) :
    let v := fun t : ℕ => (S ^ t) w
    let x := fun t => π (v t)
    let c := fun t => σ (v t)
    let e := fun t => L.C (x t) + D (v t)
    ∀ t, v (t + 1) = S (v t) ∧ x (t + 1) = L.A (x t) + L.B (L.K (c t)) + E (v t) ∧
      c (t + 1) = L.F (c t) + L.G (e t) ∧ e t = 0 := by
  dsimp only
  intro t
  rw [pow_succ', Module.End.mul_apply]
  exact ⟨rfl, LinearMap.congr_fun h.plant _, LinearMap.congr_fun h.controller _,
    LinearMap.congr_fun h.error _⟩

/-- The regulable pairs of plant and error couplings form a linear subspace. -/
def regulable (L : Loop 𝕜 P U Y V) (S : Module.End 𝕜 W) :
    Submodule 𝕜 ((W →ₗ[𝕜] P) × (W →ₗ[𝕜] Y)) where
  carrier := {z | Regulates L S z.1 z.2}
  zero_mem' := ⟨0, 0, by constructor <;> simp⟩
  add_mem' := by
    rintro ⟨E, D⟩ ⟨E', D'⟩ ⟨π, σ, h⟩ ⟨π', σ', h'⟩
    refine ⟨π + π', σ + σ', ?_⟩
    constructor
    · simp only [LinearMap.add_comp, LinearMap.comp_add, h.plant, h'.plant, Prod.fst_add]
      abel
    · simp [LinearMap.add_comp, LinearMap.comp_add, h.intertwines, h'.intertwines,
        add_add_add_comm, h.error, h'.error]
    · simpa only [Prod.snd_add, LinearMap.comp_add, add_add_add_comm] using
        (show (L.C ∘ₗ π + D) + (L.C ∘ₗ π' + D') = 0 by rw [h.error, h'.error, add_zero])
  smul_mem' := by
    rintro a ⟨E, D⟩ ⟨π, σ, h⟩
    refine ⟨a • π, a • σ, ?_⟩
    constructor <;> simp [LinearMap.smul_comp, LinearMap.comp_smul, h.plant, h.intertwines,
      ← smul_add, h.error]

/-- Regulation on a spanning set of coupling pairs gives regulation for every pair. -/
theorem regulates_of_span_eq_top {s : Set ((W →ₗ[𝕜] P) × (W →ₗ[𝕜] Y))}
    (h : ∀ z ∈ s, Regulates L S z.1 z.2) (hs : Submodule.span 𝕜 s = ⊤)
    (E : W →ₗ[𝕜] P) (D : W →ₗ[𝕜] Y) : Regulates L S E D := by
  have inc : Submodule.span 𝕜 s ≤ regulable L S := Submodule.span_le.mpr (fun z hz => h z hz)
  exact inc (hs ▸ Submodule.mem_top : (E, D) ∈ Submodule.span 𝕜 s)

/-- Coprime annihilators of the two steps give a polynomial inverse at the exosystem. -/
theorem nonresonant_of_coprime {a b : 𝕜[X]} (ha : aeval T a = 0) (hb : aeval S b = 0)
    (hc : IsCoprime a b) : Nonresonant T S := by
  obtain ⟨u, v, huv⟩ := hc
  exact ⟨a, u, ha, by simpa [hb] using congrArg (aeval S) huv⟩

/-- In finite dimension, coprime minimal polynomials suffice for nonresonance. -/
theorem nonresonant_of_coprime_minpoly [FiniteDimensional 𝕜 Q] [FiniteDimensional 𝕜 W]
    (hc : IsCoprime (minpoly 𝕜 T) (minpoly 𝕜 S)) : Nonresonant T S :=
  nonresonant_of_coprime (minpoly.aeval 𝕜 T) (minpoly.aeval 𝕜 S) hc

/-- Nonresonance forces a map intertwining the steps on an invariant subspace to vanish there. -/
theorem Nonresonant.vanishes (hn : Nonresonant T S) {M : Submodule 𝕜 W}
    (hm : ∀ x ∈ M, S x ∈ M) {f : W →ₗ[𝕜] Q} (hf : ∀ x ∈ M, f (S x) = T (f x))
    (x : W) (hx : x ∈ M) : f x = 0 := by
  obtain ⟨a, u, ha, hu⟩ := hn
  have eq : (f ∘ₗ M.subtype) ∘ₗ S.restrict hm = T ∘ₗ (f ∘ₗ M.subtype) :=
    LinearMap.ext fun z => hf z z.property
  have hp := intertwines_polynomial eq (u * a) ⟨x, hx⟩
  change f (aeval (S.restrict hm) (u * a) ⟨x, hx⟩ : M) = aeval T (u * a) (f x) at hp
  rw [coe_aeval_restrict_apply, hu] at hp
  simpa [ha] using hp

/-- With no plant coupling and nonresonant plant step, both plant state and direct error
vanish on any invariant subspace killed by the controller course. -/
theorem RegulatedCourse.vanishes_on (h : RegulatedCourse L S 0 D π σ)
    (hn : Nonresonant L.A S) {M : Submodule 𝕜 W} (hm : ∀ x ∈ M, S x ∈ M)
    (hk : M ≤ LinearMap.ker σ) (x : W) (hx : x ∈ M) : π x = 0 ∧ D x = 0 := by
  have hp := hn.vanishes hm (f := π) (fun z hz => by
    have hz' : σ z = 0 := hk hz
    simpa [hz'] using LinearMap.congr_fun h.plant z) x hx
  exact ⟨hp, by simpa [hp] using LinearMap.congr_fun h.error x⟩

/-- If every direct error coupling is regulated with zero plant coupling and the plant
is nonresonant, each coupling vanishes on the kernel of an intertwining controller course. -/
theorem exists_intertwiner_ker_le (hr : ∀ D, Regulates L S 0 D) (hn : Nonresonant L.A S)
    (D : W →ₗ[𝕜] Y) : ∃ σ : W →ₗ[𝕜] V, σ ∘ₗ S = L.F ∘ₗ σ ∧ LinearMap.ker σ ≤ LinearMap.ker D := by
  obtain ⟨π, σ, h⟩ := hr D
  refine ⟨σ, h.intertwines, fun x hx => (h.vanishes_on hn ?_ le_rfl x hx).2⟩
  intro z hz
  change σ z = 0 at hz
  exact (LinearMap.congr_fun h.intertwines z).trans (by simp [hz])

/-- With nontrivial error space, regulation for all error couplings at zero plant coupling
and plant nonresonance transfer every controller annihilator to the exosystem. -/
theorem annihilator_transfer [Nontrivial Y] (hr : ∀ D, Regulates L S 0 D)
    (hn : Nonresonant L.A S) (p : 𝕜[X]) (hp : aeval L.F p = 0) : aeval S p = 0 := by
  ext x
  change aeval S p x = 0
  by_contra hx
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one 𝕜 hx
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨σ, hs, hk⟩ := exists_intertwiner_ker_le hr hn (φ.smulRight y)
  have hz : σ (aeval S p x) = 0 := by rw [intertwines_polynomial hs, hp, LinearMap.zero_apply]
  exact hy (by simpa [hφ] using (hk hz : φ.smulRight y (aeval S p x) = 0))

/-- For nontrivial output and a finite-dimensional controller, regulation of every direct
error coupling with zero plant coupling and plant nonresonance imply minpoly divisibility. -/
theorem minpoly_dvd [Nontrivial Y] [FiniteDimensional 𝕜 V] (hr : ∀ D, Regulates L S 0 D)
    (hn : Nonresonant L.A S) : minpoly 𝕜 S ∣ minpoly 𝕜 L.F :=
  minpoly.dvd _ _ (annihilator_transfer hr hn _ (minpoly.aeval 𝕜 L.F))

/-- For a nonresonant plant, a single linear map recovers the direct error coupling from
the controller state on every regulated course with zero plant coupling. -/
theorem exists_common_readout (hn : Nonresonant L.A S) :
    ∃ H : V →ₗ[𝕜] Y, ∀ {D π σ}, RegulatedCourse L S 0 D π σ → H ∘ₗ σ = D := by
  obtain ⟨a, u, ha, hu⟩ := hn
  let q := u * a
  let fst := LinearMap.fst 𝕜 P V
  let snd := LinearMap.snd 𝕜 P V
  -- On a zero-error course this triangular step advances the plant and controller together.
  let T := (L.A ∘ₗ fst + L.B ∘ₗ L.K ∘ₗ snd).prod (L.F ∘ₗ snd)
  let i := LinearMap.inl 𝕜 P V
  let j := LinearMap.inr 𝕜 P V
  have hi : i ∘ₗ L.A = T ∘ₗ i := by ext x <;> simp [i, T, fst, snd]
  have kills (x : P) : aeval T q (i x) = 0 := by
    rw [← intertwines_polynomial hi]
    simp [q, ha]
  refine ⟨-(L.C ∘ₗ fst ∘ₗ aeval T q ∘ₗ j), ?_⟩
  intro D π σ h
  have hs : (π.prod σ) ∘ₗ S = T ∘ₗ (π.prod σ) := by
    apply LinearMap.ext
    intro w
    exact Prod.ext (by simpa [T, fst, snd] using LinearMap.congr_fun h.plant w)
      (LinearMap.congr_fun h.intertwines w)
  ext w
  have eq := intertwines_polynomial hs q w
  -- The polynomial fixes the course and kills its pure plant component.
  have split : π.prod σ w = i (π w) + j (σ w) := by simp [i, j]
  rw [show aeval S q = 1 from hu, Module.End.one_apply, split, map_add, kills, zero_add] at eq
  have plant : π w = (aeval T q (j (σ w))).1 := by
    simpa [i, j] using congrArg Prod.fst eq
  change -(L.C ((aeval T q (j (σ w))).1)) = D w
  rw [← plant]
  exact neg_eq_of_add_eq_zero_right (LinearMap.congr_fun h.error w)

/-- For a nonzero eigenvector of the exosystem, regulation for every error coupling at
zero plant coupling and plant nonresonance embed the output in the controller eigenspace. -/
theorem eigenspace_embedding (hr : ∀ D, Regulates L S 0 D) (hn : Nonresonant L.A S)
    {w : W} {μ : 𝕜} (hw : w ≠ 0) (hm : S w = μ • w) :
    ∃ J : Y →ₗ[𝕜] L.F.eigenspace μ, Function.Injective J := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one 𝕜 hw
  obtain ⟨H, hH⟩ := exists_common_readout hn
  let f := H ∘ₗ (L.F.eigenspace μ).subtype
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨π, σ, h⟩ := hr (φ.smulRight y)
    have he : σ w ∈ L.F.eigenspace μ := Module.End.mem_eigenspace_iff.mpr (by
      simpa [hm] using (LinearMap.congr_fun h.intertwines w).symm)
    exact ⟨⟨σ w, he⟩, by simpa [f, hφ] using LinearMap.congr_fun (hH h) w⟩
  obtain ⟨J, hJ⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  exact ⟨J, LinearMap.injective_of_comp_eq_id J f hJ⟩

/-- With nontrivial output, regulation for all direct error couplings at zero plant coupling
and plant nonresonance make each exosystem eigenvalue a controller eigenvalue. -/
theorem hasEigenvalue_of_regulates [Nontrivial Y] (hr : ∀ D, Regulates L S 0 D)
    (hn : Nonresonant L.A S) {w : W} {μ : 𝕜} (hw : w ≠ 0) (hm : S w = μ • w) :
    L.F.HasEigenvalue μ := by
  obtain ⟨J, inj⟩ := eigenspace_embedding hr hn hw hm
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (J y : V))
  refine ⟨(J y).property, fun hz => hy (inj ?_)⟩
  exact Subtype.ext (by simpa using hz)

/-- With a finite-dimensional controller, regulation of all direct error couplings at zero plant
coupling and plant nonresonance bound the output dimension by the dimension of the controller
eigenspace at any exosystem eigenvalue. -/
theorem finrank_le_eigenspace [FiniteDimensional 𝕜 V] (hr : ∀ D, Regulates L S 0 D)
    (hn : Nonresonant L.A S) {w : W} {μ : 𝕜} (hw : w ≠ 0) (hm : S w = μ • w) :
    Module.finrank 𝕜 Y ≤ Module.finrank 𝕜 (L.F.eigenspace μ) := by
  obtain ⟨J, hJ⟩ := eigenspace_embedding hr hn hw hm
  exact LinearMap.finrank_le_finrank_of_injective hJ

/-- With regulation of every error coupling at zero plant coupling and plant nonresonance,
independent output directions embed that many copies of an observable cyclic exosystem
in the controller, with the restricted exosystem step acting in every coordinate. -/
theorem cyclic_copies (hr : ∀ D, Regulates L S 0 D) (hn : Nonresonant L.A S)
    {γ : W →ₗ[𝕜] 𝕜} {w : W} (obs : ObservableOnOrbit S γ w)
    {r : ℕ} {y : Fin r → Y} (hy : LinearIndependent 𝕜 y) :
    ∃ J : (Fin r → cyclicSpan S w) →ₗ[𝕜] V, Function.Injective J ∧
      ∀ x, J (fun i => S.restrict (cyclicSpan_invariant S w) (x i)) = L.F (J x) := by
  classical
  choose π σ h using fun i => hr (γ.smulRight (y i))
  let M := cyclicSpan S w
  let J : (Fin r → M) →ₗ[𝕜] V := ∑ i, σ i ∘ₗ M.subtype ∘ₗ LinearMap.proj i
  have evalJ (x : Fin r → M) : J x = ∑ i, σ i (x i) := by simp [J]
  let R := S.restrict (cyclicSpan_invariant S w)
  have step (x : Fin r → M) : J (fun i => R (x i)) = L.F (J x) := by
    rw [evalJ, evalJ, map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (h i).intertwines (x i)
  refine ⟨J, ?_, step⟩
  obtain ⟨H, hH⟩ := exists_common_readout hn
  have silent (x : Fin r → M) (hx : J x = 0) (i : Fin r) : γ (x i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hy (fun j => γ (x j)) _ i
    calc
      ∑ j, γ (x j) • y j = ∑ j, H (σ j (x j)) :=
        Finset.sum_congr rfl fun j _ => (LinearMap.congr_fun (hH (h j)) (x j)).symm
      _ = H (J x) := by rw [evalJ, map_sum]
      _ = 0 := by rw [hx, map_zero]
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  have shifts (n : ℕ) : J (fun i => (R ^ n) (x i)) = 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, step, ih, map_zero]
  funext i
  apply Subtype.ext
  apply obs _ (x i).property
  intro n
  have lift : ((R ^ n) (x i) : W) = (S ^ n) (x i) := by
    simpa [R] using coe_aeval_restrict_apply (cyclicSpan_invariant S w) (X ^ n) (x i)
  rw [← lift]
  exact silent _ (shifts n) i

/-- Every finite-dimensional excited span admits a scalar readout, defined on the entire
ambient space, that detects each nonzero state of the span at some natural time. -/
theorem exists_observable_readout (S : Module.End 𝕜 W) (w : W)
    [FiniteDimensional 𝕜 (cyclicSpan S w)] : ∃ γ : W →ₗ[𝕜] 𝕜, ObservableOnOrbit S γ w := by
  classical
  let R := S.restrict (cyclicSpan_invariant S w)
  let m := minpoly 𝕜 R
  let d := m.natDegree
  have hm : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral R)
  have kills : aeval S m w = 0 := aeval_cyclic_restrict_eq_zero_iff.mp (minpoly.aeval 𝕜 R)
  let evalAt : 𝕜[X] →ₗ[𝕜] W := (LinearMap.applyₗ w).comp (aeval S).toLinearMap
  let f := evalAt ∘ₗ (degreeLT 𝕜 d).subtype
  have ker : LinearMap.ker f = ⊥ := by
    apply le_antisymm _ bot_le
    intro q hq
    change aeval S (q : 𝕜[X]) w = 0 at hq
    change q = 0
    apply Subtype.ext
    change (q : 𝕜[X]) = 0
    by_contra nz
    have dvd : m ∣ (q : 𝕜[X]) := minpoly.dvd _ _ (aeval_cyclic_restrict_eq_zero_iff.mpr hq)
    exact (not_le_of_gt ((natDegree_lt_iff_degree_lt nz).mpr (mem_degreeLT.mp q.property)))
      (natDegree_le_of_dvd dvd nz)
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective ker
  let γ := lcoeff 𝕜 (d - 1) ∘ₗ (degreeLT 𝕜 d).subtype ∘ₗ g
  have read (q : 𝕜[X]) (hq : q ∈ degreeLT 𝕜 d) :
      γ (aeval S q w) = q.coeff (d - 1) :=
    congrArg (fun z : degreeLT 𝕜 d => (z : 𝕜[X]).coeff (d - 1)) (LinearMap.congr_fun hg ⟨q, hq⟩)
  refine ⟨γ, ?_⟩
  intro x hx silent
  obtain ⟨p, rfl⟩ := mem_cyclicSpan_iff.mp hx
  let q := p % m
  have repr : aeval S q w = aeval S p w := by
    simpa [q, Module.End.mul_apply, kills] using
      congrArg (fun b : 𝕜[X] => aeval S b w) (EuclideanDomain.mod_add_div' p m)
  by_cases hq : q = 0
  · rw [← repr, hq, map_zero, LinearMap.zero_apply]
  have small : q.natDegree < d := (natDegree_lt_iff_degree_lt hq).mpr
    ((degree_mod_lt p hm).trans_eq (degree_eq_natDegree hm))
  let n := d - 1 - q.natDegree
  have topDegree : q.natDegree + n = d - 1 := by dsimp [n]; omega
  have fits : X ^ n * q ∈ degreeLT 𝕜 d := by
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq)).mp
    rw [natDegree_X_pow_mul _ hq, topDegree]
    omega
  have shifted := read (X ^ n * q) fits
  rw [map_mul, map_pow, aeval_X, Module.End.mul_apply, repr, silent, ← topDegree,
    coeff_X_pow_mul, coeff_natDegree] at shifted
  exact (leadingCoeff_ne_zero.mpr hq shifted.symm).elim

/-- Regulation of every direct error coupling at zero plant coupling and plant nonresonance
give one controller copy of a finite-dimensional excited span per independent output direction. -/
theorem finite_cyclic_copies (hr : ∀ D, Regulates L S 0 D) (hn : Nonresonant L.A S)
    (w : W) [FiniteDimensional 𝕜 (cyclicSpan S w)]
    {r : ℕ} {y : Fin r → Y} (hy : LinearIndependent 𝕜 y) :
    ∃ J : (Fin r → cyclicSpan S w) →ₗ[𝕜] V, Function.Injective J ∧
      ∀ x, J (fun i => S.restrict (cyclicSpan_invariant S w) (x i)) = L.F (J x) := by
  obtain ⟨γ, obs⟩ := exists_observable_readout S w
  exact cyclic_copies hr hn obs hy

/-- If the plant readout is onto and every plant coupling is regulated for one fixed
error coupling, every pair of plant and error couplings admits a regulated course. -/
theorem regulates_all_of_plant (hC : Function.Surjective L.C) {D₀ : W →ₗ[𝕜] Y}
    (hr : ∀ E, Regulates L S E D₀) (E : W →ₗ[𝕜] P) (D : W →ₗ[𝕜] Y) :
    Regulates L S E D := by
  let R := regulable L S
  have plantOnly (e : W →ₗ[𝕜] P) : (e, (0 : W →ₗ[𝕜] Y)) ∈ R := by
    have h₁ : (e, D₀) ∈ R := hr e
    have h₀ : ((0 : W →ₗ[𝕜] P), D₀) ∈ R := hr 0
    simpa using R.sub_mem h₁ h₀
  obtain ⟨s, hs⟩ := L.C.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hC)
  let π := -(s ∘ₗ D)
  let e := π ∘ₗ S - L.A ∘ₗ π
  have zeroError : L.C ∘ₗ π + D = 0 := by
    simp [π, ← LinearMap.comp_assoc, hs]
  have lift : (e, D) ∈ R := by
    refine ⟨π, 0, ?_⟩
    constructor <;> simp [e, zeroError]
  simpa using R.add_mem (plantOnly (E - e)) lift

/-- With scalar identity plant and exosystem steps, the plant alone regulates every
direct error coupling. Nonresonance, annihilator transfer and the controller mode fail. -/
theorem resonant_plant_wall :
    let I : Module.End 𝕜 𝕜 := 1
    let L : Loop 𝕜 𝕜 𝕜 𝕜 𝕜 := ⟨I, 0, I, 0, 0, 0⟩
    (∀ D, Regulates L I 0 D) ∧ ¬ Nonresonant L.A I ∧
      aeval L.F (X : 𝕜[X]) = 0 ∧ aeval I (X : 𝕜[X]) ≠ 0 ∧
      I 1 = (1 : 𝕜) • (1 : 𝕜) ∧ ¬ L.F.HasEigenvalue 1 := by
  intro I L
  refine ⟨fun D => ⟨-D, 0, ?_⟩, ?_, by simp [L], by simp [I], by simp [I], ?_⟩
  · constructor <;> apply LinearMap.ext <;> intro x <;> simp [I, L]
  · rintro ⟨a, u, ha, hu⟩
    change aeval I a = 0 at ha
    simp [ha] at hu
  · exact (unobserved_mode_wall (𝕜 := 𝕜)).2.2.2.2.2

/-- With all scalar plant and controller maps zero, all plant couplings are regulated
at zero direct error coupling. The plant readout misses one, the identity error coupling
cannot be regulated, and the nonresonant plant gives no controller mode at one. -/
theorem unreachable_output_wall :
    let I : Module.End 𝕜 𝕜 := 1
    let L : Loop 𝕜 𝕜 𝕜 𝕜 𝕜 := ⟨0, 0, 0, 0, 0, 0⟩
    (∀ E, Regulates L I E 0) ∧ Nonresonant L.A I ∧ ¬ Function.Surjective L.C ∧
      ¬ Regulates L I 0 I ∧ ¬ L.F.HasEigenvalue 1 := by
  intro I L
  refine ⟨fun E => ⟨E, 0, ?_⟩, ⟨X, 1, by simp [L], by simp [I]⟩, ?_, ?_, ?_⟩
  · constructor <;> apply LinearMap.ext <;> intro x <;> simp [I, L]
  · intro h
    obtain ⟨x, hx⟩ := h 1
    exact zero_ne_one hx
  · rintro ⟨π, σ, h⟩
    simpa [I, L] using LinearMap.congr_fun h.error 1
  · exact (unobserved_mode_wall (𝕜 := 𝕜)).2.2.2.2.2

/-- The unforced closed-loop step updates both plant and controller, including error feedback. -/
def loopStep (L : Loop 𝕜 P U Y V) : Module.End 𝕜 (P × V) :=
  let x := LinearMap.fst 𝕜 P V
  let c := LinearMap.snd 𝕜 P V
  (L.A ∘ₗ x + L.B ∘ₗ L.K ∘ₗ c).prod (L.F ∘ₗ c + L.G ∘ₗ L.C ∘ₗ x)

/-- The exosystem forces the plant through E and the controller through the error input. -/
def loopInput (L : Loop 𝕜 P U Y V) (E : W →ₗ[𝕜] P) (D : W →ₗ[𝕜] Y) :
    W →ₗ[𝕜] P × V := E.prod (L.G ∘ₗ D)

/-- A linear course follows the forced loop update for every exosystem state. -/
def InvariantCourse (L : Loop 𝕜 P U Y V) (S : Module.End 𝕜 W)
    (E : W →ₗ[𝕜] P) (D : W →ₗ[𝕜] Y) (X : W →ₗ[𝕜] P × V) : Prop :=
  X ∘ₗ S = loopStep L ∘ₗ X + loopInput L E D

/-- The product course is invariant exactly when its components satisfy both update equations. -/
theorem invariantCourse_iff {X : W →ₗ[𝕜] P × V} :
    let π := LinearMap.fst 𝕜 P V ∘ₗ X
    let σ := LinearMap.snd 𝕜 P V ∘ₗ X
    InvariantCourse L S E D X ↔
      π ∘ₗ S = L.A ∘ₗ π + L.B ∘ₗ L.K ∘ₗ σ + E ∧
      σ ∘ₗ S = L.F ∘ₗ σ + L.G ∘ₗ (L.C ∘ₗ π + D) := by
  dsimp only
  constructor
  · intro h
    exact ⟨LinearMap.ext fun w => congrArg Prod.fst (LinearMap.congr_fun h w),
      LinearMap.ext fun w => by
        simpa [loopStep, loopInput, add_assoc] using congrArg Prod.snd (LinearMap.congr_fun h w)⟩
  · rintro ⟨hp, hc⟩
    apply LinearMap.ext
    intro w
    exact Prod.ext (LinearMap.congr_fun hp w) (by
      simpa [loopStep, loopInput, add_assoc] using LinearMap.congr_fun hc w)

/-- For any forcing map and polynomial, the difference of its right and left polynomial
actions is a Sylvester difference, without a nonresonance premise. -/
theorem sylvester_telescopes (T : Module.End 𝕜 Q) (S : Module.End 𝕜 W)
    (q : 𝕜[X]) (Z : W →ₗ[𝕜] Q) : ∃ X : W →ₗ[𝕜] Q,
      X ∘ₗ S - T ∘ₗ X = Z ∘ₗ aeval S q - aeval T q ∘ₗ Z := by
  let fst := LinearMap.fst 𝕜 Q W
  let snd := LinearMap.snd 𝕜 Q W
  let i := LinearMap.inl 𝕜 Q W
  let j := LinearMap.inr 𝕜 Q W
  -- The upper-right block of q(B) solves the identity because q(B) commutes with B.
  let B := (T ∘ₗ fst + Z ∘ₗ snd).prod (S ∘ₗ snd)
  have hi : i ∘ₗ T = B ∘ₗ i := by ext x <;> simp [B, fst, snd, i]
  have hs : snd ∘ₗ B = S ∘ₗ snd := rfl
  refine ⟨fst ∘ₗ aeval B q ∘ₗ j, LinearMap.ext fun w => ?_⟩
  have split : B (j w) = i (Z w) + j (S w) := by simp [B, i, j, fst, snd]
  have comm : aeval B q (B (j w)) = B (aeval B q (j w)) := by
    simpa using aeval_apply_pow B q 1 (j w)
  rw [split, map_add, ← intertwines_polynomial hi] at comm
  have right := intertwines_polynomial hs q (j w)
  have eq := congrArg fst comm
  change aeval T q (Z w) + fst (aeval B q (j (S w))) =
    T (fst (aeval B q (j w))) + Z (snd (aeval B q (j w))) at eq
  rw [right] at eq
  change fst (aeval B q (j (S w))) - T (fst (aeval B q (j w))) =
    Z (aeval S q w) - aeval T q (Z w)
  change aeval T q (Z w) + _ = _ + Z (aeval S q w) at eq
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using eq)

/-- Nonresonance gives a unique solution of the forced Sylvester equation for every input map. -/
theorem Nonresonant.existsUnique_sylvester (hn : Nonresonant T S) (N : W →ₗ[𝕜] Q) :
    ∃! X : W →ₗ[𝕜] Q, X ∘ₗ S = T ∘ₗ X + N := by
  obtain ⟨a, u, ha, hu⟩ := hn
  obtain ⟨X, hX⟩ := sylvester_telescopes T S a (N ∘ₗ aeval S u)
  have unit : aeval S u ∘ₗ aeval S a = 1 := by simpa [map_mul] using hu
  rw [LinearMap.comp_assoc, unit, ha] at hX
  have sol : X ∘ₗ S = T ∘ₗ X + N := by
    have h : X ∘ₗ S - T ∘ₗ X = N := by simpa [Module.End.one_eq_id] using hX
    rw [sub_eq_iff_eq_add] at h
    simpa only [add_comm N] using h
  refine ⟨X, sol, fun X' sol' => ?_⟩
  have diff : (X' - X) ∘ₗ S = T ∘ₗ (X' - X) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, sol', sol]
    abel
  have hnr : Nonresonant T S := ⟨a, u, ha, hu⟩
  apply sub_eq_zero.mp
  exact LinearMap.ext fun x => hnr.vanishes (M := ⊤) (fun _ _ => trivial)
    (fun w _ => LinearMap.congr_fun diff w) x trivial

/-- A run follows the forced closed-loop update at every natural time. -/
def IsRun (L : Loop 𝕜 P U Y V) (S : Module.End 𝕜 W) (E : W →ₗ[𝕜] P)
    (D : W →ₗ[𝕜] Y) (w : W) (ξ : ℕ → P × V) : Prop :=
  ∀ t, ξ (t + 1) = loopStep L (ξ t) + loopInput L E D ((S ^ t) w)

/-- The observed error along a trajectory with the given exosystem start. -/
def runError (L : Loop 𝕜 P U Y V) (S : Module.End 𝕜 W) (D : W →ₗ[𝕜] Y)
    (w : W) (ξ : ℕ → P × V) (t : ℕ) : Y := L.C (ξ t).1 + D ((S ^ t) w)

/-- From every exosystem start, the trajectory of a regulated course is a run with zero
error at every natural time. -/
theorem RegulatedCourse.isRun (h : RegulatedCourse L S E D π σ) (w : W) :
    let ξ := fun t : ℕ => (π ((S ^ t) w), σ ((S ^ t) w))
    IsRun L S E D w ξ ∧ ∀ t, runError L S D w ξ t = 0 := by
  dsimp only
  refine ⟨fun t => ?_, fun t => (h.run w t).2.2.2⟩
  obtain ⟨_, plant, controller, _⟩ := h.run w t
  exact Prod.ext plant (by simpa [loopStep, loopInput, add_assoc] using controller)

/-- Every pair of exosystem and closed-loop initial states admits a run for every coupling. -/
theorem exists_run (L : Loop 𝕜 P U Y V) (S : Module.End 𝕜 W)
    (E : W →ₗ[𝕜] P) (D : W →ₗ[𝕜] Y) (w : W) (z : P × V) :
    ∃ ξ, ξ 0 = z ∧ IsRun L S E D w ξ :=
  ⟨Nat.rec z (fun t prev => loopStep L prev + loopInput L E D ((S ^ t) w)), rfl, fun _ => rfl⟩

/-- The difference of a run and an invariant course evolves by the unforced loop step. -/
theorem IsRun.sub_course {w : W} {ξ : ℕ → P × V} (hr : IsRun L S E D w ξ)
    {X : W →ₗ[𝕜] P × V} (hx : InvariantCourse L S E D X) (t : ℕ) :
    ξ t - X ((S ^ t) w) = (loopStep L ^ t) (ξ 0 - X w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hr, pow_succ' S, Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih, map_sub]
    have eq := LinearMap.congr_fun hx ((S ^ t) w)
    change X (S _) = loopStep L (X _) + loopInput L E D _ at eq
    rw [eq]
    abel

/-- Given the two loop nonresonance witnesses, a regulated course exists exactly when the
loop annihilator applied to the shift kills every run's error for every exosystem start. -/
theorem regulates_iff_run_errors {a u : 𝕜[X]} (ha : aeval (loopStep L) a = 0)
    (hu : aeval S (u * a) = 1) :
    Regulates L S E D ↔ ∀ w ξ, IsRun L S E D w ξ →
      aeval (signalShift 𝕜 Y) a (runError L S D w ξ) = 0 := by
  let H := L.C ∘ₗ LinearMap.fst 𝕜 P V
  constructor
  · rintro ⟨π, σ, h⟩ w ξ hr
    let X := π.prod σ
    have hx : InvariantCourse L S E D X := invariantCourse_iff.mpr ⟨h.plant, h.controller⟩
    let z := ξ 0 - X w
    have err : runError L S D w ξ = fun t => H ((loopStep L ^ t) z) := by
      funext t
      rw [← hr.sub_course hx]
      have zero := LinearMap.congr_fun h.error ((S ^ t) w)
      change L.C (π _) + D _ = 0 at zero
      simp [runError, H, X, eq_neg_of_add_eq_zero_left zero]
    rw [err]
    funext t
    simpa [ha] using ((signalShift_generates_at (loopStep L) H z t).polynomial_output a)
  · intro hall
    have hn : Nonresonant (loopStep L) S := ⟨a, u, ha, hu⟩
    obtain ⟨X, hx, _⟩ := hn.existsUnique_sylvester (loopInput L E D)
    have inv : InvariantCourse L S E D X := hx
    obtain ⟨hp, hc⟩ := invariantCourse_iff.mp inv
    let Q := H ∘ₗ X + D
    refine ⟨_, _, hp, hc, LinearMap.ext fun w => ?_⟩
    have kills (v : W) : Q (aeval S a v) = 0 := by
      let ξ := fun t : ℕ => X ((S ^ t) v)
      have run : IsRun L S E D v ξ := fun t => by
        simpa [ξ, pow_succ', Module.End.mul_apply] using LinearMap.congr_fun hx ((S ^ t) v)
      have zero := congrFun (hall v ξ run) 0
      have eq := (signalShift_generates_at S Q v 0).polynomial_output a
      exact (show Q (aeval S a v) = _ by simpa using eq.symm).trans zero
    have unit : aeval S a (aeval S u w) = w := by
      simpa [mul_comm u a, Module.End.mul_apply] using LinearMap.congr_fun hu w
    exact unit ▸ kills (aeval S u w)

/-- The controller carries the internal model if every error forcing compatible with an
exosystem-indexed controller course vanishes. -/
def CarriesInternalModel (F : Module.End 𝕜 V) (G : Y →ₗ[𝕜] V) (S : Module.End 𝕜 W) : Prop :=
  ∀ (σ : W →ₗ[𝕜] V) (N : W →ₗ[𝕜] Y), σ ∘ₗ S = F ∘ₗ σ + G ∘ₗ N → N = 0

/-- For a loop nonresonant with the exosystem, regulation for every coupling pair is
equivalent to the controller carrying the internal model. -/
theorem regulates_all_iff_carries (hn : Nonresonant (loopStep L) S) :
    (∀ E D, Regulates L S E D) ↔ CarriesInternalModel L.F L.G S := by
  constructor
  · intro all σ N hσ
    let E := -(L.B ∘ₗ L.K ∘ₗ σ)
    let X := (0 : W →ₗ[𝕜] P).prod σ
    have hx : InvariantCourse L S E N X := by
      apply invariantCourse_iff.mpr
      constructor
      · change 0 ∘ₗ S = L.A ∘ₗ 0 + L.B ∘ₗ L.K ∘ₗ σ + E
        simp [E]
      · change σ ∘ₗ S = L.F ∘ₗ σ + L.G ∘ₗ (L.C ∘ₗ 0 + N)
        simpa using hσ
    obtain ⟨π', σ', h⟩ := all E N
    have hx' : InvariantCourse L S E N (π'.prod σ') := invariantCourse_iff.mpr
      ⟨h.plant, h.controller⟩
    have eq := (hn.existsUnique_sylvester (loopInput L E N)).unique hx' hx
    ext w
    have hz : π' w = 0 := congrArg Prod.fst (LinearMap.congr_fun eq w)
    simpa [hz] using LinearMap.congr_fun h.error w
  · intro model E D
    obtain ⟨X, hx, _⟩ := hn.existsUnique_sylvester (loopInput L E D)
    obtain ⟨hp, hc⟩ := invariantCourse_iff.mp (show InvariantCourse L S E D X from hx)
    exact ⟨_, _, hp, hc, model _ _ hc⟩

/-- A controller carrying the internal model regulates every coupling for any plant maps
`A, B, C` and controller output map `K` whose closed-loop step is nonresonant with the exosystem. -/
theorem CarriesInternalModel.regulates_plant {F : Module.End 𝕜 V} {G : Y →ₗ[𝕜] V}
    (h : CarriesInternalModel F G S) (A : Module.End 𝕜 P) (B : U →ₗ[𝕜] P)
    (C : P →ₗ[𝕜] Y) (K : V →ₗ[𝕜] U) (hn : Nonresonant (loopStep ⟨A, B, C, F, G, K⟩) S)
    (E : W →ₗ[𝕜] P) (D : W →ₗ[𝕜] Y) : Regulates ⟨A, B, C, F, G, K⟩ S E D :=
  (regulates_all_iff_carries hn).mpr h E D

/-- With nontrivial output and nonresonance of both plant and loop, annihilation of every
run's error for every direct error coupling at zero plant coupling transfers annihilators. -/
theorem annihilator_of_run_errors [Nontrivial Y] {a u : 𝕜[X]}
    (ha : aeval (loopStep L) a = 0) (hu : aeval S (u * a) = 1) (hn : Nonresonant L.A S)
    (h : ∀ D w ξ, IsRun L S 0 D w ξ → aeval (signalShift 𝕜 Y) a (runError L S D w ξ) = 0)
    (p : 𝕜[X]) (hp : aeval L.F p = 0) : aeval S p = 0 :=
  annihilator_transfer (fun D => (regulates_iff_run_errors ha hu).mpr (h D)) hn p hp

variable {F : Module.End 𝕜 V} {G : Y →ₗ[𝕜] V} {N : W →ₗ[𝕜] Y}

/-- With nontrivial output, carrying the internal model transfers every polynomial
annihilator of the controller step to the exosystem. -/
theorem CarriesInternalModel.annihilator_transfer [Nontrivial Y] (h : CarriesInternalModel F G S)
    (p : 𝕜[X]) (hp : aeval F p = 0) : aeval S p = 0 := by
  have silent (ν : W →ₗ[𝕜] Y) : ν ∘ₗ aeval S p = 0 := by
    obtain ⟨X, eq⟩ := sylvester_telescopes F S p (G ∘ₗ ν)
    apply h X
    rw [hp, LinearMap.zero_comp, sub_zero, LinearMap.comp_assoc, sub_eq_iff_eq_add] at eq
    exact eq.trans (add_comm _ _)
  ext w
  change aeval S p w = 0
  by_contra hw
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one 𝕜 hw
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  exact hy (by simpa [hφ] using LinearMap.congr_fun (silent (φ.smulRight y)) w)

/-- With nontrivial output, a finite-dimensional controller carrying the model has minimal
polynomial divisible by the minimal polynomial of the exosystem. -/
theorem CarriesInternalModel.minpoly_dvd [Nontrivial Y] [FiniteDimensional 𝕜 V]
    (h : CarriesInternalModel F G S) : minpoly 𝕜 S ∣ minpoly 𝕜 F :=
  minpoly.dvd _ _ (h.annihilator_transfer _ (minpoly.aeval 𝕜 F))

/-- For a nontrivial exosystem, carrying the model makes the controller error input injective. -/
theorem CarriesInternalModel.injective [Nontrivial W] (h : CarriesInternalModel F G S) :
    Function.Injective G := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one 𝕜 hw
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro y hy
  change G y = 0 at hy
  have hz := h 0 (φ.smulRight y) (by ext x; simp [hy])
  simpa [hφ] using LinearMap.congr_fun hz w

/-- With nontrivial exosystem and output spaces, a controller carrying the model cannot
have a polynomial annihilator with a polynomial inverse at the exosystem. -/
theorem CarriesInternalModel.not_nonresonant [Nontrivial W] [Nontrivial Y]
    (h : CarriesInternalModel F G S) : ¬ Nonresonant F S := by
  rintro ⟨a, u, ha, hu⟩
  simp [h.annihilator_transfer a ha] at hu

/-- Iteration of the forced controller equation gives the free response and the sum of
all past error inputs transported by the controller and exosystem steps. -/
theorem forced_controller_power (h : σ ∘ₗ S = F ∘ₗ σ + G ∘ₗ N) (n : ℕ) :
    σ ∘ₗ (S ^ n) = (F ^ n) ∘ₗ σ +
      ∑ i ∈ Finset.range n, (F ^ i) ∘ₗ G ∘ₗ N ∘ₗ (S ^ (n - 1 - i)) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    apply LinearMap.ext
    intro w
    have eq := LinearMap.congr_fun ih (S w)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply] at eq ⊢
    have update : σ (S w) = F (σ w) + G (N w) := LinearMap.congr_fun h w
    rw [pow_succ, Module.End.mul_apply, eq, update, map_add, pow_succ F,
      Module.End.mul_apply, Finset.sum_range_succ]
    simp only [Nat.add_one_sub_one, Nat.sub_self, pow_zero, Module.End.one_apply]
    have shifts (i : ℕ) (hi : i ∈ Finset.range n) :
        (S ^ (n - 1 - i)) (S w) = (S ^ (n - i)) w := by
      have lt := Finset.mem_range.mp hi
      rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ, Module.End.mul_apply]
    rw [Finset.sum_congr rfl (fun i hi => by rw [shifts i hi])]
    abel

/-- A monic polynomial of any degree acts as its leading power plus its lower coefficient terms. -/
theorem monic_aeval_apply {b : 𝕜[X]} (hm : b.Monic) (R : Module.End 𝕜 Q) (x : Q) :
    aeval R b x = (∑ n ∈ Finset.range b.natDegree, b.coeff n • (R ^ n) x) +
      (R ^ b.natDegree) x := by
  simp [aeval_eq_sum_range, Finset.sum_range_succ, LinearMap.sum_apply, hm.coeff_natDegree]

/-- For a monic exosystem annihilator, a readout killing the controller polynomial, with zero
early taps and identity last tap in positive degree, forces the internal model. In degree zero
the exosystem space is trivial. -/
theorem carries_of_taps {b : 𝕜[X]} (hm : b.Monic)
    (hs : aeval S b = 0) (θ : V →ₗ[𝕜] Y) (hf : θ ∘ₗ aeval F b = 0)
    (early : ∀ i : ℕ, i + 1 < b.natDegree → θ ∘ₗ (F ^ i) ∘ₗ G = 0)
    (last : 0 < b.natDegree → θ ∘ₗ (F ^ (b.natDegree - 1)) ∘ₗ G = LinearMap.id) :
    CarriesInternalModel F G S := by
  intro σ N eq
  by_cases hd : 0 < b.natDegree
  case neg =>
    have deg : b.natDegree = 0 := by omega
    exact LinearMap.ext fun w => by
      have hw : (0 : W) = w := by simpa [deg, hs] using monic_aeval_apply hm S w
      simp [← hw]
  specialize last hd
  let d := b.natDegree
  have sample (n : ℕ) (w : W) :
      θ (σ ((S ^ n) w)) = θ ((F ^ n) (σ w)) +
        ∑ i ∈ Finset.range n, θ ((F ^ i) (G (N ((S ^ (n - 1 - i)) w)))) := by
    simpa [LinearMap.sum_apply] using
      congrArg θ (LinearMap.congr_fun (forced_controller_power eq n) w)
  have silent (n : ℕ) (hn : n < d) (w : W) : θ (σ ((S ^ n) w)) = θ ((F ^ n) (σ w)) := by
    rw [sample, Finset.sum_eq_zero, add_zero]
    intro i hi
    exact LinearMap.congr_fun (early i (by have := Finset.mem_range.mp hi; omega)) _
  have top (w : W) : θ (σ ((S ^ d) w)) = θ ((F ^ d) (σ w)) + N w := by
    rw [sample, Finset.sum_eq_single (d - 1)]
    · simpa using LinearMap.congr_fun last (N w)
    · intro i hi hne
      exact LinearMap.congr_fun (early i (by have := Finset.mem_range.mp hi; omega)) _
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by dsimp [d]; omega))).elim
  ext w
  have exo := congrArg (fun x => θ (σ x)) (monic_aeval_apply hm S w)
  have ctl := congrArg θ (monic_aeval_apply hm F (σ w))
  simp only [hs, LinearMap.zero_apply, map_zero, map_add, map_sum, map_smul] at exo
  have hz : θ (aeval F b (σ w)) = 0 := LinearMap.congr_fun hf _
  simp only [hz, map_add, map_sum, map_smul] at ctl
  rw [Finset.sum_congr rfl (fun n hn => by rw [silent n (Finset.mem_range.mp hn)]), top,
    ← add_assoc, ← ctl, zero_add] at exo
  exact exo.symm

/-- A map intertwining the two controller steps and mapping one error input to the other
pulls the internal-model property back from the target controller. -/
theorem CarriesInternalModel.pullback {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z]
    {M : Module.End 𝕜 Z} {N₀ : Y →ₗ[𝕜] Z} (h : CarriesInternalModel M N₀ S)
    (τ : V →ₗ[𝕜] Z) (hf : τ ∘ₗ F = M ∘ₗ τ) (hg : τ ∘ₗ G = N₀) :
    CarriesInternalModel F G S := by
  intro σ N eq
  apply h (τ ∘ₗ σ) N
  rw [LinearMap.comp_assoc, eq, LinearMap.comp_add, ← LinearMap.comp_assoc, hf,
    show τ ∘ₗ G ∘ₗ N = N₀ ∘ₗ N from congrArg (· ∘ₗ N) hg, LinearMap.comp_assoc]

/-- The companion step shifts the output-valued coordinates left and uses the negative
lower-coefficient sum for the new last coordinate. -/
noncomputable def companionStep (b : 𝕜[X]) (Y : Type*) [AddCommGroup Y] [Module 𝕜 Y] :
    Module.End 𝕜 (Fin b.natDegree → Y) :=
  LinearMap.pi fun i => if h : i.val + 1 < b.natDegree then LinearMap.proj ⟨i.val + 1, h⟩
    else -(∑ j : Fin b.natDegree, b.coeff j • LinearMap.proj j)

/-- The companion controller receives its error input in the last coordinate. -/
def companionInput (b : 𝕜[X]) (hd : 0 < b.natDegree) (Y : Type*) [AddCommGroup Y] [Module 𝕜 Y] :
    Y →ₗ[𝕜] (Fin b.natDegree → Y) :=
  LinearMap.single 𝕜 (fun _ => Y) ⟨b.natDegree - 1, by omega⟩

/-- Before the last coordinate is shifted out, reading coordinate zero after n companion
steps reads the original coordinate n. -/
theorem companion_sample (b : 𝕜[X]) (hd : 0 < b.natDegree) (n : ℕ) (hn : n < b.natDegree)
    (c : Fin b.natDegree → Y) :
    ((companionStep b Y ^ n) c) ⟨0, hd⟩ = c ⟨n, hn⟩ := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih (by omega)]
    simp [companionStep, hn]

/-- For a monic positive-degree polynomial the companion controller's first coordinate
kills the step polynomial, has zero early input taps and has identity final input tap. -/
theorem companion_taps {b : 𝕜[X]} (hm : b.Monic) (hd : 0 < b.natDegree) :
    let F := companionStep b Y
    let G := companionInput b hd Y
    let θ : (Fin b.natDegree → Y) →ₗ[𝕜] Y := LinearMap.proj ⟨0, hd⟩
    θ ∘ₗ aeval F b = 0 ∧ (∀ i : ℕ, i + 1 < b.natDegree → θ ∘ₗ (F ^ i) ∘ₗ G = 0) ∧
      θ ∘ₗ (F ^ (b.natDegree - 1)) ∘ₗ G = LinearMap.id := by
  intro F G θ
  let d := b.natDegree
  have small : d - 1 < d := by dsimp [d]; omega
  have sample (n : ℕ) (hn : n < d) (c : Fin d → Y) : θ ((F ^ n) c) = c ⟨n, hn⟩ :=
    companion_sample b hd n hn c
  refine ⟨LinearMap.ext fun c => ?_, fun i hi => LinearMap.ext fun y => ?_,
    LinearMap.ext fun y => ?_⟩
  · have top (c : Fin d → Y) : θ ((F ^ d) c) = -(∑ j : Fin d, b.coeff j • c j) := by
      calc
        θ ((F ^ d) c) = θ ((F ^ ((d - 1) + 1)) c) := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
        _ = (F c) ⟨d - 1, small⟩ := by rw [pow_succ, Module.End.mul_apply, sample]
        _ = _ := by
          have atEnd : ¬ (d - 1 + 1 < b.natDegree) := by dsimp [d]; omega
          simp [F, companionStep, atEnd, LinearMap.sum_apply, d]
    change θ (aeval F b c) = 0
    rw [monic_aeval_apply hm, map_add, map_sum]
    simp only [map_smul]
    rw [← Fin.sum_univ_eq_sum_range, top]
    convert add_neg_cancel (∑ j : Fin d, b.coeff j • c j) using 2
    exact Finset.sum_congr rfl fun j _ => congrArg (b.coeff j • ·) (sample j j.isLt c)
  · change θ ((F ^ i) (G y)) = 0
    rw [sample i (by omega)]
    have ne : (⟨i, by omega⟩ : Fin d) ≠ ⟨d - 1, small⟩ := by
      intro eq
      have := congrArg Fin.val eq
      dsimp at this
      dsimp [d] at *
      omega
    exact Pi.single_eq_of_ne ne _
  · change θ ((F ^ (d - 1)) (G y)) = y
    rw [sample _ small]
    exact Pi.single_eq_same _ _

/-- The companion controller on `Fin d → Y` for a monic exosystem annihilator of positive
degree `d` carries the internal model. -/
theorem companion_carries {b : 𝕜[X]} (hm : b.Monic) (hd : 0 < b.natDegree) (hs : aeval S b = 0) :
    CarriesInternalModel (companionStep b Y) (companionInput b hd Y) S := by
  obtain ⟨hf, early, last⟩ := companion_taps (Y := Y) hm hd
  exact carries_of_taps hm hs _ hf early (fun _ => last)

/-- For any basis of the output space, the output-valued companion is linearly equivalent
to the finitely supported direct sum of scalar companion steps, one per basis coordinate. -/
theorem companion_scalar_copies (b : 𝕜[X]) {ι : Type*} (basis : Module.Basis ι 𝕜 Y) :
    ∃ e : (Fin b.natDegree → Y) ≃ₗ[𝕜] (ι →₀ (Fin b.natDegree → 𝕜)),
      ∀ c j, e (companionStep b Y c) j = companionStep b 𝕜 (e c j) := by
  classical
  let I := Fin b.natDegree
  -- Expand each Y-coordinate, then exchange the degree index and the basis index.
  let expand := LinearEquiv.piCongrRight (fun _ : I => basis.repr)
  let pack := (Finsupp.linearEquivFunOnFinite 𝕜 (ι →₀ 𝕜) I).symm
  let swap : (I × ι →₀ 𝕜) ≃ₗ[𝕜] (ι × I →₀ 𝕜) := Finsupp.domLCongr (Equiv.prodComm I ι)
  let unpack := Finsupp.mapRange.linearEquiv (α := ι) (Finsupp.linearEquivFunOnFinite 𝕜 𝕜 I)
  let e := expand.trans <| pack.trans <| (Finsupp.curryLinearEquiv 𝕜).symm.trans <|
    swap.trans <| (Finsupp.curryLinearEquiv 𝕜).trans unpack
  have coord (c : I → Y) (j : ι) (i : I) : e c j i = basis.coord j (c i) := rfl
  refine ⟨e, fun c j => funext fun i => ?_⟩
  rw [coord]
  by_cases hi : i.val + 1 < b.natDegree
  · simpa [companionStep, hi] using (coord c j ⟨i.val + 1, hi⟩).symm
  · simp [companionStep, hi, LinearMap.sum_apply, coord]

/-- With scalar identity exosystem, plant and controller steps, identity error input and all
other maps zero, the controller carries the model but identity plant forcing precludes
regulation for every direct error coupling. The loop is resonant. -/
theorem resonant_loop_wall :
    let I : Module.End 𝕜 𝕜 := 1
    let L : Loop 𝕜 𝕜 𝕜 𝕜 𝕜 := ⟨I, 0, 0, I, I, 0⟩
    CarriesInternalModel L.F L.G I ∧ (∀ D, ¬ Regulates L I I D) ∧
      ¬ Nonresonant (loopStep L) I := by
  intro I L
  have fails (D : Module.End 𝕜 𝕜) : ¬ Regulates L I I D := by
    rintro ⟨π, σ, h⟩
    have eq := LinearMap.congr_fun h.plant 1
    simp [L, I] at eq
  have carries : CarriesInternalModel L.F L.G I := by
    intro σ N h
    apply LinearMap.ext
    intro w
    simpa [L, I] using LinearMap.congr_fun h w
  exact ⟨carries, fails, fun hn => fails 0 ((regulates_all_iff_carries hn).mpr carries I 0)⟩

/-- The scalar integrator with identity input and readout, negative identity controller output
and zero plant step meets both nonresonance premises, carries the model and regulates all pairs. -/
theorem integrator_loop :
    let I : Module.End 𝕜 𝕜 := 1
    let L : Loop 𝕜 𝕜 𝕜 𝕜 𝕜 := ⟨0, I, I, I, I, -I⟩
    Nonresonant (loopStep L) I ∧ Nonresonant L.A I ∧
      CarriesInternalModel L.F L.G I ∧ ∀ E D, Regulates L I E D := by
  intro I L
  have loop : Nonresonant (loopStep L) I := by
    refine ⟨X ^ 2 - X + 1, 1, ?_, by simp [I]⟩
    apply LinearMap.ext
    rintro ⟨x, c⟩
    apply Prod.ext <;> simp [loopStep, L, I, pow_two, Module.End.mul_apply]
  have plant : Nonresonant L.A I := ⟨X, 1, by simp [L], by simp [I]⟩
  have model : CarriesInternalModel L.F L.G I := (resonant_loop_wall (𝕜 := 𝕜)).1
  exact ⟨loop, plant, model, (regulates_all_iff_carries loop).mpr model⟩

/-- Over any field, regulation for every direct error coupling at one fixed plant coupling
gives regulation for every direct error coupling at zero plant coupling. -/
theorem regulates_zero_of_fixed {E₀ : W →ₗ[𝕜] P} (h : ∀ D, Regulates L S E₀ D)
    (D : W →ₗ[𝕜] Y) : Regulates L S 0 D := by
  let R := regulable L S
  have hD : (E₀, D) ∈ R := h D
  have h₀ : (E₀, (0 : W →ₗ[𝕜] Y)) ∈ R := h 0
  simpa using R.sub_mem hD h₀

/-- On finite real coordinate spaces, regulation on a nonempty open set of direct error
matrices at a fixed plant coupling implies regulation of every error coupling at zero plant
coupling. No topology on the plant, controller or input space is required. -/
theorem regulates_of_open_matrices {n r : ℕ} [Module ℝ P] [Module ℝ U] [Module ℝ V]
    (L : Loop ℝ P U (Fin r → ℝ) V) (S : Module.End ℝ (Fin n → ℝ))
    (E₀ : (Fin n → ℝ) →ₗ[ℝ] P) {O : Set (Matrix (Fin r) (Fin n) ℝ)}
    (ho : IsOpen O) (hne : O.Nonempty) (h : ∀ M ∈ O, Regulates L S E₀ (Matrix.toLin' M))
    (D : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)) : Regulates L S 0 D := by
  obtain ⟨M₀, h₀⟩ := hne
  let R := regulable L S
  let f : Matrix (Fin r) (Fin n) ℝ →ₗ[ℝ] _ :=
    (LinearMap.inr ℝ ((Fin n → ℝ) →ₗ[ℝ] P) _) ∘ₗ Matrix.toLin'.toLinearMap
  let H := R.comap f
  have inc : (fun M => M + M₀) ⁻¹' O ⊆ (H : Set _) := by
    intro M hM
    have h₁ : (E₀, Matrix.toLin' (M + M₀)) ∈ R := h _ hM
    have h₂ : (E₀, Matrix.toLin' M₀) ∈ R := h _ h₀
    change ((0 : (Fin n → ℝ) →ₗ[ℝ] P), Matrix.toLin' M) ∈ R
    simpa using R.sub_mem h₁ h₂
  have full : H = ⊤ := H.eq_top_of_nonempty_interior' ⟨0,
    interior_maximal inc (ho.preimage (continuous_id.add_const M₀)) (by simpa using h₀)⟩
  obtain ⟨M, rfl⟩ := Matrix.toLin'.surjective D
  exact (show M ∈ H by rw [full]; trivial)

section CoreBlanketBridge

variable {𝕜₀ W₀ P₀ U₀ Y₀ V₀ : Type} [Field 𝕜₀]
  [AddCommGroup W₀] [Module 𝕜₀ W₀] [AddCommGroup P₀] [Module 𝕜₀ P₀]
  [AddCommGroup U₀] [Module 𝕜₀ U₀] [AddCommGroup Y₀] [Module 𝕜₀ Y₀]
  [AddCommGroup V₀] [Module 𝕜₀ V₀]

/-- **Linear Feedback Loop as a Core `Becoming.Blanket.Blanketed` System:**
Internal state = controller `V₀`, sensory state = error `Y₀`, active state = input `U₀`,
external state = `(exosystem W₀, plant P₀)`. Internal and active transitions read only
`(controller, error)` while sensory and external transitions read only `(input, exosystem, plant)`. -/
def Loop.toBlanketed (L : Loop 𝕜₀ P₀ U₀ Y₀ V₀) (S : Module.End 𝕜₀ W₀)
    (E : W₀ →ₗ[𝕜₀] P₀) (D : W₀ →ₗ[𝕜₀] Y₀) :
    Becoming.Blanket.Blanketed V₀ Y₀ U₀ (W₀ × P₀) where
  nextInternal := fun c e _ => L.F c + L.G e
  nextSensory := fun _ u vx => L.C (L.A vx.2 + L.B u + E vx.1) + D (S vx.1)
  nextActive := fun c e _ => L.K (L.F c + L.G e)
  nextExternal := fun _ u vx => (S vx.1, L.A vx.2 + L.B u + E vx.1)

/-- Along any `RegulatedCourse`, the `toBlanketed` orbit stays exactly on the zero-error manifold. -/
theorem RegulatedCourse.blanket_course_eq {L : Loop 𝕜₀ P₀ U₀ Y₀ V₀} {S : Module.End 𝕜₀ W₀}
    {E : W₀ →ₗ[𝕜₀] P₀} {D : W₀ →ₗ[𝕜₀] Y₀} {π : W₀ →ₗ[𝕜₀] P₀} {σ : W₀ →ₗ[𝕜₀] V₀}
    (h : RegulatedCourse L S E D π σ) (w : W₀) :
    ∀ t : ℕ,
      (L.toBlanketed S E D).course ⟨σ w, 0, L.K (σ w), (w, π w)⟩ t =
        ⟨σ ((S ^ t) w), 0, L.K (σ ((S ^ t) w)), ((S ^ t) w, π ((S ^ t) w))⟩
  | 0 => rfl
  | t + 1 => by
    have ih := h.blanket_course_eq w t
    change (L.toBlanketed S E D).step
      ((L.toBlanketed S E D).course ⟨σ w, 0, L.K (σ w), (w, π w)⟩ t) = _
    rw [ih]
    have hStepW : (S ^ (t + 1)) w = S ((S ^ t) w) := by
      rw [pow_succ', Module.End.mul_apply]
    have hPlant := LinearMap.congr_fun h.plant ((S ^ t) w)
    have hInter := LinearMap.congr_fun h.intertwines ((S ^ t) w)
    have hErr := LinearMap.congr_fun h.error (S ((S ^ t) w))
    simp only [Becoming.Blanket.Blanketed.step, Loop.toBlanketed, map_zero, add_zero, hStepW]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] at hPlant hInter hErr
    rw [← hInter, ← hPlant, hErr]

/-- **Formal Bridge to Core `Becoming.InternalModel.runs_frozen_of_sensed`:**
On any `RegulatedCourse`, the blanket sensory signal is held identically at `0`, so
`Becoming.InternalModel.runs_frozen_of_sensed` directly identifies the controller-action
trajectory with the frozen orbit `Law.orbit (InternalModel.frozen (L.toBlanketed S E D) 0)`
and with the autonomous linear orbit `((L.F ^ t) (σ w), L.K ((L.F ^ t) (σ w)))`. -/
theorem RegulatedCourse.runs_frozen_as_blanket {L : Loop 𝕜₀ P₀ U₀ Y₀ V₀} {S : Module.End 𝕜₀ W₀}
    {E : W₀ →ₗ[𝕜₀] P₀} {D : W₀ →ₗ[𝕜₀] Y₀} {π : W₀ →ₗ[𝕜₀] P₀} {σ : W₀ →ₗ[𝕜₀] V₀}
    (h : RegulatedCourse L S E D π σ) (w : W₀) (t : ℕ) :
    let b := L.toBlanketed S E D
    let z : Becoming.Blanket.Parts V₀ Y₀ U₀ (W₀ × P₀) := ⟨σ w, 0, L.K (σ w), (w, π w)⟩
    Becoming.BlanketCouplings.agentParts (b.course z t) =
        Becoming.Law.orbit (Becoming.InternalModel.frozen b 0)
          (Becoming.BlanketCouplings.agentParts z) t ∧
      Becoming.BlanketCouplings.agentParts (b.course z t) =
        ((L.F ^ t) (σ w), L.K ((L.F ^ t) (σ w))) := by
  intro b z
  have hSensed : ∀ n, (b.course z n).sensory = 0 := fun n => by
    rw [h.blanket_course_eq w n]
  refine ⟨Becoming.InternalModel.runs_frozen_of_sensed b hSensed t, ?_⟩
  rw [h.blanket_course_eq w t]
  have hF : σ ((S ^ t) w) = (L.F ^ t) (σ w) := by
    simpa using intertwines_polynomial h.intertwines (X ^ t) w
  simp [Becoming.BlanketCouplings.agentParts, hF]

end CoreBlanketBridge

end Becoming.RobustInternalModel
