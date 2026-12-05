import RobustInternalModel

/-!
# Growing an internal model from a finite output record

Suppose the signal has a monic annihilator of degree at most `d`. For a candidate of degree
at most `d`, vanishing of the `d` residuals computed from the first `2d` samples certifies signal
annihilation. A least-degree passing monic generates the signal's annihilator ideal.
For every monic candidate and window length `N`, a delayed impulse has its first `N` residuals
zero and its residual at `N` equal to one.

A polynomial killing the world start or the world step kills the observed signal.
On an observable orbit, signal annihilation is equivalent to annihilation of the step restricted
to the excited span. If that span is the whole world, a certified candidate kills the world step.
In that case, if the passing candidate is monic and has positive degree, adding its error-driven
companion makes the augmented controller carry the model. The loop regulates every coupling
if its closed-loop step is nonresonant.

The bound is supplied. The results do not find it or synthesize a nonresonant loop.
They concern exact discrete-time records and make no claim about noise or stability.
-/

namespace Becoming.LearnedInternalModel

open Becoming.LinearInternalModel Becoming.RobustInternalModel Polynomial
open scoped Polynomial

variable {𝕜 U V W Y Z P I : Type*} [Field 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup Y] [Module 𝕜 Y]
  [AddCommGroup Z] [Module 𝕜 Z] [AddCommGroup P] [Module 𝕜 P]
  [AddCommGroup I] [Module 𝕜 I]

variable {S : Module.End 𝕜 W} {Γ : W →ₗ[𝕜] U} {w : W}
  {M : Module.End 𝕜 Z} {N₀ : Y →ₗ[𝕜] Z} {a b : 𝕜[X]} {d : ℕ} {o : ℕ → U}

local notation:70 p:71 " ⋆ " s:71 => aeval (signalShift 𝕜 _) p s

/-- The added component advances by its own step and feeds the original component through H. -/
def augmentStep (M : Module.End 𝕜 Z) (F : Module.End 𝕜 V) (H : Z →ₗ[𝕜] V) :
    Module.End 𝕜 (Z × V) :=
  (M.comp (LinearMap.fst 𝕜 Z V)).prod
    (F.comp (LinearMap.snd 𝕜 Z V) + H.comp (LinearMap.fst 𝕜 Z V))

/-- The same error drives both components through their respective input maps. -/
def augmentInput (N₀ : Y →ₗ[𝕜] Z) (G : Y →ₗ[𝕜] V) : Y →ₗ[𝕜] (Z × V) :=
  N₀.prod G

/-- If the added component carries the model, the augmented controller carries it for any
original controller and any linear feed from the added component. -/
theorem augment_carries (model : CarriesInternalModel M N₀ S)
    (F : Module.End 𝕜 V) (G : Y →ₗ[𝕜] V) (H : Z →ₗ[𝕜] V) :
    CarriesInternalModel (augmentStep M F H) (augmentInput N₀ G) S :=
  model.pullback (LinearMap.fst 𝕜 Z V) rfl rfl

/-- Adding the companion of a positive-degree monic world annihilator gives a controller
carrying the model for any original controller and any linear feed from the companion. -/
theorem augment_companion_carries (hm : b.Monic) (hd : 0 < b.natDegree) (hs : aeval S b = 0)
    (F : Module.End 𝕜 V) (G : Y →ₗ[𝕜] V) (H : (Fin b.natDegree → Y) →ₗ[𝕜] V) :
    CarriesInternalModel (augmentStep (companionStep b Y) F H)
      (augmentInput (companionInput b hd Y) G) S :=
  augment_carries (companion_carries hm hd hs) F G H

/-- At each time the shift polynomial acts by a finite weighted sum of successive samples. -/
theorem shift_apply (p : 𝕜[X]) (s : ℕ → U) (t : ℕ) :
    (p ⋆ s) t = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • s (t + i) := by
  simp [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply, signalShift_pow_apply]

/-- A signal killed by a monic polynomial vanishes if its first degree-many samples vanish. -/
theorem zero_of_zero_start (hm : a.Monic) {r : ℕ → U} (hr : a ⋆ r = 0)
    (start : ∀ t < a.natDegree, r t = 0) : r = 0 := by
  funext n
  change r n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < a.natDegree
    · exact start n small
    let t := n - a.natDegree
    have last : t + a.natDegree = n := by dsimp [t]; omega
    have lower (i : ℕ) (hi : i ∈ Finset.range a.natDegree) : a.coeff i • r (t + i) = 0 := by
      have := Finset.mem_range.mp hi
      rw [ih _ (by omega), smul_zero]
    have eq := congrFun hr t
    rw [shift_apply, Finset.sum_range_succ, Finset.sum_eq_zero lower, hm.coeff_natDegree,
      last, one_smul, zero_add] at eq
    exact eq

/-- The signal has some monic annihilator of degree at most the supplied bound. -/
def HasBoundedAnnihilator (d : ℕ) (o : ℕ → U) : Prop :=
  ∃ a : 𝕜[X], a.Monic ∧ a.natDegree ≤ d ∧ a ⋆ o = 0

/-- Given a bounded monic annihilator, any polynomial residual vanishing throughout the
test window vanishes everywhere. -/
theorem annihilates_of_check (bound : HasBoundedAnnihilator (𝕜 := 𝕜) d o)
    (b : 𝕜[X]) (check : ∀ t < d, (b ⋆ o) t = 0) : b ⋆ o = 0 := by
  obtain ⟨a, hm, hd, ha⟩ := bound
  apply zero_of_zero_start hm _ (fun t ht => check t (ht.trans_le hd))
  have eq := congrArg (fun p : 𝕜[X] => p ⋆ o) (mul_comm a b)
  simpa only [map_mul, Module.End.mul_apply, ha, map_zero] using eq

/-- Each residual in the test window can be computed from the record of twice the bound
in samples, for every polynomial of degree within the bound. -/
def recordResidual (b : 𝕜[X]) (hb : b.natDegree ≤ d) (record : Fin (2 * d) → U) (t : Fin d) : U :=
  ∑ i : Fin (b.natDegree + 1), b.coeff i • record ⟨t.val + i.val, by
    have := t.isLt
    have := i.isLt
    omega⟩

/-- Computing on a signal's finite record gives its shift residual at each tested time. -/
theorem recordResidual_eq (hb : b.natDegree ≤ d) (o : ℕ → U) (t : Fin d) :
    recordResidual b hb (fun i => o i) t = (b ⋆ o) t := by
  rw [shift_apply, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Agreement on the first twice the bound in samples gives equal residuals before the
bound for every polynomial whose degree is within it. -/
theorem check_eq_of_prefix (hb : b.natDegree ≤ d) {o' : ℕ → U}
    (agree : ∀ n < 2 * d, o n = o' n) (t : ℕ) (ht : t < d) : (b ⋆ o) t = (b ⋆ o') t := by
  exact (recordResidual_eq hb o ⟨t, ht⟩).symm.trans
    ((congrArg (fun r => recordResidual b hb r ⟨t, ht⟩)
      (funext fun i => agree i i.isLt)).trans (recordResidual_eq hb o' ⟨t, ht⟩))

/-- A bounded monic annihilator ensures a passing monic of least degree among the
bounded candidates on the finite record. -/
theorem exists_least_passing (bound : HasBoundedAnnihilator (𝕜 := 𝕜) d o) :
    ∃ b : 𝕜[X], b.Monic ∧ ∃ hb : b.natDegree ≤ d,
      (∀ t, recordResidual b hb (fun i => o i) t = 0) ∧
      ∀ c : 𝕜[X], c.Monic → ∀ hc : c.natDegree ≤ d,
        (∀ t, recordResidual c hc (fun i => o i) t = 0) → b.natDegree ≤ c.natDegree := by
  classical
  let Pass (n : ℕ) := ∃ b : 𝕜[X], b.natDegree = n ∧ b.Monic ∧ ∃ hb : b.natDegree ≤ d,
    ∀ t, recordResidual b hb (fun i => o i) t = 0
  obtain ⟨a, hm, hd, ha⟩ := bound
  have ex : ∃ n, Pass n := ⟨_, a, rfl, hm, hd, fun t => (recordResidual_eq hd o t).trans
    (congrFun ha t)⟩
  obtain ⟨b, deg, monic, hb, pass⟩ := Nat.find_spec ex
  exact ⟨b, monic, hb, pass, fun c cm hc h => deg.trans_le
    (Nat.find_min' ex (show Pass c.natDegree from ⟨c, rfl, cm, hc, h⟩))⟩

/-- For every monic `b` and every `N`, passing the first `N` residual checks alone does not give
that `b` annihilates the sequence. The delayed impulse has residual one at `N`. -/
theorem delayed_impulse_wall (b : 𝕜[X]) (hm : b.Monic) (N : ℕ) :
    let o : ℕ → 𝕜 := fun n => if n = N + b.natDegree then 1 else 0
    (∀ t < N, (b ⋆ o) t = 0) ∧ (b ⋆ o) N = 1 ∧ b ⋆ o ≠ 0 := by
  intro o
  have before (t i : ℕ) (h : t + i < N + b.natDegree) : o (t + i) = 0 :=
    if_neg (Nat.ne_of_lt h)
  constructor
  · intro t ht
    rw [shift_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [before _ _ (by omega), smul_zero]
  · have atN : (b ⋆ o) N = 1 := by simp [shift_apply, hm.coeff_natDegree, o]
    exact ⟨atN, fun hz => one_ne_zero (atN.symm.trans (congrFun hz N))⟩

/-- The observed signal reads the world orbit through the given linear output map. -/
abbrev orbitOutput (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) (t : ℕ) : U := Γ ((S ^ t) w)

/-- Applying a shift polynomial to the observed orbit gives the orbit read from the
polynomial image of the start. -/
theorem shift_orbitOutput (p : 𝕜[X]) :
    p ⋆ orbitOutput S Γ w = orbitOutput S Γ (aeval S p w) :=
  funext fun t => (signalShift_generates_at S Γ w t).polynomial_output p

/-- A polynomial killing the world start annihilates its observed orbit. -/
theorem orbit_annihilates_of_start {p : 𝕜[X]} (h : aeval S p w = 0) :
    p ⋆ orbitOutput S Γ w = 0 := by
  rw [shift_orbitOutput, h]
  funext t
  simp [orbitOutput]

/-- A polynomial killing the world step annihilates the observed orbit from every start. -/
theorem orbit_annihilates_of_step {p : 𝕜[X]} (h : aeval S p = 0) :
    p ⋆ orbitOutput S Γ w = 0 :=
  orbit_annihilates_of_start (LinearMap.congr_fun h w)

/-- On an observable excited span a polynomial kills the signal exactly when it kills the start. -/
theorem orbit_annihilates_iff_start (obs : ObservableOnOrbit S Γ w) (p : 𝕜[X]) :
    p ⋆ orbitOutput S Γ w = 0 ↔ aeval S p w = 0 := by
  rw [shift_orbitOutput]
  exact ⟨fun h => obs _ (aeval_mem_cyclicSpan S w p) (congrFun h),
    fun h => by ext t; simp [orbitOutput, h]⟩

/-- On an observable orbit, a polynomial annihilates the signal exactly when it annihilates
the step restricted to the excited span. -/
theorem orbit_annihilates_iff_restrict (obs : ObservableOnOrbit S Γ w) (p : 𝕜[X]) :
    p ⋆ orbitOutput S Γ w = 0 ↔ aeval (S.restrict (cyclicSpan_invariant S w)) p = 0 :=
  (orbit_annihilates_iff_start obs p).trans aeval_cyclic_restrict_eq_zero_iff.symm

/-- On an observable spanning orbit a polynomial kills the signal exactly when it kills
the whole world step. -/
theorem orbit_annihilates_iff_step (obs : ObservableOnOrbit S Γ w) (span : cyclicSpan S w = ⊤)
    (p : 𝕜[X]) : p ⋆ orbitOutput S Γ w = 0 ↔ aeval S p = 0 := by
  rw [orbit_annihilates_iff_start obs]
  refine ⟨fun hw => LinearMap.ext fun x => ?_, fun h => by rw [h]; rfl⟩
  have mem : x ∈ cyclicSpan S w := span ▸ Submodule.mem_top
  obtain ⟨q, rfl⟩ := mem_cyclicSpan_iff.mp mem
  have eq := congrArg (fun r : 𝕜[X] => aeval S r w) (mul_comm p q)
  simpa only [map_mul, Module.End.mul_apply, hw, map_zero] using eq

/-- In finite dimension the world minimal polynomial is monic, has degree at most any
upper bound on the dimension, and annihilates the observed signal. -/
theorem minpoly_signal_bound [FiniteDimensional 𝕜 W] (hd : Module.finrank 𝕜 W ≤ d) :
    (minpoly 𝕜 S).Monic ∧ (minpoly 𝕜 S).natDegree ≤ d ∧
      minpoly 𝕜 S ⋆ orbitOutput S Γ w = 0 := by
  refine ⟨minpoly.monic (Algebra.IsIntegral.isIntegral S),
    (natDegree_le_of_dvd S.minpoly_dvd_charpoly S.charpoly_monic.ne_zero).trans
      (S.charpoly_natDegree.le.trans hd), ?_⟩
  rw [shift_orbitOutput, minpoly.aeval]
  ext t
  simp [orbitOutput]

section Learning

variable (obs : ObservableOnOrbit S Γ w) (span : cyclicSpan S w = ⊤)
  (bound : HasBoundedAnnihilator (𝕜 := 𝕜) d (orbitOutput S Γ w))
  (hm : b.Monic) (hd : 0 < b.natDegree) (hb : b.natDegree ≤ d)
  (pass : ∀ t, recordResidual b hb (fun i => orbitOutput S Γ w i) t = 0)
  (F : Module.End 𝕜 V) (G : Y →ₗ[𝕜] V) (H : (Fin b.natDegree → Y) →ₗ[𝕜] V)

include obs span bound hm hd hb pass F G H

/-- On an observable spanning orbit with a supplied annihilator bound, a passing monic of
positive degree within the bound annihilates the world step. Its companion and the controller
augmented by that companion both carry the model. -/
theorem learned_internal_model :
    aeval S b = 0 ∧ CarriesInternalModel (companionStep b Y) (companionInput b hd Y) S ∧
      CarriesInternalModel (augmentStep (companionStep b Y) F H)
        (augmentInput (companionInput b hd Y) G) S := by
  have hs := (orbit_annihilates_iff_step obs span b).mp (annihilates_of_check bound b
    (fun t ht => (recordResidual_eq hb _ ⟨t, ht⟩).symm.trans (pass ⟨t, ht⟩)))
  exact ⟨hs, companion_carries hm hd hs, augment_companion_carries hm hd hs F G H⟩

/-- For the same bounded, observable spanning orbit and passing positive-degree monic,
every plant and readout giving a nonresonant augmented loop regulates every coupling. -/
theorem learned_regulates (A : Module.End 𝕜 P) (B : I →ₗ[𝕜] P) (C : P →ₗ[𝕜] Y)
    (K : ((Fin b.natDegree → Y) × V) →ₗ[𝕜] I) :
    let L : Loop 𝕜 P I Y ((Fin b.natDegree → Y) × V) :=
      ⟨A, B, C, augmentStep (companionStep b Y) F H, augmentInput (companionInput b hd Y) G, K⟩
    Nonresonant (loopStep L) S → ∀ E D, Regulates L S E D := by
  intro L hn
  exact (regulates_all_iff_carries hn).mpr
    (learned_internal_model obs span bound hm hd hb pass F G H).2.2

end Learning

/-- A nonzero signal annihilator whose degree is at most that of every monic signal annihilator
divides exactly the signal annihilators. -/
theorem least_dvd_iff_annihilates (hne : b ≠ 0) (hb : b ⋆ o = 0)
    (least : ∀ q : 𝕜[X], q.Monic → q ⋆ o = 0 → b.natDegree ≤ q.natDegree) (p : 𝕜[X]) :
    b ∣ p ↔ p ⋆ o = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [mul_comm, map_mul, Module.End.mul_apply, hb, map_zero]
  · intro hp
    classical
    let r := p % b
    have eq := congrArg (fun q : 𝕜[X] => q ⋆ o) (EuclideanDomain.mod_add_div' p b)
    have hr : r ⋆ o = 0 := by
      simpa [r, Module.End.mul_apply, hb, hp] using eq
    apply EuclideanDomain.mod_eq_zero.mp
    change r = 0
    by_contra nz
    have smaller : r.natDegree < b.natDegree :=
      natDegree_lt_natDegree nz (degree_mod_lt p hne)
    let c := r.leadingCoeff⁻¹
    have monic : (C c * r).Monic := mul_comm r (C c) ▸ monic_mul_leadingCoeff_inv nz
    have kills : (C c * r) ⋆ o = 0 := by rw [map_mul, Module.End.mul_apply, hr, map_zero]
    exact smaller.not_ge ((least _ monic kills).trans (natDegree_C_mul_le c r))

/-- Given a bounded monic annihilator, some monic within the bound passes the finite record
checks and divides exactly the polynomials that annihilate the entire signal. -/
theorem exists_passing_generator (bound : HasBoundedAnnihilator (𝕜 := 𝕜) d o) :
    ∃ b : 𝕜[X], b.Monic ∧ ∃ hb : b.natDegree ≤ d,
      (∀ t, recordResidual b hb (fun i => o i) t = 0) ∧ ∀ p : 𝕜[X], b ∣ p ↔ p ⋆ o = 0 := by
  obtain ⟨b, hm, hb, pass, least⟩ := exists_least_passing bound
  have kills := annihilates_of_check bound b fun t ht =>
    (recordResidual_eq hb o ⟨t, ht⟩).symm.trans (pass ⟨t, ht⟩)
  refine ⟨b, hm, hb, pass, least_dvd_iff_annihilates hm.ne_zero kills ?_⟩
  intro q monic hq
  by_cases hd : q.natDegree ≤ d
  · exact least q monic hd fun t => (recordResidual_eq hd o t).trans (congrFun hq t)
  · exact hb.trans (le_of_not_ge hd)

/-- **Finite-Window Annihilation Firewall (`delayed_impulse_refutes_closed_prefix_cert`):**
Without an external degree bound, no finite-window (`t < N`) residual-closed certificate can
be both sound and complete for signal annihilation, directly instantiating
`Becoming.Kernel.Modal.agree_refutes_closed_cert` via `delayed_impulse_wall`. -/
theorem delayed_impulse_refutes_closed_prefix_cert (b : 𝕜[X]) (hm : b.Monic) (N : ℕ)
    (cert : (ℕ → 𝕜) → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun o₁ o₂ : ℕ → 𝕜 => ∀ t < N, (b ⋆ o₁) t = (b ⋆ o₂) t) cert) :
    ¬ ((∀ o, b ⋆ o = 0 → cert o) ∧ (∀ o, cert o → b ⋆ o = 0)) := by
  have hWall := delayed_impulse_wall (𝕜 := 𝕜) b hm N
  let o : ℕ → 𝕜 := fun n => if n = N + b.natDegree then 1 else 0
  have hZero : b ⋆ (0 : ℕ → 𝕜) = 0 := map_zero _
  have hAgree : ∀ t < N, (b ⋆ (0 : ℕ → 𝕜)) t = (b ⋆ o) t := fun t ht => by
    rw [hZero]
    exact (hWall.1 t ht).symm
  exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun o₁ o₂ : ℕ → 𝕜 => ∀ t < N, (b ⋆ o₁) t = (b ⋆ o₂) t)
    (PropU := fun s : ℕ → 𝕜 => b ⋆ s = 0)
    hAgree hZero hWall.2.2 cert hClosed).2.2

end Becoming.LearnedInternalModel
