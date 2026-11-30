*The implementer's report, as returned (GPT Astra through `cx`), links into the working folder replaced by plain text.*

# Row MP10

All six targets are proved. On an observable orbit spanning the world, a monic candidate of degree between 1 and `d` that passes the first `2 * d` samples annihilates the world step, provided the signal has a monic annihilator of degree at most `d`. Adding its companion to any controller makes the augmented controller carry the model. A nonresonant augmented loop then regulates every coupling. Lean module · Report

| Target | Outcome |
|---|---|
| G1 | Proved as stated for arbitrary original controller and linear feed. |
| G2 | Proved as stated, including least-degree existence. Global propagation works for any candidate polynomial. The degree bound on the candidate is used to read only the finite record. |
| G3 | Proved as stated for every monic, including degree zero, and every window length. |
| G4 | Proved as stated, including the minimal-polynomial bound without an observability premise. |
| G5 | Proved as stated with the check on `Fin (2 * d)` and nonresonance as a separate regulation premise. |
| G6 | Proved as stated, with both directions of divisibility versus annihilation. |

**Verification.** 21 named source declarations (16 theorems, four definitions, one abbreviation). The module audit counted 32 constants. The final `./build.sh l --audit` output was

```text
== lean LearnedInternalModel (03:46:09)
exit 0 (03:46:17)
== axioms
MODULE LearnedInternalModel constants 32 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

**Doubts and scope.** No unresolved proof obligations or added premises. The bound is supplied, and least-degree existence is classical. The regulation corollary assumes closed-loop nonresonance. Bound discovery, nonresonance synthesis, noise, stability, and continuous time are outside the claims.

## Declaration statements and proofs

All names below are in `Becoming.LearnedInternalModel`. The shared Lean context is

```lean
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
```

### G1 · Controller augmentation

```lean
def augmentStep (M : Module.End 𝕜 Z) (F : Module.End 𝕜 V) (H : Z →ₗ[𝕜] V) :
    Module.End 𝕜 (Z × V)
```

Definition. Pairs the first component’s step with the sum of the original step and the feed through H.

```lean
def augmentInput (N₀ : Y →ₗ[𝕜] Z) (G : Y →ₗ[𝕜] V) : Y →ₗ[𝕜] (Z × V)
```

Definition. Pairs the two linear input maps on their common error input.

```lean
theorem augment_carries (model : CarriesInternalModel M N₀ S)
    (F : Module.End 𝕜 V) (G : Y →ₗ[𝕜] V) (H : Z →ₗ[𝕜] V) :
    CarriesInternalModel (augmentStep M F H) (augmentInput N₀ G) S
```

Proof. Pulls carrying back along the first projection. Both intertwining identities hold by definition.

```lean
theorem augment_companion_carries (hm : b.Monic) (hd : 0 < b.natDegree) (hs : aeval S b = 0)
    (F : Module.End 𝕜 V) (G : Y →ₗ[𝕜] V) (H : (Fin b.natDegree → Y) →ₗ[𝕜] V) :
    CarriesInternalModel (augmentStep (companionStep b Y) F H)
      (augmentInput (companionInput b hd Y) G) S
```

Proof. Applies augment_carries to the carrying witness from companion_carries.

### G2 · Finite certification

```lean
theorem shift_apply (p : 𝕜[X]) (s : ℕ → U) (t : ℕ) :
    (p ⋆ s) t = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • s (t + i)
```

Proof. Expands polynomial evaluation over the coefficient range and evaluates each shift power at t.

```lean
theorem zero_of_zero_start (hm : a.Monic) {r : ℕ → U} (hr : a ⋆ r = 0)
    (start : ∀ t < a.natDegree, r t = 0) : r = 0
```

Proof. Strong induction kills the lower terms of the recurrence. The monic leading coefficient leaves the current sample.

```lean
def HasBoundedAnnihilator (d : ℕ) (o : ℕ → U) : Prop
```

Definition. Requires a monic shift annihilator with natural degree at most d.

```lean
theorem annihilates_of_check (bound : HasBoundedAnnihilator (𝕜 := 𝕜) d o)
    (b : 𝕜[X]) (check : ∀ t < d, (b ⋆ o) t = 0) : b ⋆ o = 0
```

Proof. Polynomial actions commute, so the bounded annihilator also kills the residual. Its zero start forces it to vanish.

```lean
def recordResidual (b : 𝕜[X]) (hb : b.natDegree ≤ d) (record : Fin (2 * d) → U) (t : Fin d) : U
```

Definition. Sums the weighted samples at t + i. The bounds on t and i put every index strictly below 2 * d.

```lean
theorem recordResidual_eq (hb : b.natDegree ≤ d) (o : ℕ → U) (t : Fin d) :
    recordResidual b hb (fun i => o i) t = (b ⋆ o) t
```

Proof. Reindexes the range sum in shift_apply by Fin (b.natDegree + 1).

```lean
theorem check_eq_of_prefix (hb : b.natDegree ≤ d) {o' : ℕ → U}
    (agree : ∀ n < 2 * d, o n = o' n) (t : ℕ) (ht : t < d) : (b ⋆ o) t = (b ⋆ o') t
```

Proof. The finite records are equal by function extensionality, so recordResidual_eq gives equal residuals.

```lean
theorem exists_least_passing (bound : HasBoundedAnnihilator (𝕜 := 𝕜) d o) :
    ∃ b : 𝕜[X], b.Monic ∧ ∃ hb : b.natDegree ≤ d,
      (∀ t, recordResidual b hb (fun i => o i) t = 0) ∧
      ∀ c : 𝕜[X], c.Monic → ∀ hc : c.natDegree ≤ d,
        (∀ t, recordResidual c hc (fun i => o i) t = 0) → b.natDegree ≤ c.natDegree
```

Proof. The supplied annihilator passes at every tested index. Nat.find selects the least degree with a passing witness.

### G3 · The finite-record wall

```lean
theorem delayed_impulse_wall (b : 𝕜[X]) (hm : b.Monic) (N : ℕ) :
    let o : ℕ → 𝕜 := fun n => if n = N + b.natDegree then 1 else 0
    (∀ t < N, (b ⋆ o) t = 0) ∧ b ⋆ o ≠ 0
```

Proof. Every tested sum misses the impulse. At N only the leading coefficient contributes, giving one.

### G4 · From signal to world

```lean
abbrev orbitOutput (S : Module.End 𝕜 W) (Γ : W →ₗ[𝕜] U) (w : W) (t : ℕ) : U
```

Definition. Applies the linear readout to the world state after t steps.

```lean
theorem shift_orbitOutput (p : 𝕜[X]) :
    p ⋆ orbitOutput S Γ w = orbitOutput S Γ (aeval S p w)
```

Proof. Applies Generates.polynomial_output to signalShift_generates_at separately at every time.

```lean
theorem orbit_annihilates_iff_start (obs : ObservableOnOrbit S Γ w) (p : 𝕜[X]) :
    p ⋆ orbitOutput S Γ w = 0 ↔ aeval S p w = 0
```

Proof. The polynomial image of the start lies in the excited span. Observability detects it from its output, and a zero state gives zero output.

```lean
theorem orbit_annihilates_iff_step (obs : ObservableOnOrbit S Γ w) (span : cyclicSpan S w = ⊤)
    (p : 𝕜[X]) : p ⋆ orbitOutput S Γ w = 0 ↔ aeval S p = 0
```

Proof. Every state is a polynomial image of the start on a spanning orbit. Commutation extends annihilation to each such image.

```lean
theorem minpoly_signal_bound [FiniteDimensional 𝕜 W] (hd : Module.finrank 𝕜 W ≤ d) :
    (minpoly 𝕜 S).Monic ∧ (minpoly 𝕜 S).natDegree ≤ d ∧
      minpoly 𝕜 S ⋆ orbitOutput S Γ w = 0
```

Proof. The minimal polynomial divides the characteristic polynomial, whose degree is the dimension. Its evaluation at S is zero.

### G5 · Finite record to regulation

The next two theorems share these explicit hypotheses and controller maps.

```lean
variable (obs : ObservableOnOrbit S Γ w) (span : cyclicSpan S w = ⊤)
  (bound : HasBoundedAnnihilator (𝕜 := 𝕜) d (orbitOutput S Γ w))
  (hm : b.Monic) (hd : 0 < b.natDegree) (hb : b.natDegree ≤ d)
  (pass : ∀ t, recordResidual b hb (fun i => orbitOutput S Γ w i) t = 0)
  (F : Module.End 𝕜 V) (G : Y →ₗ[𝕜] V) (H : (Fin b.natDegree → Y) →ₗ[𝕜] V)

include obs span bound hm hd hb pass F G H
```

```lean
theorem learned_internal_model :
    aeval S b = 0 ∧ CarriesInternalModel (companionStep b Y) (companionInput b hd Y) S ∧
      CarriesInternalModel (augmentStep (companionStep b Y) F H)
        (augmentInput (companionInput b hd Y) G) S
```

Proof. Converts finite residuals to shift residuals, certifies global annihilation, transfers it to S, and applies the two companion results.

```lean
theorem learned_regulates (A : Module.End 𝕜 P) (B : I →ₗ[𝕜] P) (C : P →ₗ[𝕜] Y)
    (K : ((Fin b.natDegree → Y) × V) →ₗ[𝕜] I) :
    let L : Loop 𝕜 P I Y ((Fin b.natDegree → Y) × V) :=
      ⟨A, B, C, augmentStep (companionStep b Y) F H, augmentInput (companionInput b hd Y) G, K⟩
    Nonresonant (loopStep L) S → ∀ E D, Regulates L S E D
```

Proof. Applies the carrying-to-regulation direction of regulates_all_iff_carries to the augmented controller.

### G6 · The least annihilator

```lean
theorem least_dvd_iff_annihilates (hm : b.Monic) (hb : b ⋆ o = 0)
    (least : ∀ q : 𝕜[X], q.Monic → q ⋆ o = 0 → b.natDegree ≤ q.natDegree) (p : 𝕜[X]) :
    b ∣ p ↔ p ⋆ o = 0
```

Proof. The division remainder also annihilates the signal. A nonzero remainder normalizes to a smaller monic annihilator. Every multiple annihilates by composition.

## Round two

With a supplied degree bound `d`, the first `2 * d` samples determine a monic generator of the
signal’s annihilator ideal. On an observable orbit, the signal detects exactly the polynomials
that annihilate the world step restricted to the excited span, even when that span is proper.

1. **Done.** The delayed-impulse wall now gives the exact residual at the first unchecked time.
2. **Done.** The finite-record witness divides precisely the global annihilators. In
   `least_dvd_iff_annihilates`, the first premise changed from `hm : b.Monic` to `hne : b ≠ 0`.
   The degree comparison still ranges over monic global annihilators. Callers with a monicity
   proof can pass `hm.ne_zero`.
3. **Done.** Added the equivalence on the observable excited span and both unconditional
   implications from world annihilation to signal annihilation.
4. **Done.** The header distinguishes the `d` residual checks from the `2 * d` samples and
   makes monicity and positive degree explicit premises for adding the error-driven companion.
   It also states the generator result, the residual at the wall, and the orbit-span results.

Four theorems were added and two statements changed. The other 19 original statements match
the round-one report. The module now has 25 named source declarations and 36 audited constants.

### New and changed declarations

Here `p ⋆ o` abbreviates `aeval (signalShift 𝕜 _) p o` over the field `𝕜`.

```lean
theorem delayed_impulse_wall (b : 𝕜[X]) (hm : b.Monic) (N : ℕ) :
    let o : ℕ → 𝕜 := fun n => if n = N + b.natDegree then 1 else 0
    (∀ t < N, (b ⋆ o) t = 0) ∧ (b ⋆ o) N = 1 ∧ b ⋆ o ≠ 0
```

Proof. Before `N` every coefficient samples zero. At `N` the impulse selects the monic leading coefficient, so the residual is one and the residual sequence is nonzero.

```lean
theorem least_dvd_iff_annihilates (hne : b ≠ 0) (hb : b ⋆ o = 0)
    (least : ∀ q : 𝕜[X], q.Monic → q ⋆ o = 0 → b.natDegree ≤ q.natDegree) (p : 𝕜[X]) :
    b ∣ p ↔ p ⋆ o = 0
```

Proof. Division by nonzero `b` leaves an annihilating remainder. A nonzero remainder normalizes to a monic annihilator of smaller degree, and every multiple of `b` annihilates by composition.

```lean
theorem exists_passing_generator (bound : HasBoundedAnnihilator (𝕜 := 𝕜) d o) :
    ∃ b : 𝕜[X], b.Monic ∧ ∃ hb : b.natDegree ≤ d,
      (∀ t, recordResidual b hb (fun i => o i) t = 0) ∧ ∀ p : 𝕜[X], b ∣ p ↔ p ⋆ o = 0
```

Proof. The least passing monic annihilates by finite certification. Every bounded global monic annihilator passes, and every one above the bound has larger degree, so `least_dvd_iff_annihilates` applies.

```lean
theorem orbit_annihilates_iff_restrict (obs : ObservableOnOrbit S Γ w) (p : 𝕜[X]) :
    p ⋆ orbitOutput S Γ w = 0 ↔ aeval (S.restrict (cyclicSpan_invariant S w)) p = 0
```

Proof. Composes `orbit_annihilates_iff_start` with the reversed equivalence `aeval_cyclic_restrict_eq_zero_iff`.

```lean
theorem orbit_annihilates_of_start {p : 𝕜[X]} (h : aeval S p w = 0) :
    p ⋆ orbitOutput S Γ w = 0
```

Proof. Rewrites the residual as the observed orbit from `aeval S p w`. Every step and the readout send zero to zero.

```lean
theorem orbit_annihilates_of_step {p : 𝕜[X]} (h : aeval S p = 0) :
    p ⋆ orbitOutput S Γ w = 0
```

Proof. Evaluates the zero endomorphism equality at `w` and applies `orbit_annihilates_of_start`.

### Final audit

`./build.sh l --audit` completed with warnings treated as errors.

```text
== lean LearnedInternalModel (03:55:25)
exit 0 (03:55:39)
== axioms
MODULE LearnedInternalModel constants 36 axioms [Quot.sound, Classical.choice, propext] beyond-standard []
exit 0
```

**Doubts.** No unresolved proof obligations. The generator theorem establishes classical
existence under the supplied bound. Its witness can have degree zero, so positive degree
remains a separate premise of the companion construction.
