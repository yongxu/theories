import EssentialBarrier
import JointSimulation

/-!
# FreeValues: Excluding Pre-Supplied Candidates Excludes Their Substitutability Lower Closure

Given a formation law `R : Law P V` over arbitrary `S : Type u` and `P : S → Type u`
(without `Coherent R`, `FinitePorts P`, determinacy, or totality), this module shows that
ruling out a freely supplied candidate pool `X : V → Prop` across all valid `R`-runs of a
well-founded downward-closed cut `A` automatically rules out its entire directional
substitutability lower closure `lower R X`:

- **Directional whole-diagram re-selection:** `Relabels R v w` (and hence `lower R X v`,
  witnessing some `w ∈ X` with `Relabels R v w`) is directional and allows every node of a
  well-founded diagram to re-choose valid `R`-values simultaneously via a single local
  forward simulation `B` (`lower_iff_simulates`).
- **`Simulates.lift_runsOn`:** lifts any local simulation `Simulates R T B` to a nonempty
  downward-closed subset `A` of a well-founded diagram `U`, turning any local `R`-run `x` on
  `A` into a `B`-related `T`-run `y` on `A` using the same simulation `B` throughout `A`.
- **`no_free_lower`:** because `hno` forbids acceptance of `X` under *all* valid `R`-runs
  on `A` (i.e. even after full re-selection of `A`), a single simulation `B` with `B v w`
  (`w ∈ X`) transports any run `y` accepting `v` on `G` to a run `y'` accepting `w` on `G`.
  Using the same `B` on `v` and on all background ports `b i` is essential. This does *not*
  assert immediate in-place rewiring on a fixed run.
- **`essentialBeyond_iff_lower`:** `EssentialBeyond R X` coincides with
  `EssentialBeyond R (lower R X)`.
- **`new_value_not_lower`:** whenever an opening `OpensAfter U R n p a (fillInputs G b n)`
  is realized by a run `x` of `U` while every valid `R`-run of `U \ {n}` blocks all free
  candidates in `X`, the realized value `x n` cannot lie in `lower R X`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {V W S M : Type u} {P : S → Type u}

/-- Any local forward simulation `B` from `R` to `T` lifts every local `R`-run `x` on a
nonempty downward-closed subset `A` of a well-founded diagram `U` to a `T`-run `y` on `A`
related pointwise to `x` by the same relation `B`. -/
theorem Simulates.lift_runsOn {R : Law P V} {T : Law P W} {B : V → W → Prop}
    (hb : Simulates R T B) (U : Diagram P M) (hw : WellFounded U.Earlier)
    {A : M → Prop} (hA : U.Closed A) (hne : ∃ m, A m)
    {x : M → V} (hx : U.RunsOn R A x) :
    ∃ y, U.RunsOn T A y ∧ ∀ m, A m → B (x m) (y m) := by
  rcases hne with ⟨m₀, hm₀⟩
  let r : {m : M // A m} := ⟨m₀, hm₀⟩
  have hx' : (U.restrict hA r).Runs R (fun m => x m.val) := fun m => hx m.val m.property
  rcases hb.lift_run (U.restrict hA r) (U.restrict_wf hA r hw) hx' with ⟨z, hz, hBz⟩
  let y : M → W := fun m =>
    open Classical in if hm : A m then z ⟨m, hm⟩ else z r
  have hy_eq : ∀ (m : M) (hm : A m), y m = z ⟨m, hm⟩ := by
    intro m hm
    unfold y
    rw [dif_pos hm]
  refine ⟨y, ?_, ?_⟩
  · intro m hm
    have hsrc : (fun i => y (U.src m i)) = fun i => z ⟨U.src m i, hA m hm i⟩ :=
      funext fun i => hy_eq (U.src m i) (hA m hm i)
    rw [hsrc, hy_eq m hm]
    exact hz ⟨m, hm⟩
  · intro m hm
    rw [hy_eq m hm]
    exact hBz ⟨m, hm⟩

/-- If every valid `R`-run on a nonempty downward-closed cut `A` of a well-founded diagram `U`
prevents constructor `a` from accepting any freely supplied value in `X` on the port mask
`G` (with background wiring `b` inside `A`), then every valid `R`-run on `A` also prevents
`a` from accepting any value in `lower R X`. Because `Relabels R` is directional and permits
re-selecting the entire diagram `A` via a single simulation `B`, this relies on `hno`
forbidding acceptance across full re-selection of `A`, not on fixed-run in-place rewiring. -/
theorem no_free_lower {U : Diagram P M} {R : Law P V} {a : S} {A : M → Prop}
    {G : P a → Prop} {b : P a → M} {X : V → Prop}
    (hw : WellFounded U.Earlier) (hA : U.Closed A) (hne : ∃ m, A m) (hb : ∀ i, A (b i))
    (hno : ∀ y : M → V, U.RunsOn R A y → ∀ v, X v → ¬ Accepts R a G (fun i => y (b i)) v) :
    ∀ y : M → V, U.RunsOn R A y → ∀ v, lower R X v → ¬ Accepts R a G (fun i => y (b i)) v := by
  intro y hy v hv hacc
  rcases (lower_iff_simulates R X v).mp hv with ⟨w, hwX, B, hB, hBvw⟩
  rcases hB.lift_runsOn U hw hA hne hy with ⟨y', hy', hBy⟩
  rcases hacc with ⟨u, hu⟩
  have hinputs : ∀ i : P a,
      B (fillInputs G (fun j => y (b j)) v i) (fillInputs G (fun j => y' (b j)) w i) := by
    intro i
    rcases Classical.em (G i) with hi | hi
    · rw [fillInputs_of_mem hi (fun j => y (b j)) v,
          fillInputs_of_mem hi (fun j => y' (b j)) w]
      exact hBvw
    · rw [fillInputs_of_not_mem hi (fun j => y (b j)) v,
          fillInputs_of_not_mem hi (fun j => y' (b j)) w]
      exact hBy (b i) (hb i)
  rcases hB a (fillInputs G (fun i => y (b i)) v) (fillInputs G (fun i => y' (b i)) w)
      u hu hinputs with ⟨u', hu', _⟩
  exact hno y' hy' w hwX ⟨u', hu'⟩

private theorem closed_ne_of_opensAfter {U : Diagram P M} {R : Law P V} {n p : M} {a : S}
    {s : P a → M} (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s) :
    U.Closed (fun m => m ≠ n) ∧ ∃ m, m ≠ n := by
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, hpn, _, _⟩
  exact ⟨fun m _ i hEq => hmax m ⟨i, hEq⟩, ⟨p, hpn⟩⟩

/-- Excluding a freely supplied pool `X` in `EssentialBeyond R X` is equivalent to excluding
its entire directional substitutability lower closure `lower R X`, without assuming
`Coherent R` or `FinitePorts P`. -/
theorem essentialBeyond_iff_lower (R : Law P V) (X : V → Prop) :
    EssentialBeyond R X ↔ EssentialBeyond R (lower R X) := by
  constructor
  · rintro ⟨N, U, n, p, a, G, b, hw, hG, hb, hopens, hno⟩
    rcases closed_ne_of_opensAfter hw hopens with ⟨hclosed, hne⟩
    have hnoX : ∀ y : N → V, U.RunsOn R (fun m => m ≠ n) y →
        ∀ v, X v → ¬ Accepts R a G (fun i => y (b i)) v :=
      fun y hy v hvX => hno y hy v (Or.inl hvX)
    have hnoLow : ∀ y : N → V, U.RunsOn R (fun m => m ≠ n) y →
        ∀ v, lower R X v → ¬ Accepts R a G (fun i => y (b i)) v :=
      no_free_lower hw hclosed hne hb hnoX
    refine ⟨N, U, n, p, a, G, b, hw, hG, hb, hopens, fun y hy v hv => ?_⟩
    cases hv with
    | inl hvLow => exact hnoLow y hy v hvLow
    | inr hvq => exact hno y hy v (Or.inr hvq)
  · intro h
    exact h.antitone fun v hv => ⟨v, hv, relabels_refl R v⟩

/-- For an opening `OpensAfter U R n p a (fillInputs G b n)` realized by an `R`-run `x` of
`U`, if every valid `R`-run on `U \ {n}` blocks all freely supplied candidates in `X` on the
mask `G` (even under full re-selection of `U \ {n}`), then `x n` cannot belong to
`lower R X`. No `Coherent R`, `FinitePorts P`, or old-node rejection hypothesis is needed. -/
theorem new_value_not_lower {U : Diagram P M} {R : Law P V} {n p : M} {a : S}
    {G : P a → Prop} {b : P a → M} {X : V → Prop} {x : M → V}
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a (fillInputs G b n))
    (hb : ∀ i, b i ≠ n)
    (hno : ∀ y : M → V, U.RunsOn R (fun m => m ≠ n) y →
      ∀ v, X v → ¬ Accepts R a G (fun i => y (b i)) v)
    (hx : U.Runs R x) (hok : ∃ w, R a (fun i => x (fillInputs G b n i)) w) :
    ¬ lower R X (x n) := by
  intro hlow
  rcases closed_ne_of_opensAfter hw ho with ⟨hclosed, hne⟩
  have hacc : Accepts R a G (fun i => x (b i)) (x n) := by
    rcases hok with ⟨w, hw'⟩
    rw [fillInputs_map G b n x] at hw'
    exact ⟨w, hw'⟩
  exact no_free_lower hw hclosed hne hb hno x (fun m _ => hx m) (x n) hlow hacc

end Intrinsic.Formation
