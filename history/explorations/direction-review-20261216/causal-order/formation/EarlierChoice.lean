import Essential

/-!
# EarlierChoice: Constructing Universal Pre-Occurrence Irreplaceability from a Prior Diagram

Given a well-founded past diagram `D : Diagram P N` with a legal `R`-run `x`, a new step `d`
wired by `u : P d → N` producing `v`, and a target constructor `a` with nonempty port mask
`W : P a → Prop` and background wiring `b : P a → N` such that `a` accepts `v` on `W` under `x`
yet fails to accept `y q` for every legal `R`-run `y` of `D` and every existing node `q : N`:

- `prior_choice_opening` adjoins `(d, u)` as the fresh maximal node `none` of `U := D.extend d u`
  (with `p := some D.root` and `s := fillInputs W (fun i => some (b i)) none`), producing an
  `Option N`-diagram opening `OpensAfter U R n p a s` with
  `∀ q ≠ n, ¬ PriorAvailable U R n q a s`.
- `essential_of_prior` and `finiteEssential_of_prior` deduce `Essential R` and (via
  `covered_option_of_covered`) `FiniteEssential R` directly from `prior_choice_opening`.
- `earlier_leaf` shows by well-founded induction on `U.Earlier` that from any `p ≠ n` in a
  well-founded diagram with maximal node `n`, descending along prerequisite ports reaches a
  zero-input leaf `q ≠ n` (`P (U.op q) → False`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Adjoining a legal next step `(d, u)` producing `v` as the fresh maximal node `none` of
`D.extend d u` yields an `Option N`-diagram opening `OpensAfter` for `a` along
`fillInputs W (fun i => some (b i)) none` that no earlier node `q ≠ none` can prior-replace,
whenever no legal `R`-run `y` of `D` allows `a` to accept `y q` on `W`. -/
theorem prior_choice_opening {S V N : Type u} {P : S → Type u} {R : Law P V}
    {D : Diagram P N} (hw : WellFounded D.Earlier)
    {a : S} {W : P a → Prop} (hW : ∃ i, W i) (b : P a → N)
    {d : S} (u : P d → N) {x : N → V} (hx : D.Runs R x)
    {v : V} (hv : R d (fun j => x (u j)) v)
    (hok : Accepts R a W (fun i => x (b i)) v)
    (hbad : ∀ y : N → V, D.Runs R y → ∀ q : N,
      ¬ Accepts R a W (fun i => y (b i)) (y q)) :
    ∃ (U : Diagram P (Option N)) (n p : Option N) (s : P a → Option N),
      WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
      ∀ q : Option N, q ≠ n → ¬ PriorAvailable U R n q a s := by
  let U : Diagram P (Option N) := D.extend d u
  let s : P a → Option N := fillInputs W (fun i => some (b i)) none
  have hwU : WellFounded U.Earlier := D.extend_wf d u hw
  rcases hW with ⟨i₀, hi₀⟩
  have hfeas : (U.extend a s).Feasible R := by
    refine (U.extend_feasible_iff a s R).mpr ⟨Diagram.extendVal x v,
      (D.extend_runs d u x v).mpr ⟨hx, hv⟩, ?_⟩
    have harg : (fun i => Diagram.extendVal x v (s i)) =
        fillInputs W (fun i => x (b i)) v :=
      fillInputs_map W (fun i => some (b i)) none (Diagram.extendVal x v)
    rw [harg]
    exact hok
  have hopens : OpensAfter U R none (some D.root) a s :=
    (opensAfter_iff U R none (some D.root) a s hwU).mpr
      ⟨extend_not_earlier_none D d u,
       (by intro hEq; cases hEq),
       ⟨i₀, fillInputs_of_mem hi₀ (fun i => some (b i)) none⟩,
       hfeas⟩
  refine ⟨U, none, some D.root, s, hwU, hopens, ?_⟩
  intro q hq hprior
  cases q with
  | none => exact hq rfl
  | some q =>
    rcases hprior with ⟨y, hy, hz⟩
    have hred : Diagram.redirect s none (some q) =
        fillInputs W (fun i => some (b i)) (some q) :=
      redirect_fillInputs W (fun i => some (b i)) (n := none) (fun _ hEq => by cases hEq) (some q)
    rw [hred, fillInputs_map W (fun i => some (b i)) (some q) y] at hz
    exact hbad (fun m => y (some m)) (fun m => hy (some m) (by intro hEq; cases hEq)) q hz

/-- General construction of `Essential R` from a well-founded prior diagram `D` extended by a
legal step `(d, u)` producing a value `v` that `a` accepts on `W` while no legal `R`-run of `D`
supplies an accepted value at any existing node `q : N`. -/
theorem essential_of_prior {S V N : Type u} {P : S → Type u} {R : Law P V}
    {D : Diagram P N} (hw : WellFounded D.Earlier)
    {a : S} {W : P a → Prop} (hW : ∃ i, W i) (b : P a → N)
    {d : S} (u : P d → N) {x : N → V} (hx : D.Runs R x)
    {v : V} (hv : R d (fun j => x (u j)) v)
    (hok : Accepts R a W (fun i => x (b i)) v)
    (hbad : ∀ y : N → V, D.Runs R y → ∀ q : N,
      ¬ Accepts R a W (fun i => y (b i)) (y q)) :
    Essential R := by
  rcases prior_choice_opening hw hW b u hx hv hok hbad with ⟨U, n, p, s, hwU, hopens, hno⟩
  exact ⟨Option N, U, n, p, a, s, hwU, hopens, hno⟩

/-- Finite-diagram counterpart of `essential_of_prior`: extending a finitely covered (`Covered`)
well-founded diagram `D` preserves finite coverage via `covered_option_of_covered`, yielding
`FiniteEssential R`. -/
theorem finiteEssential_of_prior {S V N : Type u} {P : S → Type u} {R : Law P V}
    {D : Diagram P N} (hw : WellFounded D.Earlier) (hfin : Covered (fun _ : N => True))
    {a : S} {W : P a → Prop} (hW : ∃ i, W i) (b : P a → N)
    {d : S} (u : P d → N) {x : N → V} (hx : D.Runs R x)
    {v : V} (hv : R d (fun j => x (u j)) v)
    (hok : Accepts R a W (fun i => x (b i)) v)
    (hbad : ∀ y : N → V, D.Runs R y → ∀ q : N,
      ¬ Accepts R a W (fun i => y (b i)) (y q)) :
    FiniteEssential R := by
  rcases prior_choice_opening hw hW b u hx hv hok hbad with ⟨U, n, p, s, hwU, hopens, hno⟩
  exact ⟨Option N, U, n, p, a, s, hwU, covered_option_of_covered hfin, hopens, hno⟩

/-- From any node `p ≠ n` in a well-founded diagram `U` with maximal node `n`, descending along
prerequisite ports reaches a zero-input leaf `q ≠ n`. -/
theorem earlier_leaf {S M : Type u} {P : S → Type u} {U : Diagram P M} {n p : M}
    (hw : WellFounded U.Earlier) (hmax : ∀ m, ¬ U.Earlier n m) (hne : p ≠ n) :
    ∃ q, q ≠ n ∧ (P (U.op q) → False) := by
  refine hw.induction (C := fun m => m ≠ n → ∃ q, q ≠ n ∧ (P (U.op q) → False)) p ?_ hne
  intro m ih hmn
  by_cases h : Nonempty (P (U.op m))
  · let i := Classical.choice h
    exact ih (U.src m i) ⟨i, rfl⟩ fun hEq => hmax m ⟨i, hEq⟩
  · exact ⟨m, hmn, fun i => h ⟨i⟩⟩

end Intrinsic.Formation
