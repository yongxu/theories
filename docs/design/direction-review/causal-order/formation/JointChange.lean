import GeneratedChange

/-!
# JointChange: Exact Catalogue Criterion for Run-Robust Source Redirection Failure

For an arbitrary (possibly nondeterministic) local formation law `R : Law P V`, this module
characterizes `RobustChange R` purely in terms of `R` and its universal generation diagram
`catalogue o` (quantifying over runs of `catalogue o`, without claiming a decision procedure):

- `CatalogueSplit R`: on `catalogue o`, some constructor `a` has a feasible wiring `f` and an
  infeasible wiring `g` whose differing ports realize only finitely many ordered pairs of
  certificates.
- `redirect_of_wiring_split`: any finite-pair feasibility split on a well-founded diagram `T`
  yields a well-founded one-node extension exhibiting run-robust shared-source redirection failure.
- `robustChange_iff_catalogueSplit`: `RobustChange R ↔ CatalogueSplit R`, handling infinite
  port sets exactly with no determinacy, finiteness, or scheduling assumptions.
- `robustChange_iff_catalogue_of_finitePorts`: under `FinitePorts P`, the finite-pair witness
  is automatic and `RobustChange R` simplifies to an arbitrary feasible/infeasible wiring pair
  on `catalogue o`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- A finite-pair feasibility split on the universal diagram `catalogue o`: some constructor `a`
admits a feasible wiring `f` and an infeasible wiring `g` into `catalogue o` whose differing ports
take only finitely many ordered pairs of certificates. -/
def CatalogueSplit (R : Law P V) : Prop :=
  ∃ (o : Certificate R) (a : S) (f g : P a → Certificate R),
    ((catalogue o).extend a f).Feasible R ∧
    (¬ ((catalogue o).extend a g).Feasible R) ∧
    ∃ l : List (Certificate R × Certificate R), ∀ i, f i ≠ g i → (f i, g i) ∈ l

/-- Any finite-pair feasibility split on a well-founded diagram `T` yields a well-founded
one-node extension exhibiting run-robust shared-source redirection failure. -/
theorem redirect_of_wiring_split {S V M : Type u} {P : S → Type u} {R : Law P V}
    (T : Diagram P M) (hwT : WellFounded T.Earlier) {a : S} {f g : P a → M}
    (hok : (T.extend a f).Feasible R) (hfail : ¬ (T.extend a g).Feasible R)
    (l : List (M × M)) (hl : ∀ i, f i ≠ g i → (f i, g i) ∈ l) :
    ∃ (U : Diagram P (Option M)) (n p : Option M) (s : P a → Option M),
      WellFounded U.Earlier ∧ (∀ m, ¬ U.Earlier n m) ∧ p ≠ n ∧ (∃ i, s i = n) ∧
        (U.extend a s).Feasible R ∧ ¬ (U.extend a (Diagram.redirect s n p)).Feasible R := by
  let K : (P a → M) → Prop := fun k => (T.extend a k).Feasible R
  rcases one_pair_of_finite_pairs (fun _ : M => True) K (f := f) (g := g)
      (fun _ => True.intro) (fun _ => True.intro) hok hfail l hl with
    ⟨F, G, v, w, _, _, hpair, hFok, hGfail⟩
  have hne : ∃ i, F i ≠ G i :=
    Classical.byContradiction fun hno => by
      have hFG : F = G := funext fun i =>
        Classical.byContradiction fun hdiff => hno ⟨i, hdiff⟩
      exact hGfail ((congrArg K hFG).mp hFok)
  rcases (T.extend_feasible_iff a F R).mp hFok with ⟨x, hx, z, hz⟩
  rcases route_pair F G v w hpair hne F w id (fun _ => rfl) rfl with
    ⟨s, huse, hval, hred⟩
  let U : Diagram P (Option M) := T.extend (T.op v) (T.src v)
  have hmapVal : ∀ u : Option M,
      Diagram.extendVal x (x v) u = x (Diagram.extendVal id v u) := by
    intro u
    cases u <;> rfl
  have hxs : (fun i => Diagram.extendVal x (x v) (s i)) = fun i => x (F i) :=
    funext fun i => (hmapVal (s i)).trans (congrArg x (hval i))
  have hred_eq : ∀ i, Diagram.redirect s none (some w) i = some (G i) := fun i =>
    let ⟨m, hm, hmg⟩ := hred i
    hm.trans (congrArg some (hmg : m = G i))
  refine ⟨U, none, some w, s,
    Diagram.extend_wf T (T.op v) (T.src v) hwT,
    extend_not_earlier_none T (T.op v) (T.src v),
    (by intro hEq; cases hEq),
    huse, ?_, ?_⟩
  · refine (U.extend_feasible_iff a s R).mpr ⟨Diagram.extendVal x (x v),
      (Diagram.extend_runs T (T.op v) (T.src v) x (x v)).mpr ⟨hx, hx v⟩, z, ?_⟩
    exact (congrArg (fun k => R a k z) hxs).mpr hz
  · intro hru
    rcases (U.extend_feasible_iff a (Diagram.redirect s none (some w)) R).mp hru with
      ⟨y, hy, z', hz'⟩
    have hfun : (fun i => y (Diagram.redirect s none (some w) i)) = fun i => y (some (G i)) :=
      funext fun i => congrArg y (hred_eq i)
    exact hGfail ((T.extend_feasible_iff a G R).mpr
      ⟨fun m => y (some m), fun m => hy (some m), z',
        (congrArg (fun k => R a k z') hfun).mp hz'⟩)

/-- For any local formation law `R`, run-robust shared-source redirection failure `RobustChange R`
holds if and only if the universal diagram `catalogue o` exhibits a `CatalogueSplit R`. -/
theorem robustChange_iff_catalogueSplit (R : Law P V) : RobustChange R ↔ CatalogueSplit R := by
  constructor
  · rintro ⟨_, U, n, p, a, s, hwf, _, _, _, hfeas, hnfeas⟩
    rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, z, hz⟩
    rcases lift_to_catalogue U hwf hx with ⟨h, hfst, hmap⟩
    refine ⟨h p, a, fun i => h (s i), fun i => h (Diagram.redirect s n p i), ?_, ?_,
      [(h n, h p)], ?_⟩
    · refine ((catalogue (h p)).extend_feasible_iff a (fun i => h (s i)) R).mpr
        ⟨Sigma.fst, catalogue_runs (h p), z, ?_⟩
      exact (congrArg (fun k => R a k z) (funext fun i => hfst (s i))).mpr hz
    · intro hcat
      rcases ((catalogue (h p)).extend_feasible_iff a
        (fun i => h (Diagram.redirect s n p i)) R).mp hcat with ⟨y, hy, w, hw⟩
      exact hnfeas ((U.extend_feasible_iff a (Diagram.redirect s n p) R).mpr
        ⟨fun m => y (h m), U.run_pullback (hmap (h p)) hy, w, hw⟩)
    · intro i hne
      by_cases hsi : s i = n
      · change (h (s i), h (Diagram.redirect s n p i)) ∈ [(h n, h p)]
        rw [Diagram.redirect_eq s p hsi, hsi]
        exact List.Mem.head []
      · exact False.elim (hne (congrArg h (Diagram.redirect_ne s p hsi).symm))
  · rintro ⟨o, a, f, g, hok, hfail, l, hl⟩
    rcases redirect_of_wiring_split (catalogue o) (catalogue_wf o) hok hfail l hl with
      ⟨U, n, p, s, h⟩
    exact ⟨Option (Certificate R), U, n, p, a, s, h⟩

/-- Under finite ports, run-robust shared-source redirection failure coincides with any
feasible/infeasible wiring pair on `catalogue o`. -/
theorem robustChange_iff_catalogue_of_finitePorts (R : Law P V) (hp : FinitePorts P) :
    RobustChange R ↔ ∃ (o : Certificate R) (a : S) (f g : P a → Certificate R),
      ((catalogue o).extend a f).Feasible R ∧ ¬ ((catalogue o).extend a g).Feasible R := by
  rw [robustChange_iff_catalogueSplit R]
  constructor
  · rintro ⟨o, a, f, g, hok, hfail, _⟩
    exact ⟨o, a, f, g, hok, hfail⟩
  · rintro ⟨o, a, f, g, hok, hfail⟩
    rcases hp a with ⟨l, hl⟩
    refine ⟨o, a, f, g, hok, hfail, l.map (fun i => (f i, g i)), ?_⟩
    intro i _
    exact List.mem_map.mpr ⟨i, hl i, rfl⟩

end Intrinsic.Formation
