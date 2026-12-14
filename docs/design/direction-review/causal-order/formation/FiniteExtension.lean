import FinitePrior

/-!
# FiniteExtension: Finite-Diagram Characterization of Absence of Finite Robust Change

For an arbitrary (possibly partial and nondeterministic) local formation law `R : Law P V`
with finite constructor ports (`FinitePorts P`) — without assuming `FiniteOutputs R`,
determinacy, totality, rootedness, or inhabitedness of `V` — this module proves that the
absence of finite-diagram run-robust redirection failure (`¬ FiniteRobustChange R`) is
equivalent both to arbitrary one-step extension of feasible finite well-founded diagrams by
enabled activities (`AllFiniteExtensions R`) and to joint feasibility of every finite
well-founded diagram built solely from enabled activities (`AllFiniteWirings R`):

- `AllFiniteWirings.no_finiteRobustChange`: if every finitely covered well-founded diagram
  using only enabled activities is feasible under `R`, then no `FiniteRobustChange R` can
  occur (without needing `FinitePorts P`).
- `no_finiteRobustChange_iff_allFiniteExtensions`: under `FinitePorts P`,
  `(¬ FiniteRobustChange R) ↔ AllFiniteExtensions R`, by lifting any feasible finitely
  covered diagram `D` into `catalogue o`, restricting to a finitely covered downward-closed
  subdiagram `T0` covering `f(D)` and the port-certificate inputs `c(P a)` via
  `finite_closed_cover_gen`, ruling out a wiring split via `redirect_of_wiring_split`, and
  pulling back the resulting run along `f` via `Diagram.run_pullback_on`.
- `no_finiteRobustChange_iff_allFiniteWirings`: combining `AllFiniteExtensions.finiteWirings`
  with the preceding results yields `(¬ FiniteRobustChange R) ↔ AllFiniteWirings R` under
  `FinitePorts P`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V : Type u} {P : S → Type u}

/-- If every finitely covered well-founded diagram built from enabled activities is feasible
under `R`, then no finite-diagram run-robust redirection failure can occur (without needing
`FinitePorts P` or `FiniteOutputs R`). -/
theorem AllFiniteWirings.no_finiteRobustChange {R : Law P V} (h : AllFiniteWirings R) :
    ¬ FiniteRobustChange R := by
  rintro ⟨M, U, n, p, a, s, hw, hcov, hopens, hnotfeas⟩
  rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨_, _, _, hfeas⟩
  have hwf_orig : WellFounded (U.extend a s).Earlier := U.extend_wf a s hw
  have hen : ∀ m : Option M,
      Enabled (Possible R) ((U.extend a (Diagram.redirect s n p)).op m) := by
    intro m
    cases m with
    | none => exact enabled_op_of_feasible hwf_orig hfeas none
    | some k => exact enabled_op_of_feasible hwf_orig hfeas (some k)
  exact hnotfeas (h (Option M) (U.extend a (Diagram.redirect s n p))
    (U.extend_wf a (Diagram.redirect s n p) hw)
    (covered_option_of_covered hcov) hen)

/-- Under finite ports (`FinitePorts P`), without assuming finite outputs (`FiniteOutputs R`),
the absence of finite-diagram run-robust redirection failure is equivalent to arbitrary
one-step extensibility of feasible finitely covered well-founded diagrams by enabled
activities (`AllFiniteExtensions R`). -/
theorem no_finiteRobustChange_iff_allFiniteExtensions (R : Law P V) (hp : FinitePorts P) :
    (¬ FiniteRobustChange R) ↔ AllFiniteExtensions R := by
  constructor
  · intro hno M D hw hcov hfeas a ha s
    rcases hcov with ⟨lD, hlD⟩
    rcases hfeas with ⟨x, hx⟩
    rcases lift_to_catalogue D hw hx with ⟨f, _, hf⟩
    let o : Certificate R := f D.root
    rcases ha with ⟨ts, v, hbuild⟩
    rw [Builds] at hbuild
    rcases hbuild with ⟨g, hR, hkids⟩
    rcases Classical.axiomOfChoice (fun i => certificate_of_builds (hkids i)) with ⟨c, hc⟩
    rcases hp a with ⟨lP, hlP⟩
    rcases finite_closed_cover_gen hp (catalogue o) (catalogue_wf o)
        (lD.map f ++ lP.map c) with ⟨A, hAcl, hAcov, hAmem⟩
    have hAf : ∀ m : M, A (f m) := fun m =>
      hAmem (f m) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m, hlD m True.intro, rfl⟩)))
    have hAc : ∀ i : P a, A (c i) := fun i =>
      hAmem (c i) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, hlP i, rfl⟩)))
    let r0 : {k : Certificate R // A k} := ⟨o, hAf D.root⟩
    let T0 : Diagram P {k : Certificate R // A k} := (catalogue o).restrict hAcl r0
    have hwT0 : WellFounded T0.Earlier := (catalogue o).restrict_wf hAcl r0 (catalogue_wf o)
    have hcovT0 : Covered (fun _ : {k : Certificate R // A k} => True) :=
      covered_subtype hAcov r0
    let c' : P a → {k : Certificate R // A k} := fun i => ⟨c i, hAc i⟩
    let fs' : P a → {k : Certificate R // A k} := fun i => ⟨f (s i), hAf (s i)⟩
    have hT0_c : (T0.extend a c').Feasible R :=
      (T0.extend_feasible_iff a c' R).mpr
        ⟨fun k => k.val.1, fun k => catalogue_runs o k.val, v,
          (congrArg (fun k => R a k v) (funext hc)).mpr hR⟩
    have hT0_fs : (T0.extend a fs').Feasible R := by
      apply Classical.byContradiction
      intro hnfeas
      rcases redirect_of_wiring_split T0 hwT0 hT0_c hnfeas
          (lP.map (fun i => (c' i, fs' i)))
          (fun i _ => List.mem_map.mpr ⟨i, hlP i, rfl⟩) with
        ⟨U, n, p, sU, hwU, hmax, hpn, huse, hokU, hfailU⟩
      exact hno ⟨Option {k : Certificate R // A k}, U, n, p, a, sU,
        hwU, covered_option_of_covered hcovT0,
        (opensAfter_iff U R n p a sU hwU).mpr ⟨hmax, hpn, huse, hokU⟩,
        hfailU⟩
    rcases (T0.extend_feasible_iff a fs' R).mp hT0_fs with ⟨y, hy, w, hw_a⟩
    let y1 : Certificate R → V := fun k =>
      open Classical in if h : A k then y ⟨k, h⟩ else k.1
    have hy1_eq : ∀ {k : Certificate R} (hk : A k), y1 k = y ⟨k, hk⟩ := by
      intro k hk
      unfold y1
      rw [dif_pos hk]
    have hy1_runs : (catalogue o).RunsOn R A y1 := by
      intro k hk
      have hsrc : (fun i => y1 ((catalogue o).src k i)) =
          fun i => y ⟨(catalogue o).src k i, hAcl k hk i⟩ :=
        funext fun i => hy1_eq (hAcl k hk i)
      rw [hsrc, hy1_eq hk]
      exact hy ⟨k, hk⟩
    refine (D.extend_feasible_iff a s R).mpr
      ⟨fun m => y1 (f m), D.run_pullback_on (hf o) hy1_runs hAf, w, ?_⟩
    exact (congrArg (fun k => R a k w) (funext fun i => hy1_eq (hAf (s i)))).mpr hw_a
  · intro h
    exact AllFiniteWirings.no_finiteRobustChange (AllFiniteExtensions.finiteWirings h)

/-- Under finite ports (`FinitePorts P`), without assuming finite outputs (`FiniteOutputs R`),
the absence of finite-diagram run-robust redirection failure is equivalent to joint feasibility
of every finitely covered well-founded diagram built from enabled activities
(`AllFiniteWirings R`). -/
theorem no_finiteRobustChange_iff_allFiniteWirings (R : Law P V) (hp : FinitePorts P) :
    (¬ FiniteRobustChange R) ↔ AllFiniteWirings R :=
  ⟨fun hno => AllFiniteExtensions.finiteWirings
      ((no_finiteRobustChange_iff_allFiniteExtensions R hp).mp hno),
   AllFiniteWirings.no_finiteRobustChange⟩

end Intrinsic.Formation
