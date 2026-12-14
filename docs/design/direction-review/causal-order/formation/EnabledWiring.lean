import JointChange

/-!
# EnabledWiring: Closing All Enabled Wirings vs. Absence of Run-Robust Redirection

When a past formation diagram is allowed to re-select any valid `R`-run rather than staying
locked to a single old run, two distinct closure properties arise for enabled constructors
`Enabled (Possible R)`:

- `ClosedValues R`: there exists a set `X` of reachable values of `R` closed under every
  enabled constructor (on every tuple of inputs in `X`, some output lies in `X`), without
  presupposing `X` is nonempty (any enabled zero-port constructor automatically inhabits `X`).
- `AllWirings R`: every well-founded diagram using only enabled constructors is `R`-feasible.
- `AllExtensions R`: every feasible well-founded diagram remains feasible after adjoining
  any enabled constructor wired arbitrarily to its existing nodes.

Main results:
- `closedValues_iff_allWirings`: `ClosedValues R ↔ AllWirings R`, via `simulation_iff` from
  the single-value enabled-activity law `PUnit.{u + 1}` into `R`.
- `AllWirings.extensions` and `AllExtensions.no_robustChange`: `AllWirings R` implies
  `AllExtensions R`, which in turn rules out `RobustChange R` (neither needs `FinitePorts P`).
- `no_robustChange_iff_allExtensions`: under `FinitePorts P`, absence of run-robust
  redirection effects (`¬ RobustChange R`) is equivalent to `AllExtensions R`, via
  `robustChange_iff_catalogue_of_finitePorts`, `lift_to_catalogue`, and `Diagram.run_pullback`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

private def enabledLaw (R : Law P V) : Law P PUnit.{u + 1} :=
  fun a _ _ => Enabled (Possible R) a

private theorem feasible_enabledLaw_iff (R : Law P V) {M : Type u} (D : Diagram P M) :
    D.Feasible (enabledLaw R) ↔ ∀ m, Enabled (Possible R) (D.op m) := by
  constructor
  · rintro ⟨_, hx⟩ m
    exact hx m
  · intro hen
    exact ⟨fun _ => PUnit.unit, fun m => hen m⟩

private theorem reachableValue_step {R : Law P V} {a : S} {g : P a → V} {w : V}
    (hR : R a g w) (hg : ∀ i, ReachableValue R (g i)) : ReachableValue R w := by
  rcases Classical.axiomOfChoice (fun i => (reachableValue_iff R (g i)).mp (hg i)) with ⟨ts, hts⟩
  exact (reachableValue_iff R w).mpr ⟨.node a ts, (builds_node R a ts w).mpr ⟨g, hR, hts⟩⟩

/-- Every node of a feasible well-founded diagram under `R` uses a constructor enabled under
`Possible R`. -/
theorem enabled_op_of_feasible {R : Law P V} {M : Type u} {D : Diagram P M}
    (hw : WellFounded D.Earlier) (hfeas : D.Feasible R) (m : M) :
    Enabled (Possible R) (D.op m) := by
  rcases D.unfolds_iff.mpr hw with ⟨t, ht⟩
  rcases hfeas with ⟨x, hx⟩
  have hbuild : Builds R (t m) (x m) := D.runs_builds ht hx m
  rw [ht m] at hbuild
  exact ⟨fun i => t (D.src m i), x m, hbuild⟩

/-- There exists a set `X` of reachable values of `R` closed under every enabled constructor:
whenever `a` is enabled under `Possible R` and every port receives a value in `X`, `R` permits
at least one output value still in `X`. Nonemptiness of `X` is not presupposed. -/
def ClosedValues (R : Law P V) : Prop :=
  ∃ X : V → Prop, (∀ v, X v → ReachableValue R v) ∧
    ∀ a, Enabled (Possible R) a → ∀ g : P a → V, (∀ i, X (g i)) → ∃ w, R a g w ∧ X w

/-- Every well-founded diagram whose nodes only use enabled constructors is feasible under `R`. -/
def AllWirings (R : Law P V) : Prop :=
  ∀ (M : Type u) (D : Diagram P M), WellFounded D.Earlier →
    (∀ m, Enabled (Possible R) (D.op m)) → D.Feasible R

/-- Every feasible well-founded diagram remains feasible when extended by any enabled
constructor wired arbitrarily to existing nodes. -/
def AllExtensions (R : Law P V) : Prop :=
  ∀ (M : Type u) (D : Diagram P M), WellFounded D.Earlier → D.Feasible R →
    ∀ a, Enabled (Possible R) a → ∀ s : P a → M, (D.extend a s).Feasible R

/-- Feasibility of every well-founded diagram built from enabled constructors is equivalent
to the existence of a set of reachable values closed under all enabled constructors. -/
theorem closedValues_iff_allWirings (R : Law P V) : ClosedValues R ↔ AllWirings R := by
  constructor
  · rintro ⟨X, _, hclosed⟩ M D hw hen
    have hsim : Simulates (enabledLaw R) R (fun _ v => X v) :=
      fun a _ g _ ha hB => hclosed a ha g hB
    exact (simulation_iff (enabledLaw R) R).mp ⟨fun _ v => X v, hsim⟩ M D hw
      ((feasible_enabledLaw_iff R D).mpr hen)
  · intro hall
    have hpres :
        ∀ (M : Type u) (D : Diagram P M),
          WellFounded D.Earlier → D.Feasible (enabledLaw R) → D.Feasible R :=
      fun M D hw hfeas => hall M D hw ((feasible_enabledLaw_iff R D).mp hfeas)
    rcases (simulation_iff (enabledLaw R) R).mpr hpres with ⟨B, hB⟩
    refine ⟨fun v => B PUnit.unit v ∧ ReachableValue R v, fun _ hv => hv.2, ?_⟩
    intro a ha g hg
    rcases hB a (fun _ => PUnit.unit) g PUnit.unit ha (fun i => (hg i).1) with ⟨w, hR, hBw⟩
    exact ⟨w, hR, hBw, reachableValue_step hR (fun i => (hg i).2)⟩

/-- If every well-founded diagram using enabled constructors is feasible, then every feasible
well-founded diagram admits arbitrary one-step extensions by enabled constructors. -/
theorem AllWirings.extensions {R : Law P V} (h : AllWirings R) : AllExtensions R := by
  intro M D hw hfeas a ha s
  apply h (Option M) (D.extend a s) (D.extend_wf a s hw)
  intro m
  cases m with
  | none => exact ha
  | some n => exact enabled_op_of_feasible hw hfeas n

/-- If every feasible well-founded diagram admits arbitrary extensions by enabled constructors,
then no run-robust redirection effect can occur (without needing `FinitePorts P`). -/
theorem AllExtensions.no_robustChange {R : Law P V} (h : AllExtensions R) : ¬ RobustChange R := by
  rintro ⟨M, U, n, p, a, s, hw, _, _, _, hfeas, hnfeas⟩
  have hU : U.Feasible R := by
    rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  have ha : Enabled (Possible R) a :=
    enabled_op_of_feasible (U.extend_wf a s hw) hfeas none
  exact hnfeas (h M U hw hU a ha (Diagram.redirect s n p))

/-- Under finite ports, the absence of run-robust redirection effects is equivalent to arbitrary
one-step extensibility of feasible well-founded diagrams by enabled constructors. -/
theorem no_robustChange_iff_allExtensions (R : Law P V) (hp : FinitePorts P) :
    (¬ RobustChange R) ↔ AllExtensions R := by
  constructor
  · intro hno M D hw hfeas a ha s
    rcases hfeas with ⟨x, hx⟩
    rcases lift_to_catalogue D hw hx with ⟨f, _, hf⟩
    let o : Certificate R := f D.root
    rcases ha with ⟨ts, v, hbuild⟩
    rw [Builds] at hbuild
    rcases hbuild with ⟨g, hR, hkids⟩
    rcases Classical.axiomOfChoice (fun i => certificate_of_builds (hkids i)) with ⟨c, hc⟩
    have hcat_c : ((catalogue o).extend a c).Feasible R := by
      refine ((catalogue o).extend_feasible_iff a c R).mpr ⟨Sigma.fst, catalogue_runs o, v, ?_⟩
      have hcg : (fun i => Sigma.fst (c i)) = g := funext hc
      rw [hcg]
      exact hR
    have hcat_fs : ((catalogue o).extend a (fun i => f (s i))).Feasible R :=
      Classical.byContradiction fun hnfeas =>
        hno ((robustChange_iff_catalogue_of_finitePorts R hp).mpr
          ⟨o, a, c, fun i => f (s i), hcat_c, hnfeas⟩)
    rcases ((catalogue o).extend_feasible_iff a (fun i => f (s i)) R).mp hcat_fs with
      ⟨y, hy, w, hw_a⟩
    exact (D.extend_feasible_iff a s R).mpr
      ⟨fun m => y (f m), D.run_pullback (hf o) hy, w, hw_a⟩
  · exact AllExtensions.no_robustChange

end Intrinsic.Formation
