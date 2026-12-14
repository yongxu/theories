import Wiring

/-!
# Catalogue: Universal Well-Founded Diagram of Realizing Witnesses

Given a source formation law `R : Law P V`, this module builds a single universal
well-founded diagram `catalogue o : Diagram P (Certificate R)` whose nodes are all
well-founded generation witnesses of `R` itself.

- Every actual bottom-up witness of `R` (recording a constructor `a`, its realized
  output `v : V`, the local step `R a g v`, and its prerequisite witnesses) is its
  own node in `catalogue o`; the diagram's `op` retains only the constructor `a`,
  forgetting the internal values `V`.
- No success/failure labels, external readouts, clocks, single-root reachability,
  or reductions tailored to a target law `T` are presupposed; the designated `root`
  `o : Certificate R` is an arbitrary witness needed only to inhabit `Diagram.root`
  and plays no observational role.
- `catalogue o` carries the canonical `R`-run `Sigma.fst` (`catalogue_runs`), is
  feasible under `R` (`catalogue_feasible`) and well-founded (`catalogue_wf`), and
  every `R`-feasible well-founded diagram `D` (with arbitrary sharing, reconvergence,
  or multiple terminals, at the same universe `Type u`) admits a wiring morphism
  into `catalogue o` (`mapsTo_catalogue`).
- Consequently, checking whether every `R`-feasible well-founded diagram is also
  `T`-feasible reduces to checking feasibility of the single diagram `catalogue o`
  under `T` (`catalogue_iff`), which in particular implies tree-level possibility
  inclusion (`possible_of_catalogue`).
- Eliminating the quantification over all well-founded diagrams altogether,
  directed lifting of well-founded `R`-runs to `T`-runs under a parameterized
  pointwise correspondence `C h` (`ok h`) is equivalent to the existence of a local
  forward simulation relation `B : V → W → Prop` contained in `C h` (`Simulates`,
  `Simulates.lift_run`, `simulation_under_iff`), specializing directly to
  feasibility preservation (`simulation_iff`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Well-founded generation witness for `R` realizing value `v : V`: records the
applied constructor `a`, prerequisite values `g`, local legality `R a g v`, and
prerequisite witnesses, with no external readout or target-dependent pruning. -/
private inductive CertAt {S : Type u} {P : S → Type u} {V : Type u}
    (R : Law P V) : V → Type u where
  | mk (a : S) (g : P a → V) (v : V) (ok : R a g v)
      (kids : ∀ i : P a, CertAt R (g i)) : CertAt R v

variable {S : Type u} {P : S → Type u} {V W N : Type u}

/-- A realization certificate of `R`: a value `v : V` paired with a well-founded
witness of how `R` generates `v`. Each actual generation witness is a distinct node
of `catalogue`. -/
abbrev Certificate (R : Law P V) : Type u :=
  Σ v : V, CertAt R v

private def certAtOp {R : Law P V} {v : V} (c : CertAt R v) : S :=
  CertAt.casesOn (motive := fun _ _ => S) c (fun a _ _ _ _ => a)

private def certAtSrc {R : Law P V} {v : V} (c : CertAt R v) : P (certAtOp c) → Certificate R :=
  CertAt.casesOn (motive := fun _ t => P (certAtOp t) → Certificate R) c
    (fun _ g _ _ kids i => ⟨g i, kids i⟩)

private noncomputable def certAtTree {R : Law P V} {v : V} (c : CertAt R v) : Tree P :=
  CertAt.rec (motive := fun _ _ => Tree P) (fun a _ _ _ _ ih => .node a ih) c

/-- Zero-input witness certifying spontaneous formation at a portless constructor. -/
def originCert {R : Law P V} {a : S} (ha : P a → False) {x : V}
    (hx : R a (fun i => False.elim (ha i)) x) : Certificate R :=
  ⟨x, .mk a (fun i => False.elim (ha i)) x hx (fun i => False.elim (ha i))⟩

/-- The universal diagram of `R`: every well-founded generation witness of `R` is a
node, wired to its immediate sub-witnesses and exposing only its constructor `op`.
The designated `root` `o` merely inhabits `Diagram.root` and is not observed. -/
def catalogue {R : Law P V} (o : Certificate R) : Diagram P (Certificate R) where
  root := o
  op := fun c => certAtOp c.2
  src := fun c => certAtSrc c.2

/-- Reading off each witness's own value gives a canonical `R`-run on `catalogue o`. -/
theorem catalogue_runs {R : Law P V} (o : Certificate R) : (catalogue o).Runs R Sigma.fst :=
  fun c =>
    CertAt.casesOn
      (motive := fun v t => R (certAtOp t) (fun i => (certAtSrc t i).1) v)
      c.2 (fun _ _ _ ok _ => ok)

/-- The catalogue of `R` is realized under `R` by reading off each witness's own value. -/
theorem catalogue_feasible {R : Law P V} (o : Certificate R) : (catalogue o).Feasible R :=
  ⟨Sigma.fst, catalogue_runs o⟩

private theorem catalogue_unfolds {R : Law P V} (o : Certificate R) :
    (catalogue o).Unfolds (fun c => certAtTree c.2) := fun c =>
  CertAt.casesOn
    (motive := fun _ t =>
      certAtTree t = .node (certAtOp t) (fun i => certAtTree (certAtSrc t i).2))
    c.2 (fun _ _ _ _ _ => rfl)

/-- Erasing recorded values unfolds every certificate to its formation tree, so the
prerequisite relation of `catalogue o` is well-founded. -/
theorem catalogue_wf {R : Law P V} (o : Certificate R) : WellFounded (catalogue o).Earlier :=
  (catalogue o).unfolds_iff.mp ⟨fun c => certAtTree c.2, catalogue_unfolds o⟩

/-- Every `R`-run `x` on a well-founded diagram `D` lifts to a certificate assignment
`f : N → Certificate R` projecting back to `x` pointwise and forming a wiring morphism
into `catalogue o` for every root choice `o`. -/
theorem lift_to_catalogue {R : Law P V} (D : Diagram P N) (hw : WellFounded D.Earlier)
    {x : N → V} (hx : D.Runs R x) :
    ∃ f : N → Certificate R, (∀ n, (f n).1 = x n) ∧
      ∀ o : Certificate R, D.Runs (catalogue o).incidence f := by
  let step : ∀ n, (∀ m, D.Earlier m n → CertAt R (x m)) → CertAt R (x n) :=
    fun n rec =>
      .mk (D.op n) (fun i => x (D.src n i)) (x n) (hx n)
        (fun i => rec (D.src n i) ⟨i, rfl⟩)
  let c : ∀ n, CertAt R (x n) := hw.fix step
  refine ⟨fun n => ⟨x n, c n⟩, fun _ => rfl, fun _ n => ?_⟩
  have hn : c n = step n (fun m _ => c m) := WellFounded.fix_eq hw step n
  exact (congrArg
    (fun z : CertAt R (x n) => (⟨certAtOp z, certAtSrc z⟩ : Σ b, P b → Certificate R))
    hn).symm

/-- Every well-founded diagram feasible under `R` maps homomorphically into `catalogue o`
by lifting a witnessing `R`-run via `lift_to_catalogue`. -/
theorem mapsTo_catalogue {R : Law P V} (o : Certificate R) (D : Diagram P N)
    (hw : WellFounded D.Earlier) (h : D.Feasible R) : D.MapsTo (catalogue o) := by
  rcases h with ⟨x, hx⟩
  rcases lift_to_catalogue D hw hx with ⟨f, _, hf⟩
  exact ⟨f, hf o⟩

/-- Universal reduction theorem: `T` realizes every well-founded `R`-feasible diagram
(across all node types in `Type u`, without rootedness or no-sharing assumptions) if
and only if `T` realizes the single universal diagram `catalogue o`. -/
theorem catalogue_iff {R : Law P V} (o : Certificate R) (T : Law P W) :
    (catalogue o).Feasible T ↔
      ∀ (N : Type u) (D : Diagram P N), WellFounded D.Earlier → D.Feasible R → D.Feasible T := by
  constructor
  · intro hT M D hw hR
    exact D.feasible_of_mapsTo (mapsTo_catalogue o D hw hR) hT
  · intro hall
    exact hall (Certificate R) (catalogue o) (catalogue_wf o) (catalogue_feasible o)

private theorem exists_certAt_of_builds {R : Law P V} {t : Tree P} {v : V}
    (hb : Builds R t v) : ∃ c : CertAt R v, certAtTree c = t := by
  induction t generalizing v with
  | node a f ih =>
    rw [Builds] at hb
    rcases hb with ⟨g, hR, hkids⟩
    have hch : ∀ i, ∃ c : CertAt R (g i), certAtTree c = f i :=
      fun i => ih i (hkids i)
    rcases Classical.axiomOfChoice hch with ⟨kids, htrees⟩
    refine ⟨.mk a g v hR kids, ?_⟩
    show Tree.node a (fun i => certAtTree (kids i)) = Tree.node a f
    exact congrArg (Tree.node a) (funext htrees)

/-- Every value `v` built by `R` along some formation tree `t` admits a realization
certificate `c : Certificate R` with `c.1 = v`. -/
theorem certificate_of_builds {R : Law P V} {t : Tree P} {v : V}
    (hb : Builds R t v) : ∃ c : Certificate R, c.1 = v := by
  rcases exists_certAt_of_builds hb with ⟨c, _⟩
  exact ⟨⟨v, c⟩, rfl⟩

/-- Feasibility of `catalogue o` under `T` transfers tree-level possibility from `R` to `T`. -/
theorem possible_of_catalogue {R : Law P V} {o : Certificate R} {T : Law P W}
    (h : (catalogue o).Feasible T) {t : Tree P} (ht : Possible R t) : Possible T t := by
  rcases h with ⟨w, hw⟩
  rcases ht with ⟨v, hb⟩
  rcases exists_certAt_of_builds hb with ⟨c, hct⟩
  have hbuild : Builds T (certAtTree c) (w ⟨v, c⟩) :=
    (catalogue o).runs_builds (catalogue_unfolds o) hw ⟨v, c⟩
  rw [hct] at hbuild
  exact ⟨w ⟨v, c⟩, hbuild⟩

/-- Local forward simulation relation `B : V → W → Prop` from `R` to `T`:
`B` may be partial and multi-valued (neither a total nor a single-valued function).
Every constructor `a` — including portless constructors with empty input `P a` —
and every pointwise `B`-related combination of inputs `(f, g)` is universally
quantified: whenever `R a f v` holds and `∀ i, B (f i) (g i)`, `T` can realize
some `w : W` with `T a g w` and `B v w`. -/
def Simulates (R : Law P V) (T : Law P W) (B : V → W → Prop) : Prop :=
  ∀ (a : S) (f : P a → V) (g : P a → W) (v : V),
    R a f v → (∀ i, B (f i) (g i)) → ∃ w, T a g w ∧ B v w

/-- Any local forward simulation `B` from `R` to `T` lifts every `R`-run on a
well-founded diagram to a `B`-related `T`-run, without assuming `W` is inhabited. -/
theorem Simulates.lift_run {R : Law P V} {T : Law P W} {B : V → W → Prop}
    (hb : Simulates R T B) (D : Diagram P N) (hw : WellFounded D.Earlier)
    {f : N → V} (hf : D.Runs R f) : ∃ g, D.Runs T g ∧ ∀ n, B (f n) (g n) := by
  let F : N → Type u := fun n => { w : W // B (f n) w }
  have hstep : ∀ n (rec : ∀ m, D.Earlier m n → F m),
      ∃ w, T (D.op n) (fun i => (rec (D.src n i) ⟨i, rfl⟩).val) w ∧ B (f n) w :=
    fun n rec =>
      hb (D.op n) (fun i => f (D.src n i))
        (fun i => (rec (D.src n i) ⟨i, rfl⟩).val) (f n) (hf n)
        (fun i => (rec (D.src n i) ⟨i, rfl⟩).property)
  let step : ∀ n, (∀ m, D.Earlier m n → F m) → F n := fun n rec =>
    ⟨Classical.choose (hstep n rec), (Classical.choose_spec (hstep n rec)).2⟩
  let val : ∀ n, F n := hw.fix step
  refine ⟨fun n => (val n).val, ?_, fun n => (val n).property⟩
  intro n
  have hval : (val n).val = Classical.choose (hstep n (fun m _ => val m)) :=
    congrArg Subtype.val (WellFounded.fix_eq hw step n)
  exact (congrArg (T (D.op n) (fun i => (val (D.src n i)).val)) hval).mpr
    (Classical.choose_spec (hstep n (fun m _ => val m))).1

/-- Parameterized local characterization of well-founded run lifting: given a family
of local correspondence conditions `C h : V → W → Prop` indexed by `h : H` with
`ok h` (assumed inhabited via `base`), every well-founded `R`-run lifts to a
`T`-run pointwise satisfying `C h` for some `ok h` if and only if some `ok h`
admits a local forward simulation relation `B : V → W → Prop` from `R` to `T`
contained in `C h`. -/
theorem simulation_under_iff (R : Law P V) (T : Law P W) {H : Type u}
    (ok : H → Prop) (C : H → V → W → Prop) (base : ∃ h, ok h) :
    (∃ h, ok h ∧ ∃ B, Simulates R T B ∧ ∀ v w, B v w → C h v w) ↔
      ∀ (M : Type u) (D : Diagram P M), WellFounded D.Earlier →
        ∀ f, D.Runs R f → ∃ h, ok h ∧ ∃ g, D.Runs T g ∧ ∀ n, C h (f n) (g n) := by
  constructor
  · rintro ⟨h, hok, B, hB, hBC⟩ M D hw f hf
    rcases hB.lift_run D hw hf with ⟨g, hg, hfg⟩
    exact ⟨h, hok, g, hg, fun n => hBC (f n) (g n) (hfg n)⟩
  · intro hrun
    have hall :
        ∃ h, ok h ∧
          ∃ F : Certificate R → W,
            (∀ c : Certificate R, T (certAtOp c.2) (fun i => F (certAtSrc c.2 i)) (F c)) ∧
            ∀ c : Certificate R, C h c.1 (F c) := by
      cases Classical.em (Nonempty (Certificate R)) with
      | inl hne =>
        rcases hne with ⟨o⟩
        exact hrun (Certificate R) (catalogue o) (catalogue_wf o) Sigma.fst (catalogue_runs o)
      | inr hne =>
        rcases base with ⟨h, hok⟩
        exact ⟨h, hok, fun c => False.elim (hne ⟨c⟩),
          fun c => False.elim (hne ⟨c⟩), fun c => False.elim (hne ⟨c⟩)⟩
    rcases hall with ⟨h, hok, F, hF, hC⟩
    refine ⟨h, hok, fun v w => ∃ c : CertAt R v, F ⟨v, c⟩ = w, ?_, ?_⟩
    · intro a f g v hR hrel
      rcases Classical.axiomOfChoice hrel with ⟨kids, hkids⟩
      let c : CertAt R v := .mk a f v hR kids
      refine ⟨F ⟨v, c⟩, ?_, ⟨c, rfl⟩⟩
      have hstep : T a (fun i => F ⟨f i, kids i⟩) (F ⟨v, c⟩) := hF ⟨v, c⟩
      have hfun : (fun i => F ⟨f i, kids i⟩) = g := funext hkids
      exact (congrArg (fun k => T a k (F ⟨v, c⟩)) hfun).mp hstep
    · rintro v w ⟨c, rfl⟩
      exact hC ⟨v, c⟩

/-- Local characterization of well-founded feasibility preservation: every
well-founded `R`-feasible diagram (over any node type in `Type u`) is `T`-feasible
if and only if there exists a local forward simulation relation `B : V → W → Prop`
from `R` to `T`, with no determinism, totality, inhabitedness, or base-witness
assumptions on `R` or `T`. Obtained as the trivial-correspondence instance of
`simulation_under_iff`. -/
theorem simulation_iff (R : Law P V) (T : Law P W) :
    (∃ B, Simulates R T B) ↔
      ∀ (N : Type u) (D : Diagram P N), WellFounded D.Earlier → D.Feasible R → D.Feasible T := by
  have h := simulation_under_iff R T (H := PUnit.{u + 1})
    (fun _ => True) (fun _ _ _ => True) ⟨PUnit.unit, True.intro⟩
  constructor
  · rintro ⟨B, hB⟩ M D hw ⟨f, hf⟩
    rcases h.mp ⟨PUnit.unit, True.intro, B, hB, fun _ _ _ => True.intro⟩ M D hw f hf with
      ⟨_, _, g, hg, _⟩
    exact ⟨g, hg⟩
  · intro hall
    rcases h.mpr (by
      intro M D hw f hf
      rcases hall M D hw ⟨f, hf⟩ with ⟨g, hg⟩
      exact ⟨PUnit.unit, True.intro, g, hg, fun _ => True.intro⟩) with ⟨_, _, B, hB, _⟩
    exact ⟨B, hB⟩

end Intrinsic.Formation
