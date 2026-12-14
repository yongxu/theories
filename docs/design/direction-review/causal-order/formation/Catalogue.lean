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
- `catalogue o` is itself feasible under `R` (`catalogue_feasible`) and well-founded
  (`catalogue_wf`), and every `R`-feasible well-founded diagram `D` (with arbitrary
  sharing, reconvergence, or multiple terminals, at the same universe `Type u`)
  admits a wiring morphism into `catalogue o` (`mapsTo_catalogue`).
- Consequently, checking whether every `R`-feasible well-founded diagram is also
  `T`-feasible reduces to checking feasibility of the single diagram `catalogue o`
  under `T` (`catalogue_iff`), which in particular implies tree-level possibility
  inclusion (`possible_of_catalogue`).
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

/-- The catalogue of `R` is realized under `R` by reading off each witness's own value. -/
theorem catalogue_feasible {R : Law P V} (o : Certificate R) : (catalogue o).Feasible R :=
  ⟨Sigma.fst, fun c =>
    CertAt.casesOn
      (motive := fun v t => R (certAtOp t) (fun i => (certAtSrc t i).1) v)
      c.2 (fun _ _ _ ok _ => ok)⟩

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

/-- Every well-founded diagram feasible under `R` maps homomorphically into `catalogue o`
by recursively assembling the `R`-witness at each node along `hw`. -/
theorem mapsTo_catalogue {R : Law P V} (o : Certificate R) (D : Diagram P N)
    (hw : WellFounded D.Earlier) (h : D.Feasible R) : D.MapsTo (catalogue o) := by
  rcases h with ⟨v, hv⟩
  let step : ∀ n, (∀ m, D.Earlier m n → CertAt R (v m)) → CertAt R (v n) :=
    fun n rec =>
      .mk (D.op n) (fun i => v (D.src n i)) (v n) (hv n)
        (fun i => rec (D.src n i) ⟨i, rfl⟩)
  let c : ∀ n, CertAt R (v n) := hw.fix step
  refine ⟨fun n => ⟨v n, c n⟩, fun n => ?_⟩
  have hn : c n = step n (fun m _ => c m) := WellFounded.fix_eq hw step n
  exact (congrArg
    (fun z : CertAt R (v n) => (⟨certAtOp z, certAtSrc z⟩ : Σ b, P b → Certificate R))
    hn).symm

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

end Intrinsic.Formation
