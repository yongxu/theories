import Network

/-!
# Wiring: Structure-Preserving Diagram Morphisms and Incidence Laws

Every diagram `D : Diagram P N` induces its own canonical formation law
`D.incidence : Law P N`, permitting a step `(a, f) ↦ n` precisely when the
sigma pair `⟨a, f⟩` matches `⟨D.op n, D.src n⟩`.

- A morphism `D.MapsTo E` is defined as `D.Feasible E.incidence`: a node map
  `f : N → M` preserving each node's constructor (`op`) and every named
  prerequisite port (`src`). It does **not** require preserving `root` and does
  **not** require injectivity; accordingly, its universal characterization
  (`mapsTo_iff`) governs `Feasible` only (transferring existence of a run from
  `E` to `D`), serving as the mother lemma for deducing feasibility of unseen
  diagrams from arbitrary families of feasible diagrams.
- Strengthening with `f D.root = E.root` yields `D.MapsRoot E`, which
  characterizes universal root-output inclusion across all laws and runs
  (`mapsRoot_iff`), distinguishing realization somewhere in a diagram from
  realization at its designated root.
- On an unfolding diagram (`D.Unfolds t`), the trees built at node `n` by
  `D.incidence` are exactly `{t n}` (`builds_incidence_iff`), so the possible
  trees of `D.incidence` are precisely the node unfoldings `{t n | n : N}`
  (`possible_incidence_iff`), inheriting any hereditary property holding at
  `D.root` whenever `D` is rooted (`possible_incidence_of_live`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S : Type u} {P : S → Type u} {N M V : Type u}
variable (D : Diagram P N)

/-- The canonical incidence law of `D`: allows constructor `a` with port-indexed
inputs `f : P a → N` to form node `n` exactly when `⟨a, f⟩ = ⟨D.op n, D.src n⟩`. -/
def incidence : Law P N :=
  fun a f n => (⟨a, f⟩ : Σ b, P b → N) = ⟨D.op n, D.src n⟩

/-- `D.MapsTo E` holds when there is a wiring morphism `f : N → M` from `D` to `E`
preserving every node's constructor and every named prerequisite port.
It does not require `f D.root = E.root` or injectivity, and its scope is
limited to transferring `Feasible`. -/
def MapsTo (E : Diagram P M) : Prop :=
  D.Feasible E.incidence

/-- Every diagram is feasible under its own incidence law via the identity map. -/
theorem feasible_incidence : D.Feasible D.incidence :=
  ⟨fun n => n, fun _ => rfl⟩

/-- Pulling back a run `v` of `R` on `E` along a wiring morphism `f` (`D.Runs E.incidence f`)
yields a run `v ∘ f` of `R` on `D`. -/
theorem run_pullback {E : Diagram P M} {f : N → M} (hf : D.Runs E.incidence f)
    {R : Law P V} {v : M → V} (hv : E.Runs R v) :
    D.Runs R (fun n => v (f n)) := by
  intro n
  have hfn :
      (⟨D.op n, fun i => f (D.src n i)⟩ : Σ b, P b → M) = ⟨E.op (f n), E.src (f n)⟩ :=
    hf n
  exact (congrArg (fun z : Σ b, P b → M => R z.1 (fun i => v (z.2 i)) (v (f n))) hfn).mpr
    (hv (f n))

/-- A wiring morphism `D.MapsTo E` transfers feasibility from `E` to `D` for every
formation law `R`. -/
theorem feasible_of_mapsTo {E : Diagram P M} (h : D.MapsTo E) {R : Law P V}
    (he : E.Feasible R) : D.Feasible R :=
  let ⟨f, hf⟩ := h
  let ⟨v, hv⟩ := he
  ⟨fun n => v (f n), D.run_pullback hf hv⟩

/-- Universal characterization of `MapsTo`: `D` maps into `E` if and only if
every formation law making `E` feasible also makes `D` feasible. -/
theorem mapsTo_iff (E : Diagram P M) :
    D.MapsTo E ↔ ∀ (V : Type u) (R : Law P V), E.Feasible R → D.Feasible R :=
  ⟨fun h _ _ he => D.feasible_of_mapsTo h he,
   fun h => h M E.incidence E.feasible_incidence⟩

/-- A root-preserving wiring morphism from `D` to `E`: preserves every node's
constructor and named prerequisite ports and sends `D.root` to `E.root`.
Injectivity is still not required. -/
def MapsRoot (E : Diagram P M) : Prop :=
  ∃ f, D.Runs E.incidence f ∧ f D.root = E.root

/-- Every root-preserving morphism is in particular a `MapsTo` morphism. -/
theorem mapsTo_of_mapsRoot {E : Diagram P M} (h : D.MapsRoot E) : D.MapsTo E :=
  let ⟨f, hf, _⟩ := h
  ⟨f, hf⟩

/-- Universal characterization of `MapsRoot`: `D` maps into `E` preserving the
root if and only if, for every law `R` and run `v` on `E`, the root value
`v E.root` is also realized at `D.root` by some run of `R` on `D`. -/
theorem mapsRoot_iff (E : Diagram P M) :
    D.MapsRoot E ↔
      ∀ (V : Type u) (R : Law P V) (v : M → V),
        E.Runs R v → ∃ u, D.Runs R u ∧ u D.root = v E.root := by
  constructor
  · rintro ⟨f, hf, hroot⟩ _ _ v hv
    exact ⟨fun n => v (f n), D.run_pullback hf hv, congrArg v hroot⟩
  · intro h
    exact h M E.incidence (fun m => m) (fun _ => rfl)

/-- On an unfolding diagram, `D.incidence` builds tree `s` at node `n` if and
only if `s` is the unfolding `t n`. -/
theorem builds_incidence_iff {t : N → Tree P} (ht : D.Unfolds t) (s : Tree P) (n : N) :
    Builds D.incidence s n ↔ s = t n := by
  constructor
  · induction s generalizing n with
    | node a f ih =>
      intro h
      rw [Builds] at h
      rcases h with ⟨g, hg, hkids⟩
      have hf : f = fun i => t (g i) := funext fun i => ih i (g i) (hkids i)
      have hg' : (⟨a, g⟩ : Σ b, P b → N) = ⟨D.op n, D.src n⟩ := hg
      have hnode :
          Tree.node a (fun i => t (g i)) = Tree.node (D.op n) (fun i => t (D.src n i)) :=
        congrArg (fun z : Σ b, P b → N => Tree.node z.1 (fun i => t (z.2 i))) hg'
      exact (congrArg (Tree.node a) hf).trans (hnode.trans (ht n).symm)
  · intro hs
    rw [hs]
    have hid : D.Runs D.incidence (fun m => m) := fun _ => rfl
    exact D.runs_builds ht hid n

/-- On an unfolding diagram, the trees possible under `D.incidence` are precisely
the node unfoldings `t n`. -/
theorem possible_incidence_iff {t : N → Tree P} (ht : D.Unfolds t) (s : Tree P) :
    Possible D.incidence s ↔ ∃ n, s = t n :=
  ⟨fun ⟨n, hn⟩ => ⟨n, (D.builds_incidence_iff ht s n).mp hn⟩,
   fun ⟨n, hn⟩ => ⟨n, (D.builds_incidence_iff ht s n).mpr hn⟩⟩

/-- On a rooted unfolding diagram, every tree possible under `D.incidence`
inherits any hereditary predicate `L` holding at `t D.root`. -/
theorem possible_incidence_of_live {L : Tree P → Prop} (hL : Hereditary L) (hroot : D.Rooted)
    {t : N → Tree P} (ht : D.Unfolds t) (hlive : L (t D.root)) {s : Tree P}
    (h : Possible D.incidence s) : L s := by
  rcases (D.possible_incidence_iff ht s).mp h with ⟨n, hs⟩
  rw [hs]
  rcases hroot n with ⟨p, hp⟩
  exact D.live_of_at hL ht hlive hp

end Intrinsic.Formation.Diagram
