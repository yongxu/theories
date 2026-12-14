import SupplyUpdate

/-!
# JointSimulation: Local Simulation and Joint Multi-Input Substitutability

Given a port signature `P : S → Type u` and local relational formation laws `R : Law P V`
and `T : Law P W` — with no finiteness, determinacy, or inhabitedness of `Tree P` assumed —
this module characterizes both single-input substitutability (`Relabels R`) and simultaneous
substitution of an arbitrary family of fixed named inputs (`KeepsInputs R T x y`) in terms
of local `Simulates` relations.

- `relabels_iff_simulates` and `lower_iff_simulates` express `Relabels R v w` and
  `lower R X v` directly via existence of a simulation relation `B` with `Simulates R R B`
  and `B v w`.
- `NamedPorts P I` adjoins an `I`-indexed family of zero-port input constructors `.inl i`,
  whose values are fixed in advance by `pins R x` (unlike `MayUse`, where each run or
  diagram may re-select a value from an offer set, and unlike bottom-up updates over
  independent formation histories). Each diagram `D : Diagram (NamedPorts P I) N` ranges over
  all of its nodes `N` (including parts not reachable from `D.root`, with no single-root
  restriction), while `D.root` excludes empty diagrams.
- `Simulates.pins` lifts any local simulation `B` between `R` and `T` matching every pair
  `(x i, y i)` to a simulation between `pins R x` and `pins T y`.
- `keepsInputs_iff` proves — with no finiteness or nonemptiness hypothesis on `I` or `P` —
  that joint preservation of feasibility across all well-founded `NamedPorts P I` diagrams
  holds iff a **single** simulation relation `B` satisfies `Simulates R T B` and matches
  every pair `(x i, y i)` simultaneously. Even in the degenerate boundary case where `I` is
  empty and `R` has no successful zero-input step (including when zero-port constructors
  exist in `P` yet produce no outputs under `R`), so that every well-founded diagram is
  infeasible under `pins R x`, `keepsInputs_iff` remains true unconditionally via
  `simulation_iff`.
- `coherent_iff` shows that pointwise `Relabels R` upgrades to joint `KeepsInputs R R`
  for every named-input family (`Coherent R`) iff `Relabels R` itself is a simulation
  (`Simulates R R (Relabels R)`).
- `universal_coherent_iff` shows that `Coherent R` holds for every value type `V : Type u`
  and every law `R : Law P V` iff every constructor has at most one port
  (`∀ a (i j : P a), i = j`). Necessity is witnessed uniformly for arbitrary `a` and
  `i, j : P a` by the constant-input law on `V = P a`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V W I : Type u} {P : S → Type u}

/-- Single-source substitutability `Relabels R v w` holds if and only if some local
simulation `B` of `R` by `R` relates `v` to `w`. -/
theorem relabels_iff_simulates (R : Law P V) (v w : V) :
    Relabels R v w ↔ ∃ B, Simulates R R B ∧ B v w := by
  refine ((relabels_iff R v w).trans (simulation_iff (pin R v) (pin R w)).symm).trans ?_
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_, ?_⟩
    · intro a f g u hR hfg
      exact hB (some a) f g u hR hfg
    · rcases hB none (fun i => nomatch i) (fun i => nomatch i) v rfl
        (fun i => nomatch i) with ⟨w', hw', hBvw'⟩
      have hEq : w' = w := hw'
      rw [hEq] at hBvw'
      exact hBvw'
  · rintro ⟨B, hB, hBvw⟩
    refine ⟨B, ?_⟩
    intro a f g u hpin hfg
    cases a with
    | none =>
      have hu : u = v := hpin
      refine ⟨w, rfl, ?_⟩
      rw [hu]
      exact hBvw
    | some a =>
      exact hB a f g u hpin hfg

/-- Simulation characterization of the substitutability lower closure `lower R X`. -/
theorem lower_iff_simulates (R : Law P V) (X : V → Prop) (v : V) :
    lower R X v ↔ ∃ w, X w ∧ ∃ B, Simulates R R B ∧ B v w := by
  constructor
  · rintro ⟨w, hw, hrel⟩
    exact ⟨w, hw, (relabels_iff_simulates R v w).mp hrel⟩
  · rintro ⟨w, hw, hsim⟩
    exact ⟨w, hw, (relabels_iff_simulates R v w).mpr hsim⟩

/-- Extend constructor ports `P` with an `I`-indexed family of zero-port named inputs
(`.inl i`). Named inputs act as sources directly, without assuming `Tree P` is inhabited. -/
def NamedPorts (P : S → Type u) (I : Type u) : Sum I S → Type u
  | .inl _ => PEmpty.{u+1}
  | .inr a => P a

/-- Pin each named input `.inl i` to the pre-fixed value `x i`, while keeping law `R`
at every original constructor `.inr a`. -/
def pins (R : Law P V) (x : I → V) : Law (NamedPorts P I) V
  | .inl i, _, v => v = x i
  | .inr a, f, v => R a f v

/-- Joint substitutability of a pre-fixed family of named inputs `x` under `R` by `y`
under `T` across all well-founded diagrams over `NamedPorts P I`. Because every input
name is fixed in advance (rather than re-chosen per run as in `MayUse`, or generated as
independent histories), all names must be preserved together in the same diagram. -/
def KeepsInputs (R : Law P V) (T : Law P W) (x : I → V) (y : I → W) : Prop :=
  ∀ (N : Type u) (D : Diagram (NamedPorts P I) N),
    WellFounded D.Earlier → D.Feasible (pins R x) → D.Feasible (pins T y)

/-- A local simulation `B` between `R` and `T` matching every named input pair `(x i, y i)`
lifts to a local simulation between `pins R x` and `pins T y`. -/
theorem Simulates.pins {R : Law P V} {T : Law P W} {B : V → W → Prop}
    (hB : Simulates R T B) {x : I → V} {y : I → W} (hxy : ∀ i, B (x i) (y i)) :
    Simulates (Intrinsic.Formation.pins R x) (Intrinsic.Formation.pins T y) B := by
  intro a f g v hpin hfg
  cases a with
  | inl i =>
    have hv : v = x i := hpin
    refine ⟨y i, rfl, ?_⟩
    rw [hv]
    exact hxy i
  | inr a =>
    exact hB a f g v hpin hfg

/-- Exact simulation criterion for joint multi-input substitutability (no finiteness
assumption on `I` or `P`): `KeepsInputs R T x y` holds iff a single simulation relation
`B` between `R` and `T` relates `x i` to `y i` simultaneously for every `i : I`. -/
theorem keepsInputs_iff (R : Law P V) (T : Law P W) (x : I → V) (y : I → W) :
    KeepsInputs R T x y ↔ ∃ B, Simulates R T B ∧ ∀ i, B (x i) (y i) := by
  refine (simulation_iff (pins R x) (pins T y)).symm.trans ?_
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_, ?_⟩
    · intro a f g v hR hfg
      exact hB (.inr a) f g v hR hfg
    · intro i
      rcases hB (.inl i) (fun e => nomatch e) (fun e => nomatch e) (x i) rfl
        (fun e => nomatch e) with ⟨w, hw, hBw⟩
      have hEq : w = y i := hw
      rw [hEq] at hBw
      exact hBw
  · rintro ⟨B, hB, hxy⟩
    exact ⟨B, hB.pins hxy⟩

/-- Coherence of `R`: pointwise single-input substitutability `Relabels R (x i) (y i)`
always upgrades to joint multi-input substitutability `KeepsInputs R R x y` for every
family of pre-fixed named inputs `I : Type u`. -/
def Coherent (R : Law P V) : Prop :=
  ∀ (I : Type u) (x y : I → V), (∀ i, Relabels R (x i) (y i)) → KeepsInputs R R x y

/-- `R` is coherent if and only if `Relabels R` itself is a local simulation of `R`. -/
theorem coherent_iff (R : Law P V) :
    Coherent R ↔ Simulates R R (Relabels R) := by
  constructor
  · intro hcoh
    let Pair := {p : V × V // Relabels R p.1 p.2}
    have hkeep : KeepsInputs R R (fun p : Pair => p.1.1) (fun p : Pair => p.1.2) :=
      hcoh Pair (fun p => p.1.1) (fun p => p.1.2) (fun p => p.2)
    rcases (keepsInputs_iff R R (fun p : Pair => p.1.1) (fun p : Pair => p.1.2)).mp hkeep with
      ⟨B, hB, hBcov⟩
    intro a f g v hR hfg
    rcases hB a f g v hR (fun i => hBcov ⟨(f i, g i), hfg i⟩) with ⟨w, hRw, hBvw⟩
    exact ⟨w, hRw, (relabels_iff_simulates R v w).mpr ⟨B, hB, hBvw⟩⟩
  · intro hsim I x y hxy
    exact (keepsInputs_iff R R x y).mpr ⟨Relabels R, hsim, hxy⟩

/-- Universal coherence across all value types and laws over `P` holds if and only if
every constructor port type `P a` has at most one port (`∀ a (i j : P a), i = j`).
No inhabitedness of `Tree P` is assumed; necessity is witnessed uniformly for arbitrary
`a` and `i, j : P a` by the agreement law on `V = P a`. -/
theorem universal_coherent_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), Coherent R) ↔ ∀ a (i j : P a), i = j := by
  constructor
  · intro hall a i j
    let R : Law P (P a) := fun b f v => ∀ k : P b, f k = v
    have hrel : ∀ v w : P a, Relabels R v w := fun v w =>
      (relabels_iff_simulates R v w).mpr
        ⟨fun _ y => y = w, fun _ _ _ _ _ hfg => ⟨w, hfg, rfl⟩, rfl⟩
    have hsim : Simulates R R (Relabels R) := (coherent_iff R).mp (hall (P a) R)
    rcases hsim a (fun _ => i) (fun k => k) i (fun _ => rfl) (fun k => hrel i k) with
      ⟨w, hw, _⟩
    have hi : i = w := hw i
    have hj : j = w := hw j
    exact hi.trans hj.symm
  · intro hsub V R
    refine (coherent_iff R).mpr ?_
    intro a f g v hR hfg
    cases Classical.em (Nonempty (P a)) with
    | inl hne =>
      rcases hne with ⟨i⟩
      rcases (relabels_iff_simulates R (f i) (g i)).mp (hfg i) with ⟨B, hB, hBfg⟩
      have hBall : ∀ j : P a, B (f j) (g j) := by
        intro j
        rw [hsub a j i]
        exact hBfg
      rcases hB a f g v hR hBall with ⟨w, hRw, hBvw⟩
      exact ⟨w, hRw, (relabels_iff_simulates R v w).mpr ⟨B, hB, hBvw⟩⟩
    | inr hne =>
      have hEq : g = f := funext fun i => False.elim (hne ⟨i⟩)
      rw [hEq]
      exact ⟨v, hR, relabels_refl R v⟩

end Intrinsic.Formation
