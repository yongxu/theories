import Transfer
import OrderBasis
import WiringIdentity

/-!
# FinitePart: Substitutability Across Arbitrary Finite Well-Founded Diagrams

This module characterizes when one source value set `X` can be replaced by `Y`
under a fixed formation law `R : Law P V` across all **finite** well-founded
open-input diagrams `E : Diagram (OpenPorts P) M` — allowing multiple endpoints,
sharing, reconvergence, and arbitrarily infinite constructor port types `P`, with
no rootedness assumption and no finiteness assumption on `catalogue (Allows R v)`
itself.

- `Covered A` asserts that a predicate `A` is contained in a finite list.
- `Diagram.Closed D A` asserts downward closure of `A` along every prerequisite
  port of `D`, and `Diagram.RunsOn D R A g` asserts that `g` obeys `R` on `A`.
- `MayOn R Y D A` asserts that some `w ∈ Y` admits a local `pin R w`-run on `A`,
  allowing `w` to depend on the finite closed part `A` (distinct from a single
  global `w` working across all `A`).
- `FiniteTransfer R X Y` asserts `MayUse R X E → MayUse R Y E` for every
  well-founded open-input diagram `E` on a `Covered` node type `M : Type u`.
- `finiteTransfer_iff` proves that `FiniteTransfer R X Y` holds if and only if
  every `v ∈ X` and every finite (`Covered`) downward-closed subset `A` of
  `catalogue (Allows R v)` (including empty `A`, which detects `Y` empty via the
  single-node open-input diagram `openUnit`) satisfies `MayOn R Y (catalogue (Allows R v)) A`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {V N : Type u}

/-- A predicate `A` is covered by a finite list of elements. -/
abbrev Covered {α : Type u} (A : α → Prop) : Prop := FinitePred A

/-- A subset `A` of nodes of `D` is downward-closed along every prerequisite port. -/
def Diagram.Closed (D : Diagram P N) (A : N → Prop) : Prop :=
  ∀ n, A n → ∀ i, A (D.src n i)

/-- `g` obeys formation law `R` at every node in `A`. -/
def Diagram.RunsOn (D : Diagram P N) (R : Law P V) (A : N → Prop) (g : N → V) : Prop :=
  ∀ n, A n → R (D.op n) (fun i => g (D.src n i)) (g n)

/-- Some value `v ∈ X` admits a local run of `pin R v` on the subset `A` of `D`. -/
def MayOn (R : Law P V) (X : V → Prop) (D : Diagram (OpenPorts P) N) (A : N → Prop) : Prop :=
  ∃ v, X v ∧ ∃ g, D.RunsOn (pin R v) A g

/-- `X` can be replaced by `Y` under `R` across all finite well-founded open-input
diagrams (allowing sharing, reconvergence, multiple endpoints, and infinite ports). -/
def FiniteTransfer (R : Law P V) (X Y : V → Prop) : Prop :=
  ∀ (M : Type u) (E : Diagram (OpenPorts P) M),
    WellFounded E.Earlier → Covered (fun _ : M => True) → MayUse R X E → MayUse R Y E

/-- The image of a `Covered` type under any map `f` is `Covered`. -/
theorem covered_range {α β : Type u} (hcov : Covered (fun _ : α => True)) (f : α → β) :
    Covered (fun b => ∃ a, f a = b) := by
  rcases hcov with ⟨l, hl⟩
  refine ⟨l.map f, ?_⟩
  rintro b ⟨a, rfl⟩
  exact List.mem_map.mpr ⟨a, hl a True.intro, rfl⟩

/-- An inhabited subtype `{x // A x}` of a `Covered` predicate `A` is itself `Covered`. -/
theorem covered_subtype {α : Type u} {A : α → Prop} (hcov : Covered A) (r : {x // A x}) :
    Covered (fun _ : {x // A x} => True) := by
  rcases hcov with ⟨l, hl⟩
  let f : α → {x // A x} := fun x =>
    open Classical in if h : A x then ⟨x, h⟩ else r
  refine ⟨l.map f, fun y _ => ?_⟩
  rcases y with ⟨x, hx⟩
  have hfx : f x = ⟨x, hx⟩ := by unfold f; rw [dif_pos hx]
  rw [← hfx]
  exact List.mem_map.mpr ⟨x, hl x hx, rfl⟩

/-- Restrict a diagram `D` to a nonempty downward-closed subset `A` of its nodes,
with an arbitrary designated root `r : {n // A n}`. -/
def Diagram.restrict (D : Diagram P N) {A : N → Prop} (hclosed : D.Closed A)
    (r : {n // A n}) : Diagram P {n // A n} where
  root := r
  op := fun x => D.op x.val
  src := fun x i => ⟨D.src x.val i, hclosed x.val x.property i⟩

/-- Subtype projection is a wiring morphism from `D.restrict hclosed r` back to `D`. -/
theorem Diagram.restrict_mapsTo (D : Diagram P N) {A : N → Prop}
    (hclosed : D.Closed A) (r : {n // A n}) :
    (D.restrict hclosed r).MapsTo D :=
  ⟨Subtype.val, fun _ => rfl⟩

/-- Restricting a well-founded diagram to a downward-closed subset preserves
well-foundedness of `Earlier`. -/
theorem Diagram.restrict_wf (D : Diagram P N) {A : N → Prop}
    (hclosed : D.Closed A) (r : {n // A n}) (hw : WellFounded D.Earlier) :
    WellFounded (D.restrict hclosed r).Earlier := by
  exact (D.restrict hclosed r).wellFounded_of_mapsTo (D.restrict_mapsTo hclosed r) hw

/-- Feasibility of a restricted diagram `D.restrict hclosed r` under `R` is equivalent
to existence of a local run `D.RunsOn R A g`. -/
theorem Diagram.restrict_feasible_iff (D : Diagram P N) {A : N → Prop}
    (hclosed : D.Closed A) (r : {n // A n}) (R : Law P V) :
    (D.restrict hclosed r).Feasible R ↔ ∃ g, D.RunsOn R A g := by
  constructor
  · rintro ⟨u, hu⟩
    let g : N → V := fun n =>
      open Classical in if h : A n then u ⟨n, h⟩ else u r
    refine ⟨g, fun n hn => ?_⟩
    have hgn : g n = u ⟨n, hn⟩ := by unfold g; rw [dif_pos hn]
    have hsrc : (fun i => g (D.src n i)) = fun i => u ⟨D.src n i, hclosed n hn i⟩ :=
      funext fun i => by unfold g; rw [dif_pos (hclosed n hn i)]
    rw [hsrc, hgn]
    exact hu ⟨n, hn⟩
  · rintro ⟨g, hg⟩
    exact ⟨fun x => g x.val, fun x => hg x.val x.property⟩

/-- `MayUse` on the restriction `D.restrict hclosed r` coincides with `MayOn` on `A`. -/
theorem mayUse_restrict_iff (R : Law P V) (X : V → Prop) (D : Diagram (OpenPorts P) N)
    {A : N → Prop} (hclosed : D.Closed A) (r : {n // A n}) :
    MayUse R X (D.restrict hclosed r) ↔ MayOn R X D A := by
  constructor
  · rintro ⟨w, hw, hfeas⟩
    exact ⟨w, hw, (D.restrict_feasible_iff hclosed r (pin R w)).mp hfeas⟩
  · rintro ⟨w, hw, hruns⟩
    exact ⟨w, hw, (D.restrict_feasible_iff hclosed r (pin R w)).mpr hruns⟩

/-- The image of a wiring morphism `E.Runs D.incidence f` is downward-closed in `D`. -/
theorem Diagram.closed_range_of_runs_incidence {M : Type u} (E : Diagram P M) (D : Diagram P N)
    {f : M → N} (hf : E.Runs D.incidence f) :
    D.Closed (fun n => ∃ m, f m = n) := by
  rintro n ⟨m, rfl⟩ i
  have hfm :
      (⟨E.op m, fun j => f (E.src m j)⟩ : Σ b, P b → N) = ⟨D.op (f m), D.src (f m)⟩ :=
    hf m
  let Q : (Σ b, P b → N) → Prop := fun z => ∀ k : P z.1, ∃ m', f m' = z.2 k
  have hQ : Q ⟨E.op m, fun j => f (E.src m j)⟩ := fun j => ⟨E.src m j, rfl⟩
  exact (congrArg Q hfm).mp hQ i

/-- Pulling back a local run `D.RunsOn R A g` along a wiring morphism `f` whose
range lies in `A` yields a full run of `R` on `E`. -/
theorem Diagram.run_pullback_on {M : Type u} (E : Diagram P M) {D : Diagram P N}
    {f : M → N} (hf : E.Runs D.incidence f)
    {R : Law P V} {A : N → Prop} {g : N → V}
    (hg : D.RunsOn R A g) (hA : ∀ m, A (f m)) :
    E.Runs R (fun m => g (f m)) := by
  intro m
  have hfm :
      (⟨E.op m, fun i => f (E.src m i)⟩ : Σ b, P b → N) = ⟨D.op (f m), D.src (f m)⟩ :=
    hf m
  exact (congrArg (fun z : Σ b, P b → N => R z.1 (fun i => g (z.2 i)) (g (f m))) hfm).mpr
    (hg (f m) (hA m))

/-- Single-node open-input diagram in `Type u`, testing non-emptiness of source sets. -/
def openUnit (P : S → Type u) : Diagram (OpenPorts P) PUnit.{u+1} where
  root := PUnit.unit
  op := fun _ => none
  src := fun _ i => nomatch i

/-- The single-node open-input diagram is vacuously well-founded. -/
theorem openUnit_wf (P : S → Type u) : WellFounded (openUnit P).Earlier :=
  WellFounded.intro fun x =>
    Acc.intro x fun _ h => by
      rcases h with ⟨i, _⟩
      exact nomatch i

/-- The node set of `openUnit` is covered by the singleton list `[PUnit.unit]`. -/
theorem openUnit_covered : Covered (fun _ : PUnit.{u+1} => True) :=
  ⟨[PUnit.unit], fun u _ => by
    cases u
    exact List.Mem.head []⟩

/-- `MayUse R X (openUnit P)` holds if and only if `X` is inhabited. -/
theorem mayUse_openUnit_iff (R : Law P V) (X : V → Prop) :
    MayUse R X (openUnit P) ↔ ∃ v, X v := by
  constructor
  · rintro ⟨v, hv, _⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, hv, ⟨fun _ => v, fun _ => rfl⟩⟩

/-- Finite transfer from an inhabited source set `X` forces `Y` to be inhabited. -/
theorem exists_of_finiteTransfer {R : Law P V} {X Y : V → Prop}
    (htr : FiniteTransfer R X Y) {v : V} (hv : X v) : ∃ w, Y w :=
  (mayUse_openUnit_iff R Y).mp <|
    htr PUnit.{u+1} (openUnit P) (openUnit_wf P) openUnit_covered
      ((mayUse_openUnit_iff R X).mpr ⟨v, hv⟩)

/-- `FiniteTransfer` transfers `MayOn` across any finite downward-closed subset of
any well-founded open-input diagram. -/
theorem FiniteTransfer.mayOn {R : Law P V} {X Y : V → Prop} (htr : FiniteTransfer R X Y)
    {D : Diagram (OpenPorts P) N} (hw : WellFounded D.Earlier)
    {A : N → Prop} (hc : D.Closed A) (hf : Covered A) (hx : MayOn R X D A) :
    MayOn R Y D A := by
  cases Classical.em (∃ n, A n) with
  | inl hne =>
    rcases hne with ⟨n₀, hn₀⟩
    let r : {n // A n} := ⟨n₀, hn₀⟩
    have hmayX : MayUse R X (D.restrict hc r) :=
      (mayUse_restrict_iff R X D hc r).mpr hx
    have hmayY : MayUse R Y (D.restrict hc r) :=
      htr {n // A n} (D.restrict hc r) (D.restrict_wf hc r hw) (covered_subtype hf r) hmayX
    exact (mayUse_restrict_iff R Y D hc r).mp hmayY
  | inr hnone =>
    rcases hx with ⟨v, hv, _⟩
    rcases exists_of_finiteTransfer htr hv with ⟨w, hwY⟩
    exact ⟨w, hwY, fun _ => w, fun n hn => False.elim (hnone ⟨n, hn⟩)⟩

/-- Exact characterization of finite-diagram substitutability: `X` can be replaced
by `Y` across all finite well-founded open-input diagrams (allowing arbitrary
sharing, reconvergence, multiple endpoints, and infinite ports) if and only if
every `v ∈ X` and every finite downward-closed subset `A` of `catalogue (Allows R v)`
admits some `w ∈ Y` (possibly depending on `A`) with a local `pin R w`-run on `A`. -/
theorem finiteTransfer_iff (R : Law P V) (X Y : V → Prop) :
    FiniteTransfer R X Y ↔
      ∀ v, X v → ∀ A, (catalogue (Allows R v)).Closed A → Covered A →
        MayOn R Y (catalogue (Allows R v)) A := by
  constructor
  · intro htr v hv A hclosed hcov
    rcases catalogue_feasible (Allows R v) with ⟨g, hg⟩
    exact htr.mayOn (catalogue_wf (Allows R v)) hclosed hcov ⟨v, hv, g, fun n _ => hg n⟩
  · intro h M E hw hcov hmay
    rcases hmay with ⟨v, hv, hfv⟩
    rcases mapsTo_catalogue (Allows R v) E hw hfv with ⟨f, hf⟩
    have hclosed : (catalogue (Allows R v)).Closed (fun n => ∃ m, f m = n) :=
      E.closed_range_of_runs_incidence (catalogue (Allows R v)) hf
    have hcovA : Covered (fun n => ∃ m, f m = n) := covered_range hcov f
    rcases h v hv (fun n => ∃ m, f m = n) hclosed hcovA with ⟨w, hwY, g, hg⟩
    exact ⟨w, hwY, fun m => g (f m), E.run_pullback_on hf hg (fun m => ⟨m, rfl⟩)⟩

end Intrinsic.Formation
