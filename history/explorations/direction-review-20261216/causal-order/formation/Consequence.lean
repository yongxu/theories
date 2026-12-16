import SharedOrigin
import Wiring
import Components

/-!
# Consequence: Exact Diagram-Level Consequences and Family Realizability

Given a hereditary tree-level formation support `L : Tree P → Prop` and an
arbitrary (possibly empty) family of rooted, unfolding diagrams
`E : ∀ i, Diagram P (M i)` whose root unfoldings lie in `L`, this module
characterizes:

1. **The canonical joint boundary law (`consequenceLaw L E`).**
   Indexed by `Option I`, it takes the disjoint union (`components`) of
   `routed L` on `none` (carrier `Tree P × Addr P`) and each incidence law
   `(E i).incidence` on `some i` (carrier `M i`). This single law is shared
   across all target diagrams `D`, remains well-defined when `I` is empty,
   realizes exact tree-level support `L`, makes every `E i` feasible, and
   makes a rooted unfolding diagram `D` feasible if and only if either
   `L (t D.root) ∧ D.NoSharing` or `∃ i, D.MapsTo (E i)`.
2. **Exact forced consequences (`forall_feasible_given_iff`).**
   Every law realizing `L` and every `E i` also realizes `D` if and only if
   `(L (t D.root) ∧ D.NoSharing) ∨ ∃ i, D.MapsTo (E i)`.
3. **Consistency of arbitrary positive/negative diagram specifications
   (`exists_realizing_family_iff`).**
   For an unrestricted family `E` and any specification `Y : I → Prop`, some
   realization of `L` matches `Y` on every `E i` if and only if `Y` implies
   root liveness in `L`, accepts every `L`-live sharing-free `E i`, and is
   backward-closed along `MapsTo`. The witness is obtained by applying
   `consequenceLaw` to the positive subfamily `{i : I // Y i}`.

**Scope clarifications.**
- Constraints govern tree-level support (`Possible R = L`) and diagram
  feasibility (`Feasible R`) only; universal and existential statements range
  over arbitrary carriers `V : Type u` and arbitrary (possibly nondeterministic)
  local formation laws `R : Law P V`, without presupposing a fixed carrier,
  readout, or diagram decidability.
- `D.MapsTo E` preserves constructors (`op`) and named prerequisite ports (`src`),
  and does **not** require preserving `root` or injectivity.
- `consequenceLaw L E` serves solely as a mathematical boundary witness, not as
  an additional physical assumption.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Carrier family indexed by `Option I` for the canonical consequence law:
`Tree P × Addr P` on `none` (hosting `routed L`) and `M i` on `some i`
(hosting `(E i).incidence`). -/
def consequenceCarrier {S : Type u} (P : S → Type u) {I : Type u} (M : I → Type u) :
    Option I → Type u
  | none => Tree P × Addr P
  | some i => M i

variable {S : Type u} {P : S → Type u} {I : Type u} {M : I → Type u} {N : Type u}

/-- Component family of laws indexed by `Option I`: `routed L` at `none` and
`(E i).incidence` at `some i`. -/
def consequenceComponent (L : Tree P → Prop) (E : ∀ i, Diagram P (M i)) :
    ∀ k : Option I, Law P (consequenceCarrier P M k)
  | none => routed L
  | some i => (E i).incidence

/-- Canonical joint boundary law for support `L` and diagram family `E`:
the disjoint union (`components`) of `routed L` and all `(E i).incidence`.
A single law shared across all target diagrams `D`, valid even when `I` is empty. -/
def consequenceLaw (L : Tree P → Prop) (E : ∀ i, Diagram P (M i)) :
    Law P (Sigma (consequenceCarrier P M)) :=
  components (consequenceComponent L E)

/-- Under a hereditary `L` and a family `E` of rooted unfolding diagrams whose
root unfoldings satisfy `L`, tree-level feasibility of `consequenceLaw L E`
coincides with `L`. -/
theorem possible_consequenceLaw {L : Tree P → Prop} (hL : Hereditary L)
    (E : ∀ i, Diagram P (M i)) {s : ∀ i, M i → Tree P}
    (hroot : ∀ i, (E i).Rooted) (hs : ∀ i, (E i).Unfolds (s i))
    (hlive : ∀ i, L (s i (E i).root)) (t : Tree P) :
    Possible (consequenceLaw L E) t ↔ L t := by
  constructor
  · intro h
    rcases (possible_components (consequenceComponent L E) t).mp h with ⟨k, hk⟩
    cases k with
    | none => exact (possible_routed hL t).mp hk
    | some i => exact (E i).possible_incidence_of_live hL (hroot i) (hs i) (hlive i) hk
  · intro ht
    exact (possible_components (consequenceComponent L E) t).mpr
      ⟨none, (possible_routed hL t).mpr ht⟩

/-- Every rooted member `E i` of the family is feasible under `consequenceLaw L E`. -/
theorem feasible_consequenceLaw_of_mem (L : Tree P → Prop) (E : ∀ i, Diagram P (M i))
    (i : I) (hroot : (E i).Rooted) :
    (E i).Feasible (consequenceLaw L E) :=
  ((E i).feasible_components hroot (consequenceComponent L E)).mpr
    ⟨some i, (E i).feasible_incidence⟩

/-- Exact feasibility characterization of `consequenceLaw L E` on any rooted
unfolding diagram `D`: `D` is feasible if and only if either `L (t D.root)` with
no shared reachable nodes, or `D` maps into some `E i` (not necessarily
root-preservingly). -/
theorem feasible_consequenceLaw_iff {L : Tree P → Prop} (hL : Hereditary L)
    (E : ∀ i, Diagram P (M i))
    (D : Diagram P N) (hd : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t) :
    D.Feasible (consequenceLaw L E) ↔
      (L (t D.root) ∧ D.NoSharing) ∨ ∃ i, D.MapsTo (E i) := by
  constructor
  · intro h
    rcases (D.feasible_components hd (consequenceComponent L E)).mp h with ⟨k, hk⟩
    cases k with
    | none => exact Or.inl ((D.feasible_routed hL hd ht).mp hk)
    | some i => exact Or.inr ⟨i, hk⟩
  · intro h
    refine (D.feasible_components hd (consequenceComponent L E)).mpr ?_
    rcases h with hns | ⟨i, hi⟩
    · exact ⟨none, (D.feasible_routed hL hd ht).mpr hns⟩
    · exact ⟨some i, hi⟩

/-- Exact forced diagram consequences of a hereditary tree-level support `L`
together with a family `E` of known feasible rooted unfolding diagrams:
every realization `R` (over arbitrary carrier `V : Type u` and possibly
nondeterministic local law `R`) matching `L` on trees and realizing all `E i`
also realizes `D` if and only if either `L (t D.root) ∧ D.NoSharing` or `D`
maps into some `E i`. -/
theorem forall_feasible_given_iff {L : Tree P → Prop} (hL : Hereditary L)
    (E : ∀ i, Diagram P (M i)) {s : ∀ i, M i → Tree P}
    (hroot : ∀ i, (E i).Rooted) (hs : ∀ i, (E i).Unfolds (s i))
    (hlive : ∀ i, L (s i (E i).root))
    (D : Diagram P N) (hd : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t) :
    (∀ (V : Type u) (R : Law P V),
        (∀ u, Possible R u ↔ L u) → (∀ i, (E i).Feasible R) → D.Feasible R) ↔
      (L (t D.root) ∧ D.NoSharing) ∨ ∃ i, D.MapsTo (E i) := by
  constructor
  · intro hall
    have hfeas : D.Feasible (consequenceLaw L E) :=
      hall (Sigma (consequenceCarrier P M)) (consequenceLaw L E)
        (possible_consequenceLaw hL E hroot hs hlive)
        (fun i => feasible_consequenceLaw_of_mem L E i (hroot i))
    exact (feasible_consequenceLaw_iff hL E D hd ht).mp hfeas
  · intro h V R hR hE
    rcases h with hns | ⟨i, hmap⟩
    · exact (D.forall_feasible_iff hL hd ht).mpr hns V R hR
    · exact D.feasible_of_mapsTo hmap (hE i)

/-- Realizability / consistency of an arbitrary positive-and-negative diagram
feasibility specification `Y : I → Prop` relative to a hereditary tree-level
support `L` (without assuming all `E i` are live in `L`):
some carrier `V : Type u` and law `R : Law P V` realize exact tree support `L`
and assign feasibility `Y i` to every `E i` if and only if
(1) every `Y`-positive diagram has an `L`-live root unfolding,
(2) every `L`-live sharing-free diagram is `Y`-positive, and
(3) `Y` is backward-closed along `MapsTo` (which need not preserve roots). -/
theorem exists_realizing_family_iff {L : Tree P → Prop} (hL : Hereditary L)
    (E : ∀ i, Diagram P (M i)) {s : ∀ i, M i → Tree P}
    (hroot : ∀ i, (E i).Rooted) (hs : ∀ i, (E i).Unfolds (s i))
    (Y : I → Prop) :
    (∃ (V : Type u) (R : Law P V),
        (∀ t, Possible R t ↔ L t) ∧ (∀ i, (E i).Feasible R ↔ Y i)) ↔
      (∀ i, Y i → L (s i (E i).root)) ∧
      (∀ i, L (s i (E i).root) → (E i).NoSharing → Y i) ∧
      (∀ i j, (E i).MapsTo (E j) → Y j → Y i) := by
  constructor
  · rintro ⟨V, R, hR, hY⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hy
      exact (hR (s i (E i).root)).mp ((E i).possible_of_feasible (hs i) ((hY i).mpr hy))
    · intro i hlive hns
      exact (hY i).mp (((E i).forall_feasible_iff hL (hroot i) (hs i)).mpr ⟨hlive, hns⟩ V R hR)
    · intro i j hmap hyj
      exact (hY i).mp ((E i).feasible_of_mapsTo hmap ((hY j).mpr hyj))
  · rintro ⟨hY_live, hY_ns, hY_map⟩
    let M' : {i : I // Y i} → Type u := fun j => M j.val
    let E' : ∀ j : {i : I // Y i}, Diagram P (M' j) := fun j => E j.val
    let s' : ∀ j : {i : I // Y i}, M' j → Tree P := fun j => s j.val
    have hroot' : ∀ j : {i : I // Y i}, (E' j).Rooted := fun j => hroot j.val
    have hs' : ∀ j : {i : I // Y i}, (E' j).Unfolds (s' j) := fun j => hs j.val
    have hlive' : ∀ j : {i : I // Y i}, L (s' j (E' j).root) := fun j => hY_live j.val j.property
    refine ⟨Sigma (consequenceCarrier P M'), consequenceLaw L E',
      possible_consequenceLaw hL E' hroot' hs' hlive', ?_⟩
    intro i
    constructor
    · intro hfeas
      rcases (feasible_consequenceLaw_iff hL E' (E i) (hroot i) (hs i)).mp hfeas with
        ⟨hlive_i, hns_i⟩ | ⟨j, hmap⟩
      · exact hY_ns i hlive_i hns_i
      · exact hY_map i j.val hmap j.property
    · intro hy
      exact feasible_consequenceLaw_of_mem L E' ⟨i, hy⟩ (hroot i)

end Intrinsic.Formation
