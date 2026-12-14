import Consequence
import WiringIdentity

/-!
# Identification: Exact Classification of Diagram Equivalence over a Fixed Tree Support

Given a hereditary tree-level formation support `L : Tree P → Prop` and two
rooted, unfolding diagrams `D : Diagram P N` and `E : Diagram P M` (with no
finiteness/size assumption and no assumption that their unfoldings or root
constructors coincide), this module combines the shared-origin boundary
(`SharedOrigin` / `Consequence`) with unrestricted wiring rigidity
(`WiringIdentity`) into two exact characterizations:

1. **One-way forced feasibility (`forall_feasible_imp_iff`).**
   When `L (s E.root)`, every `L`-realizing law making `E` feasible also makes
   `D` feasible if and only if either `L (t D.root) ∧ D.NoSharing` (so `D` is
   already forced by `L` alone) or `D.MapsTo E` (a wiring morphism from `D`
   into `E`, not required to preserve roots).
2. **Exact equivalence classification over fixed `L` (`feasible_equiv_over_iff`).**
   `D` and `E` have identical feasibility across all carriers `V : Type u` and
   all local formation laws `R : Law P V` realizing `L` if and only if they fall
   into one of three regimes:
   - both root unfoldings are forbidden by `L` (`¬ L (t D.root) ∧ ¬ L (s E.root)`),
     so neither diagram is ever feasible under `L`;
   - both root unfoldings are permitted by `L` and neither diagram has sharing
     (`L (t D.root) ∧ L (s E.root) ∧ D.NoSharing ∧ E.NoSharing`), so both are
     feasible under every `L`-realizing law; or
   - both root unfoldings are permitted by `L` and `D.Isomorphic E`.

**Boundary of identifiability.**
The `L`-permitted shared regime suffices for exact identification up to
isomorphism (`isomorphic_iff_feasible_equiv_over_of_sharing`): whenever `D` is
rooted, unfolding, `L`-permitted, and has genuine sharing, feasibility
equivalence across all `L`-compatible laws identifies `D` up to isomorphism
against every rooted diagram `E` — without presupposing that `E` is given an
unfolding (its unfolding is derived from feasibility under `literal L` in the
forward direction, and well-foundedness of `E.Earlier` follows from isomorphism
via `WiringIdentity.wellFounded_of_mapsTo` in the reverse direction). Outside
this regime, feasibility over `L` merges each of the other two regimes (excluded
by `L`, or `L`-permitted and sharing-free) into a single equivalence class
regardless of internal structure, though whether either of those classes happens
to degenerate to a single isomorphism class for a particular `(P, L)` is not
excluded here.

**Scope.**
Equivalence quantifies over all carriers `V : Type u` and all (possibly
nondeterministic) laws `R : Law P V` with `Possible R = L`. Nothing here claims
that finitely many observations decide equivalence, nor assumes identical root
nodes or identical root unfoldings.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S : Type u} {P : S → Type u} {N M : Type u}
variable (D : Diagram P N)

/-- One-way diagram consequence over a fixed hereditary tree support `L`:
assuming `E`'s root unfolding is permitted by `L`, every `L`-realizing law
making `E` feasible also makes `D` feasible if and only if either `D` is
already `L`-live and sharing-free, or `D` admits a wiring morphism into `E`. -/
theorem forall_feasible_imp_iff {L : Tree P → Prop} (hL : Hereditary L)
    (hD : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t)
    (E : Diagram P M) (hE : E.Rooted) {s : M → Tree P} (hs : E.Unfolds s)
    (hElive : L (s E.root)) :
    (∀ (V : Type u) (R : Law P V),
        (∀ r, Possible R r ↔ L r) → E.Feasible R → D.Feasible R) ↔
      (L (t D.root) ∧ D.NoSharing) ∨ D.MapsTo E := by
  have hgiven :=
    forall_feasible_given_iff (I := PUnit.{u + 1}) (M := fun _ => M) hL
      (fun _ => E) (s := fun _ => s) (fun _ => hE) (fun _ => hs) (fun _ => hElive)
      D hD ht
  constructor
  · intro hall
    rcases hgiven.mp (fun V R hR hER => hall V R hR (hER PUnit.unit)) with hns | ⟨_, hmap⟩
    · exact Or.inl hns
    · exact Or.inr hmap
  · intro h V R hR hER
    rcases h with hns | hmap
    · exact hgiven.mpr (Or.inl hns) V R hR (fun _ => hER)
    · exact hgiven.mpr (Or.inr ⟨PUnit.unit, hmap⟩) V R hR (fun _ => hER)

/-- Exact classification of diagram feasibility equivalence under a fixed
hereditary tree support `L` (for arbitrary rooted, unfolding diagrams `D` and
`E`, with no size bound and no assumption that their unfoldings coincide):
`D` and `E` agree on every `L`-realizing law if and only if both are excluded
by `L`, both are `L`-live and sharing-free, or both are `L`-live and
isomorphic. -/
theorem feasible_equiv_over_iff {L : Tree P → Prop} (hL : Hereditary L)
    (hD : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t)
    (E : Diagram P M) (hE : E.Rooted) {s : M → Tree P} (hs : E.Unfolds s) :
    (∀ (V : Type u) (R : Law P V),
        (∀ r, Possible R r ↔ L r) → (D.Feasible R ↔ E.Feasible R)) ↔
      (¬ L (t D.root) ∧ ¬ L (s E.root)) ∨
      (L (t D.root) ∧ L (s E.root) ∧ ((D.NoSharing ∧ E.NoSharing) ∨ D.Isomorphic E)) := by
  constructor
  · intro heq
    have hlit : D.Feasible (literal L) ↔ E.Feasible (literal L) :=
      heq (Tree P) (literal L) (possible_literal hL)
    have hlive : L (t D.root) ↔ L (s E.root) :=
      (D.feasible_literal hL hD ht).symm.trans (hlit.trans (E.feasible_literal hL hE hs))
    rcases Classical.em (L (t D.root)) with hDt | hDdead
    · have hEs : L (s E.root) := hlive.mp hDt
      have hrt : D.Feasible (routed L) ↔ E.Feasible (routed L) :=
        heq (Tree P × Addr P) (routed L) (possible_routed hL)
      have hns_iff : D.NoSharing ↔ E.NoSharing := by
        have hDrt := D.feasible_routed hL hD ht
        have hErt := E.feasible_routed hL hE hs
        exact ⟨fun hDns => (hErt.mp (hrt.mp (hDrt.mpr ⟨hDt, hDns⟩))).2,
               fun hEns => (hDrt.mp (hrt.mpr (hErt.mpr ⟨hEs, hEns⟩))).2⟩
      rcases Classical.em D.NoSharing with hDns | hDsh
      · exact Or.inr ⟨hDt, hEs, Or.inl ⟨hDns, hns_iff.mp hDns⟩⟩
      · have hEsh : ¬ E.NoSharing := fun hEns => hDsh (hns_iff.mpr hEns)
        have hDE : D.MapsTo E := by
          rcases (D.forall_feasible_imp_iff hL hD ht E hE hs hEs).mp
              (fun V R hR hER => (heq V R hR).mpr hER) with ⟨_, hDns⟩ | hmap
          · exact False.elim (hDsh hDns)
          · exact hmap
        have hED : E.MapsTo D := by
          rcases (E.forall_feasible_imp_iff hL hE hs D hD ht hDt).mp
              (fun V R hR hDR => (heq V R hR).mp hDR) with ⟨_, hEns⟩ | hmap
          · exact False.elim (hEsh hEns)
          · exact hmap
        have hiso : D.Isomorphic E :=
          (D.isomorphic_iff_mapsTo E hD (D.unfolds_iff.mp ⟨t, ht⟩) hE).mpr ⟨hDE, hED⟩
        exact Or.inr ⟨hDt, hEs, Or.inr hiso⟩
    · exact Or.inl ⟨hDdead, fun hEs => hDdead (hlive.mpr hEs)⟩
  · intro h V R hR
    rcases h with ⟨hDdead, hEdead⟩ | ⟨hDt, hEs, hcase⟩
    · exact ⟨fun hDF => False.elim (hDdead ((hR (t D.root)).mp (D.possible_of_feasible ht hDF))),
             fun hEF => False.elim (hEdead ((hR (s E.root)).mp (E.possible_of_feasible hs hEF)))⟩
    · rcases hcase with ⟨hDns, hEns⟩ | hiso
      · exact ⟨fun _ => (E.forall_feasible_iff hL hE hs).mpr ⟨hEs, hEns⟩ V R hR,
               fun _ => (D.forall_feasible_iff hL hD ht).mpr ⟨hDt, hDns⟩ V R hR⟩
      · exact (D.isomorphic_iff_feasible_equiv E hD (D.unfolds_iff.mp ⟨t, ht⟩) hE).mp hiso V R

/-- Identification in the `L`-permitted shared regime: whenever `D` is rooted,
unfolding, `L`-permitted at its root, and has genuine sharing, feasibility
equivalence across all `L`-compatible laws identifies `D` up to isomorphism
against every rooted diagram `E`, without presupposing an unfolding of `E`
(in the forward direction an unfolding `s` of `E` is derived from feasibility
under `literal L`, forcing `E` to be `L`-live, shared, and isomorphic to `D`;
in the reverse direction `WellFounded E.Earlier` is derived from isomorphism
via `WiringIdentity`). -/
theorem isomorphic_iff_feasible_equiv_over_of_sharing {L : Tree P → Prop} (hL : Hereditary L)
    (hD : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t)
    (hDt : L (t D.root)) (hDsh : ¬ D.NoSharing)
    (E : Diagram P M) (hE : E.Rooted) :
    (∀ (V : Type u) (R : Law P V),
        (∀ r, Possible R r ↔ L r) → (D.Feasible R ↔ E.Feasible R)) ↔
      D.Isomorphic E := by
  constructor
  · intro heq
    rcases (heq (Tree P) (literal L) (possible_literal hL)).mp
        ((D.feasible_literal hL hD ht).mpr hDt) with ⟨s, hr⟩
    have hs : E.Unfolds s := fun n => (hr n).2
    rcases (D.feasible_equiv_over_iff hL hD ht E hE hs).mp heq with
      ⟨hDdead, _⟩ | ⟨_, _, hcase⟩
    · exact False.elim (hDdead hDt)
    · rcases hcase with ⟨hDns, _⟩ | hiso
      · exact False.elim (hDsh hDns)
      · exact hiso
  · intro hiso V R _
    exact (D.isomorphic_iff_feasible_equiv E hD (D.unfolds_iff.mp ⟨t, ht⟩) hE).mp hiso V R

end Intrinsic.Formation.Diagram
