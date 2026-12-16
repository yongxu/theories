import ServiceCriterion

/-!
# PhysicalOrHidden: Two Mutually Exclusive Failure Witnesses for Aftercare

Refines the negated coverage criterion of `ServiceCriterion` into two independently auditable
failure witnesses at a `Prior` state `x` needing `aftercare` service:
- `NoRemedy`: a physical failure — `x` is unsettled and every offered `repair` still admits a
  reachable unsettled continuation (leaving no safe `act` or `repair` candidate at `x`).
- `AmbiguousOffers`: an informational ("hidden") failure — at least one safe candidate exists at
  `x`, yet every safe candidate shares a possible reading with an unsafe available offer at some
  `Prior` state. Here "hidden" denotes observational confounding only, with no inference of motive.
- `NoRemedy.not_ambiguous`: at any single state `x`, `NoRemedy` and `AmbiguousOffers` are mutually
  exclusive. Globally, however, a system may fail at multiple states and for different reasons at
  different states.
- `failure_iff`: under the hypotheses of `aftercare_unique_iff`, no robust rule exists iff some
  `Prior` state needing service satisfies `NoRemedy` or `AmbiguousOffers`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S}

/-- Physical failure witness at `x`: `x` is unsettled, and every offered `repair` admits a
reachable continuation that is still unsettled. -/
def NoRemedy (H : Presentation D E) (act repair : E → Prop) (good fixed : S → E → Prop)
    (x : S) : Prop :=
  ¬Settled H act good fixed x ∧
  ∀ d, Offer H repair x d → ∃ t z, AddsOne H d x t ∧ D.Reach t z ∧ ¬Settled H act good fixed z

/-- Informational ("hidden") failure witness at `x`: a safe `act ∨ repair` candidate exists at `x`,
but every safe candidate can emit a reading also emittable by an unsafe available `act ∨ repair`
offer at some `Prior` state. -/
def AmbiguousOffers (H : Presentation D E) (act repair : E → Prop) (good fixed pick : S → E → Prop)
    (R : S → E → O → Prop) (x : S) : Prop :=
  (∃ d, (act d ∨ repair d) ∧ Available H d x ∧ SafeHere H act repair good fixed pick x d) ∧
    ∀ d, (act d ∨ repair d) → Available H d x → SafeHere H act repair good fixed pick x d →
      ∃ y f o, Prior H act repair good pick y ∧ (act f ∨ repair f) ∧ Available H f y ∧
        R x d o ∧ R y f o ∧ ¬SafeHere H act repair good fixed pick y f

variable {H : Presentation D E} {act repair : E → Prop} {good fixed : S → E → Prop}
  {R : S → E → O → Prop}

private theorem no_candidate_of_noRemedy {pick : S → E → Prop} (ex : Exclusive H act) {x : S}
    (hno : NoRemedy H act repair good fixed x) :
    ¬∃ d, (act d ∨ repair d) ∧ Available H d x ∧ SafeHere H act repair good fixed pick x d := by
  rintro ⟨d, hd | hd, hav, hsafe⟩
  · rcases has_commitment hno.1 with ⟨c, hc, hxc⟩
    exact Offer.empty ex ⟨hd, hav⟩ c hxc hc
  · rcases hno.2 d ⟨hd, hav⟩ with ⟨t, z, hadd, hreach, hunset⟩
    exact hunset ((hsafe.2 hd).2 t hadd z hreach)

private theorem noRemedy_of_no_candidate (sep : ∀ d, act d → ¬repair d) {x : S}
    (hneed : (aftercare H act repair good fixed).need x)
    (hno : ¬∃ d, (act d ∨ repair d) ∧ Available H d x ∧
      SafeHere H act repair good fixed (fun _ _ => True) x d) :
    NoRemedy H act repair good fixed x := by
  have hunset : ¬Settled H act good fixed x := by
    rcases hneed with ⟨d, ⟨hd, hav⟩, hgood⟩ | hunset
    · exact False.elim (hno ⟨d, Or.inl hd, hav,
        ⟨fun _ => ⟨hgood, trivial⟩, fun hrep => False.elim (sep d hd hrep)⟩⟩)
    · exact hunset
  refine ⟨hunset, fun d ho => ?_⟩
  rcases ho with ⟨hd, hav⟩
  refine Classical.byContradiction fun hbad => hno ⟨d, Or.inr hd, hav, ?_⟩
  exact ⟨fun hact => False.elim (sep d hact hd), fun _ =>
    ⟨hunset, fun t hadd z hreach =>
      Classical.byContradiction fun hns => hbad ⟨t, z, hadd, hreach, hns⟩⟩⟩

/-- At any single state `x`, `NoRemedy` and `AmbiguousOffers` are mutually exclusive;
globally, different states may fail for different reasons. -/
theorem NoRemedy.not_ambiguous {pick : S → E → Prop} (ex : Exclusive H act) {x : S}
    (hno : NoRemedy H act repair good fixed x) :
    ¬AmbiguousOffers H act repair good fixed pick R x :=
  fun hamb => no_candidate_of_noRemedy ex hno hamb.1

/-- No robust reading rule for `aftercare` exists iff some `Prior` state needing service
exhibits either a physical failure (`NoRemedy`) or an informational failure (`AmbiguousOffers`). -/
theorem failure_iff (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d) (total : ∀ x e, ∃ o, R x e o)
    (unique : ∀ z d e, good z d → good z e → d = e) :
    (¬ ∃ rule, Robust H (aftercare H act repair good fixed) R rule) ↔
      ∃ x, Prior H act repair good (fun _ _ => True) x ∧
        (aftercare H act repair good fixed).need x ∧
        (NoRemedy H act repair good fixed x ∨
          AmbiguousOffers H act repair good fixed (fun _ _ => True) R x) := by
  rw [aftercare_unique_iff ex once sep total unique]
  constructor
  · intro hncov
    have hfail : ∃ x, Prior H act repair good (fun _ _ => True) x ∧
        (aftercare H act repair good fixed).need x ∧
        ∀ d, (act d ∨ repair d) → Available H d x →
          ¬∀ o, R x d o → Acceptable H act repair good fixed (fun _ _ => True) R o := by
      apply Classical.byContradiction
      intro hno
      apply hncov
      intro x hpr hneed
      apply Classical.byContradiction
      intro hnd
      exact hno ⟨x, hpr, hneed, fun d hd hav hacc => hnd ⟨d, hd, hav, hacc⟩⟩
    rcases hfail with ⟨x, hpr, hneed, hbad⟩
    refine ⟨x, hpr, hneed, ?_⟩
    by_cases hcand : ∃ d, (act d ∨ repair d) ∧ Available H d x ∧
        SafeHere H act repair good fixed (fun _ _ => True) x d
    · refine Or.inr ⟨hcand, fun d hd hav _ => Classical.byContradiction fun hno => ?_⟩
      apply hbad d hd hav
      intro o hrxo y f hpry hf havy hryo
      exact Classical.byContradiction fun hnsafe =>
        hno ⟨y, f, o, hpry, hf, havy, hrxo, hryo, hnsafe⟩
    · exact Or.inl (noRemedy_of_no_candidate sep hneed hcand)
  · rintro ⟨x, hpr, hneed, hfail⟩ hcov
    rcases hcov x hpr hneed with ⟨d, hd, hav, hacc⟩
    rcases total x d with ⟨o₀, hrxo₀⟩
    have hsafe : SafeHere H act repair good fixed (fun _ _ => True) x d :=
      hacc o₀ hrxo₀ x d hpr hd hav hrxo₀
    rcases hfail with hno | hamb
    · exact no_candidate_of_noRemedy ex hno ⟨d, hd, hav, hsafe⟩
    · rcases hamb.2 d hd hav hsafe with ⟨y, f, o, hpry, hf, havy, hrxo, hryo, hnsafe⟩
      exact hnsafe (hacc o hrxo y f hpry hf havy hryo)

end Intrinsic.Repair
