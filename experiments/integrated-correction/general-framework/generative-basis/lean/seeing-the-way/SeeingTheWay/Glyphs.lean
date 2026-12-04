import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.GrammarLaws

/-!
# Seeing the Way · Core Predicates & Fixed Points (`SeeingTheWay.Glyphs`)

`0`-axiom (`[]`, zero Mathlib, zero L2/L3; depends only on `Init`, `Becoming.Kernel.*`, and
transitive `Std` via `GenerativeCore`) mathematical foundation for `SeeingTheWay`, using canonical
Tier-1 English identifiers mapped directly to `Becoming.Kernel.Modal.{Closed, Box, Gfp, ContextEq,
ParamIndep, ExactSummary}`, `Becoming.Kernel.DissipativeOpen`, and `Becoming.Kernel.Enriched`.
-/

namespace SeeingTheWay

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u v w z

/-- Co-habited causal field: shared world carrier `World`, causal transition relation `step`,
and contextual viability predicate `viable : Context → World → Prop`. -/
structure DaoField (World : Type u) (Context : Type v) where
  step : World → World → Prop
  viable : Context → World → Prop

/-- All-context viability: state `x` is viable in every context `c : Context`. -/
def viableAll {World : Type u} {Context : Type v} (F : DaoField World Context) (x : World) : Prop :=
  ∀ c : Context, F.viable c x

/-- Guarded step operator for `Dao`: viable in all contexts now and all causal successors remain in `P`. -/
def daoGuardOp {World : Type u} {Context : Type v} (F : DaoField World Context) :
    (World → Prop) → (World → Prop) :=
  guardBoxOp F.step (viableAll F)

/-- **Dao (`Dao F`)**: greatest fixed point (`Gfp`) invariant of all-context viability closed under `F.step`. -/
def Dao {World : Type u} {Context : Type v} (F : DaoField World Context) : World → Prop :=
  Gfp (daoGuardOp F)

/-- `P` is a sound closed invariant on `F`: all-context viable and `Closed` under `F.step`. -/
def SoundClosed {World : Type u} {Context : Type v} (F : DaoField World Context) (P : World → Prop) : Prop :=
  (∀ x, P x → viableAll F x) ∧ Closed F.step P

/-- `P` is a maximal sound closed invariant on `F`. -/
def MaximalSoundClosed {World : Type u} {Context : Type v} (F : DaoField World Context) (P : World → Prop) : Prop :=
  SoundClosed F P ∧ ∀ Q : World → Prop, SoundClosed F Q → ∀ x, Q x → P x

/-- `daoGuardOp F` is monotone. -/
theorem daoGuardOp_mono {World : Type u} {Context : Type v} (F : DaoField World Context) :
    MonotoneOp (daoGuardOp F) :=
  guardBoxOp_mono F.step (viableAll F)

/-- Fixed-point characterization of `Dao`. -/
theorem dao_fixed {World : Type u} {Context : Type v} (F : DaoField World Context) (x : World) :
    Dao F x ↔ viableAll F x ∧ Box F.step (Dao F) x :=
  gfp_fixed (daoGuardOp_mono F) x

/-- Every state in `Dao F` is viable in all contexts. -/
theorem dao_viableAll {World : Type u} {Context : Type v} (F : DaoField World Context) {x : World}
    (hx : Dao F x) : viableAll F x :=
  ((dao_fixed F x).mp hx).1

/-- `Dao F` is closed under causal transitions `F.step`. -/
theorem dao_closed {World : Type u} {Context : Type v} (F : DaoField World Context) :
    Closed F.step (Dao F) :=
  fun x hx => ((dao_fixed F x).mp hx).2

/-- `Dao F` is a sound closed invariant. -/
theorem dao_soundClosed {World : Type u} {Context : Type v} (F : DaoField World Context) :
    SoundClosed F (Dao F) :=
  ⟨fun _ hx => dao_viableAll F hx, dao_closed F⟩

/-- Greatest-invariant law: every sound closed invariant is contained in `Dao F`. -/
theorem dao_greatest {World : Type u} {Context : Type v} (F : DaoField World Context) {P : World → Prop}
    (hS : SoundClosed F P) : ∀ x, P x → Dao F x :=
  gfp_greatest (fun x hx => ⟨hS.1 x hx, hS.2 x hx⟩)

/-- `Dao F` is a maximal sound closed invariant. -/
theorem dao_maximalSoundClosed {World : Type u} {Context : Type v} (F : DaoField World Context) :
    MaximalSoundClosed F (Dao F) :=
  ⟨dao_soundClosed F, fun _ hS => dao_greatest F hS⟩

/-- Every maximal sound closed invariant coincides pointwise with `Dao F`. -/
theorem maximalSoundClosed_iff_dao {World : Type u} {Context : Type v} (F : DaoField World Context)
    {P : World → Prop} (hM : MaximalSoundClosed F P) : ∀ x, P x ↔ Dao F x :=
  fun x => ⟨dao_greatest F hM.1 x, hM.2 (Dao F) (dao_soundClosed F) x⟩

/-- `Dao F` is preserved along the reflexive-transitive grammar closure `Becoming.«所闭» F.step`. -/
theorem dao_preserved_along_closure {World : Type u} {Context : Type v} (F : DaoField World Context)
    {x y : World} (hx : Dao F x) (hCl : Becoming.«所闭» F.step x y) : Dao F y :=
  closed_closure (dao_closed F) hx hCl

/-- Representation hygiene guardrail: `Dao F x` is independent of external parameter labels (`ParamIndep`). -/
theorem dao_label_independent {World : Type u} {Context : Type v} {Label : Type w} (x : World) :
    ParamIndep (fun (F : DaoField World Context) (_ : Label) => Dao F x) :=
  paramIndep_of_dynamics (fun F : DaoField World Context => Dao F x)

/-- Exact summary characterization via fibers (`exactSummary_iff_fibers`). -/
theorem passthrough_iff_context_eq {World : Type u} {Context : Type v} {Obs : Type w}
    (L : Context → World → Prop) (q : World → Obs) :
    ExactSummary L q ↔ ∀ s t, q s = q t → ContextEq L s t :=
  exactSummary_iff_fibers L q

/-- Dissipative mutual coupling enters `Dao` under explicit Rule-2 neutrality premise. -/
theorem dissipative_cyclic_enters_dao {X₁ : Type u} {U₁ : Type v} {Y₁ : Type w}
    {X₂ : Type u} {U₂ : Type v} {Y₂ : Type w}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allow : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat) :
    (∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) →
        D₁.inRate u₁ (D₁.out x₁ u₁) + D₂.inRate u₂ (D₂.out x₂ u₂) ≤
        D₁.outRate u₁ (D₁.out x₁ u₁) + D₂.outRate u₂ (D₂.out x₂ u₂)) →
      let F : DaoField (X₁ × X₂) Unit :=
        { step := (coupledPair D₁ D₂).allowedStepRel Allow
          viable := fun _ p => D₁.storage p.1 + D₂.storage p.2 ≤ R }
      ∀ x₁ x₂, D₁.storage x₁ + D₂.storage x₂ ≤ R → Dao F (x₁, x₂) := by
  intro hNeu F x₁ x₂ hSub
  have hInv := (cyclic_pair_dissipative_invariant D₁ D₂ Allow R hNeu).1
  exact dao_greatest F ⟨fun p hp _ => hp, hInv⟩ (x₁, x₂) hSub

end SeeingTheWay
