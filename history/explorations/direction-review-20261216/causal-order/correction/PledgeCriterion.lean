import PledgeLower
import PledgeCounter
import PledgeDue
import PledgeAlways

set_option autoImplicit false

/-!
# Pledge Service Criteria and Bounded-Entry Characterization

Equates live pledge service (`Possible`), finite-state live pledge service (`Small`), and
eventual-delivery service (`Kept`) with stage-wise (`ByStage`) and uniform (`Uniform`) coverage,
and characterizes when every servable pledge can be kept in terms of `BoundedEntry`.
-/

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I : Type u} {D : System S} {A : Type} {H : Presentation D I} {C : A → I → Prop}

/-- `openNow` is servable under the coarsest receipt `same` via some small-indexed fixed menu
family `B : Type`, with no height or shape bound on menus. -/
def Possible (H : Presentation D I) (C : A → I → Prop) : Prop :=
  ∃ (B : Type) (menu : B → Node I A → Prop), CanServe (model H C) (openNow H C) menu same

/-- `openNow` admits finite-state live service under `same` via some small-indexed fixed menu
family `B : Type`, with no height or shape bound on menus. -/
def Small (H : Presentation D I) (C : A → I → Prop) : Prop :=
  ∃ (B : Type) (menu : B → Node I A → Prop), FiniteService (model H C) (openNow H C) (fixedMenus menu) same

/-- `complete` is served by some controller with arbitrary state-reading supply and arbitrary
receipt routing, with progress governed solely by `Serves`. -/
def Kept (H : Presentation D I) (C : A → I → Prop) : Prop :=
  ∃ (B : Type) (M V : Type u) (supply : B → Cut H C → Node I A → Prop)
    (route : Node I A → Option M) (step : M → V → V) (init : V) (pick : V → B),
    Serves (model H C) (complete H C) supply route step init pick

/-- Live pledge service under `same` is equivalent to stage-wise coverage `ByStage H C`. -/
theorem possible_iff : Possible H C ↔ ByStage H C := by
  constructor
  · rintro ⟨_, _, _, _, _, _, ok⟩
    exact by_stage ok
  · intro h
    exact ⟨A, choose, can_open h⟩

/-- Finite-state live pledge service under `same` is equivalent to uniform coverage `Uniform C`. -/
theorem small_iff : Small H C ↔ Uniform C := by
  constructor
  · rintro ⟨_, _, _, _, _, pick, ⟨vs, hvs⟩, ok⟩
    refine uniform_of_used ok ⟨vs.map pick, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact List.mem_map.mpr ⟨z.2, hvs z.2 trivial, rfl⟩
  · intro uC
    exact ⟨A, choose, finite_open uC same⟩

/-- Eventual-delivery service of `complete` (even with unrestricted supply and routing) is
equivalent to uniform coverage `Uniform C`. -/
theorem kept_iff : Kept H C ↔ Uniform C := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, ok⟩
    exact promised_everywhere ok
  · intro uC
    rcases finite_complete uC same with ⟨V, step, init, pick, _, ok⟩
    exact ⟨A, PUnit.{u+1}, V, fixedMenus choose, same, step, init, pick, ok⟩

/-- Eventual-delivery service is equivalent to finite-state live pledge service. -/
theorem kept_iff_small : Kept H C ↔ Small H C :=
  kept_iff.trans small_iff.symm

/-- Every historical event of `H` is visible within some uniform finite path-length bound. -/
def BoundedEntry (H : Presentation D I) : Prop := ∃ n, ∀ i, Short H n i

/-- Every servable pledge on `H` can be kept iff `H` has bounded entry. -/
theorem every_pledge_iff (H : Presentation D I) :
    (∀ (A : Type) (C : A → I → Prop), Possible H C → Kept H C) ↔ BoundedEntry H := by
  constructor
  · intro h
    have hpos : Possible H (Short H) :=
      possible_iff.mpr (fun n => ⟨n, fun _ hi => hi⟩)
    exact kept_iff.mp (h Nat (Short H) hpos)
  · rintro ⟨n, hn⟩ A C hpos
    rcases possible_iff.mp hpos n with ⟨a, ha⟩
    exact kept_iff.mpr ⟨a, fun i => ha i (hn i)⟩

/-- There exists a pledge that is `Possible` yet neither `Small` nor `Kept` iff `H` lacks bounded
entry. -/
theorem gap_iff (H : Presentation D I) :
    (∃ (A : Type) (C : A → I → Prop), Possible H C ∧ ¬Small H C ∧ ¬Kept H C) ↔ ¬BoundedEntry H := by
  constructor
  · rintro ⟨A, C, hpos, _, hnotkept⟩ hb
    exact hnotkept ((every_pledge_iff H).mpr hb A C hpos)
  · intro hnb
    refine ⟨Nat, Short H, possible_iff.mpr (fun n => ⟨n, fun _ hi => hi⟩), ?_, ?_⟩
    · intro hs
      exact hnb (small_iff.mp hs)
    · intro hk
      exact hnb (kept_iff.mp hk)

end Intrinsic.Repair.Receipt.Pledge
