import Becoming.World
import Becoming.Reading
import Becoming.OverExchange
import Becoming.ExchangePremises
import Becoming.Runs
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Local Exchange-Law Representation: Exact `World ↔ ExchangeLaw` Characterization

1. **Exact representation of balanced worlds (`balanced_world_exact_exchangeLaw_representation`):**
   Every balanced `World` is realized as a feasible course of a non-anticipating `ExchangeLaw` with
   idle rest; conversely every feasible course of a non-anticipating `ExchangeLaw` induces a
   `World.ReadOffExchange` with idle rest.
2. **Open-rest absorption (`any_world_admits_open_exchangeLaw_with_rest`):**
   Even an unbalanced `World` admits a balanced non-anticipating `ExchangeLaw` over `Option w.Relatum`
   once the rest of the unfolding is counted (`World.withRest_balanced`).
3. **Finite single-step realizability (`closed_step_exchange_iff_total_conserved`,
   `dissipative_step_exchange_iff_total_le`):**
   A single-step transition `h₀ → h₁` over a finite condition list `cs` admits a closed (resp.
   dissipative) finite-participant transfer step iff `total cs h₁ = total cs h₀` (resp. `≤`).
4. **Locality via modal closure (`exchangeLaw_local_through_obs_iff_fiber_closed`) and
   course-vs-law underdetermination (`course_history_cannot_fix_exchangeLaw`):**
   Reading through couplings `obs` is exact `Kernel.Modal.Closed` on `AlikeThroughUpTo` fibers,
   while realized courses `(levels, course)` underdetermine counterfactual `RespondsBelow` laws.
-/

namespace ExchangeLawRepresentation.LocalExchangeCharacterization

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## 1. Exact `World ↔ ExchangeLaw` Representation -/

theorem elr_add_sub_cancel_nat (a : Nat) : ∀ c : Nat, a + c - c = a
  | 0 => rfl
  | c + 1 => (Nat.succ_sub_succ (a + c) c).trans (elr_add_sub_cancel_nat a c)

/-- Canonical non-anticipating `ExchangeLaw` reading the step-indexed exchanges of a `World`. -/
def worldToExchangeLaw (w : World) : ExchangeLaw w.Relatum w.Relatum where
  take t f _ c := w.flow.take t f c
  give t f _ c := w.flow.give t f c

theorem worldToExchangeLaw_nonanticipating (w : World) :
    (worldToExchangeLaw w).Nonanticipating :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl⟩

theorem worldToExchangeLaw_levels (w : World) (bal : w.Balanced) :
    ∀ t c, (worldToExchangeLaw w).levels w.flow.present (w.web.level 0) t c = w.web.level t c
  | 0, _ => rfl
  | t + 1, c => by
    have ih : (worldToExchangeLaw w).levels w.flow.present (w.web.level 0) t c = w.web.level t c :=
      worldToExchangeLaw_levels w bal t c
    have step :
        (worldToExchangeLaw w).levels w.flow.present (w.web.level 0) (t + 1) c =
          (worldToExchangeLaw w).levels w.flow.present (w.web.level 0) t c +
            w.flow.given t c - w.flow.taken t c :=
      ExchangeLaw.levels_succ (law := worldToExchangeLaw w) (present := w.flow.present)
        (start := w.web.level 0) t c
    have eqSub :
        w.web.level t c + w.flow.given t c - w.flow.taken t c = w.web.level (t + 1) c :=
      (congrArg (· - w.flow.taken t c) (bal t c).symm).trans (elr_add_sub_cancel_nat _ _)
    exact step.trans ((congrArg (fun x => x + w.flow.given t c - w.flow.taken t c) ih).trans eqSub)

theorem balanced_world_feasible (w : World) (bal : w.Balanced) :
    (worldToExchangeLaw w).Feasible w.flow.present (w.web.level 0) :=
  fun t c => by
    have hEq := worldToExchangeLaw_levels w bal t c
    have hBal : w.web.level (t + 1) c + w.flow.taken t c = w.web.level t c + w.flow.given t c :=
      bal t c
    have hLe : w.flow.taken t c ≤ w.web.level t c + w.flow.given t c :=
      Nat.le_trans (Nat.le_add_left _ (w.web.level (t + 1) c)) (Nat.le_of_eq hBal)
    exact Eq.subst
      (motive := fun x =>
        ((worldToExchangeLaw w).course w.flow.present (w.web.level 0)).taken t c ≤
          x + ((worldToExchangeLaw w).course w.flow.present (w.web.level 0)).given t c)
      hEq.symm hLe

/-- **Exact Representation Slice (`balanced_world_exact_exchangeLaw_representation`):**
Every balanced `World` is realized as a feasible course of a non-anticipating `ExchangeLaw` with
idle rest; conversely, every feasible course of a non-anticipating `ExchangeLaw` generates a
`World.ReadOffExchange` with idle rest. -/
theorem balanced_world_exact_exchangeLaw_representation (w : World) (bal : w.Balanced)
    (need : Nat → w.Relatum → w.Relatum → Nat) :
    ∃ (law : ExchangeLaw w.Relatum w.Relatum) (present : Nat → List w.Relatum)
      (start : w.Relatum → Nat),
      law.Nonanticipating ∧
      law.Feasible present start ∧
      (∀ t c, law.levels present start t c = w.web.level t c) ∧
      (∀ t f c, (law.course present start).take t f c = w.flow.take t f c ∧
        (law.course present start).give t f c = w.flow.give t f c) ∧
      ((law.readWorld present start need).ReadOffExchange ∧
        ∀ t, ¬ (law.readWorld present start need).withRest.web.active t none) :=
  ⟨worldToExchangeLaw w, w.flow.present, w.web.level 0,
   worldToExchangeLaw_nonanticipating w,
   balanced_world_feasible w bal,
   worldToExchangeLaw_levels w bal,
   fun _ _ _ => ⟨rfl, rfl⟩,
   ExchangeLaw.readWorld_readOffExchange need,
   (ExchangeLaw.readWorld_closed_iff (law := worldToExchangeLaw w)
     (present := w.flow.present) (start := w.web.level 0) (need := need)
     (worldToExchangeLaw_nonanticipating w)).mpr (balanced_world_feasible w bal)⟩

/-- **Open-Rest Absorption (`any_world_admits_open_exchangeLaw_with_rest`):**
Even an unbalanced `World` admits a balanced non-anticipating `ExchangeLaw` once the rest of the
unfolding (`none`) is counted via `World.withRest`. -/
theorem any_world_admits_open_exchangeLaw_with_rest (w : World) :
    ∃ (law : ExchangeLaw (Option w.Relatum) (Option w.Relatum))
      (present : Nat → List (Option w.Relatum)) (start : Option w.Relatum → Nat),
      law.Nonanticipating ∧
      law.Feasible present start ∧
      (∀ t c, law.levels present start t c = w.withRest.web.level t c) ∧
      (∀ t f c, (law.course present start).take t f c = w.withRest.flow.take t f c ∧
        (law.course present start).give t f c = w.withRest.flow.give t f c) :=
  ⟨worldToExchangeLaw w.withRest, w.withRest.flow.present, w.withRest.web.level 0,
   worldToExchangeLaw_nonanticipating w.withRest,
   balanced_world_feasible w.withRest World.withRest_balanced,
   worldToExchangeLaw_levels w.withRest World.withRest_balanced,
   fun _ _ _ => ⟨rfl, rfl⟩⟩

/-! ## 2. Finite-List Single-Step Conservation & Dissipation Realizability -/

/-- A closed single-step transfer over `cs`: participating members all belong to `cs`, every
condition in `cs` changes by what is given minus taken, and each participant conserves its total
across `cs` (no external source or sink). -/
def ClosedStepExchange {C : Type} (cs : List C) (h₀ h₁ : C → Nat) : Prop :=
  ∃ (present : List C) (take give : C → C → Nat),
    (∀ f, f ∈ present → f ∈ cs) ∧
    (∀ f, f ∈ present → total cs (take f) = total cs (give f)) ∧
    (∀ c, c ∈ cs → h₁ c + total present (fun f => take f c) = h₀ c + total present (fun f => give f c))

/-- A dissipative single-step transfer over `cs`: each participant gives at most what it takes
from `cs`. -/
def DissipativeStepExchange {C : Type} (cs : List C) (h₀ h₁ : C → Nat) : Prop :=
  ∃ (present : List C) (take give : C → C → Nat),
    (∀ f, f ∈ present → f ∈ cs) ∧
    (∀ f, f ∈ present → total cs (give f) ≤ total cs (take f)) ∧
    (∀ c, c ∈ cs → h₁ c + total present (fun f => take f c) = h₀ c + total present (fun f => give f c))

theorem closed_step_exchange_iff_total_conserved {C : Type} (cs : List C) (h₀ h₁ : C → Nat) :
    ClosedStepExchange cs h₀ h₁ ↔ total cs h₁ = total cs h₀ := by
  constructor
  · intro ⟨present, take, give, _, hCons, hBal⟩
    have hLhs :
        total cs h₁ + total present (fun f => total cs (take f)) =
          total cs (fun c => h₁ c + total present (fun f => take f c)) :=
      (congrArg (total cs h₁ + ·) (total_swap take cs present)).trans
        (total_add h₁ (fun c => total present (fun f => take f c)) cs).symm
    have hRhs :
        total cs h₀ + total present (fun f => total cs (give f)) =
          total cs (fun c => h₀ c + total present (fun f => give f c)) :=
      (congrArg (total cs h₀ + ·) (total_swap give cs present)).trans
        (total_add h₀ (fun c => total present (fun f => give f c)) cs).symm
    have hMid :
        total cs (fun c => h₁ c + total present (fun f => take f c)) =
          total cs (fun c => h₀ c + total present (fun f => give f c)) :=
      total_congr_on fun c hc => hBal c hc
    have hEqCons :
        total present (fun f => total cs (take f)) =
          total present (fun f => total cs (give f)) :=
      total_congr_on fun f hf => hCons f hf
    have hSumEq :
        total cs h₁ + total present (fun f => total cs (take f)) =
          total cs h₀ + total present (fun f => total cs (take f)) :=
      hLhs.trans (hMid.trans (hRhs.symm.trans (congrArg (total cs h₀ + ·) hEqCons.symm)))
    exact Becoming.add_right_cancel _ hSumEq
  · intro hTot
    cases cs with
    | nil =>
      refine ⟨[], fun _ _ => 0, fun _ _ => 0, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun _ hc => nomatch hc)⟩
    | cons a₀ rest =>
      refine ⟨[a₀], fun _ c => h₀ c, fun _ c => h₁ c, ?_, ?_, ?_⟩
      · intro f hm
        cases hm with
        | head => exact List.Mem.head rest
        | tail _ hm' => exact nomatch hm'
      · intro _ _
        exact hTot.symm
      · intro c _
        show h₁ c + (h₀ c + 0) = h₀ c + (h₁ c + 0)
        rw [Nat.add_zero, Nat.add_zero, Nat.add_comm]

theorem dissipative_step_exchange_iff_total_le {C : Type} (cs : List C) (h₀ h₁ : C → Nat) :
    DissipativeStepExchange cs h₀ h₁ ↔ total cs h₁ ≤ total cs h₀ := by
  constructor
  · intro ⟨present, take, give, _, hDiss, hBal⟩
    have hLhs :
        total cs h₁ + total present (fun f => total cs (take f)) =
          total cs (fun c => h₁ c + total present (fun f => take f c)) :=
      (congrArg (total cs h₁ + ·) (total_swap take cs present)).trans
        (total_add h₁ (fun c => total present (fun f => take f c)) cs).symm
    have hRhs :
        total cs h₀ + total present (fun f => total cs (give f)) =
          total cs (fun c => h₀ c + total present (fun f => give f c)) :=
      (congrArg (total cs h₀ + ·) (total_swap give cs present)).trans
        (total_add h₀ (fun c => total present (fun f => give f c)) cs).symm
    have hMid :
        total cs (fun c => h₁ c + total present (fun f => take f c)) =
          total cs (fun c => h₀ c + total present (fun f => give f c)) :=
      total_congr_on fun c hc => hBal c hc
    have hLeGive :
        total present (fun f => total cs (give f)) ≤
          total present (fun f => total cs (take f)) :=
      total_le present fun f hf => hDiss f hf
    have hSumLe :
        total cs h₁ + total present (fun f => total cs (take f)) ≤
          total cs h₀ + total present (fun f => total cs (take f)) :=
      Nat.le_trans (Nat.le_of_eq (hLhs.trans (hMid.trans hRhs.symm)))
        (Nat.add_le_add_left hLeGive (total cs h₀))
    exact Becoming.le_of_add_le_add_right _ hSumLe
  · intro hTot
    cases cs with
    | nil =>
      refine ⟨[], fun _ _ => 0, fun _ _ => 0, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun _ hc => nomatch hc)⟩
    | cons a₀ rest =>
      refine ⟨[a₀], fun _ c => h₀ c, fun _ c => h₁ c, ?_, ?_, ?_⟩
      · intro f hm
        cases hm with
        | head => exact List.Mem.head rest
        | tail _ hm' => exact nomatch hm'
      · intro _ _
        exact hTot
      · intro c _
        show h₁ c + (h₀ c + 0) = h₀ c + (h₁ c + 0)
        rw [Nat.add_zero, Nat.add_zero, Nat.add_comm]

/-- Sharp counterexample: a unit net gain over `[()]` cannot be realized as a closed or
dissipative finite exchange without an external source. -/
theorem closed_and_dissipative_step_fail_on_net_gain :
    ¬ ClosedStepExchange [()] (fun _ => 0) (fun _ => 1) ∧
    ¬ DissipativeStepExchange [()] (fun _ => 0) (fun _ => 1) :=
  ⟨fun h => Nat.zero_ne_one ((closed_step_exchange_iff_total_conserved [()] _ _).mp h).symm,
   fun h => Nat.not_succ_le_zero 0 ((dissipative_step_exchange_iff_total_le [()] _ _).mp h)⟩

/-! ## 3. Locality via Modal Closure & Course-vs-Law Underdetermination -/

/-- **Exact Locality Characterization (`exchangeLaw_local_through_obs_iff_fiber_closed`):**
A `ExchangeLaw` reads through coupling `obs` for members outside `part` iff for every such
member `h`, step `t`, and reference history `l₀`, `GivesAlike t h l₀` is `Kernel.Modal.Closed`
along `W.AlikeThroughUpTo obs h · · t` fibers. -/
theorem exchangeLaw_local_through_obs_iff_fiber_closed {F C : Type}
    (law : ExchangeLaw F C) (W : Web F C) (obs : F → C → Prop) (part : F → Bool) :
    law.Through W obs part ↔
      ∀ h, part h = false → ∀ t l₀,
        Closed (fun l l' => W.AlikeThroughUpTo obs h l l' t) (fun l => law.GivesAlike t h l₀ l) := by
  constructor
  · intro hThrough h hOut t l₀ l hGive l' hAlike c
    have hStep := hThrough h hOut t l l' hAlike c
    exact ⟨(hGive c).1.trans hStep.1, (hGive c).2.trans hStep.2⟩
  · intro hClosed h hOut t l l' hAlike
    exact hClosed h hOut t l l (fun _ => ⟨rfl, rfl⟩) l' hAlike

/-- Any `AlikeThroughUpTo` fiber split in step exchanges refutes `ExchangeLaw.Through` and refutes
every `AlikeThroughUpTo`-closed local summary certificate. -/
theorem fiber_split_refutes_exchangeLaw_through {F C : Type}
    (law : ExchangeLaw F C) (W : Web F C) (obs : F → C → Prop) (part : F → Bool)
    {h : F} (hOut : part h = false) {t : Nat} {l₁ l₂ : Nat → C → Nat}
    (hAlike : W.AlikeThroughUpTo obs h l₁ l₂ t)
    (hSplit : ¬ law.GivesAlike t h l₁ l₂)
    (Target : (Nat → C → Nat) → Prop) (hYes : Target l₁) (hNo : ¬ Target l₂)
    (cert : (Nat → C → Nat) → Prop)
    (hCertClosed : Closed (fun a b => W.AlikeThroughUpTo obs h a b t) cert) :
    ¬ law.Through W obs part ∧
    ¬ ((∀ l, Target l → cert l) ∧ (∀ l, cert l → Target l)) :=
  ⟨fun hThrough => hSplit (hThrough h hOut t l₁ l₂ hAlike),
   (agree_refutes_closed_cert hAlike hYes hNo cert hCertClosed).2.2⟩

/-- Two non-anticipating `ExchangeLaw`s share the same realized course over `single` from `fun _ => 1`. -/
def SameCourseFromOne (law₁ law₂ : ExchangeLaw Unit Unit) : Prop :=
  (∀ t c, law₁.levels ExchangeLaw.single (fun _ => 1) t c =
      law₂.levels ExchangeLaw.single (fun _ => 1) t c) ∧
    ∀ t f c,
      (law₁.course ExchangeLaw.single (fun _ => 1)).take t f c =
        (law₂.course ExchangeLaw.single (fun _ => 1)).take t f c ∧
      (law₁.course ExchangeLaw.single (fun _ => 1)).give t f c =
        (law₂.course ExchangeLaw.single (fun _ => 1)).give t f c

/-- **Course-vs-Law Underdetermination (`course_history_cannot_fix_exchangeLaw`):**
Realized level-and-exchange courses `(levels, course)` strictly underdetermine counterfactual
`RespondsBelow` requirements: `ExchangeLaw.responsive` and `ExchangeLaw.unresponsive` produce
identical courses for all `t`, yet any certificate closed under `SameCourseFromOne` cannot be both
sound and complete for `RespondsBelow` at step `0`. -/
theorem course_history_cannot_fix_exchangeLaw
    (cert : ExchangeLaw Unit Unit → Prop)
    (hClosed : Closed SameCourseFromOne cert) :
    SameCourseFromOne ExchangeLaw.responsive ExchangeLaw.unresponsive ∧
    (ExchangeLaw.responsive.readWeb ExchangeLaw.single (fun _ => 1) ExchangeLaw.needOne).requires 0 () () ∧
    ¬ (ExchangeLaw.unresponsive.readWeb ExchangeLaw.single (fun _ => 1) ExchangeLaw.needOne).requires 0 () () ∧
    ¬ ((∀ law, (law.readWeb ExchangeLaw.single (fun _ => 1) ExchangeLaw.needOne).requires 0 () () → cert law) ∧
       (∀ law, cert law → (law.readWeb ExchangeLaw.single (fun _ => 1) ExchangeLaw.needOne).requires 0 () ())) :=
  have hPair := ExchangeLaw.requirement_beyond_course
  ⟨hPair.1,
   hPair.2.1 0,
   hPair.2.2 0,
   (agree_refutes_closed_cert
     (Agree := SameCourseFromOne)
     (PropU := fun law => (law.readWeb ExchangeLaw.single (fun _ => 1) ExchangeLaw.needOne).requires 0 () ())
     hPair.1 (hPair.2.1 0) (hPair.2.2 0) cert hClosed).2.2⟩

end ExchangeLawRepresentation.LocalExchangeCharacterization
