import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import CryptoClosure.CommitmentAndAntiRewrite

/-!
# Sudden Cryptographic Assumption Collapse vs. `CutAt` Migration Headroom (`CryptoClosure.PremiseCollapseHeadroom`)

Closure #5 (`FPC3` `L1`, strictly `0` axioms `[]`, `Init`-only, zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero duplicate `FiberSplit`/`ParamIndep`/`FinitePrefix*`).

Formalizes:
1. **Sudden Computational-Trapdoor Collapse vs. `CutAt` Migration Deadline & `DiscreteDissipative`:**
   Models an assumption breaking at step `t_break` with migration starting at `migrateStart` of
   duration `migrateSteps`, safety floor `0 < floor`, and reserve margin `margin`.
   - `sudden_assumption_collapse_breaches_if_margin_lt_migration`: when `margin < migrateSteps` and
     migration is reactive (`t_break ≤ migrateStart`), the survival predicate `ViableAt` hits an
     exact `Becoming.Kernel.FiniteCounting.CutAt` point of no return at `t_break + margin + 1`, and
     reactive completion at `migrateStart + migrateSteps` strictly breaches `floor`.
   - `preemptive_migration_headroom_preserves_viability`: conversely, preemptive migration
     (`migrateStart + migrateSteps ≤ t_break`) OR completion within the exposure headroom
     (`migrateStart + migrateSteps ≤ t_break + margin`, e.g., `migrateStart = t_break` with
     `migrateSteps ≤ margin`) preserves `ViableAt` for all `t`, and post-migration states enter
     `Becoming.Kernel.Modal.Gfp` of `migrationDissipative` via `neutral_pair_gfp_viability`.
2. **Information-Theoretic / Hash-Binding Immunity Separation:**
   - `computational_binding_breaks_under_capability_jump`: a scheme whose binding rests on a
     bounded adversary work threshold `B` breaks as soon as adversary capability jumps to `B' > B`.
   - `perfect_binding_invariant_under_capability_jump`: `PerfectBinding` from
     `CryptoClosure.CommitmentAndAntiRewrite` remains invariant under arbitrary adversary capability
     jumps `cap' : Nat`, blocking all equivocation openings regardless of adversary resources.
3. **Dual Firewalls (`验 ⊭` and `独 ⊭`):**
   - `finite_unbroken_history_never_certifies_future_hardness` (`验 ⊭`, via
     `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`): passing any finite unbroken
     hardness prefix `0..T` never certifies eternal computational hardness.
   - `migration_headroom_dynamics_not_entails_normative` (`独 ⊭`, via
     `Becoming.Kernel.Modal.ParamIndep` / `Becoming.EvaluativeIndependence.Independent`): dynamical
     migration headroom and viability never entail normative worth.

Rule 2 empirical boundary (`AGENTS.md` Rule 2): these theorems prove structural consequences of
exact `margin`, `migrateSteps`, `t_break`, `BoundedBindingAt`, and `PerfectBinding`. Real-world
hash collision resistance (e.g. SHA-256) remains computational and empirically indexed rather than
unconditional `PerfectBinding`, and real migration lead-times remain an empirical operational bound.
-/

namespace CryptoClosure

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.FiniteCounting
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

universe u v w

/-! ## Section 1: Sudden Assumption Collapse vs. `CutAt` Migration Headroom -/

/-- Step-wise exposure indicator: `1` when the assumption has broken (`t_break ≤ s`) and migration
has not yet completed (`s < migrateStart + migrateSteps`), and `0` otherwise. -/
def exposedStep (t_break migrateStart migrateSteps s : Nat) : Nat :=
  match Nat.decLe t_break s, Nat.decLt s (migrateStart + migrateSteps) with
  | isTrue _, isTrue _ => 1
  | _, _ => 0

theorem exposedStep_le_one (t_break migrateStart migrateSteps s : Nat) :
    exposedStep t_break migrateStart migrateSteps s ≤ 1 := by
  unfold exposedStep
  cases Nat.decLe t_break s with
  | isFalse _ => exact Nat.zero_le 1
  | isTrue _ =>
    cases Nat.decLt s (migrateStart + migrateSteps) with
    | isFalse _ => exact Nat.zero_le 1
    | isTrue _ => exact Nat.le_refl 1

theorem exposedStep_eq_one_of_between {t_break migrateStart migrateSteps s : Nat}
    (hBreak : t_break ≤ s) (hOpen : s < migrateStart + migrateSteps) :
    exposedStep t_break migrateStart migrateSteps s = 1 := by
  unfold exposedStep
  cases Nat.decLe t_break s with
  | isFalse h => exact absurd hBreak h
  | isTrue _ =>
    cases Nat.decLt s (migrateStart + migrateSteps) with
    | isFalse h => exact absurd hOpen h
    | isTrue _ => rfl

theorem exposedStep_eq_zero_of_lt_break {t_break migrateStart migrateSteps s : Nat}
    (hLt : s < t_break) :
    exposedStep t_break migrateStart migrateSteps s = 0 := by
  unfold exposedStep
  cases Nat.decLe t_break s with
  | isFalse _ => rfl
  | isTrue h => exact absurd h (Nat.not_le_of_gt hLt)

theorem exposedStep_eq_zero_of_migrated {t_break migrateStart migrateSteps s : Nat}
    (hDone : migrateStart + migrateSteps ≤ s) :
    exposedStep t_break migrateStart migrateSteps s = 0 := by
  unfold exposedStep
  cases Nat.decLe t_break s with
  | isFalse _ => rfl
  | isTrue _ =>
    cases Nat.decLt s (migrateStart + migrateSteps) with
    | isFalse _ => rfl
    | isTrue h => exact absurd h (Nat.not_lt_of_ge hDone)

/-- Cumulative post-break unmigrated exposure steps up to time `t`. -/
def exposedCount (t_break migrateStart migrateSteps : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => exposedCount t_break migrateStart migrateSteps t +
      exposedStep t_break migrateStart migrateSteps t

theorem exposedCount_monotone (t_break migrateStart migrateSteps : Nat) :
    MonotoneNat (exposedCount t_break migrateStart migrateSteps) := by
  intro _ _ hLe
  induction hLe with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem exposedCount_zero_of_le_break {t_break migrateStart migrateSteps : Nat} :
    ∀ {t : Nat}, t ≤ t_break → exposedCount t_break migrateStart migrateSteps t = 0
  | 0, _ => rfl
  | t + 1, hLe => by
    have hPrev : exposedCount t_break migrateStart migrateSteps t = 0 :=
      exposedCount_zero_of_le_break (Nat.le_trans (Nat.le_succ t) hLe)
    have hStep : exposedStep t_break migrateStart migrateSteps t = 0 :=
      exposedStep_eq_zero_of_lt_break hLe
    change exposedCount t_break migrateStart migrateSteps t +
        exposedStep t_break migrateStart migrateSteps t = 0
    rw [hPrev, hStep]

theorem exposedCount_zero_of_preemptive {t_break migrateStart migrateSteps : Nat}
    (hPre : migrateStart + migrateSteps ≤ t_break) :
    ∀ t : Nat, exposedCount t_break migrateStart migrateSteps t = 0
  | 0 => rfl
  | t + 1 => by
    have hPrev := exposedCount_zero_of_preemptive hPre t
    have hStep : exposedStep t_break migrateStart migrateSteps t = 0 := by
      cases Nat.lt_or_ge t t_break with
      | inl hLt => exact exposedStep_eq_zero_of_lt_break hLt
      | inr hGe => exact exposedStep_eq_zero_of_migrated (Nat.le_trans hPre hGe)
    change exposedCount t_break migrateStart migrateSteps t +
        exposedStep t_break migrateStart migrateSteps t = 0
    rw [hPrev, hStep]

theorem exposedCount_add_of_le {t_break migrateStart migrateSteps : Nat} :
    ∀ k : Nat, t_break + k ≤ migrateStart + migrateSteps →
      exposedCount t_break migrateStart migrateSteps (t_break + k) = k
  | 0, _ => exposedCount_zero_of_le_break (Nat.le_refl t_break)
  | k + 1, hLe => by
    have hPrev : exposedCount t_break migrateStart migrateSteps (t_break + k) = k :=
      exposedCount_add_of_le k (Nat.le_trans (Nat.le_succ (t_break + k)) hLe)
    have hStep : exposedStep t_break migrateStart migrateSteps (t_break + k) = 1 :=
      exposedStep_eq_one_of_between (Nat.le_add_right t_break k) hLe
    change exposedCount t_break migrateStart migrateSteps (t_break + k) +
        exposedStep t_break migrateStart migrateSteps (t_break + k) = k + 1
    rw [hPrev, hStep]

theorem exposedCount_const_after_migration (t_break migrateStart migrateSteps : Nat) :
    ∀ k : Nat,
      exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps + k) =
      exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps)
  | 0 => rfl
  | k + 1 => by
    have hPrev := exposedCount_const_after_migration t_break migrateStart migrateSteps k
    have hStep : exposedStep t_break migrateStart migrateSteps (migrateStart + migrateSteps + k) = 0 :=
      exposedStep_eq_zero_of_migrated (Nat.le_add_right (migrateStart + migrateSteps) k)
    change exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps + k) +
        exposedStep t_break migrateStart migrateSteps (migrateStart + migrateSteps + k) =
      exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps)
    rw [hPrev, hStep]
    rfl

theorem exposedCount_le_at_end (t_break migrateStart migrateSteps t : Nat) :
    exposedCount t_break migrateStart migrateSteps t ≤
      exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps) := by
  cases Nat.lt_or_ge t (migrateStart + migrateSteps) with
  | inl hLt =>
    exact exposedCount_monotone t_break migrateStart migrateSteps (Nat.le_of_lt hLt)
  | inr hGe =>
    obtain ⟨k, hEq⟩ := Becoming.le_dest hGe
    rw [hEq, exposedCount_const_after_migration]
    exact Nat.le_refl _

theorem exposedCount_end_le_of_window {t_break migrateStart migrateSteps margin : Nat}
    (hWin : migrateStart + migrateSteps ≤ t_break + margin) :
    exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps) ≤ margin := by
  cases Nat.lt_or_ge (migrateStart + migrateSteps) t_break with
  | inl hLt =>
    rw [exposedCount_zero_of_le_break (Nat.le_of_lt hLt)]
    exact Nat.zero_le margin
  | inr hGe =>
    obtain ⟨k, hEq⟩ := Becoming.le_dest hGe
    have hK : k ≤ margin := by
      apply Becoming.Naturals.le_of_add_le_add_left (k := t_break)
      exact hEq ▸ hWin
    have hCnt : exposedCount t_break migrateStart migrateSteps (t_break + k) = k :=
      exposedCount_add_of_le k (Nat.le_of_eq hEq.symm)
    rw [hEq, hCnt]
    exact hK

/-- Dissipative state `(time, accumulated_exposure)` tracking assumption break and migration. -/
abbrev MigrationState : Type := Nat × Nat

/-- Concrete `DiscreteDissipative` open system over `natOrderedScale`: at step `s.1`, accumulated
exposure rises by `exposedStep t_break migrateStart migrateSteps s.1`, matching `inRate = exposedStep`
and `outRate = 0`. Once migration completes (`migrateStart + migrateSteps ≤ s.1`), `inRate = 0 ≤ 0`
gives exact dissipative neutrality. -/
def migrationDissipative (t_break migrateStart migrateSteps : Nat) :
    DiscreteDissipative Nat natOrderedScale MigrationState Unit Nat :=
  DiscreteDissipative.ofDet
    (fun s _ => (s.1 + 1, s.2 + exposedStep t_break migrateStart migrateSteps s.1))
    (fun s _ => s.1)
    (fun s => s.2)
    (fun _ t => exposedStep t_break migrateStart migrateSteps t)
    (fun _ _ => 0)
    (fun _ _ => Nat.le_refl _)

/-- Post-migration coupling predicate: the system has completed migration (`migrateStart + migrateSteps ≤ s.1`). -/
def PostMigrationAllowed (t_break migrateStart migrateSteps : Nat)
    (s : MigrationState) (_ : Unit) : Prop :=
  t_break = t_break ∧ migrateStart + migrateSteps ≤ s.1

theorem postMigrationAllowed_neutral (t_break migrateStart migrateSteps : Nat)
    (s : MigrationState) (u : Unit)
    (hAllow : PostMigrationAllowed t_break migrateStart migrateSteps s u) :
    (migrationDissipative t_break migrateStart migrateSteps).inRate u
        ((migrationDissipative t_break migrateStart migrateSteps).out s u) ≤
      (migrationDissipative t_break migrateStart migrateSteps).outRate u
        ((migrationDissipative t_break migrateStart migrateSteps).out s u) := by
  change exposedStep t_break migrateStart migrateSteps s.1 ≤ 0
  rw [exposedStep_eq_zero_of_migrated hAllow.2]
  exact Nat.le_refl 0

/-- Reserve viability at step `t`: remaining reserve `(floor + margin) - exposedCount ... t` meets `floor`. -/
def ViableAt (floor margin t_break migrateStart migrateSteps t : Nat) : Prop :=
  floor ≤ (floor + margin) - exposedCount t_break migrateStart migrateSteps t

theorem viableAt_antitone {floor : Nat} (hPos : 0 < floor)
    (margin t_break migrateStart migrateSteps : Nat) :
    AntitoneNat (ViableAt floor margin t_break migrateStart migrateSteps) :=
  monotone_reserve_antitone hPos (Nat.le_add_right floor margin)
    (exposedCount_monotone t_break migrateStart migrateSteps)

theorem viableAt_cutAt_of_reactive_collapse {floor margin t_break migrateStart migrateSteps : Nat}
    (hPos : 0 < floor) (hReact : t_break ≤ migrateStart) (hLt : margin < migrateSteps) :
    CutAt (ViableAt floor margin t_break migrateStart migrateSteps) (t_break + margin + 1) := by
  have hWinLe : t_break + (margin + 1) ≤ migrateStart + migrateSteps :=
    Nat.le_trans (Nat.add_le_add_left hLt t_break) (Nat.add_le_add_right hReact migrateSteps)
  have hCntAt : exposedCount t_break migrateStart migrateSteps (t_break + (margin + 1)) = margin + 1 :=
    exposedCount_add_of_le (margin + 1) hWinLe
  have hSubMargin : (floor + margin) - floor = margin :=
    Becoming.Naturals.add_sub_cancel_left floor margin
  constructor
  · unfold ViableAt
    rw [Nat.add_assoc t_break margin 1, hCntAt]
    have hTooLate : (floor + margin) - floor < margin + 1 := by
      rw [hSubMargin]
      exact Nat.lt_succ_self margin
    have hBreach : (floor + margin) - (margin + 1) < floor :=
      late_margin_breach hPos (Nat.le_add_right floor margin) hTooLate
    exact Nat.not_le_of_gt hBreach
  · intro n hn
    unfold ViableAt
    have hLeEnd : n ≤ t_break + margin := Nat.le_of_lt_succ hn
    have hExpLe : exposedCount t_break migrateStart migrateSteps n ≤ margin := by
      cases Nat.lt_or_ge n t_break with
      | inl hBefore =>
        rw [exposedCount_zero_of_le_break (Nat.le_of_lt hBefore)]
        exact Nat.zero_le margin
      | inr hAfter =>
        obtain ⟨k, hEq⟩ := Becoming.le_dest hAfter
        have hk : k ≤ margin :=
          Becoming.Naturals.le_of_add_le_add_left (k := t_break) (hEq ▸ hLeEnd)
        have hkWin : t_break + k ≤ migrateStart + migrateSteps :=
          Nat.le_trans (hEq ▸ hLeEnd) (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hLt) t_break)
            (Nat.add_le_add_right hReact migrateSteps))
        rw [hEq, exposedCount_add_of_le k hkWin]
        exact hk
    exact (reserve_margin_viable_iff hPos (Nat.le_add_right floor margin)).mpr
      (hSubMargin.symm ▸ hExpLe)

/-- **Sudden Assumption Collapse Breaches Safety Floor (`sudden_assumption_collapse_breaches_if_margin_lt_migration`):**
Given an assumption breaking at `t_break`, a reactive migration starting at `migrateStart ≥ t_break`
of duration `migrateSteps`, and reserve margin `margin < migrateSteps` above a positive safety floor
`0 < floor`:
1. Viability admits an exact `Becoming.Kernel.FiniteCounting.CutAt` deadline at `t_break + margin + 1`.
2. Reactive migration completes past the cut (`¬ ViableAt ... (migrateStart + migrateSteps)`).
3. The post-migration reserve strictly breaches `floor`. -/
theorem sudden_assumption_collapse_breaches_if_margin_lt_migration
    {floor margin t_break migrateStart migrateSteps : Nat}
    (hPos : 0 < floor) (hReact : t_break ≤ migrateStart) (hLt : margin < migrateSteps) :
    CutAt (ViableAt floor margin t_break migrateStart migrateSteps) (t_break + margin + 1) ∧
    ¬ ViableAt floor margin t_break migrateStart migrateSteps (migrateStart + migrateSteps) ∧
    (floor + margin) - exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps) < floor := by
  have hCut : CutAt (ViableAt floor margin t_break migrateStart migrateSteps) (t_break + margin + 1) :=
    viableAt_cutAt_of_reactive_collapse hPos hReact hLt
  have hLate : t_break + margin + 1 ≤ migrateStart + migrateSteps :=
    Nat.le_trans (Nat.add_le_add_left hLt t_break) (Nat.add_le_add_right hReact migrateSteps)
  have hNotViable : ¬ ViableAt floor margin t_break migrateStart migrateSteps (migrateStart + migrateSteps) :=
    hCut.late_turn_fails (viableAt_antitone hPos margin t_break migrateStart migrateSteps) hLate
  have hBreach :
      (floor + margin) - exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps) < floor :=
    Nat.gt_of_not_le hNotViable
  exact ⟨hCut, hNotViable, hBreach⟩

/-- **Preemptive Migration or Sufficient Headroom Preserves Viability (`preemptive_migration_headroom_preserves_viability`):**
Given `0 < floor`, if EITHER migration completes preemptively before/at the break
(`migrateStart + migrateSteps ≤ t_break`, valid even when `margin < migrateSteps`) OR migration
completes within the exposure window (`migrateStart + migrateSteps ≤ t_break + margin`, e.g.,
reactive at `t_break` with `migrateSteps ≤ margin`), then:
1. `ViableAt floor margin t_break migrateStart migrateSteps t` holds at EVERY step `t : Nat`.
2. The completed migration state enters `Becoming.Kernel.Modal.Gfp` of `migrationDissipative` and
   preserves `floor ≤ (floor + margin) - s'.2` along every post-migration trace. -/
theorem preemptive_migration_headroom_preserves_viability
    {floor margin t_break migrateStart migrateSteps : Nat}
    (hPos : 0 < floor)
    (hSched : migrateStart + migrateSteps ≤ t_break ∨
      migrateStart + migrateSteps ≤ t_break + margin) :
    (∀ t : Nat, ViableAt floor margin t_break migrateStart migrateSteps t) ∧
    (let endState : MigrationState :=
       (migrateStart + migrateSteps,
        exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps))
     let D := migrationDissipative t_break migrateStart migrateSteps
     let Allowed := PostMigrationAllowed t_break migrateStart migrateSteps
     let guard : MigrationState → Prop := fun s => floor ≤ (floor + margin) - s.2
     Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) endState ∧
     ∀ s', (∃ us, Generative.Trace (D.toProcess Allowed) endState us s') → guard s') := by
  have hEndLe : exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps) ≤ margin := by
    cases hSched with
    | inl hPre =>
      rw [exposedCount_zero_of_preemptive hPre]
      exact Nat.zero_le margin
    | inr hWin =>
      exact exposedCount_end_le_of_window hWin
  have hSubMargin : (floor + margin) - floor = margin :=
    Becoming.Naturals.add_sub_cancel_left floor margin
  have hViableAll : ∀ t : Nat, ViableAt floor margin t_break migrateStart migrateSteps t := by
    intro t
    unfold ViableAt
    have hExpLe : exposedCount t_break migrateStart migrateSteps t ≤ margin :=
      Nat.le_trans (exposedCount_le_at_end t_break migrateStart migrateSteps t) hEndLe
    exact (reserve_margin_viable_iff hPos (Nat.le_add_right floor margin)).mpr
      (hSubMargin.symm ▸ hExpLe)
  refine ⟨hViableAll, ?_⟩
  let endState : MigrationState :=
    (migrateStart + migrateSteps,
     exposedCount t_break migrateStart migrateSteps (migrateStart + migrateSteps))
  let D := migrationDissipative t_break migrateStart migrateSteps
  let Allowed := PostMigrationAllowed t_break migrateStart migrateSteps
  let guard : MigrationState → Prop := fun s => floor ≤ (floor + margin) - s.2
  have hSound : ∀ s : MigrationState, D.sublevel margin s → guard s := by
    intro s hs
    exact (reserve_margin_viable_iff hPos (Nat.le_add_right floor margin)).mpr
      (hSubMargin.symm ▸ hs)
  have hInitSub : D.sublevel margin endState := hEndLe
  exact neutral_pair_gfp_viability D margin natOrderedScale_rightCancellative
    (postMigrationAllowed_neutral t_break migrateStart migrateSteps) hSound hInitSub

/-! ## Section 2: Information-Theoretic / Hash-Binding Immunity Separation -/

/-- Resource-bounded computational binding: no adversary exerting work at most `cap` (under
`workOf`) can open a commitment `c` to two distinct messages `m₁ ≠ m₂`. -/
def BoundedBindingAt {M : Type u} {R : Type v} {C : Type w}
    (S : CommitScheme M R C) (workOf : C → M → R → M → R → Nat) (cap : Nat) : Prop :=
  ∀ c m₁ r₁ m₂ r₂, workOf c m₁ r₁ m₂ r₂ ≤ cap →
    S.verify c m₁ r₁ = true → S.verify c m₂ r₂ = true → m₁ = m₂

/-- Abstract capability-jump refutation: any scheme admitting an equivocation `(c, m₁, r₁, m₂, r₂)`
loses `BoundedBindingAt` as soon as adversary capability `cap'` reaches `workOf c m₁ r₁ m₂ r₂`. -/
theorem bounded_binding_breaks_above_threshold {M : Type u} {R : Type v} {C : Type w}
    {S : CommitScheme M R C} {workOf : C → M → R → M → R → Nat}
    {c : C} {m₁ m₂ : M} {r₁ r₂ : R} {cap' : Nat}
    (hNe : m₁ ≠ m₂) (hV₁ : S.verify c m₁ r₁ = true) (hV₂ : S.verify c m₂ r₂ = true)
    (hCap : workOf c m₁ r₁ m₂ r₂ ≤ cap') :
    ¬ BoundedBindingAt S workOf cap' := by
  intro hBound
  exact hNe (hBound c m₁ r₁ m₂ r₂ hCap hV₁ hV₂)

/-- Work function modeling a trapdoor assumption that remains intact up to bound `B` and yields
an opening collision at work `B + 1`. -/
def trapdoorOpenWork (B : Nat) (_ : Bool) (m₁ : Bool) (_ : Bool) (m₂ : Bool) (_ : Bool) : Nat :=
  if Becoming.PremiseRecognition.boolEq m₁ m₂ then 0 else B + 1

/-- **Computational Binding Collapse Under Capability Jump (`computational_binding_breaks_under_capability_jump`):**
For any trapdoor bound `B : Nat`, `xorHidingCommit` satisfies `BoundedBindingAt` up to `B`, yet
immediately breaks under any adversary capability jump `B < B'` (`¬ BoundedBindingAt ... B'`),
exhibiting concrete valid equivocating openings `(false, false)` and `(true, true)`. -/
theorem computational_binding_breaks_under_capability_jump (B B' : Nat) (hJump : B < B') :
    BoundedBindingAt xorHidingCommit (trapdoorOpenWork B) B ∧
    ¬ BoundedBindingAt xorHidingCommit (trapdoorOpenWork B) B' ∧
    (xorHidingCommit.verify (xorHidingCommit.commit false false) false false = true ∧
     xorHidingCommit.verify (xorHidingCommit.commit false false) true true = true) := by
  have hSafe : BoundedBindingAt xorHidingCommit (trapdoorOpenWork B) B := by
    intro _ m₁ _ m₂ _ hWork _ _
    unfold trapdoorOpenWork at hWork
    cases hEq : Becoming.PremiseRecognition.boolEq m₁ m₂ with
    | true =>
      exact (Becoming.PremiseRecognition.boolEq_true_iff m₁ m₂).mp hEq
    | false =>
      rw [hEq] at hWork
      exact absurd (Nat.lt_succ_self B) (Nat.not_lt_of_ge hWork)
  have hBreak : ¬ BoundedBindingAt xorHidingCommit (trapdoorOpenWork B) B' :=
    bounded_binding_breaks_above_threshold
      (S := xorHidingCommit) (workOf := trapdoorOpenWork B)
      (c := xorHidingCommit.commit false false)
      (m₁ := false) (m₂ := true) (r₁ := false) (r₂ := true)
      Bool.noConfusion rfl rfl hJump
  exact ⟨hSafe, hBreak, ⟨rfl, rfl⟩⟩

/-- **Perfect Binding Immunity Under Capability Jump (`perfect_binding_invariant_under_capability_jump`):**
In contrast to bounded computational assumptions, any `PerfectBinding` scheme `S` (from
`CryptoClosure.CommitmentAndAntiRewrite`) satisfies `BoundedBindingAt S workOf cap'` for EVERY work
metric `workOf` and EVERY arbitrarily jumped adversary capability `cap' : Nat`, and blocks every
retroactive rewrite `m₁ ≠ m₂`. -/
theorem perfect_binding_invariant_under_capability_jump {M : Type u} {R : Type v} {C : Type w}
    {S : CommitScheme M R C} (hBind : PerfectBinding S)
    (workOf : C → M → R → M → R → Nat) (cap' : Nat) :
    BoundedBindingAt S workOf cap' ∧
    (∀ m₁ m₂ r₁ r₂, m₁ ≠ m₂ → S.verify (S.commit m₁ r₁) m₂ r₂ = false) :=
  ⟨fun c m₁ r₁ m₂ r₂ _ h₁ h₂ => hBind c m₁ r₁ m₂ r₂ h₁ h₂,
   fun _ _ r₁ r₂ hNe => binding_blocks_retroactive_rewrite hBind r₁ r₂ hNe⟩

/-- Concrete `PerfectBinding` immunity witnesses on `bindingOnlyCommit` and `listNatBindingCommit`. -/
theorem concrete_perfect_binding_immunity (cap' : Nat) :
    BoundedBindingAt bindingOnlyCommit (fun _ _ _ _ _ => 0) cap' ∧
    BoundedBindingAt listNatBindingCommit (fun _ _ _ _ _ => 0) cap' :=
  ⟨(perfect_binding_invariant_under_capability_jump bindingOnlyCommit_separates.1
      (fun _ _ _ _ _ => 0) cap').1,
   (perfect_binding_invariant_under_capability_jump listNatBindingCommit_perfectBinding
      (fun _ _ _ _ _ => 0) cap').1⟩

/-! ## Section 3: Dual Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Finite prefix `[tr T, ..., tr 0]` of a discrete-time hardness trace (`0`-axiom `Init` list). -/
def hardnessPrefix {α : Type u} : Nat → (Nat → α) → List α
  | 0, tr => [tr 0]
  | n + 1, tr => tr (n + 1) :: hardnessPrefix n tr

theorem hardnessPrefix_congr {α : Type u} :
    ∀ (T : Nat) {f g : Nat → α}, (∀ t, t ≤ T → f t = g t) →
      hardnessPrefix T f = hardnessPrefix T g
  | 0, _, _, hEq => congrArg (fun x => [x]) (hEq 0 (Nat.le_refl 0))
  | n + 1, f, g, hEq =>
    have hHead : f (n + 1) = g (n + 1) := hEq (n + 1) (Nat.le_refl (n + 1))
    have hTail : hardnessPrefix n f = hardnessPrefix n g :=
      hardnessPrefix_congr n (fun t ht => hEq t (Nat.le_succ_of_le ht))
    (congrArg (fun x => x :: hardnessPrefix n f) hHead).trans (congrArg (g (n + 1) :: ·) hTail)

/-- Delayed assumption-collapse trace: unbroken (`true`) throughout `0..T`, breaking (`false`) at `T + 1`. -/
def delayedHardnessCollapse (T t : Nat) : Bool :=
  match Nat.decLe t T with
  | isTrue _ => true
  | isFalse _ => false

theorem hardnessPrefix_delayedHardnessCollapse (T : Nat) :
    hardnessPrefix T (fun _ => true) = hardnessPrefix T (delayedHardnessCollapse T) :=
  hardnessPrefix_congr T (fun t ht => by
    unfold delayedHardnessCollapse
    cases Nat.decLe t T with
    | isTrue _ => rfl
    | isFalse h => exact absurd ht h)

/-- **`验 ⊭` (`finite_unbroken_history_never_certifies_future_hardness`):**
For any finite horizon `T`, no classifier `cert : (Nat → Bool) → Prop` closed under `T`-prefix
equality can be both sound and complete for eternal hardness (`∀ t, tr t = true`). Routed directly
through `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem finite_unbroken_history_never_certifies_future_hardness (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => hardnessPrefix T a = hardnessPrefix T b) cert) :
    ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true)) := by
  have hBad : ¬ ∀ t, delayedHardnessCollapse T t = true := by
    intro hAll
    have hAt : delayedHardnessCollapse T (T + 1) = true := hAll (T + 1)
    unfold delayedHardnessCollapse at hAt
    cases hDec : Nat.decLe (T + 1) T with
    | isTrue h => exact absurd (Nat.lt_succ_self T) (Nat.not_lt_of_ge h)
    | isFalse _ =>
      rw [hDec] at hAt
      exact Bool.noConfusion hAt
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => hardnessPrefix T a = hardnessPrefix T b)
    (TailProp := fun tr : Nat → Bool => ∀ t, tr t = true)
    (hardnessPrefix_delayedHardnessCollapse T) (fun _ => rfl) hBad cert hClosed).2.2

/-- Sound finite-prefix hardness refuters stay undecided (`false`) on `delayedHardnessCollapse T`
even though hardness collapses at `T + 1`. -/
theorem sound_hardness_prefix_monitor_passes_delayed_collapse (T : Nat)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr, (∀ t, tr t = true) → refutes (hardnessPrefix T tr) = false) :
    refutes (hardnessPrefix T (delayedHardnessCollapse T)) = false ∧
    delayedHardnessCollapse T (T + 1) = false := by
  refine ⟨sound_prefix_monitor_passes_bad hardnessPrefix T
    (hardnessPrefix_delayedHardnessCollapse T) (fun _ => rfl) refutes hSound, ?_⟩
  unfold delayedHardnessCollapse
  cases Nat.decLe (T + 1) T with
  | isTrue h => exact absurd (Nat.lt_succ_self T) (Nat.not_lt_of_ge h)
  | isFalse _ => rfl

/-- Purely dynamical migration-headroom configuration (`独 ⊭` domain). -/
structure HeadroomSchedule where
  floor : Nat
  margin : Nat
  t_break : Nat
  migrateStart : Nat
  migrateSteps : Nat

/-- Purely dynamical migration-headroom viability law (reads NO evaluative parameter `V`). -/
def HeadroomLaw (d : HeadroomSchedule) : Prop :=
  0 < d.floor ∧
  (d.migrateStart + d.migrateSteps ≤ d.t_break ∨
   d.migrateStart + d.migrateSteps ≤ d.t_break + d.margin) ∧
  ∀ t : Nat, ViableAt d.floor d.margin d.t_break d.migrateStart d.migrateSteps t

theorem headroomLaw_concrete_witness : HeadroomLaw ⟨1, 2, 3, 3, 1⟩ := by
  have hPos : 0 < (1 : Nat) := Nat.zero_lt_one
  have hSched : (3 + 1 ≤ 3) ∨ (3 + 1 ≤ 3 + 2) := .inr (Nat.le_succ_of_le (Nat.le_refl 4))
  exact ⟨hPos, hSched, (preemptive_migration_headroom_preserves_viability hPos hSched).1⟩

/-- **`独 ⊭` (`migration_headroom_dynamics_not_entails_normative`):**
Any parameter-independent dynamical migration-headroom law `headroomLaw : D → Prop` satisfied at
`d₀` never entails any normative worth predicate `NormativeWorth : V → Prop` admitting a
counter-parameter `v₀`. Routed directly through `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem migration_headroom_dynamics_not_entails_normative {D : Type u} {V : Type v}
    (headroomLaw : D → Prop)
    (hIndep : ParamIndep (fun (d : D) (_ : V) => headroomLaw d))
    {d₀ : D} (hSat : headroomLaw d₀)
    (NormativeWorth : V → Prop) {v₀ : V} (hFail : ¬ NormativeWorth v₀) :
    ¬ (∀ (d : D) (v : V), headroomLaw d → NormativeWorth v) :=
  hIndep.cannot_entail (d := d₀) (v := v₀) hSat hFail

/-- Concrete `独 ⊭` witness: `HeadroomSchedule` `⟨1, 2, 3, 3, 1⟩` satisfies `HeadroomLaw` and
is strictly `Independent` of `Bool` worth, yet never entails `worth = true`. -/
theorem migration_headroom_normative_concrete_witness :
    Independent (fun (d : HeadroomSchedule) (_ : Bool) => HeadroomLaw d) ∧
    HeadroomLaw ⟨1, 2, 3, 3, 1⟩ ∧
    ¬ (∀ (d : HeadroomSchedule) (worth : Bool), HeadroomLaw d → worth = true) := by
  have hInd : Independent (fun (d : HeadroomSchedule) (_ : Bool) => HeadroomLaw d) :=
    independent_of_dynamics HeadroomLaw
  exact ⟨hInd, headroomLaw_concrete_witness,
    migration_headroom_dynamics_not_entails_normative HeadroomLaw hInd
      headroomLaw_concrete_witness (fun b : Bool => b = true) (v₀ := false) Bool.noConfusion⟩

end CryptoClosure
