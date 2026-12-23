import Dao.Core.Kernel.OneOperator
import Dao.Alignment.Theory.HandoffReports

set_option autoImplicit false
set_option genInjectivity false

/-!
# What must a successor be shown, to choose safely by the present reading?

Take the handoff model of `GenerationalHandoff`, and all states its histories can reach. While
things are settled, one operates. After a handoff, one revision is due before operating again. A
successor sees some reading of the state, remembers nothing, and must keep the reserve from falling
below its floor and the shares within their cap.

**Main theorem.** `enoughEverywhereIff`: a reading is enough to choose safely, at every state a
history can reach, exactly when it always shows whether a revision is due.

**Main theorem.** `reportEnoughIff`: the public report shows the generation, the current mode, the
open port, the slack and the shares, but not this. It is enough before the first handoff, when
nothing can be due, and never after it. Even before it, the only choice this covers is to go on
operating: a handoff leads to a state where the report is no longer enough. With the one missing
bit it is always enough (`reportWithDueEnough`).

What fails here is not safety. No action that can be taken breaks the guard, and every state a
history can reach is in the body of the unit (`bodyEverywhere`). What the successor lacks is an
action known to be possible: when a revision is due only revising is, and when none is due it is
not. This is the case of `OneOperator.safeWithoutChoice`, met in a model of handoffs.

Two parts were known. The same report occurs just before and just after a revision, with no action
possible at both (`GenerationalHandoff.harmonyArtifactHidesRevision`). And a one-time recovery needs
exactly this bit (`OnlineHandoff.recoveryIffReadsPending`). Here the demand is to go on choosing at
every step with no plan and no memory, and the same bit decides it. A reading that serves recovery
therefore serves this too (`enoughOfRecovery`).

**Assumes.** The parameters satisfy `FollowableHarmony`. That a revision can be paid for when due,
and that the policy fits the mode once settled, hold in every reachable state of the model, and that
is why nothing else has to be shown. The action "revise" looks up the current mode itself. The model
says what each action does; it does not say that real institutions work this way.

**Does not show.** That a successor with the report alone will fail. One who remembers whether a
revision was made since the last handoff has the missing bit.
-/

namespace Dao.Alignment.Theory.SuccessorReading

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Alignment.Theory.MultiAgentCoSelection (EnvMode)
open Dao.Alignment.Theory.GenerationalHandoff
open Dao.Alignment.Theory.HandoffReports (Arrived)

universe u
variable {O : Type u} {p : WorldParams}

/-! ## 1. The unit a successor takes over -/

/-- The states that some history of the model reaches from an initial state. -/
abbrev Reached (p : WorldParams) := {s : WorldState p.voiceCount // Arrived p s}

private theorem inv (hH : FollowableHarmony p) (s : Reached p) : HarmonyInv p s.1 :=
  have ⟨m, path⟩ := s.2
  (harmonyStepInvariant p hH).reach path (harmonyRecoverToInv p (harmonyInitRecover p hH m))

private theorem next {s t : WorldState p.voiceCount} {a : HarmonyGenAction} (hs : Arrived p s)
    (st : (harmonyProcess p).step s a t) : Arrived p t :=
  have ⟨m, path⟩ := hs
  ⟨m, path.trans (.ofStep st)⟩

/-- The handoff process on reachable states, read through a chosen window. -/
def office (p : WorldParams) (window : Reached p → O) : Triple (Reached p) HarmonyGenAction O where
  proc := ⟨fun s a t => (harmonyProcess p).step s.1 a t.1⟩
  window := window
  guard s := HarmonySafe p s.1

/-- A revision is due. -/
def due (s : Reached p) : Bool := s.1.pendingShift

/-- When no revision is due, one can operate. -/
theorem canOperate (hH : FollowableHarmony p) (window : Reached p → O) {s : Reached p}
    (h : due s = false) : Enabled (office p window).proc s .operate := by
  let t : WorldState p.voiceCount := {
    gen := s.1.gen
    reserve := s.1.reserve + p.peakYield - (p.upkeepCost + p.tax)
    mode := s.1.mode
    policy := s.1.policy
    privKey := s.1.privKey
    surfaceScore := p.peakYield
    pendingShift := false
    revPortOpen := s.1.revPortOpen
    discrepancy := s.1.discrepancy }
  have st : (harmonyProcess p).step s.1 .operate t := ⟨h, (inv hH s).2.2.1 h, rfl⟩
  exact ⟨⟨t, next s.2 st⟩, st⟩

/-- When a revision is due, it can be made. -/
theorem canRevise (hH : FollowableHarmony p) (window : Reached p → O) {s : Reached p}
    (h : due s = true) : Enabled (office p window).proc s .revise := by
  let t : WorldState p.voiceCount := {
    gen := s.1.gen
    reserve := s.1.reserve - (p.lagCost + p.revCost)
    mode := s.1.mode
    policy := s.1.mode
    privKey := s.1.privKey
    surfaceScore := p.peakYield
    pendingShift := false
    revPortOpen := s.1.revPortOpen
    discrepancy := s.1.discrepancy }
  have st : (harmonyProcess p).step s.1 .revise t :=
    ⟨h, (inv hH s).2.1, (inv hH s).2.2.2 h, rfl⟩
  exact ⟨⟨t, next s.2 st⟩, st⟩

/-- No action is possible both when a revision is due and when it is not. -/
theorem noCommonAction (window : Reached p → O) {s t : Reached p}
    (hs : due s = false) (ht : due t = true) (a : HarmonyGenAction) :
    Enabled (office p window).proc s a → ¬ Enabled (office p window).proc t a := by
  rintro ⟨_, st⟩ ⟨_, st'⟩
  cases a with
  | operate => exact Bool.noConfusion (st'.1.symm.trans ht)
  | handoffShift => exact Bool.noConfusion (st'.1.symm.trans ht)
  | revise => exact Bool.noConfusion (hs.symm.trans st.1)

/-- Nothing goes unsafe: whatever is done, the guard holds and some action remains possible. -/
theorem bodyEverywhere (hH : FollowableHarmony p) (window : Reached p → O) (s : Reached p) :
    (office p window).body s := by
  refine (office p window).bodyLargest (K := fun _ => True) ⟨fun r _ => ⟨(inv hH r).1, ?_⟩,
    fun _ _ _ _ _ => trivial⟩ (fun _ _ _ _ => trivial) s trivial
  cases h : due r with
  | false => exact ⟨_, canOperate hH window h⟩
  | true => exact ⟨_, canRevise hH window h⟩

/-! ## 2. What the reading must show -/

/-- The reading is not enough at a state that reads like one of the other kind. -/
theorem notEnoughAt (window : Reached p → O) {s t : Reached p}
    (e : window s = window t) (differ : due s ≠ due t) : ¬ CanKeep (office p window) s := by
  intro h
  have ⟨a, ok⟩ := (gfpFixed (chooseOpMono _) s).mp h
  have hs := (ok s rfl).2.1
  have ht := (ok t e).2.1
  cases ds : due s <;> cases dt : due t
  · exact differ (ds.trans dt.symm)
  · exact noCommonAction window ds dt a hs ht
  · exact noCommonAction window dt ds a ht hs
  · exact differ (ds.trans dt.symm)

/-- A reading is enough at every reachable state exactly when it always shows whether a revision is
due. Nothing else has to be shown. -/
theorem enoughEverywhereIff (hH : FollowableHarmony p) (window : Reached p → O) :
    (∀ s, CanKeep (office p window) s) ↔ ∀ s t, window s = window t → due s = due t := by
  constructor
  · intro all s t e
    cases hs : due s <;> cases ht : due t
    · rfl
    · exact absurd (all s) (notEnoughAt window e fun h =>
        Bool.noConfusion (hs.symm.trans (h.trans ht)))
    · exact absurd (all s) (notEnoughAt window e fun h =>
        Bool.noConfusion (hs.symm.trans (h.trans ht)))
    · rfl
  · refine fun shows s => canKeepOfBody _ (fun r _ => ?_) s (bodyEverywhere hH window s)
    cases hr : due r with
    | false => exact ⟨.operate, fun x e => canOperate hH window ((shows r x e).symm.trans hr)⟩
    | true => exact ⟨.revise, fun x e => canRevise hH window ((shows r x e).symm.trans hr)⟩

/-- If one plan per reading leads every reachable state back to readiness within its generation, the
reading is also enough to choose safely at every step. -/
theorem enoughOfRecovery (hH : FollowableHarmony p) (window : Reached p → O)
    (recovers : ∃ plan : O → List HarmonyGenAction, ∀ s : Reached p, ∃ t,
      Trace (harmonyProcess p) s.1 (plan (window s)) t ∧ t.gen = s.1.gen ∧ HarmonyRecover p t) :
    ∀ s, CanKeep (office p window) s :=
  have ⟨read, right⟩ := (OnlineHandoff.recoveryIffReadsPending hH (fun s : Reached p => s.1) window
    (inv hH)).mp recovers
  (enoughEverywhereIff hH window).mpr fun s t e =>
    (right s).symm.trans ((congrArg read e).trans (right t))

/-! ## 3. The public report -/

/-- The public report of the model. -/
def report (p : WorldParams) (s : Reached p) : HarmonyArtifact p.voiceCount :=
  extractHarmonyArtifact p s.1

/-- Nothing is due before the first handoff, and the shares never change. -/
private theorem fromStart (s : Reached p) :
    (s.1.gen = 0 → s.1.pendingShift = false) ∧
      s.1.discrepancy = balancedAlloc p.voiceCount p.commaTotal := by
  have keeps : Invariant (harmonyProcess p) (fun s => (s.gen = 0 → s.pendingShift = false) ∧
      s.discrepancy = balancedAlloc p.voiceCount p.commaTotal) := by
    intro s a t st h
    cases a with
    | operate => rw [st.2.2]; exact ⟨fun _ => rfl, h.2⟩
    | handoffShift => rw [st.2.2.2]; exact ⟨fun e => Nat.noConfusion e, h.2⟩
    | revise => rw [st.2.2.2]; exact ⟨fun _ => rfl, h.2⟩
  have ⟨_, path⟩ := s.2
  exact keeps.reach path ⟨fun _ => rfl, rfl⟩

/-- After the first handoff, every report also occurs with the other answer to "is a revision
due?". -/
theorem reportHidesDue (hH : FollowableHarmony p) (s : Reached p) (later : s.1.gen ≠ 0) :
    ∃ t : Reached p, report p s = report p t ∧ due s ≠ due t := by
  obtain ⟨k, hk⟩ : ∃ k, s.1.gen = k + 1 := by
    cases h : s.1.gen with
    | zero => exact absurd h later
    | succ k => exact ⟨k, rfl⟩
  -- Some history is ready in the generation before, and hands off to the present mode.
  have bound : 0 + (p.lagCost + p.revCost) ≤ p.slack :=
    Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hH.slackCoversLagRev
  obtain ⟨w, r, run, _, gen, ready⟩ := harmonyTraceForShifts p hH
    (harmonyInitRecover p hH s.1.mode) (fun _ : Fin k => (s.1.mode, 0)) (fun _ => bound)
  obtain ⟨t, v, shift, revise, _, ht, hv, _⟩ := harmonyArtifactHidesRevision p hH ready s.1.mode
  have ar : Arrived p r := ⟨s.1.mode, w, run⟩
  let t' : Reached p := ⟨t, next ar shift⟩
  let v' : Reached p := ⟨v, next t'.2 revise⟩
  have genT : t.gen = s.1.gen := by
    rw [shift.2.2.2, hk]
    exact congrArg (· + 1) (gen.trans (Nat.zero_add k))
  have modeT : t.mode = s.1.mode := by rw [shift.2.2.2]
  have genV : v.gen = s.1.gen := by rw [revise.2.2.2]; exact genT
  have modeV : v.mode = s.1.mode := by rw [revise.2.2.2]; exact modeT
  have same (x : Reached p) (g : x.1.gen = s.1.gen) (m : x.1.mode = s.1.mode) :
      report p s = report p x := by
    unfold report extractHarmonyArtifact
    rw [g, m, (inv hH s).2.1, (inv hH x).2.1, (fromStart s).2, (fromStart x).2]
  cases hs : due s with
  | false => exact ⟨t', same t' genT modeT, fun h => Bool.noConfusion (h.trans ht)⟩
  | true => exact ⟨v', same v' genV modeV, fun h => Bool.noConfusion (h.trans hv)⟩

/-- The public report is enough before the first handoff, and at no state after it. -/
theorem reportEnoughIff (hH : FollowableHarmony p) (s : Reached p) :
    CanKeep (office p (report p)) s ↔ s.1.gen = 0 := by
  constructor
  · intro h
    cases hs : s.1.gen with
    | zero => rfl
    | succ k =>
      have ⟨_, e, differ⟩ := reportHidesDue hH s fun h => Nat.noConfusion (hs.symm.trans h)
      exact absurd h (notEnoughAt _ e differ)
  · refine fun first => (canKeepIff _ s).mpr ⟨fun r => r.1.gen = 0, first, fun r hr =>
      ⟨.operate, fun x e => ?_⟩⟩
    have hx : x.1.gen = 0 := (congrArg HarmonyArtifact.gen e).symm.trans hr
    refine ⟨(inv hH x).1, canOperate hH _ ((fromStart x).1 hx), fun t st => ?_⟩
    exact (congrArg WorldState.gen st.2.2).trans hx

/-- The report with one more bit, whether a revision is due, is enough at every reachable state. -/
theorem reportWithDueEnough (hH : FollowableHarmony p) (s : Reached p) :
    CanKeep (office p fun s => (report p s, due s)) s :=
  (enoughEverywhereIff hH _).mpr (fun _ _ e => congrArg Prod.snd e) s

end Dao.Alignment.Theory.SuccessorReading
