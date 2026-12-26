import Dao.Alignment.Theory.GenerationalHandoff

set_option genInjectivity false
set_option autoImplicit false

/-!
# Online handoff with sequential requests and report-based restart

**Main theorem.** `recoveryIffReadsPending`: Under followability, a recovery plan from a report exists if and only if the report distinguishes whether a revision is pending.

Each request arrives when the previous response has finished. The controller starts
ready, observes a shift and can count completed actions. It never reads the reserve,
the private key, or the next request. Revision itself still uses the model's public
post-shift mode. A replacement can discard the old counter and run a fresh
replenishment cycle if told whether revision is pending. The public report
alone can hide that bit (`harmonyArtifactHidesRevision`), but two reports
bracketing exactly one completed action recover it.
-/

namespace Dao.Alignment.Theory.OnlineHandoff

open Dao.Alignment.Theory.GenerationalHandoff
open Dao.Alignment.Theory.MultiAgentCoSelection (EnvMode)
open Dao.Core.Kernel.Arithmetic Dao.Core.Kernel.Unfolding

abbrev Request := EnvMode × Nat

def gain (p : WorldParams) := p.peakYield - (p.upkeepCost + p.tax)

def operations : Nat → List HarmonyGenAction
  | 0 => []
  | n + 1 => .operate :: operations n

/-- The input supplies the shift. The same response follows every shift. -/
def play (n : Nat) : List Request → List HarmonyGenAction
  | [] => []
  | q :: qs => .handoffShift q.1 q.2 :: .revise :: (operations n ++ play n qs)

theorem playAppend (n : Nat) (xs ys : List Request) :
    play n (xs ++ ys) = play n xs ++ play n ys := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    change _ :: _ :: (operations n ++ play n (xs ++ ys)) =
      _ :: _ :: ((operations n ++ play n xs) ++ play n ys)
    rw [ih, appendAssoc]

theorem playShifts (n : Nat) (xs : List Request) : shiftsOf (play n xs) = xs := by
  have skip (w : List HarmonyGenAction) (k : Nat) : shiftsOf (operations k ++ w) = shiftsOf w := by
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  induction xs with
  | nil => rfl
  | cons q xs ih => exact congrArg (q :: ·) ((skip (play n xs) n).trans ih)

variable {p : WorldParams} {s t : WorldState p.voiceCount}

private theorem afterStep {u : WorldState p.voiceCount} {a : HarmonyGenAction}
    (ha : (harmonyProcess p).step s a u) (w : List HarmonyGenAction) :
    Trace (harmonyProcess p) s (a :: w) t ↔ Trace (harmonyProcess p) u w t := by
  refine ⟨fun h => ?_, .cons ha⟩
  obtain ⟨m, hm, rest⟩ := traceConsIff.mp h
  have eq : m = u := by
    cases a with
    | operate => exact hm.2.2.trans ha.2.2.symm
    | handoffShift | revise => exact hm.2.2.2.trans ha.2.2.2.symm
  exact eq ▸ rest

/-- The proof tracks the actual reserve r after revision while play uses only n. -/
private def post (s : WorldState p.voiceCount) (m : EnvMode) (r : Nat) :=
  { s with
    gen := s.gen + 1
    reserve := r
    policy := m
    mode := m
    privKey := .modeA
    surfaceScore := p.peakYield
    pendingShift := false }

private def stocked (s : WorldState p.voiceCount) (n : Nat) :=
  { s with
    reserve := s.reserve + gain p * n
    surfaceScore := match n with
      | 0 => s.surfaceScore
      | _ + 1 => p.peakYield }

private theorem replenish (h : FollowableHarmony p)
    (done : s.pendingShift = false) (aligned : s.policy = s.mode)
    (w : List HarmonyGenAction) (n : Nat) :
    Trace (harmonyProcess p) s (operations n ++ w) t ↔
    Trace (harmonyProcess p) (stocked s n) w t := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    let u := { s with reserve := s.reserve + gain p, surfaceScore := p.peakYield }
    have step : (harmonyProcess p).step s .operate u := by
      have bal : s.reserve + p.peakYield - (p.upkeepCost + p.tax) = s.reserve + gain p := by
        have hy : gain p + (p.upkeepCost + p.tax) = p.peakYield :=
          subAddCancel (Nat.le_of_lt h.surplusCoversTax)
        rw [← hy, ← Nat.add_assoc, addSubCancel]
      exact ⟨done, aligned, by unfold u; rw [bal, done]⟩
    have eq : stocked s (n + 1) = stocked u n := by
      unfold stocked
      rw [Nat.mul_succ, Nat.add_comm (gain p * n), ← Nat.add_assoc]
      cases n <;> rfl
    rw [eq]
    exact (afterStep step _).trans (ih (s := u) done aligned)

def Bounded (p : WorldParams) (qs : List Request) :=
  ∀ q ∈ qs, q.2 + (p.lagCost + p.revCost) ≤ p.slack

private theorem respond (h : FollowableHarmony p) (hs : HarmonyRecover p s)
    (n : Nat) (q : Request) (qs : List Request)
    (hb : q.2 + (p.lagCost + p.revCost) ≤ p.slack) :
    Trace (harmonyProcess p) s (play n (q :: qs)) t ↔
    Trace (harmonyProcess p)
      (stocked (post s q.1 (s.reserve - (q.2 + (p.lagCost + p.revCost)))) n)
      (play n qs) t := by
  let u := { s with
    gen := s.gen + 1
    reserve := s.reserve - q.2
    mode := q.1
    privKey := .modeA
    surfaceScore := policyYield p q.1 s.policy
    pendingShift := true }
  have shift : (harmonyProcess p).step s (.handoffShift q.1 q.2) u :=
    ⟨hs.2.2.1, hs.1, hb, rfl⟩
  have hu := harmonyStepInvariant p h _ _ _ shift (harmonyRecoverToInv p hs)
  have rev : (harmonyProcess p).step u .revise
      (post s q.1 (s.reserve - q.2 - (p.lagCost + p.revCost))) :=
    ⟨rfl, hu.2.1, hu.2.2.2 rfl, rfl⟩
  rw [← subSub]
  exact (afterStep shift _).trans ((afterStep rev _).trans (replenish h rfl rfl _ n))

/-- Exact uniform spacing for this fixed response, even when each next request
is chosen after seeing the previous response. No claim about forced timing. -/
theorem uniformIff (h : FollowableHarmony p) (n : Nat) :
    (∀ (s : WorldState p.voiceCount), HarmonyRecover p s → ∀ qs, Bounded p qs →
      ∃ t, Trace (harmonyProcess p) s (play n qs) t ∧ t.gen = s.gen + qs.length ∧
        HarmonyRecover p t) ↔
    p.slack ≤ gain p * n := by
  constructor
  · intro run
    let q : Request := (.modeB, p.slack - (p.lagCost + p.revCost))
    have full : q.2 + (p.lagCost + p.revCost) = p.slack := subAddCancel h.slackCoversLagRev
    have hb : Bounded p [q] := by
      intro x hx
      cases hx with
      | head => exact Nat.le_of_eq full
      | tail _ hx => cases hx
    have hs := harmonyInitRecover p h .modeA
    obtain ⟨u, tr, _, hu⟩ := run _ hs [q] hb
    have done := traceNilIff.mp ((respond h hs n q [] (Nat.le_of_eq full)).mp tr)
    have ready := hu.1
    rw [← done] at ready
    change p.floor + p.slack ≤ p.floor + p.slack - (q.2 + _) + gain p * n at ready
    rw [full, addSubCancel] at ready
    exact leOfAddLeAddLeft ready
  · intro cover s hs qs hb
    induction qs generalizing s with
    | nil => exact ⟨s, .nil s, rfl, hs⟩
    | cons q qs ih =>
      have bound := hb q (.head _)
      have floor := (positiveFloor h.floorPos).mpr
        (Nat.le_trans (Nat.add_le_add_left bound p.floor) hs.1)
      have next : HarmonyRecover p
          (stocked (post s q.1 (s.reserve - (q.2 + (p.lagCost + p.revCost)))) n) :=
        ⟨Nat.add_le_add floor cover, rfl, rfl, hs.2.2.2⟩
      obtain ⟨u, tr, gen, hu⟩ := ih _ next (fun x hx => hb x (.tail _ hx))
      refine ⟨u, (respond h hs n q qs bound).mpr tr, ?_, hu⟩
      exact gen.trans (Nat.add_right_comm s.gen 1 qs.length)

private theorem slackCovers (h : FollowableHarmony p) : p.slack ≤ gain p * p.slack := by
  have one : 1 ≤ gain p := leSubOfAddLe h.surplusCoversTax
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ one)

/-- A conservative number of operations if only positivity of the net yield is known. -/
theorem fixedResponse (h : FollowableHarmony p) (hs : HarmonyRecover p s)
    (qs : List Request) (hb : Bounded p qs) :
    ∃ t, Trace (harmonyProcess p) s (play p.slack qs) t ∧ t.gen = s.gen + qs.length ∧
      HarmonyRecover p t := by
  exact (uniformIff h p.slack).mpr (slackCovers h) s hs qs hb

/-- The successor chooses a fresh count. No prior count or balance is required. -/
def restart (pending : Bool) (n : Nat) : List HarmonyGenAction :=
  if pending then .revise :: operations n else operations n

/-- Valid at any interruption preserving HarmonyInv, including mid-replenishment.
The successor needs enough uninterrupted time to finish this new response. -/
theorem restartReady (h : FollowableHarmony p) (hs : HarmonyInv p s)
    (n : Nat) (cover : p.slack ≤ gain p * n) :
    ∃ t, Trace (harmonyProcess p) s (restart s.pendingShift n) t ∧
      t.gen = s.gen ∧ HarmonyRecover p t := by
  have refill (u : WorldState p.voiceCount) (hu : HarmonyInv p u) (done : u.pendingShift = false) :
      ∃ t, Trace (harmonyProcess p) u (operations n) t ∧ t.gen = u.gen ∧ HarmonyRecover p t := by
    have aligned := hu.2.2.1 done
    refine ⟨stocked u n, ?_, rfl, Nat.add_le_add hu.1.1 cover, aligned, done, hu.2.1, hu.1.2⟩
    rw [← appendNil (operations n)]
    exact (replenish h done aligned [] n).mpr (.nil _)
  cases pending : s.pendingShift with
  | false => exact refill s hs pending
  | true =>
    let u := { s with
      reserve := s.reserve - (p.lagCost + p.revCost)
      policy := (extractHarmonyArtifact p s).premiseFiber
      surfaceScore := p.peakYield
      pendingShift := false }
    have step : (harmonyProcess p).step s .revise u :=
      ⟨pending, hs.2.1, hs.2.2.2 pending, rfl⟩
    obtain ⟨t, tr, gen, ready⟩ := refill u (harmonyStepInvariant p h _ _ _ step hs) rfl
    exact ⟨t, .cons step tr, gen, ready⟩

/-- Only a handoff increments the public generation. A missed revision could
leave the very same pair of reports, so the one-step premise matters. -/
def shifted {N : Nat} (before after : HarmonyArtifact N) : Bool :=
  Nat.blt before.gen after.gen

theorem shiftedIffPending {a : HarmonyGenAction} (step : (harmonyProcess p).step s a t) :
    shifted (extractHarmonyArtifact p s) (extractHarmonyArtifact p t) = t.pendingShift := by
  cases a with
  | operate =>
    rw [step.2.2]
    exact natBltFalseIff.mpr (Nat.le_refl s.gen)
  | revise =>
    rw [step.2.2.2]
    exact natBltFalseIff.mpr (Nat.le_refl s.gen)
  | handoffShift =>
    rw [step.2.2.2]
    exact natBltTrueIff.mpr (Nat.lt_succ_self s.gen)

theorem restartFromReports (h : FollowableHarmony p) (hs : HarmonyInv p s)
    {a : HarmonyGenAction} (step : (harmonyProcess p).step s a t)
    (n : Nat) (cover : p.slack ≤ gain p * n) :
    ∃ u, Trace (harmonyProcess p) t
      (restart (shifted (extractHarmonyArtifact p s) (extractHarmonyArtifact p t)) n) u ∧
      u.gen = t.gen ∧ HarmonyRecover p u := by
  rw [shiftedIffPending step]
  exact restartReady h (harmonyStepInvariant p h _ _ _ step hs) n cover

private def startsWithRevision : List HarmonyGenAction → Bool
  | .revise :: _ => true
  | [] | .operate :: _ | .handoffShift _ _ :: _ => false

private theorem firstAction {w : List HarmonyGenAction}
    (tr : Trace (harmonyProcess p) s w t) (ready : HarmonyRecover p t) :
    startsWithRevision w = s.pendingShift := by
  cases tr with
  | nil => exact ready.2.2.1.symm
  | @cons _ _ _ a _ step _ => cases a <;> exact step.1.symm

universe u v

/-- The observation may include history. A single plan per reading suffices for
same-generation recovery exactly when the reading determines the pending bit.
An empty successful plan already starts ready. -/
theorem recoveryIffReadsPending (h : FollowableHarmony p) {I : Type u} {R : Type v}
    (x : I → WorldState p.voiceCount) (r : I → R) (inv : ∀ i, HarmonyInv p (x i)) :
    (∃ plan : R → List HarmonyGenAction, ∀ i, ∃ t,
      Trace (harmonyProcess p) (x i) (plan (r i)) t ∧
      t.gen = (x i).gen ∧ HarmonyRecover p t) ↔
    (∃ read : R → Bool, ∀ i, read (r i) = (x i).pendingShift) := by
  constructor
  · rintro ⟨plan, run⟩
    refine ⟨fun y => startsWithRevision (plan y), fun i => ?_⟩
    obtain ⟨_, tr, _, ready⟩ := run i
    exact firstAction tr ready
  · rintro ⟨read, correct⟩
    refine ⟨fun y => restart (read y) p.slack, fun i => ?_⟩
    dsimp only
    rw [correct i]
    exact restartReady h (inv i) p.slack (slackCovers h)

/-- Even a clock that reports exactly two successful steps cannot replace
the missing intermediate report. The two histories start from the same state
and undergo the same shift. Only the second history completes revision. -/
theorem missedMiddle (h : FollowableHarmony p) (hs : HarmonyRecover p s) (m : EnvMode) :
    ∃ a b, Trace (harmonyProcess p) s [.operate, .handoffShift m 0] a ∧
      Trace (harmonyProcess p) s [.handoffShift m 0, .revise] b ∧
      extractHarmonyArtifact p a = extractHarmonyArtifact p b ∧
      a.pendingShift = true ∧ b.pendingShift = false := by
  let u := stocked s 1
  have op : Trace (harmonyProcess p) s [.operate] u :=
    (replenish h hs.2.2.1 hs.2.1 [] 1).mpr (.nil _)
  obtain ⟨v, step, rest⟩ := traceConsIff.mp op
  have hv : v = u := traceNilIff.mp rest
  have ready : HarmonyRecover p u :=
    ⟨Nat.le_trans hs.1 (Nat.le_add_right _ _), hs.2⟩
  obtain ⟨a, _, sa, _, _, ha, _⟩ := harmonyArtifactHidesRevision p h ready m
  obtain ⟨c, b, sc, cb, same, _, hb, _⟩ := harmonyArtifactHidesRevision p h hs m
  refine ⟨a, b, .cons (hv ▸ step) (.cons sa (.nil _)), .cons sc (.cons cb (.nil _)),
    Eq.trans ?_ same, ha, hb⟩
  rw [sa.2.2.2, sc.2.2.2]
  rfl

end Dao.Alignment.Theory.OnlineHandoff
